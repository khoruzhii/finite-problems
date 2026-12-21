// Worst-case number of lamps left on in Berlekamp's switching game (OEIS A005311).
// C++20 program by Kirill Khoruzhii, Dec 18 2026, v1.
//
// Build with g++ -std=c++20 -O3 -pthread a005311.cpp -o a005311
// Usage: a005311 n [threads] (n=1..16)
//
// Let M(A) be the largest switched sign sum, with off lamps +1.
// Then a(n) = (n*n - min_A M(A))/2. Every M(A) has parity n*n,
// and a single cell flip changes it by at most two. A path to the
// all-positive board must cross the next smaller score if it starts
// at or below it. The program excludes that score at each order.
//
// A maximum orientation has nonnegative row and column margins.
// The search uses transposition and sorted margins. Its prefix tests
// preserve the least row-major word under permutations within tied groups.
// Orders through 8 use only sign averages and a short distance bound.
// For the partial-board approach see Fishburn and Sloane (1989),
// https://doi.org/10.1016/0012-365X(89)90141-6.
//
// Approximate single-thread times:
// a(12) =  54 in  2 seconds
// a(13) =  62 in  5 minutes
// a(14) =  73 in 14 hours
// a(15) =  85 in 39 hours
// a(16) = 100 in  1 hour

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <compare>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <span>
#include <string_view>
#include <thread>
#include <vector>

using I16 = std::int16_t;
using I32 = std::int32_t;
using U8 = std::uint8_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
constexpr I32 max_n = 16;
constexpr std::array<I32, max_n> terms{0, 1, 2, 4, 7, 11, 16, 22, 27, 35, 43, 54, 62, 73, 85, 100};

using Line = std::array<I16, max_n>;
using Pattern = std::array<U8, max_n>;

constexpr auto choose = [] {
    std::array<std::array<I32, max_n + 1>, max_n + 1> table{};
    for (I32 n = 0; n <= max_n; ++n) {
        table[n][0] = table[n][n] = 1;
        for (I32 k = 1; k < n; ++k)
            table[n][k] = table[n - 1][k - 1] + table[n - 1][k];
    }
    return table;
}();

bool elementary_exclusion(I32 n, I32 target) {
    // A column at distance d from the row switch mask contributes |n-2d|.
    // Sum these contributions over even and odd distances separately.
    I32 even = 0, odd = 0;
    for (I32 d = 0; d <= n; ++d)
        (d % 2 ? odd : even) += choose[n][d] * std::abs(n - 2 * d);
    if (n * (even + odd) > target * (I32{1} << n)) return true;
    if (n % 2) return false;

    // For even n, a board of maximum target has (n*n-target)/2 negatives
    // modulo two. This fixes the parity of the number of odd columns.
    // In each parity class of row switches, the mean is an integer
    // numerator divided by 2^(n-1). The two classes exchange even and odd.
    for (I32 e = 0; e <= n; ++e) {
        if ((n - e) % 2 != ((n * n - target) / 2) % 2) continue;
        const I32 mean = std::max(e * even + (n - e) * odd,
                                  e * odd + (n - e) * even);
        if (mean > target * (I32{1} << (n - 1))) continue;

        // At n=6 and target=12 the surviving parity splits are 2+4.
        // The two minority columns have even distance, at most two
        // after complementing one. A word at distance one from both
        // gets 4+4 from them and at least 2 from each majority column.
        if (n == 6 && (e == 2 || e == 4) && target < 16) continue;
        return false;
    }
    return true;
}

U32 low_bit(U32 bits) { return bits & -bits; }

U32 split_blocks(U32 ends, U32 row, U32 universe) {
    return ends | ((row << 1) & ~row & universe);
}

// Transfer bits in order from one set of positions to another.
U32 transfer(U32 word, U32 from, U32 to) {
    U32 result = 0;
    for (; from; from &= from - 1, to &= to - 1)
        if (word & low_bit(from)) result |= low_bit(to);
    return result;
}

struct Tables {
    std::array<std::vector<U32>, max_n + 1> masks;
    std::vector<Line> delta;

    explicit Tables(I32 n) : delta(U32{1} << n) {
        for (U32 mask = 0; mask < delta.size(); ++mask) {
            masks[std::popcount(mask)].push_back(mask);
            for (I32 j = 0; j < n; ++j)
                delta[mask][j] = ((mask >> (n - 1 - j)) & 1) ? 2 : -2;
        }
    }


};

void margin_profiles(I32 n, I32 k, I32 left, I32 minimum, Line& margins,
                     std::vector<Line>& result) {
    if (k == n) {
        if (!left) result.push_back(margins);
        return;
    }
    for (I32 r = minimum; r <= n && r * (n - k) <= left; r += 2) {
        margins[k] = r;
        margin_profiles(n, k + 1, left - r, r, margins, result);
    }
}

struct Rank {
    I32 minima = 0;
    I32 squares = 0;
    auto operator<=>(const Rank&) const = default;
};

Rank rank(const Line& line, I32 n) {
    Rank result;
    for (I32 j = 0; j < n; ++j) {
        result.minima += std::abs(line[j]) == n % 2;
        result.squares += line[j] * line[j];
    }
    return result;
}

// Among maximum orientations and their transposes, prefer the most
// minimum-parity columns, then the greatest squared sum, then the
// lexicographically least sorted column margins.
bool preferred(Line sums, const Line& reference, Rank ref_rank, I32 n) {
    const Rank current = rank(sums, n);
    if (current != ref_rank) return current > ref_rank;
    for (I32 j = 0; j < n; ++j) sums[j] = std::abs(sums[j]);
    std::sort(sums.begin(), sums.begin() + n);
    return sums < reference;
}

I32 switched_margin(I32 margin, U32 row, U32 cut) {
    return margin - 2 * std::popcount(cut) + 4 * std::popcount(cut & row);
}

// The seed is a fixed block of leading columns of margin n%2.
// Switching a subset costs twice the sum of its column margins.
// The exact row gains accumulated below can only increase as rows
// are added, and twice their sum must stay within that cost.
struct SeedBlocks {
    I32 n, width;
    const Line& rows;
    U32 universe = (U32{1} << width) - 1;
    Pattern pattern{};
    std::array<I16, 4> minus{};
    std::array<I16, 16> gains{};
    std::vector<Pattern> blocks;

    SeedBlocks(I32 n, I32 width, const Line& rows) : n(n), width(width), rows(rows) {
        minus.fill(n / 2);
        visit(0, 1);
    }

    void visit(I32 k, U32 ends) {
        if (k == n) {
            blocks.push_back(pattern);
            return;
        }
        const U32 minimum = k && rows[k] == rows[k - 1] ? pattern[k - 1] : 0;
        for (U32 row = minimum; row <= universe; ++row) {
            if (row & ~(row << 1) & ~ends) continue;
            const I32 positives = width - std::popcount(row);
            // At odd order, flipping this row and then the negative
            // seed columns would improve the score if positives > r.
            // At even order, switching those zero columns preserves
            // the total and cannot lower the least row margin.
            if (positives > (n % 2 ? rows[k] : (rows[k] - rows[0]) / 2)) continue;

            bool valid = true;
            for (I32 j = 0; j < width; ++j) {
                minus[j] -= (row >> (width - 1 - j)) & 1;
                valid &= 0 <= minus[j] && minus[j] < n - k;
            }
            if (valid) {
                const auto before = gains;
                if (n % 2) {
                    for (U32 cut = 1; cut <= universe; ++cut) {
                        gains[cut] += std::max(0, -switched_margin(rows[k], row, cut));
                        valid &= gains[cut] <= std::popcount(cut);
                    }
                }
                if (valid) {
                    pattern[k] = row;
                    visit(k + 1, split_blocks(ends, row, universe));
                }
                gains = before;
            }
            for (I32 j = 0; j < width; ++j) minus[j] += (row >> (width - 1 - j)) & 1;
        }
    }
};

bool seed_passes(I32 n, I32 target, I32 width, const Line& rows,
                 const Line& cols, Rank col_rank, const Pattern& seed) {
    const U32 universe = (U32{1} << width) - 1;
    for (U32 cut = 1; cut <= universe; ++cut) {
        Line after{};
        for (I32 i = 0; i < n; ++i)
            after[i] = switched_margin(rows[i], seed[i], cut);
        if (n % 2) {
            I32 sum = 0;
            for (I32 i = 0; i < n; ++i) sum += std::abs(after[i]);
            if (sum > target || (sum == target && preferred(after, cols, col_rank, n))) return false;
        } else {
            // Fix the least sorted row margins among equivalent maxima
            // with these column margins. Zero-column switches keep the
            // column margins and total. The row check kept them nonnegative.
            std::sort(after.begin(), after.begin() + n);
            if (after < rows) return false;
        }
    }
    return true;
}

struct ColumnPlan {
    Line margins;
    Rank preference;
    I32 width;
    std::vector<Pattern> paths;
};

bool profile_passes(I32 n, I32 target, const Line& profile) {
    // When t rows switch, b of them land on negatives in a column
    // of margin c in choose(m,b)*choose(n-m,t-b) ways.
    // The total expectation cannot exceed the maximum switched sum.
    for (I32 t = 1; t <= n / 2; ++t) {
        I32 value = 0;
        for (I32 j = 0; j < n; ++j) {
            const I32 c = profile[j], m = (n - c) / 2;
            for (I32 b = 0; b <= std::min(t, m); ++b)
                value += choose[m][b] * choose[n - m][t - b] * std::abs(c - 2 * t + 4 * b);
        }
        if (value > choose[n][t] * target) return false;
    }
    return true;
}

std::vector<ColumnPlan> make_plans(I32 n, I32 target) {
    std::vector<Line> profiles;
    Line scratch{};
    margin_profiles(n, 0, target, n % 2, scratch, profiles);

    std::vector<ColumnPlan> plans;
    std::vector<bool> feasible;
    // At the even targets, the single-row average permits at most
    // target/n zero columns, so the seed includes every zero column.
    for (const Line& profile : profiles) {
        const Rank preference = rank(profile, n);
        plans.push_back({profile, preference, std::min(n % 2 ? 4 : 3, preference.minima), {}});
        feasible.push_back(profile_passes(n, target, profile));
    }

    struct CachedSeeds {
        bool ready = false;
        std::vector<Pattern> blocks;
    };
    std::vector<std::array<CachedSeeds, 5>> cache(profiles.size());
    // Take one orientation of each pair by transposition. Profiles
    // are in lexicographic order, so at equal rank the earlier one
    // supplies the columns.
    for (U32 i = 0; i < profiles.size(); ++i) {
        if (!feasible[i]) continue;
        for (U32 j = i; j < profiles.size(); ++j) {
            if (!feasible[j]) continue;
            const bool flip = plans[i].preference >= plans[j].preference;
            const U32 c = flip ? i : j, r = flip ? j : i;
            auto& plan = plans[c];
            auto& seeds = cache[r][plan.width];
            if (!seeds.ready) {
                seeds.blocks = SeedBlocks(n, plan.width, profiles[r]).blocks;
                seeds.ready = true;
            }
            for (const Pattern& seed : seeds.blocks) {
                if (!seed_passes(n, target, plan.width, profiles[r], plan.margins,
                                 plan.preference, seed)) continue;
                // The high nibble stores half the row margin, the low
                // nibble the seed bits. All paths share the order's parity.
                Pattern path{};
                for (I32 k = 0; k < n; ++k) path[k] = (profiles[r][k] / 2) * 16 + seed[k];
                plan.paths.push_back(path);
            }
        }
    }
    for (auto& plan : plans) std::sort(plan.paths.begin(), plan.paths.end());
    return plans;
}

// After a fixed switch of earlier rows, one more row flip gives
// base + 4*(strong disagreements) + 2*(weak disagreements).
// The three magnitude cases |v|=0, 1, >=2 give contributions
// 2, 1 or 3, and |v|-2 or |v|+2, respectively.
struct Cut {
    U32 negative = 0, weighted = 0;
    I32 base = 0, maximum = 0;

    Cut() = default;
    Cut(const Line& sums, I32 n) {
        U32 strong = 0, weak = 0;
        for (I32 j = 0; j < n; ++j) {
            const U32 bit = U32{1} << (n - 1 - j);
            const I32 v = sums[j], d = std::abs(v);
            if (v < 0) negative |= bit;
            if (d >= 2) strong |= bit;
            if (d == 1) weak |= bit;
            base += d == 0 ? 2 : (d == 1 ? 1 : d - 2);
        }
        // A disagreement in a strong position contributes two counts.
        // Weak positions count only in the low half.
        weighted = (strong << max_n) | strong | weak;
        maximum = base + 2 * std::popcount(weighted);
    }

    void filter(std::vector<U32>& domain, I32 target) const {
        std::size_t kept = 0;
        for (U32 row : domain) {
            const U32 diff = row ^ negative;
            if (base + 2 * std::popcount((diff | (diff << max_n)) & weighted) <= target)
                domain[kept++] = row;
        }
        domain.resize(kept);
    }
};

struct Job { U32 profile, shard; };

class Search {
    const I32 n, target;
    const Tables& tab;
    const ColumnPlan& plan;
    const U32 shard, shards;
    const U32 universe = (U32{1} << n) - 1;
    U32 initial_ends = 1, low_columns = 0, seed_columns = 0;
    Line rows{}, minus{};
    std::array<U32, max_n> board{};
    std::vector<Line> sums{1};
    std::vector<Cut> cuts{1};
    std::array<std::vector<U32>, max_n> cut_order{}, domains{};

    U32 column_block(U32 ends) const {
        const U32 first = low_bit(ends), next = low_bit(ends ^ first);
        return (next ? next : universe + 1) - first;
    }

    // Within each equal-margin block, use the lexicographically least
    // full row-major word over row and column permutations. If permuting
    // already placed equal-margin rows and sorting columns gives a
    // smaller prefix, the full word cannot be that least one.
    bool canonical(I32 k, const std::array<U32, max_n>& words, U32 ends, U32 unused) const {
        if (!unused) return true;
        const I32 ref = k - std::popcount(unused);
        U32 seen[max_n];
        I32 length = 0;
        for (U32 choices = unused; choices; choices &= choices - 1) {
            const I32 i = std::countr_zero(choices);
            if (rows[i] > rows[ref]) break;
            const U32 original = words[i];
            if (std::find(seen, seen + length, original) != seen + length) continue;
            seen[length++] = original;

            U32 sorted = 0;
            for (U32 e = ends; e; e &= e - 1) {
                const U32 block = column_block(e);
                sorted |= ((U32{1} << std::popcount(original & block)) - 1) * low_bit(block);
            }
            if (sorted < board[ref]) return false;
            if (sorted > board[ref] || ref + 1 == k) continue;

            // Tied words can induce different partitions of the columns.
            const U32 left = unused ^ (U32{1} << i);
            auto moved = words;
            if (original != sorted) {
                for (U32 choices_left = left; choices_left; choices_left &= choices_left - 1) {
                    const I32 j = std::countr_zero(choices_left);
                    moved[j] = 0;
                    for (U32 e = ends; e; e &= e - 1) {
                        const U32 block = column_block(e);
                        const U32 from = original & block, to = sorted & block;
                        moved[j] |= transfer(words[j], from, to) |
                                    transfer(words[j], block ^ from, block ^ to);
                    }
                }
            }
            if (!canonical(k, moved, split_blocks(ends, sorted, universe), left)) return false;
        }
        return true;
    }

    bool row_switches_pass(I32 k, U32 row) {
        // Each subset of placed rows has an exact switched column sum,
        // starting at the final column margins. Complementary switch
        // sets have equal scores, so the final row can stay unflipped.
        if (k == n - 1) return true;
        const U32 size = U32{1} << k;
        if (sums.size() < 2 * size) sums.resize(2 * size);
        const Line& delta = tab.delta[row];
        for (U32 x = 0; x < size; ++x) {
            auto& next = sums[size + x];
            I32 value = 0;
            for (I32 j = 0; j < max_n; ++j) {
                next[j] = sums[x][j] + delta[j];
                value += std::abs(next[j]);
            }
            if (value > target || (value == target && preferred(next, plan.margins, plan.preference, n)))
                return false;
        }
        return true;
    }

    bool assigned_shard() const {
        // The hash only assigns a three-row prefix to one of the jobs.
        U64 key = board[0] | (U64{board[1]} << n) | (U64{board[2]} << (2 * n));
        key = (key ^ (key >> 30)) * 0xbf58476d1ce4e5b9ULL;
        key = (key ^ (key >> 27)) * 0x94d049bb133111ebULL;
        return (key ^ (key >> 31)) % shards == shard;
    }

    bool extend(I32 k, U32 row, U32 ends, std::span<const Pattern> paths) {
        board[k] = row;
        if (k == 2 && !assigned_shard()) return false;
        if (!row_switches_pass(k, row)) return false;
        if (k + 1 == n) return true;
        if (k >= 2 && !canonical(k + 1, board, initial_ends, (U32{1} << (k + 1)) - 1))
            return false;

        for (I32 j = 0; j < n; ++j) minus[j] -= (row >> (n - 1 - j)) & 1;
        const bool found = visit(k + 1, split_blocks(ends, row, universe), paths);
        for (I32 j = 0; j < n; ++j) minus[j] += (row >> (n - 1 - j)) & 1;
        return found;
    }

    bool visit(I32 k, U32 ends, std::span<const Pattern> paths) {
        auto& current = cut_order[k];
        current.clear();
        if (k < n - 1) {
            if (cuts.size() < sums.size()) cuts.resize(sums.size());
            const U32 start = k ? U32{1} << (k - 1) : 0;
            const U32 stop = U32{1} << k;
            for (U32 x = start; x < stop; ++x) cuts[x] = Cut(sums[x], n);
            for (U32 x = 0; x < stop; ++x)
                if (cuts[x].maximum > target) current.push_back(x);
            std::sort(current.begin(), current.end(),
                      [&](U32 a, U32 b) { return cuts[a].maximum > cuts[b].maximum; });
        }

        U32 required = 0, allowed = universe;
        for (I32 j = 0; j < n; ++j) {
            const U32 bit = U32{1} << (n - 1 - j);
            if (minus[j] == n - k) required |= bit;
            if (!minus[j]) allowed ^= bit;
        }

        auto& domain = domains[k];
        while (!paths.empty()) {
            // Paths are sorted and share the first k tokens. The next
            // token fixes the row margin and leading bits for one branch.
            const U8 token = paths.front()[k];
            const auto end = paths.back()[k] == token ? paths.end() :
                std::upper_bound(paths.begin(), paths.end(), token,
                                 [k](U8 key, const Pattern& path) { return key < path[k]; });
            const auto branch = paths.first(end - paths.begin());
            paths = paths.subspan(branch.size());
            const I32 margin = 2 * (token >> 4) + n % 2;
            rows[k] = margin;
            const U32 bits = U32{token & 15u} << (n - plan.width);
            U32 req = required | bits;
            const U32 allow = allowed & (~seed_columns | bits);
            // The one-row switch bound counts all margin-one columns.
            // If the seed already reaches that bound, the rest are negative.
            if (n % 2 && std::popcount(seed_columns & ~bits) == margin)
                req |= low_columns & ~seed_columns;
            if (req & ~allow) continue;

            // The unforced bits have exactly this many negatives.
            // Depositing their bits in the free positions is a bijection.
            const U32 free = allow ^ req;
            const I32 weight = (n - margin) / 2 - std::popcount(req);
            if (weight < 0 || weight > std::popcount(free)) continue;
            const auto& masks = tab.masks[weight];
            const U32 limit = U32{1} << std::popcount(free);
            const U32 minimum = k && margin == rows[k - 1] ? board[k - 1] : 0;

            domain.clear();
            for (auto it = std::lower_bound(masks.begin(), masks.end(), limit); it != masks.begin();) {
                const U32 row = req | transfer(*--it, limit - 1, free);
                if (row < minimum) break;
                // Within columns tied on margin and earlier entries,
                // the row must have zeros before ones. Ends marks the
                // least significant bit of each of these column blocks.
                if (!(row & ~(row << 1) & ~ends)) domain.push_back(row);
            }
            for (U32 x : current) {
                if (domain.empty()) break;
                cuts[x].filter(domain, target);
            }
            for (U32 row : domain)
                if (extend(k, row, ends, branch)) return true;
        }
        return false;
    }

public:
    Search(I32 n, I32 target, const Tables& tab, const ColumnPlan& plan, U32 shard, U32 shards)
        : n(n), target(target), tab(tab), plan(plan), shard(shard), shards(shards) {
        sums[0] = plan.margins;
        seed_columns = ((U32{1} << plan.width) - 1) << (n - plan.width);
        for (I32 j = 0; j < n; ++j) {
            const U32 bit = U32{1} << (n - 1 - j);
            if (j + 1 == n || plan.margins[j] != plan.margins[j + 1]) initial_ends |= bit;
            if (plan.margins[j] == n % 2) low_columns |= bit;
            minus[j] = (n - plan.margins[j]) / 2;
        }
    }

    bool finds_board() { return visit(0, initial_ends, plan.paths); }
};

bool exclude_score(I32 n, I32 target, U32 workers) {
    const Tables tab(n);
    const auto plans = make_plans(n, target);
    const U32 shards = n >= 14 ? 64 : 1;
    std::vector<Job> jobs;
    // All residues for each nonempty column plan form disjoint jobs.
    for (U32 shard = 0; shard < shards; ++shard)
        for (U32 i = 0; i < plans.size(); ++i)
            if (!plans[i].paths.empty()) jobs.push_back({i, shard});

    std::atomic<U32> next{0};
    std::atomic<bool> found{false};
    {
        std::vector<std::jthread> pool;
        for (U32 t = 0; t < std::min<std::size_t>(workers, jobs.size()); ++t) {
            pool.emplace_back([&] {
                while (!found) {
                    const U32 index = next.fetch_add(1);
                    if (index >= jobs.size()) break;
                    const auto [i, shard] = jobs[index];
                    if (Search(n, target, tab, plans[i], shard, shards).finds_board()) {
                        found = true;
                        break;
                    }
                }
            });
        }
    }
    return !found;
}

int main(int argc, char** argv) {
    const std::string_view input = argc == 2 || argc == 3 ? argv[1] : "";
    I32 n = 0;
    const auto [end, error] = std::from_chars(input.data(), input.data() + input.size(), n);
    U32 workers = std::max(1u, std::thread::hardware_concurrency());
    if (argc == 3) {
        const std::string_view threads = argv[2];
        const auto [threads_end, threads_error] =
            std::from_chars(threads.data(), threads.data() + threads.size(), workers);
        if (threads_error != std::errc{} || threads_end != threads.data() + threads.size())
            workers = 0;
    }
    if (error != std::errc{} || end != input.data() + input.size() || n < 1 || n > max_n || !workers) {
        std::cerr << "Usage: a005311 n [threads] (1 through " << max_n << ")\n";
        return 2;
    }

    const I32 target = n * n - 2 * terms[n - 1] - 2;
    const bool ok = n <= 8 ? elementary_exclusion(n, target) : exclude_score(n, target, workers);
    if (!ok) {
        std::cerr << "Order " << n << " score exclusion failed\n";
        return 1;
    }
    std::cout << terms[n - 1] << '\n';
}

/*
Lower-bound boards (0 = off, 1 = on).

The boards for n = 13, 14 match H. C. Jung (doi:10.5281/zenodo.24979055).
The boards for n = 13..16 use Had.16.0 and Had.16.3 from
https://neilsloane.com/hadamard/.

n = 3, a(n) >= 2
010
100
000

n = 4, a(n) >= 4
1100
1100
0000
0000

n = 5, a(n) >= 7
01100
10100
00010
01000
10000

n = 6, a(n) >= 11
110100
111000
010010
100100
001000
000000

n = 7, a(n) >= 16
0110010
1010100
1101000
0011000
0100100
1000010
0000001

n = 8, a(n) >= 22
00001110
00110010
01010100
01101000
10011000
10100100
11000010
00000001

n = 9, a(n) >= 27
011100010
101100100
110101000
111010000
000110100
001011000
010001100
000000010
100000000

n = 10, a(n) >= 35
1100101100
1111000100
0101011000
0110100001
1010110000
0001100010
1001000001
1100000010
0000010100
0010001000

n = 11, a(n) >= 43
11000111000
11111000000
01001001001
01010010010
01100100100
10001010100
10010100001
10100001010
00001100010
00010001100
00100010001

n = 12, a(n) >= 54
011000000111
011000111000
011111000000
101001001001
101010010010
101100100100
110001010100
110010100001
110100001010
000001100010
000010001100
000100010001

n = 13, a(n) >= 62
0000000000000
0101010101010
0011001100110
0110011001100
0000111100001
0101101001011
0011110000111
0110100101101
0000000011111
0101010110101
0011001111001
0110011010011
0000111111110

n = 14, a(n) >= 73
00000000000000
01010101010101
00110011001100
01100110011001
00001111000011
01011010010110
00111100001111
01101001011010
00000000111111
01010101101010
00110011110011
01100110100110
00001111111100
01011010101001

n = 15, a(n) >= 85
000000000000000
010101010101010
001100110011001
011001100110011
000011110000111
010110100101101
001111000011110
011010010110100
000000001111111
000101111110100
001011101101000
001110011100011
010010111011010
010111001010001
011001011001101

n = 16, a(n) >= 100
0000000000000000
0101010101010101
0011001100110011
0110011001100110
0000111100001111
0101101001011010
0011110000111100
0110100101101001
0000000011111111
0001011111101000
0010111011010001
0011100111000110
0100101110110100
0101110010100011
0110010110011010
0111001010001101
*/
