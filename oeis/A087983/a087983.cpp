// Number of different values taken by the permanent of n X n (0,1)-matrices (OEIS A087983).
// C++20 program by Kirill Khoruzhii, Oct 29 2026, v1.
//
// Compute spectra in increasing order. Extend smaller matrices by an identity
// block and bound the remaining zero layers by Bregman and Laplace expansions.
// Enumerate rectangular prefixes up to row and column permutations and
// complete their last column by subset sums of its cofactors.
//
// Usage: a087983 n [threads]   (n=0..12)
// 
// Approximate single-thread times:
// a(9)  =    64008 in 30 seconds
// a(10) =   590330 in  5 minutes
// a(11) =  6139091 in 90 minutes
// a(12) = 70606815 in 30 hours

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <cstdint>
#include <functional>
#include <iostream>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <unordered_set>
#include <utility>
#include <vector>

using U8 = std::uint8_t;
using U16 = std::uint16_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using U128 = unsigned __int128;
using Columns = std::array<U16, 12>;
using Permutation = std::array<U8, 24>;
using Profile = std::array<U8, 12>;

constexpr auto factorial = [] {
    std::array<U32, 13> a{};
    a[0] = 1;
    for (int i = 1; i <= 12; ++i) a[i] = a[i - 1] * i;
    return a;
}();

struct ArrayHash {
    template<class T, std::size_t N>
    std::size_t operator()(const std::array<T, N>& a) const {
        U64 h = 1469598103934665603ULL;
        for (T x : a) h = (h ^ x) * 1099511628211ULL;
        return h;
    }
};

template<class T, std::size_t N, class Less = std::less<>>
void sort_prefix(std::array<T, N>& a, int n, Less less = {}) {
    for (int i = 1; i < n; ++i) {
        T value = a[i];
        int j = i;
        while (j && less(value, a[j - 1])) { a[j] = a[j - 1]; --j; }
        a[j] = value;
    }
}

U128 power(U128 x, int n) {
    U128 r = 1;
    while (n--) r *= x;
    return r;
}

bool power_ge(U32 x, int n, U128 target) {
    U128 r = 1;
    while (n--) {
        if (r > target / x) return true;
        r *= x;
    }
    return r >= target;
}

U32 root_ceiling(int n, U32 scale) {
    const U128 target = U128(factorial[n]) * power(scale, n);
    U32 lo = 1, hi = scale * n;
    while (lo < hi) {
        U32 mid = (lo + hi) / 2;
        if (power_ge(mid, n, target)) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

void profiles(int n, int at, int minimum, int left, Profile& p, std::vector<Profile>& out) {
    if (at == n) {
        if (!left) out.push_back(p);
        return;
    }
    const int slots = n - at;
    if (left < minimum * slots || left > (n - 1) * slots) return;
    for (int d = minimum; d < n && d <= left / slots; ++d) {
        if (left - d > (n - 1) * (slots - 1)) continue;
        p[at] = U8(d);
        profiles(n, at + 1, d, left - d, p, out);
    }
}

// upper[z] bounds matrices with at least z zeros.
std::vector<U32> upper_bounds(int n, const std::vector<U32>& previous) {
    const int size = int(previous.size());
    const U128 denominator = power(200, n);
    std::array<U32, 13> root{};
    for (int d = 1; d <= n; ++d) root[d] = root_ceiling(d, 200);
    std::vector<U128> product(n * n + 1);
    product[0] = 1;
    for (int r = 0; r < n; ++r) {
        std::vector<U128> next(n * n + 1);
        for (int s = 0; s <= r * n; ++s) if (product[s])
            for (int d = 1; d <= n; ++d)
                next[s + d] = std::max(next[s + d], product[s] * root[d]);
        product.swap(next);
    }
    std::vector<U32> upper(size);
    for (int z = 0; z <= n * n; ++z)
        upper[z] = U32(std::min<U128>(factorial[n], product[n * n - z] / denominator));

    struct Bound {
        Profile count{};
        U32 bregman = 0;
        std::array<std::array<U64, 13>, 12> row{};
    };
    const int last = std::min(n * (n - 1), 30);
    for (int z = 0; z <= last; ++z) {
        Profile p{};
        std::vector<Profile> states;
        profiles(n, 0, 0, z, p, states);
        std::vector<Bound> bounds;
        for (const Profile& q : states) {
            Bound b;
            U128 numerator = 1;
            for (int j = 0; j < n; ++j) {
                numerator *= root[n - q[j]];
                ++b.count[q[j]];
            }
            b.bregman = U32(std::min<U128>(factorial[n], numerator / denominator));
            for (int d = 0; d < n; ++d) {
                std::array<U64, 12> weight{};
                std::array<int, 12> sorted{};
                std::iota(sorted.begin(), sorted.end(), 0);
                U64 total = 0;
                for (int j = 0; j < n; ++j) {
                    int minor = z - d - q[j];
                    weight[j] = minor < 0 ? factorial[n - 1] : previous[minor];
                    total += weight[j];
                }
                sort_prefix(sorted, n, [&](int a, int c) { return weight[a] < weight[c]; });
                for (int k = 1; k <= n; ++k) {
                    std::array<int, 12> lo{}, hi{};
                    int low = 0, high = 0;
                    U64 removed = 0;
                    for (int j = 0; j < n; ++j) {
                        lo[j] = std::max(0, int(q[j]) - (n - k));
                        hi[j] = std::min(k, int(q[j]));
                        low += lo[j]; high += hi[j];
                        removed += U64(lo[j]) * weight[j];
                    }
                    if (k * d < low || k * d > high) continue;
                    int extra = k * d - low;
                    for (int i = 0; i < n && extra; ++i) {
                        int j = sorted[i];
                        int take = std::min(extra, hi[j] - lo[j]);
                        removed += U64(take) * weight[j]; extra -= take;
                    }
                    b.row[d][k] = (k * total - removed) / k;
                }
            }
            bounds.push_back(b);
        }
        U64 best = 0;
        for (std::size_t r = 0; r < bounds.size(); ++r)
            for (std::size_t c = 0; c <= r; ++c) {
                const Bound& a = bounds[r];
                const Bound& b = bounds[c];
                U64 value = std::min(a.bregman, b.bregman);
                if (value <= best) continue;
                for (int d = 0; d < n; ++d) {
                    if (a.count[d]) value = std::min(value, b.row[d][a.count[d]]);
                    if (b.count[d]) value = std::min(value, a.row[d][b.count[d]]);
                }
                best = std::max(best, value);
            }
        upper[z] = U32(std::min<U64>(upper[z], best));
    }
    for (int z = 1; z < size; ++z) upper[z] = std::min(upper[z], upper[z - 1]);
    return upper;
}

struct Values {
    U32 maximum;
    std::size_t size;
    std::unique_ptr<std::atomic<U64>[]> bits;

    explicit Values(int n) : maximum(factorial[n]), size((U64(maximum) + 64) / 64),
        bits(std::make_unique<std::atomic<U64>[]>(size)) {
        for (std::size_t i = 0; i < size; ++i) bits[i].store(0, std::memory_order_relaxed);
    }
    U64 word(std::size_t i) const { return bits[i].load(std::memory_order_acquire); }
    bool contains(U32 value) const { return (word(value >> 6) >> (value & 63)) & 1; }
    void add(U32 value) {
        if (contains(value)) return;
        bits[value >> 6].fetch_or(U64(1) << (value & 63), std::memory_order_acq_rel);
    }
    U32 prefix(U32 start = 0) const {
        while (start <= maximum) {
            int offset = start & 63;
            U64 lower = offset ? (U64(1) << offset) - 1 : 0;
            U64 missing = ~word(start >> 6) & ~lower;
            if (missing) return std::min(maximum + 1, (start & ~U32(63)) + std::countr_zero(missing));
            start = std::min(maximum + 1, (start & ~U32(63)) + 64);
        }
        return start;
    }
    U32 count() const {
        U32 result = 0;
        for (std::size_t i = 0; i < size; ++i) result += std::popcount(word(i));
        return result;
    }
};

std::array<int, 24> orbits(int size, const std::vector<Permutation>& generators,
                           U32 fixed = 0) {
    std::array<int, 24> parent{};
    std::iota(parent.begin(), parent.end(), 0);
    auto find = [&](int x) {
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    };
    for (const Permutation& p : generators) {
        bool allowed = true;
        for (U32 b = fixed; b; b &= b - 1) {
            int x = std::countr_zero(b);
            allowed &= p[x] == x;
        }
        if (allowed) for (int x = 0; x < size; ++x) parent[find(x)] = find(p[x]);
    }
    for (int x = 0; x < size; ++x) parent[x] = find(x);
    return parent;
}

struct Canonical {
    Columns code{};
    Permutation order{};
    std::vector<Permutation> generators;
};

struct Labeler {
    using Partition = std::vector<U32>;
    int rows, cols, size;
    std::array<U32, 24> adjacent{};
    Canonical best;
    bool found = false;

    Labeler(int r, const Columns& columns, int c) : rows(r), cols(c), size(r + c) {
        for (int j = 0; j < cols; ++j) {
            adjacent[rows + j] = columns[j];
            for (U32 b = columns[j]; b; b &= b - 1) adjacent[std::countr_zero(b)] |= 1U << (rows + j);
        }
    }
    void add(const Permutation& p) {
        bool identity = true;
        for (int i = 0; i < size; ++i) identity &= p[i] == i;
        if (!identity && std::find(best.generators.begin(), best.generators.end(), p) == best.generators.end())
            best.generators.push_back(p);
    }
    bool twins(U32 cell) const {
        U32 first = adjacent[std::countr_zero(cell)];
        for (U32 b = cell; b; b &= b - 1)
            if (adjacent[std::countr_zero(b)] != first) return false;
        return true;
    }
    void refine(Partition& partition) const {
        for (;;) {
            Partition next;
            bool changed = false;
            for (U32 cell : partition) {
                if (std::has_single_bit(cell)) { next.push_back(cell); continue; }
                struct Entry { U8 vertex; std::array<U8, 24> signature{}; };
                std::vector<Entry> entries;
                for (U32 b = cell; b; b &= b - 1) {
                    int v = std::countr_zero(b);
                    Entry e{U8(v), {}};
                    for (std::size_t i = 0; i < partition.size(); ++i)
                        e.signature[i] = U8(std::popcount(adjacent[v] & partition[i]));
                    entries.push_back(e);
                }
                std::sort(entries.begin(), entries.end(), [](const Entry& a, const Entry& b) {
                    return a.signature != b.signature ? a.signature < b.signature : a.vertex < b.vertex;
                });
                U32 group = 0;
                for (std::size_t i = 0; i < entries.size(); ++i) {
                    if (i && entries[i].signature != entries[i - 1].signature) {
                        next.push_back(group); group = 0; changed = true;
                    }
                    group |= 1U << entries[i].vertex;
                }
                next.push_back(group);
            }
            partition.swap(next);
            if (!changed) return;
        }
    }
    void search(Partition partition, U32 fixed) {
        refine(partition);
        int branch = -1;
        for (std::size_t i = 0; i < partition.size(); ++i) {
            U32 cell = partition[i];
            if (twins(cell)) {
                int first = std::countr_zero(cell);
                for (U32 b = cell & (cell - 1); b; b &= b - 1) {
                    Permutation p{};
                    std::iota(p.begin(), p.end(), 0);
                    std::swap(p[first], p[std::countr_zero(b)]);
                    add(p);
                }
            } else if (branch < 0 || std::popcount(cell) < std::popcount(partition[branch])) branch = int(i);
        }
        if (branch < 0) {
            Permutation order{};
            int at = 0;
            for (U32 cell : partition)
                for (U32 b = cell; b; b &= b - 1) order[at++] = U8(std::countr_zero(b));
            Columns code{};
            for (int c = 0; c < cols; ++c)
                for (int r = 0; r < rows; ++r)
                    if ((adjacent[order[rows + c]] >> order[r]) & 1U) code[c] |= U16(1U << (rows - 1 - r));
            if (!found || code < best.code) {
                found = true; best.code = code; best.order = order;
            } else if (code == best.code) {
                Permutation p{};
                std::iota(p.begin(), p.end(), 0);
                for (int i = 0; i < size; ++i) p[best.order[i]] = order[i];
                add(p);
            }
            return;
        }
        const U32 cell = partition[branch];
        U32 processed = 0;
        for (U32 b = cell; b; b &= b - 1) {
            int v = std::countr_zero(b);
            const auto orbit = orbits(size, best.generators, fixed);
            bool duplicate = false;
            for (U32 done = processed; done; done &= done - 1)
                duplicate |= orbit[v] == orbit[std::countr_zero(done)];
            if (duplicate) continue;
            Partition child = partition;
            child[branch] = 1U << v;
            child.insert(child.begin() + branch + 1, cell ^ (1U << v));
            search(std::move(child), fixed | (1U << v));
            processed |= 1U << v;
        }
    }
    Canonical run() {
        Partition partition{(1U << rows) - 1};
        if (cols) partition.push_back(((1U << cols) - 1) << rows);
        search(std::move(partition), 0);
        return std::move(best);
    }
};

Canonical canonical(int rows, const Columns& columns, int count) { return Labeler(rows, columns, count).run(); }

U32 permute_mask(U32 mask, const Permutation& p) {
    U32 result = 0;
    while (mask) {
        U32 bit = mask & -mask;
        result |= 1U << p[std::countr_zero(bit)]; mask ^= bit;
    }
    return result;
}

struct Model {
    int n, prefix_zeros;
    U32 full, cutoff;
    std::vector<U32> upper;
    std::array<U32, 13> root{};
    std::array<std::array<U128, 13>, 13> powers{};
    U128 denominator;
    std::array<std::vector<U32>, 13> masks;

    Model(int order, U32 known, std::vector<U32> bounds)
        : n(order), full((1U << n) - 1), cutoff(known), upper(std::move(bounds)), denominator(power(100, n)) {
        int z = 0;
        while (upper[z] > cutoff) ++z;
        int cap = std::max(0, z - 1);
        prefix_zeros = cap - (cap + n - 1) / n;
        for (U32 mask = 0; mask <= full; ++mask) masks[std::popcount(mask)].push_back(mask);
        for (int d = 1; d <= n; ++d) root[d] = root_ceiling(d, 100);
        for (int d = 0; d <= n; ++d) {
            powers[d][0] = 1;
            for (int k = 1; k <= n; ++k) powers[d][k] = powers[d][k - 1] * root[d];
        }
    }
};

struct Counter {
    const Model& model;
    Values& values;
    Columns columns{};
    std::array<std::array<U32, 1U << 12>, 13> dp{};
    std::array<U128, 13> bregman{};
    std::array<std::array<U32, 1U << 12>, 12> stamps{};
    std::array<U32, 12> tokens{};
    std::unordered_set<std::array<U32, 12>, ArrayHash> completed;
    U32 missing;

    Counter(const Model& m, Values& v) : model(m), values(v), missing(m.cutoff + 1) {
        dp[0][0] = 1; bregman[0] = 1;
    }
    bool prune(int k, int zeros) {
        const int n = model.n, degree = std::popcount(columns[k - 1]);
        const U32 last = model.full ^ columns[k - 1], threshold = missing - 1;
        if (model.upper[zeros + (n - k) * degree] <= threshold) return true;
        bregman[k] = bregman[k - 1] * model.root[n - degree];
        if (bregman[k] * model.powers[n - degree][n - k] / model.denominator <= threshold) return true;
        U64 sum = 0;
        for (U32 mask : model.masks[k]) {
            U32 total = 0;
            for (U32 b = last & mask; b; b &= b - 1) {
                U32 bit = b & -b;
                total += dp[k - 1][mask ^ bit];
            }
            dp[k][mask] = total; sum += total;
        }
        if (sum * factorial[n - k] <= threshold) return true;
        if (k + 3 >= n) {
            std::array<U64, 12> cofactor{};
            for (U32 mask : model.masks[k])
                for (U32 b = model.full ^ mask; b; b &= b - 1) cofactor[std::countr_zero(b)] += dp[k][mask];
            sort_prefix(cofactor, n);
            U64 best = 0;
            for (int r = degree; r < n; ++r) best += cofactor[r];
            if (best * factorial[n - k - 1] <= threshold) return true;
        }
        return false;
    }
    void close() {
        const int n = model.n;
        std::array<U32, 12> weights{};
        U32 total = 0;
        for (int r = 0; r < n; ++r) {
            weights[r] = dp[n - 1][model.full ^ (1U << r)];
            total += weights[r];
        }
        sort_prefix(weights, n);
        if (completed.contains(weights)) return;
        missing = values.prefix(missing);
        const U32 threshold = missing - 1;
        auto subsets = [&](auto&& self, int at, U32 loss) -> void {
            if (total <= threshold || loss >= total - threshold) return;
            if (at == n) { values.add(total - loss); return; }
            int end = at + 1;
            while (end < n && weights[end] == weights[at]) ++end;
            if (!weights[at]) { self(self, end, loss); return; }
            for (int k = 0; k <= end - at; ++k) {
                U64 next = U64(loss) + U64(k) * weights[at];
                if (next >= total - threshold) break;
                self(self, end, U32(next));
            }
        };
        subsets(subsets, 0, 0);
        if (completed.size() >= 65536) completed.clear();
        completed.insert(weights);
    }
    void search(int depth, int zeros, const Canonical& parent, std::vector<Columns>* tasks = nullptr) {
        const int n = model.n, end = tasks ? std::min(n - 1, 4) : n - 1;
        if (depth == end) {
            if (tasks) tasks->push_back(columns);
            else close();
            return;
        }
        missing = values.prefix(missing);
        if (++tokens[depth] == 0) { stamps[depth].fill(0); ++tokens[depth]; }
        const U32 token = tokens[depth];
        std::vector<Permutation> generators;
        for (const Permutation& p : parent.generators) {
            bool moves = false;
            for (int r = 0; r < n; ++r) moves |= p[r] != r;
            if (moves) generators.push_back(p);
        }
        std::unordered_set<Columns, ArrayHash> children;
        int minimum = depth ? std::popcount(columns[depth - 1]) : 0;
        for (int degree = minimum; degree <= n; ++degree) {
            if (zeros + degree * (end - depth) > model.prefix_zeros) break;
            for (U32 mask : model.masks[degree]) {
                if (stamps[depth][mask] == token) continue;
                std::vector<U32> orbit{mask}; stamps[depth][mask] = token;
                for (std::size_t i = 0; i < orbit.size(); ++i)
                    for (const Permutation& p : generators) {
                        U32 next = permute_mask(orbit[i], p);
                        if (stamps[depth][next] != token) {
                            stamps[depth][next] = token; orbit.push_back(next);
                        }
                    }
                columns[depth] = U16(mask);
                if (prune(depth + 1, zeros + degree)) continue;
                Canonical child = canonical(n, columns, depth + 1);
                if (!children.insert(child.code).second) continue;
                int selected = 0;
                for (int c = 0; c <= depth; ++c) {
                    int v = child.order[n + c];
                    if (std::popcount(columns[v - n]) == degree) selected = v;
                }
                auto group = orbits(n + depth + 1, child.generators);
                if (group[selected] != group[n + depth]) {
                    Columns reduced{};
                    int at = 0;
                    for (int c = 0; c <= depth; ++c) if (n + c != selected) reduced[at++] = columns[c];
                    if (canonical(n, reduced, depth).code != parent.code) continue;
                }
                search(depth + 1, zeros + degree, child, tasks);
            }
        }
    }
    void run(const Columns& task, int depth) {
        columns = task;
        missing = values.prefix(missing);
        int zeros = 0;
        for (int k = 1; k <= depth; ++k) {
            zeros += std::popcount(columns[k - 1]);
            if (prune(k, zeros)) return;
        }
        search(depth, zeros, canonical(model.n, columns, depth));
    }
};

U32 count(int n, int workers) {
    if (n < 2) return U32(n + 1);
    Values values(n);
    values.add(0);
    values.add(1);
    std::vector<U32> bounds(n * n + 1);
    bounds[0] = 1;
    for (int order = 2; order <= n; ++order) {
        bounds = upper_bounds(order, bounds);
        Model model(order, values.prefix() - 1, bounds);
        std::vector<Columns> tasks;
        Counter prepare(model, values);
        prepare.search(0, 0, canonical(order, {}, 0), &tasks);
        int active = int(std::min<std::size_t>(workers, tasks.size()));
        if (active) {
            std::atomic<std::size_t> next{0};
            std::vector<std::jthread> threads;
            for (int i = 0; i < active; ++i) threads.emplace_back([&] {
                Counter worker(model, values);
                for (;;) {
                    auto id = next.fetch_add(1, std::memory_order_relaxed);
                    if (id >= tasks.size()) break;
                    worker.run(tasks[id], std::min(order - 1, 4));
                }
            });
        }
    }
    return values.count();
}

int argument(std::string_view text) {
    int value = 0;
    auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), value);
    if (error != std::errc{} || end != text.data() + text.size()) throw std::invalid_argument("Invalid integer argument");
    return value;
}

int main(int argc, char** argv) {
    try {
        if (argc != 2 && argc != 3) throw std::invalid_argument("Usage: a087983 n [threads]");
        int n = argument(argv[1]);
        int workers = argc == 3 ? argument(argv[2]) : int(std::max(1U, std::thread::hardware_concurrency()));
        if (n < 0 || n > 12 || workers < 1) throw std::invalid_argument("Use n=0,...,12 and a positive thread count");
        std::cout << count(n, workers) << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "Error: " << error.what() << '\n';
        return 1;
    }
}
