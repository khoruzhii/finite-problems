// Number of labelled 2n x 2n Takuzu grids (OEIS A253316), n=0,...,6.
// C++20 program by Kirill Khoruzhii, Sep 28 2026, v1.

// Enumerate first-three-row prefixes up to complementation and left-right
// reflection, extend them row by row, and count compatible three-row suffixes
// using a precomputed bitmap index. Sum the counts with their symmetry weights.
//
// Approximate single-thread times:
// a(5) = 48183195384      in 30 seconds
// a(6) = 4972955852202492 in 650 hours

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <cstdint>
#include <exception>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <vector>

using U32 = std::uint32_t;
using U64 = std::uint64_t;
using U128 = unsigned __int128;
constexpr int max_side = 12;
constexpr int max_rows = 208;
constexpr int max_pairs = max_side * (max_side - 1) / 2;
using Domain = std::array<U64, (max_rows + 63) / 64>;

void add(U64& target, U64 value) {
    if (value > std::numeric_limits<U64>::max() - target)
        throw std::overflow_error("The count does not fit in U64");
    target += value;
}

// Bit i*(i-1)/2+j, i>j, says that columns i and j still have equal prefixes.
template<class Function> void each_pair(U128 bits, Function function) {
    for (; bits; bits &= bits - 1) {
        int pair = U64(bits) ? std::countr_zero(U64(bits)) : 64 + std::countr_zero(U64(bits >> 64));
        function(pair);
    }
}

bool no_triple(U32 row, int width) {
    U32 mask = (1u << (width - 2)) - 1;
    U32 changes = row ^ (row >> 1);
    return ((changes | (changes >> 1)) & mask) == mask;
}

struct Task {
    std::array<int, 3> rows{};
    U32 weight = 0;
};

struct Model {
    int side, root_depth, row_count, domain_words;
    U32 full;
    U64 target = 0;
    std::vector<U32> row;
    std::vector<U64> expanded;
    std::vector<U128> equal;
    std::array<U128, max_pairs> reverse_pair{};
    std::array<std::vector<int>, 4> transform;
    std::vector<Domain> next;
    std::array<std::array<Domain, 4096>, 2> forced{};
    std::array<U32, 64> spread{};
    std::array<std::array<U32, 4>, max_side + 1> possible{};

    explicit Model(int n) : side(2 * n), root_depth(std::min(3, side)),
        row_count(0), domain_words(0), full((1u << side) - 1) {
        for (int j = 0; j < side; ++j) target |= U64(n) << (4 * j);
        for (U32 bits = 0; bits <= full; ++bits)
            if (std::popcount(bits) == n && no_triple(bits, side)) row.push_back(bits);
        row_count = int(row.size());
        if (row_count > max_rows) throw std::logic_error("Row capacity exceeded");
        domain_words = (row_count + 63) / 64;
        expanded.resize(row_count); equal.resize(row_count);
        for (auto& map : transform) map.resize(row_count);
        for (int a = 0; a < row_count; ++a) {
            U32 reversed = 0;
            for (int j = 0; j < side; ++j) {
                expanded[a] |= U64((row[a] >> j) & 1) << (4 * j);
                reversed |= ((row[a] >> j) & 1) << (side - 1 - j);
            }
            int b = int(std::lower_bound(row.begin(), row.end(), reversed) - row.begin());
            transform[0][a] = a; transform[1][a] = row_count - 1 - a;
            transform[2][a] = b; transform[3][a] = row_count - 1 - b;
            int pair = 0;
            for (int i = 0; i < side; ++i) for (int j = 0; j < i; ++j, ++pair)
                if (((row[a] >> i) & 1) == ((row[a] >> j) & 1)) equal[a] |= U128(1) << pair;
            for (int depth = 2; depth <= side; ++depth) {
                U32 prefix = row[a] & ((1u << depth) - 1);
                possible[depth][(prefix >> (depth - 2)) & 3] |= 1u << std::popcount(prefix);
            }
        }
        for (int i = 0, pair = 0; i < side; ++i) for (int j = 0; j < i; ++j, ++pair) {
            int a = side - 1 - j, b = side - 1 - i;
            reverse_pair[pair] = U128(1) << (a * (a - 1) / 2 + b);
        }
        next.resize(row_count * row_count);
        for (int a = 0; a < row_count; ++a) for (int b = 0; b < row_count; ++b)
            if (a != b) for (int c = 0; c < row_count; ++c)
                if (c != a && c != b && ((row[a] ^ row[b]) | (row[b] ^ row[c])) == full)
                    next[a * row_count + b][c / 64] |= U64(1) << (c % 64);
        for (U32 x = 0; x < spread.size(); ++x)
            for (int j = 0; j < 6; ++j) spread[x] |= ((x >> j) & 1) << (2 * j);
        // Six-column requirement codes: 0=free, 1=one, 2=zero, 3=impossible.
        for (int group = 0; group < 2; ++group) for (U32 code = 0; code < 4096; ++code) {
            U32 ones = 0, zeros = 0;
            for (int j = 0; j < 6; ++j) {
                if (code & (1u << (2 * j))) ones |= 1u << (6 * group + j);
                if (code & (2u << (2 * j))) zeros |= 1u << (6 * group + j);
            }
            for (int r = 0; r < row_count; ++r)
                if ((row[r] & ones) == ones && !(row[r] & zeros))
                    forced[group][code][r / 64] |= U64(1) << (r % 64);
        }
    }

    bool triple(int a, int b, int c) const {
        return (next[a * row_count + b][c / 64] >> (c % 64)) & 1;
    }

    std::vector<Task> tasks() const {
        std::vector<Task> result;
        std::array<int, 3> ids{};
        auto visit = [&](auto&& self, int depth) -> void {
            if (depth == root_depth) {
                std::array<U64, 4> images{};
                for (int g = 0; g < 4; ++g) for (int k = 0; k < root_depth; ++k)
                    images[g] |= U64(row[transform[g][ids[k]]]) << (side * k);
                if (images[0] != *std::min_element(images.begin(), images.end())) return;
                std::sort(images.begin(), images.end());
                U32 weight = U32(std::unique(images.begin(), images.end()) - images.begin());
                result.push_back({ids, weight}); return;
            }
            for (int r = 0; r < row_count; ++r) {
                bool duplicate = false;
                for (int k = 0; k < depth; ++k) duplicate |= ids[k] == r;
                if (duplicate || (depth >= 2 && !triple(ids[depth - 2], ids[depth - 1], r))) continue;
                ids[depth] = r; self(self, depth + 1);
            }
        };
        visit(visit, 0); return result;
    }
};

// Every legal triple of distinct rows has six legal orders. Fixing its first
// row leaves two orders. Store their number (0, 1 or 2) for each preceding row.
// The bitmaps also record row membership, first-row bits and equal column pairs.
struct SuffixIndex {
    const Model& model;
    int prefix, first_field, equal_field;
    std::vector<U32> canonical; // 4 * representative key + transformation.
    std::vector<int> lookup;
    struct Bucket {
        std::size_t size = 0, words = 0;
        std::vector<U64> bits;
        Domain rows{}, preceding{};
        U128 equal = 0;
        U32 first_zero = 0, first_one = 0;
    };
    std::vector<Bucket> buckets;

    explicit SuffixIndex(const Model& m) : model(m),
        prefix(m.side >= 6 ? m.side - 3 : m.side), first_field(3 * m.row_count),
        equal_field(first_field + m.side) {
        if (prefix == m.side) return;
        int fields = equal_field + m.side * (m.side - 1) / 2;
        canonical.resize(1u << model.side); lookup.assign(canonical.size(), -1);
        for (U32 key = 0; key < canonical.size(); ++key) {
            U32 reversed = 0;
            for (int j = 0; j < model.side; ++j) reversed |= ((key >> j) & 1) << (model.side - 1 - j);
            std::array<U32, 4> images{key, model.full ^ key, reversed, model.full ^ reversed};
            U32 g = U32(std::min_element(images.begin(), images.end()) - images.begin());
            canonical[key] = 4 * images[g] + g;
        }
        groups([&](U32 key, const auto&, int) {
            if (lookup[key] < 0) { lookup[key] = int(buckets.size()); buckets.emplace_back(); }
            ++buckets[lookup[key]].size;
        });
        for (auto& bucket : buckets) {
            bucket.words = (bucket.size + 63) / 64;
            bucket.bits.resize(bucket.words * fields);
            bucket.size = 0;
        }
        groups([&](U32 key, const auto& ids, int first) {
            Bucket& bucket = buckets[lookup[key]];
            std::size_t record = bucket.size++;
            auto set = [&](int field) { bucket.bits[field * bucket.words + record / 64] |= U64(1) << (record % 64); };
            int f = ids[first], a = ids[(first + 1) % 3], b = ids[(first + 2) % 3];
            for (int r : ids) { set(r); bucket.rows[r / 64] |= U64(1) << (r % 64); }
            for (int r = 0; r < model.row_count; ++r) if (r != f && r != a && r != b) {
                int weight = int(model.triple(r, f, a)) + int(model.triple(r, f, b));
                if (weight) {
                    bucket.preceding[r / 64] |= U64(1) << (r % 64);
                    set(weight * model.row_count + r);
                }
            }
            U32 first_bits = model.row[f];
            bucket.first_one |= first_bits; bucket.first_zero |= model.full ^ first_bits;
            for (U32 bits = first_bits; bits; bits &= bits - 1) set(first_field + std::countr_zero(bits));
            U128 equal = model.equal[f] & model.equal[a] & model.equal[b];
            bucket.equal |= equal;
            each_pair(equal, [&](int pair) { set(equal_field + pair); });
        });
    }

    template<class Function> void groups(Function emit) const {
        for (int a = 0; a < model.row_count; ++a)
            for (int b = a + 1; b < model.row_count; ++b)
                for (int c = b + 1; c < model.row_count; ++c) if (model.triple(a, b, c)) {
                    U32 x = model.row[a], y = model.row[b], z = model.row[c];
                    // Each suffix column has one or two ones. The majority bit
                    // is 1 exactly for a column with two ones, so it is a key.
                    U32 key = (x & y) | (x & z) | (y & z);
                    if (canonical[key] / 4 != key) continue;
                    std::array<int, 3> ids{a, b, c};
                    for (int first = 0; first < 3; ++first) emit(key, ids, first);
                }
    }

    U64 query(const std::array<int, max_side>& rows, U64 sum, U128 equal) const {
        // Feasibility checks in the prefix search guarantee that every remaining
        // column count is 1 or 2. The second bit of its four-bit lane distinguishes them.
        U64 wanted = model.target - sum;
        U32 key = 0;
        for (int j = 0; j < model.side; ++j) key |= U32((wanted >> (4 * j + 1)) & 1) << j;
        U32 code = canonical[key], g = code % 4;
        int address = lookup[code / 4];
        if (address < 0) return 0;
        const Bucket& bucket = buckets[address];
        const auto& map = model.transform[g];
        int preceding = map[rows[prefix - 1]];
        if (!(bucket.preceding[preceding / 64] & (U64(1) << (preceding % 64)))) return 0;
        U32 last = model.row[preceding];
        U32 forced_bits = model.full ^ (last ^ model.row[map[rows[prefix - 2]]]);
        if ((forced_bits & ~last & ~bucket.first_one) || (forced_bits & last & ~bucket.first_zero)) return 0;
        if (g & 2) {
            U128 reversed = 0;
            each_pair(equal, [&](int pair) { reversed |= model.reverse_pair[pair]; });
            equal = reversed;
        }
        std::array<const U64*, max_side> positive{};
        std::array<const U64*, 2 * max_side + max_pairs> negative{};
        int positive_count = 0, negative_count = 0;
        auto field = [&](int id) { return bucket.bits.data() + id * bucket.words; };
        for (U32 bits = forced_bits & bucket.first_one & bucket.first_zero; bits; bits &= bits - 1) {
            int j = std::countr_zero(bits);
            if ((last >> j) & 1) negative[negative_count++] = field(first_field + j);
            else positive[positive_count++] = field(first_field + j);
        }
        for (int k = 0; k < prefix - 1; ++k) {
            int r = map[rows[k]];
            if (bucket.rows[r / 64] & (U64(1) << (r % 64))) negative[negative_count++] = field(r);
        }
        each_pair(equal & bucket.equal, [&](int pair) { negative[negative_count++] = field(equal_field + pair); });
        const U64* weight1 = field(model.row_count + preceding);
        const U64* weight2 = field(2 * model.row_count + preceding);
        U64 result = 0;
        if (bucket.words == 1) {
            U64 bits = weight1[0] | weight2[0];
            for (int k = 0; k < positive_count; ++k) bits &= positive[k][0];
            for (int k = 0; k < negative_count; ++k) bits &= ~negative[k][0];
            return std::popcount(bits & weight1[0]) + 2 * std::popcount(bits & weight2[0]);
        }
        for (std::size_t begin = 0; begin < bucket.words; begin += 8) {
            std::size_t length = std::min<std::size_t>(8, bucket.words - begin);
            std::array<U64, 8> live{};
            for (std::size_t j = 0; j < length; ++j) live[j] = weight1[begin + j] | weight2[begin + j];
            for (int k = 0; k < positive_count; ++k)
                for (std::size_t j = 0; j < length; ++j) live[j] &= positive[k][begin + j];
            for (int k = 0; k < negative_count; ++k)
                for (std::size_t j = 0; j < length; ++j) live[j] &= ~negative[k][begin + j];
            for (std::size_t j = 0; j < length; ++j)
                result += std::popcount(live[j] & weight1[begin + j])
                        + 2 * std::popcount(live[j] & weight2[begin + j]);
        }
        return result;
    }
};

struct Counter {
    const SuffixIndex& index;
    const Model& model;
    std::array<int, max_side> rows{};
    Domain used{};
    U64 total = 0;
    explicit Counter(const SuffixIndex& i) : index(i), model(i.model) {}

    void search(int depth, U64 sum, U128 equal) {
        if (depth == index.prefix) {
            add(total, depth == model.side ? equal == 0 : index.query(rows, sum, equal));
            return;
        }
        U32 ones = 0, zeros = 0;
        U32 last = model.row[rows[depth - 1]];
        for (int j = 0; j < model.side; ++j) {
            int count = (sum >> (4 * j)) & 15;
            int bit = (last >> j) & 1;
            if (!((model.possible[depth + 1][bit] >> count) & 1)) ones |= 1u << j;
            if (!((model.possible[depth + 1][bit + 2] >> (count + 1)) & 1)) zeros |= 1u << j;
        }
        if (ones & zeros) return;
        U32 code0 = model.spread[ones & 63] | (model.spread[zeros & 63] << 1);
        U32 code1 = model.spread[(ones >> 6) & 63] | (model.spread[(zeros >> 6) & 63] << 1);
        const auto& candidates = model.next[rows[depth - 2] * model.row_count + rows[depth - 1]];
        for (int w = 0; w < model.domain_words; ++w) {
            U64 bits = candidates[w] & model.forced[0][code0][w] & model.forced[1][code1][w] & ~used[w];
            while (bits) {
                int r = 64 * w + std::countr_zero(bits); bits &= bits - 1;
                rows[depth] = r; used[w] |= U64(1) << (r % 64);
                search(depth + 1, sum + model.expanded[r], equal & model.equal[r]);
                used[w] ^= U64(1) << (r % 64);
            }
        }
    }

    U64 operator()(const Task& task) {
        used = {}; total = 0;
        U64 sum = 0; U128 equal = ~U128(0);
        for (int k = 0; k < model.root_depth; ++k) {
            int r = task.rows[k]; rows[k] = r; used[r / 64] |= U64(1) << (r % 64);
            sum += model.expanded[r]; equal &= model.equal[r];
        }
        search(model.root_depth, sum, equal); return total;
    }
};

U64 count(int n, U32 workers = std::thread::hardware_concurrency()) {
    if (n < 0 || n > max_side / 2) throw std::invalid_argument("Supported range: n=0,...,6 (boards up to 12x12)");
    if (!n) return 1;
    auto model = std::make_unique<Model>(n);
    SuffixIndex index(*model);
    auto tasks = model->tasks();
    workers = std::clamp(workers, U32(1), U32(tasks.size()));
    std::vector<U64> totals(workers);
    std::vector<std::exception_ptr> errors(workers);
    std::atomic<std::size_t> next{0};
    std::atomic<bool> failed{false};
    {
        std::vector<std::jthread> threads;
        for (U32 worker = 0; worker < workers; ++worker) threads.emplace_back([&, worker] {
            try {
                Counter counter(index);
                while (!failed.load(std::memory_order_relaxed)) {
                    std::size_t id = next.fetch_add(1, std::memory_order_relaxed);
                    if (id >= tasks.size()) break;
                    U64 value = counter(tasks[id]);
                    if (value > std::numeric_limits<U64>::max() / tasks[id].weight)
                        throw std::overflow_error("Weighted count does not fit in U64");
                    add(totals[worker], value * tasks[id].weight);
                }
            } catch (...) { errors[worker] = std::current_exception(); failed.store(true, std::memory_order_relaxed); }
        });
    }
    U64 result = 0;
    for (U32 worker = 0; worker < workers; ++worker) {
        if (errors[worker]) std::rethrow_exception(errors[worker]);
        add(result, totals[worker]);
    }
    return result;
}

int main(int argc, char** argv) {
    try {
        if (argc < 2 || argc > 3) throw std::invalid_argument("Usage: a253316 n [threads]   (n=0,...,6; side length is 2n)");
        std::string_view text(argv[1]); int n = -1;
        auto parsed = std::from_chars(text.data(), text.data() + text.size(), n);
        if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size())
            throw std::invalid_argument("n must be an integer in 0,...,6");
        U32 workers = std::thread::hardware_concurrency();
        if (argc == 3) {
            std::string_view cpus(argv[2]);
            auto parsed = std::from_chars(cpus.data(), cpus.data() + cpus.size(), workers);
            if (parsed.ec != std::errc{} || parsed.ptr != cpus.data() + cpus.size() || !workers)
                throw std::invalid_argument("Thread count must be a positive integer");
        }
        std::cout << count(n, workers) << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "Error: " << error.what() << '\n'; return 1;
    }
}
