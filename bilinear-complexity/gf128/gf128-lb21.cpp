// Exhaustive checks for the lower bound of 21 for multiplication in GF(2^7).
// C++20 program by Kirill Khoruzhii, Jakob Moosbauer, and Isaac Wood, Dec 7 2026, v1.
//
// Build: g++ -std=c++20 -O3 -DNDEBUG -pthread gf128-lb21.cpp -o gf128-lb21
// Usage: ./gf128-lb21 [threads]
// Uses one thread by default and prints PASS or FAIL. See gf128-lb21.md for the proof.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using U8 = std::uint8_t;
using U16 = std::uint16_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using U128 = unsigned __int128;

constexpr int degree = 7, field_size = 1 << degree;
constexpr int matrix_bits = degree * degree;
using Groups = std::array<U64, 7>;

void require(bool condition) {
    if (!condition) throw std::runtime_error("finite check failed");
}

int first_point(U128 mask) {
    U64 low = U64(mask);
    return low ? std::countr_zero(low) : 64 + std::countr_zero(U64(mask >> 64));
}

int take_point(U128& mask) {
    int i = first_point(mask);
    mask &= mask - 1;
    return i;
}

constexpr U128 point(int i) { return U128{1} << i; }

int parity(unsigned v) { return std::popcount(v) & 1; }

constexpr auto row_positions = [] {
    std::array<U64, field_size> positions{};
    for (unsigned v = 1; v < positions.size(); ++v)
        positions[v] = positions[v & (v - 1)] | (U64{1} << (degree * std::countr_zero(v)));
    return positions;
}();

U64 outer(int column, int row) { return row_positions[column] * row; }

const auto rank_one = [] {
    std::array<U64, field_size * field_size> result{};
    for (int a = 1; a < field_size; ++a)
        for (int b = 1; b < field_size; ++b)
            result[(a << degree) | b] = outer(a, b);
    return result;
}();

int rank(U64 matrix, int limit = degree) {
    int count = 0;
    while (matrix && count < limit) {
        int first = std::countr_zero(matrix);
        int column = first % degree;
        U64 row = (matrix >> (first - column)) & 127;
        matrix ^= ((matrix >> column) & row_positions[127]) * row;
        ++count;
    }
    return count;
}

U64 transpose(U64 matrix) {
    U64 result = 0;
    for (; matrix; matrix &= matrix - 1) {
        int i = std::countr_zero(matrix);
        result |= U64{1} << (degree * (i % degree) + i / degree);
    }
    return result;
}

template<int N>
struct Basis {
    std::array<U64, N> rows{};
    U64 pivots = 0;

    int dimension() const { return std::popcount(pivots); }

    U64 reduce(U64 value) const {
        for (U64 bits = value & pivots; bits;) {
            int i = std::bit_width(bits) - 1;
            value ^= rows[i];
            bits = value & pivots & ((U64{1} << i) - 1);
        }
        return value;
    }

    bool insert(U64 value) {
        value = reduce(value);
        if (!value) return false;
        int i = std::bit_width(value) - 1;
        rows[i] = value;
        pivots |= U64{1} << i;
        return true;
    }
};

U128 extend(U128 space, int vector) {
    if (space & point(vector)) return space;
    U128 translated = 0;
    for (U128 bits = space; bits;) translated |= point(take_point(bits) ^ vector);
    return space | translated;
}

Basis<degree> row_basis(U64 m) {
    Basis<degree> basis;
    for (int i = 0; i < degree; ++i) basis.insert(m >> (degree * i) & 127);
    return basis;
}

std::vector<int> independent_rows(U64 m) {
    auto basis = row_basis(m);
    std::vector<int> result;
    for (U64 row : basis.rows)
        if (row) result.push_back(row);
    return result;
}

U128 row_space(U64 m) {
    U128 result = 1;
    for (int i = 0; i < degree; ++i) result = extend(result, m >> (degree * i) & 127);
    return result;
}

std::vector<std::array<int, 2>> two_spaces(U128 allowed) {
    std::vector<std::array<int, 2>> result;
    for (U128 first = allowed & ~U128{1}; first;) {
        int a = take_point(first);
        for (U128 second = first; second;) {
            int b = take_point(second);
            if ((a ^ b) > b && (allowed & point(a ^ b))) result.push_back({a, b});
        }
    }
    return result;
}

int product(int a, int b) {
    int result = 0;
    while (b) {
        if (b & 1) result ^= a;
        b >>= 1;
        a <<= 1;
        if (a & field_size) a ^= field_size | 3;
    }
    return result;
}

struct Field {
    std::array<std::array<U8, field_size>, field_size> products{};
    std::array<int, field_size> inverse{}, form{}, trace_element{};
    std::array<U64, field_size> matrix{};
    std::array<U128, field_size> evaluates{};

    Field() {
        for (int a = 0; a < field_size; ++a)
            for (int b = 0; b < field_size; ++b) {
                products[a][b] = product(a, b);
                if (products[a][b] == 1) inverse[a] = b;
                if (parity(a & b)) evaluates[a] |= point(b);
            }
        for (int a = 0; a < field_size; ++a) {
            require(!a || inverse[a]);
            for (int j = 0; j < degree; ++j) {
                int b = products[a][1 << j];
                matrix[a] |= outer(b, 1 << j);
                int trace = 0;
                for (int k = 0; k < degree; ++k) {
                    trace ^= b;
                    b = products[b][b];
                }
                require(trace < 2);
                form[a] |= trace << j;
            }
            trace_element[form[a]] = a;
        }
    }

    std::array<int, 4> representative(std::array<int, 4> original) const {
        std::array<int, 4> best{field_size, field_size, field_size, field_size};
        for (int a : original) {
            std::array<int, 4> image;
            for (int i = 0; i < 4; ++i) image[i] = products[inverse[a]][original[i]];
            for (int k = 0; k < degree; ++k) {
                std::sort(image.begin(), image.end());
                best = std::min(best, image);
                for (int& v : image) v = products[v][v];
            }
        }
        return best;
    }

    std::vector<std::array<int, 4>> planes() const {
        std::vector<std::array<int, 4>> result;
        for (int a = 2; a < field_size; ++a)
            for (int b = a + 1; b < field_size; ++b) {
                int c = 1 ^ a ^ b;
                if (c <= b) continue;
                std::array<int, 4> plane{1, a, b, c};
                if (representative(plane) == plane) result.push_back(plane);
            }
        require(result.size() == 93);
        return result;
    }

    std::vector<std::array<int, 2>> image_planes() const {
        std::vector<std::array<int, 2>> result;
        for (int b = 2; b < field_size; ++b) {
            if ((b ^ 1) < b) continue;
            int least = b;
            for (int a : {b, b ^ 1})
                for (int c : {1, b, b ^ 1})
                    if (a != c) least = std::min(least, int(products[inverse[a]][c]));
            if (least == b) result.push_back({1, b});
        }
        require(result.size() == 21);
        return result;
    }
};


struct CutPatterns {
    std::array<std::set<std::array<int, 4>>, 3> other;

    CutPatterns() {
        std::array<int, 8> counts{}, weights{};
        int accepted = 0, type3 = 0, type5 = 0;
        auto inspect = [&] {
            for (int x = 1; x < 8; ++x) {
                weights[x] = 0;
                for (int a = 1; a < 8; ++a)
                    if (parity(a & x)) weights[x] += counts[a];
                if (weights[x] < 7) return;
            }
            ++accepted;
            auto sorted = counts;
            std::sort(sorted.begin(), sorted.end());
            bool three = sorted == std::array<int, 8>{0, 1, 1, 2, 2, 2, 3, 3};
            bool five = sorted == std::array<int, 8>{0, 2, 2, 2, 2, 2, 2, 2};
            int sevens = std::count(weights.begin() + 1, weights.end(), 7);
            require(three == (sevens == 3 && std::count(weights.begin() + 1, weights.end(), 8) == 2));
            require(five == (sevens == 0));
            type3 += three;
            type5 += five;
            if (three) {
                constexpr std::array<int, 16> shape{0, 0, 0, 2, 0, 2, 1, 0, 0, 2, 3, 0, 3, 0, 0, 1};
                bool found = false;
                for (int a = 1; a < 8; ++a)
                    for (int b = 1; b < 8; ++b)
                        for (int c = b + 1; c < 8; ++c) {
                            if (a == b || a == c || !(a ^ b ^ c)) continue;
                            if (weights[a] != 7 || weights[b] != 7 || weights[c] != 7) continue;
                            bool matches = true;
                            for (int f = 1; f < 8; ++f) {
                                int mask = parity(f & a) | (parity(f & b) << 1)
                                    | (parity(f & c) << 2) | (parity(f & (a ^ b ^ c)) << 3);
                                if (shape[mask] != counts[f]) matches = false;
                            }
                            found |= matches;
                        }
                require(found);
            }
            if (three || five) return;

            for (int anchor = 1; anchor < 8; ++anchor) {
                if (weights[anchor] != 7) continue;
                std::array<int, 4> inside{};
                std::array<int, 3> outside{};
                int i = 0, j = 0;
                for (int a = 1; a < 8; ++a) {
                    if (parity(a & anchor)) inside[i++] = counts[a];
                    else outside[j++] = counts[a];
                }
                std::sort(inside.begin(), inside.end());
                std::sort(outside.begin(), outside.end());
                int tight = std::count(outside.begin(), outside.end(), 3);
                require(tight == 1 || tight == 2);
                other[tight].insert(inside);
            }
        };
        auto compositions = [&](auto&& recurse, int i, int left) -> void {
            if (i == 7) {
                counts[i] = left;
                inspect();
                return;
            }
            for (int n = 0; n <= left; ++n) {
                counts[i] = n;
                recurse(recurse, i + 1, left - n);
            }
        };
        compositions(compositions, 1, 14);
        require(accepted == 197 && type3 == 84 && type5 == 1);
        require(other[1] == std::set<std::array<int, 4>>{{0, 2, 2, 3}, {1, 2, 2, 2}});
        require(other[2] == std::set<std::array<int, 4>>{{0, 1, 3, 3}, {1, 1, 2, 3}});
    }
};

template<int Dimension, std::size_t Length>
auto evaluations(const std::array<int, Length>& columns) {
    std::array<U32, 1U << Dimension> result{};
    for (unsigned x = 1; x < result.size(); ++x)
        for (unsigned j = 0; j < Length; ++j)
            result[x] |= U32(parity(x & columns[j])) << j;
    return result;
}

std::vector<std::array<int, 9>> residual_nine() {
    // Normalize four independent parity columns and take GL(4,2) orbits.
    std::unordered_set<U64> seen;
    std::vector<std::array<int, 9>> result;
    std::array<std::array<int, 16>, 12> moves{};
    int count = 0;
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b)
            if (a != b) {
                for (int v = 1; v < 16; ++v) moves[count][v] = 4 * (v ^ ((v >> a & 1) << b));
                ++count;
            }
    constexpr U64 identity = (U64{1} << 4) | (U64{1} << 8) | (U64{1} << 16) | (U64{1} << 32);
    auto enumerate = [&](auto&& recurse, int first, int left, U64 multiset) -> void {
        if (left) {
            for (int v = first; v < 16; ++v) recurse(recurse, v, left - 1, multiset + (U64{1} << (4 * v)));
            return;
        }
        if (!seen.insert(multiset).second) return;
        std::vector<U64> orbit{multiset};
        for (std::size_t i = 0; i < orbit.size(); ++i)
            for (const auto& move : moves) {
                U64 image = 0;
                for (int v = 1; v < 16; ++v) image |= (orbit[i] >> (4 * v) & 15) << move[v];
                if (seen.insert(image).second) orbit.push_back(image);
            }

        std::array<int, 9> generator{};
        int j = 0;
        U64 extras = multiset - identity;
        for (int v = 1; v < 16; ++v)
            for (int times = int(extras >> (4 * v) & 15); times > 0; --times) {
                for (int i = 0; i < 4; ++i)
                    if (v >> i & 1) generator[i] |= 1 << j;
                generator[4 + j] = 1 << j;
                ++j;
            }
        require(j == 5);
        result.push_back(generator);
    };
    enumerate(enumerate, 1, 5, identity);
    require(result.size() == 134);
    return result;
}

using Residual = std::array<int, 13>;

std::vector<Residual> residual_thirteen() {
    std::vector<Residual> result;
    int lifted = 0;
    for (const auto& code : residual_nine()) {
        auto words = evaluations<5>(code);
        std::vector<std::pair<int, int>> narrow;
        for (int x = 1; x < 32; ++x) {
            int weight = std::popcount(words[x]);
            require(weight >= 2);
            if (weight < 4) narrow.emplace_back(x, weight);
        }

        Residual columns{1};
        for (int j = 0; j < 9; ++j) columns[4 + j] = 2 * code[j];
        for (int a = 0; a < 32; ++a)
            for (int b = a; b < 32; ++b)
                for (int c = b; c < 32; ++c) {
                    bool keep = true;
                    for (const auto& [x, weight] : narrow) {
                        int w = parity(x & a) + parity(x & b) + parity(x & c);
                        if (w < 4 - weight || w > weight) {
                            keep = false;
                            break;
                        }
                    }
                    if (!keep) continue;
                    ++lifted;
                    columns[1] = 2 * a + 1;
                    columns[2] = 2 * b + 1;
                    columns[3] = 2 * c + 1;
                    auto residual = evaluations<6>(columns);
                    for (int x = 1; x < 64 && keep; ++x)
                        for (int y = 1; y < x; ++y)
                            if (std::popcount(residual[x] | residual[y]) < 7) {
                                keep = false;
                                break;
                            }
                    if (keep) result.push_back(columns);
                }
    }
    require(lifted == 44849 && result.size() == 4569);
    return result;
}

const auto cuts = [] {
    std::vector<std::array<int, 3>> result;
    for (int a = 0; a < degree; ++a)
        for (int b = a + 1; b < degree; ++b)
            for (int c = b + 1; c < degree; ++c) {
                int pivots = (1 << a) | (1 << b) | (1 << c);
                for (int x = 0; x < 1 << a; ++x)
                    for (int y = 0; y < 1 << b; ++y)
                        for (int z = 0; z < 1 << c; ++z)
                            if (!((x | y | z) & pivots))
                                result.push_back({x | (1 << a), y | (1 << b), z | (1 << c)});
            }
    require(result.size() == 11811);
    return result;
}();

struct WeightCounters {
    U64 ones = 0, twos = 0, fours = 0;

    WeightCounters add(U64 bits) const {
        return {ones ^ bits, twos ^ (ones & bits), fours ^ (ones & twos & bits)};
    }

    bool can_finish(const std::array<U64, 4>& minimum, int remaining) const {
        const std::array<U64, 4> enough{~U64{0}, ones | twos | fours, twos | fours,
                                         (ones & twos) | fours};
        for (int i = 1; i + remaining < 4; ++i)
            if (minimum[i + remaining] & ~enough[i]) return false;
        return true;
    }
};

struct RestrictionLift {
    const CutPatterns& patterns;
    const Residual& residual;
    std::array<U64, 4> minimum{};
    std::array<U64, 64> evaluation_masks{};
    struct Test {
        int x, y, tight;
    };
    std::vector<Test> lines;
    std::array<int, 7> labels{};

    RestrictionLift(const CutPatterns& patterns, const Residual& residual)
        : patterns(patterns), residual(residual) {
        auto words = evaluations<6>(residual);
        for (int x = 1; x < 64; ++x) {
            int w = std::popcount(words[x]);
            require(w >= 4);
            for (int n = 1; n <= 7 - w; ++n) minimum[n] |= U64{1} << x;
            for (int y = x + 1; y < 64; ++y) {
                if (y > (x ^ y) || std::popcount(words[x] | words[y]) != 7) continue;
                int tight = (w == 4) + (std::popcount(words[y]) == 4) + (std::popcount(words[x ^ y]) == 4);
                require(tight == 1 || tight == 2);
                lines.push_back({x, y, tight});
            }
            for (int a = 1; a < 64; ++a)
                if (parity(a & x)) evaluation_masks[a] |= U64{1} << x;
        }
    }

    bool escapes() const {
        for (const auto& [x, y, tight] : lines) {
            std::array<int, 4> counts{};
            for (int a : labels) ++counts[parity(x & a) + 2 * parity(y & a)];
            std::sort(counts.begin(), counts.end());
            if (!patterns.other[tight].contains(counts)) return false;
        }
        std::array<int, 20> generator;
        for (int j = 0; j < 7; ++j) generator[j] = 2 * labels[j] + 1;
        for (int j = 0; j < 13; ++j) generator[7 + j] = 2 * residual[j];
        auto words = evaluations<7>(generator);
        std::array<int, 128> weight{};
        for (int x = 1; x < 128; ++x) weight[x] = std::popcount(words[x]);
        for (const auto& [x, y, z] : cuts) {
            int support = std::popcount(words[x] | words[y] | words[z]);
            if (support < 14) return false;
            if (support > 14) continue;
            int seven = 0, eight = 0;
            for (int a : {x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z}) {
                seven += weight[a] == 7;
                eight += weight[a] == 8;
            }
            if (!seven || (seven == 3 && eight == 2)) return false;
        }
        return true;
    }

    bool search(int depth, int least, WeightCounters ones, WeightCounters zeros) {
        int remaining = 7 - depth;
        if (!ones.can_finish(minimum, remaining) || !zeros.can_finish(minimum, remaining)) return false;
        if (!remaining) return escapes();
        for (int a = least; a < 64; ++a) {
            labels[depth] = a;
            U64 evaluated = evaluation_masks[a];
            if (search(depth + 1, a, ones.add(evaluated), zeros.add(~evaluated))) return true;
        }
        return false;
    }

    void check() { require(!search(1, 0, {}, {~U64{0}, 0, 0})); }
};

struct Endpoint {
    U64 matrix;
    U128 columns = 0, rows, annihilator = ~U128{0};
    std::array<U8, field_size> preimage{};

    Endpoint(const Field& field, U64 m) : matrix(m), rows(row_space(m)) {
        U64 transposed = transpose(m);
        std::array<U8, field_size> images{};
        for (int x = 0; x < field_size; ++x) {
            if (x)
                images[x] = images[x & (x - 1)] ^ (transposed >> (degree * std::countr_zero(unsigned(x))) & 127);
            int image = images[x];
            if (!(columns & point(image))) {
                columns |= point(image);
                preimage[image] = x;
            }
            if (!image) annihilator &= ~field.evaluates[x];
        }
    }
};

std::vector<U64> common_edges(const Field& field, const Endpoint& a, const Endpoint& b,
                              int order, bool direct_at_b, int next_rank = 0) {
    U128 image = a.columns;
    U128 forms = a.annihilator;
    if (direct_at_b) {
        image &= b.columns;
        forms &= b.annihilator;
    }
    std::vector<U64> result;
    if (order == 1) {
        require(direct_at_b);
        for (U128 values = image & ~U128{1}; values;) {
            int v = take_point(values);
            U128 rows = forms & field.evaluates[a.preimage[v]] & field.evaluates[b.preimage[v]];
            while (rows) result.push_back(outer(v, take_point(rows)));
        }
        return result;
    }

    require(order == 2);
    for (const auto& [x, y] : two_spaces(image)) {
        U128 eval_x = field.evaluates[a.preimage[x]], eval_y = field.evaluates[a.preimage[y]];
        U128 px = forms & eval_x & ~eval_y, py = forms & eval_y & ~eval_x;
        if (direct_at_b) {
            U128 ex = field.evaluates[b.preimage[x]], ey = field.evaluates[b.preimage[y]];
            px &= ex & ~ey;
            py &= ey & ~ex;
        } else {
            if (!(b.columns & (point(x) | point(y) | point(x ^ y)))) continue;
            if (!(b.columns & point(x)) || !(b.columns & point(y))) {
                px &= b.rows;
                py &= b.rows;
            }
        }

        while (px) {
            int u = take_point(px);
            U64 first = outer(x, u);
            for (U128 rest = py; rest;) {
                int v = take_point(rest);
                if (!direct_at_b && !(b.rows & (point(u) | point(v) | point(u ^ v)))) continue;
                U64 edge = first ^ outer(y, v);
                if (direct_at_b || rank(b.matrix ^ edge, next_rank + 1) <= next_rank)
                    result.push_back(edge);
            }
        }
    }
    return result;
}

template<class Emit>
void join_rank_three(const Endpoint& a, const Endpoint& b, Emit emit) {
    static const auto planes = two_spaces(~U128{0});
    for (const auto& [x, y] : planes) {
        U128 image = point(x) | point(y) | point(x ^ y);
        if (!(a.columns & image)) continue;
        auto inspect = [&](const std::array<int, 2>& row) {
            int u = row[0], v = row[1];
            if (!(a.rows & (point(u) | point(v) | point(u ^ v)))) return;
            for (int p : {u, v, u ^ v})
                for (int q : {u, v, u ^ v}) {
                    if (p == q) continue;
                    U64 edge = outer(x, p) ^ outer(y, q);
                    if (rank(a.matrix ^ edge, 3) == 2 && rank(b.matrix ^ edge, 3) == 2)
                        emit(edge);
                }
        };
        if ((image & a.columns) == image) {
            for (const auto& row : planes) inspect(row);
        } else {
            for (const auto& row : two_spaces(a.rows)) inspect(row);
        }
    }
}

struct Exchange {
    std::array<U64, matrix_bits> images{};
    bool enabled;

    Exchange(const Field& field, int scalar) : enabled(scalar != 0) {
        if (!enabled) return;
        for (int i = 0; i < degree; ++i)
            for (int j = 0; j < degree; ++j) {
                int column = field.products[scalar][field.trace_element[1 << j]];
                int row = field.form[field.products[field.inverse[scalar]][1 << i]];
                images[degree * i + j] = outer(column, row);
            }
    }

    U64 apply(U64 matrix) const {
        U64 value = 0;
        for (; matrix; matrix &= matrix - 1) value ^= images[std::countr_zero(matrix)];
        return value;
    }

    int compare(U64 matrix) const {
        if (!enabled) return -1;
        U64 image = apply(matrix);
        return (matrix > image) - (matrix < image);
    }
};

struct Restriction {
    std::array<int, 4> vertices;
    Groups groups;
};

template<class Emit>
void rank_thirteen(const Field& field, const std::array<int, 4>& plane, Emit emit) {
    U128 common = ~U128{0};
    for (int x : plane) common &= field.evaluates[field.inverse[x]];
    while (common) {
        U64 anchor = outer(1, take_point(common));
        std::array<Endpoint, 4> endpoints{
            Endpoint(field, field.matrix[plane[0]] ^ anchor),
            Endpoint(field, field.matrix[plane[1]] ^ anchor),
            Endpoint(field, field.matrix[plane[2]] ^ anchor),
            Endpoint(field, field.matrix[plane[3]] ^ anchor)
        };

        std::array<std::array<std::vector<U64>, 4>, 4> choices;
        std::array<std::array<std::unordered_set<U64>, 4>, 4> membership;
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j) {
                choices[i][j] = common_edges(field, endpoints[i], endpoints[j], 2, true);
                membership[i][j].insert(choices[i][j].begin(), choices[i][j].end());
            }
        auto edge = [&](int i, int j) -> const auto& {
            return choices[std::min(i, j)][std::max(i, j)];
        };
        auto accepts = [&](int i, int j, U64 m) {
            return membership[std::min(i, j)][std::max(i, j)].contains(m);
        };
        std::array<int, 4> order{0, 1, 2, 3}, preferred = order;
        auto cost = [&](const auto& o) {
            return edge(o[0], o[1]).size() * edge(o[0], o[2]).size();
        };
        do {
            if (cost(order) < cost(preferred)) preferred = order;
        } while (std::next_permutation(order.begin(), order.end()));
        auto [a, b, c, d] = preferred;
        for (U64 ab : edge(a, b))
            for (U64 ac : edge(a, c)) {
                U64 ad = endpoints[a].matrix ^ ab ^ ac;
                if (!accepts(a, d, ad)) continue;
                for (U64 bc : edge(b, c)) {
                    U64 bd = endpoints[b].matrix ^ ab ^ bc;
                    U64 cd = endpoints[c].matrix ^ ac ^ bc;
                    if (accepts(b, d, bd) && accepts(c, d, cd))
                        emit(Restriction{{plane[a], plane[b], plane[c], plane[d]},
                                         {ab, ac, ad, bc, bd, cd, anchor}});
                }
            }
    }
}

template<class Emit>
void type_three(const Field& field, std::array<int, 4> plane, Emit emit) {
    do {
        if (plane[1] > plane[2]) continue;
        U128 forms = ~U128{0};
        for (int i = 0; i < 3; ++i) forms &= field.evaluates[field.inverse[plane[i]]];
        while (forms) {
            int form = take_point(forms);
            U64 anchor = outer(1, form);
            std::array<Endpoint, 3> residual{
                Endpoint(field, field.matrix[plane[0]] ^ anchor),
                Endpoint(field, field.matrix[plane[1]] ^ anchor),
                Endpoint(field, field.matrix[plane[2]] ^ anchor)
            };
            auto ab = common_edges(field, residual[0], residual[1], 2, true);
            auto ac = common_edges(field, residual[0], residual[2], 2, true);
            auto bc = common_edges(field, residual[1], residual[2], 1, true);
            if (ab.empty() || ac.empty() || bc.empty()) continue;
            Exchange exchange(field, field.inverse[field.trace_element[form]]);
            for (U64 a : ab) {
                int first = exchange.compare(a);
                if (first > 0) continue;
                for (U64 b : ac) {
                    int second = first ? first : exchange.compare(b);
                    if (second > 0) continue;
                    U64 ad = residual[0].matrix ^ a ^ b;
                    if (rank(ad, 3) != 2) continue;
                    for (U64 c : bc) {
                        if (!second && exchange.compare(c) > 0) continue;
                        U64 bd = residual[1].matrix ^ a ^ c;
                        U64 cd = residual[2].matrix ^ b ^ c;
                        if (rank(bd, 4) == 3 && rank(cd, 4) == 3)
                            emit(Restriction{plane, {a, b, ad, c, bd, cd, anchor}});
                    }
                }
            }
        }
    } while (std::next_permutation(plane.begin(), plane.end()));
}

struct AnchorRules {
    std::array<std::array<U128, 4>, 4> smaller{}, only_here{};
    std::array<int, field_size> index{};
    U128 need_this = 0;
    bool possible = true;

    AnchorRules(const Field& field, const std::array<int, 4>& plane) {
        std::array<int, 3> other{plane[0] ^ plane[1], plane[0] ^ plane[2], plane[0] ^ plane[3]};
        std::array<int, field_size> covered{};
        for (int i = 0; i < 4; ++i) {
            index[plane[i]] = i;
            covered[plane[i]] = 1;
        }

        std::array<std::array<U128, 4>, 4> later{};
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j) {
                std::array<int, 4> candidate{plane[i], plane[j], 0, 0};
                int k = 2;
                for (int x : other)
                    if (x != (plane[i] ^ plane[j])) candidate[k++] = x;
                U128 vertices = 0;
                for (int x : candidate) vertices |= point(x);
                if (field.representative(candidate) < plane) smaller[i][j] = smaller[j][i] = vertices;
                else {
                    later[i][j] = later[j][i] = vertices;
                    for (int x : candidate) ++covered[x];
                }
            }
        for (int x : other)
            if (!covered[x]) possible = false;

        U128 unique = 0;
        for (int x = 1; x < field_size; ++x)
            if (covered[x] == 1) unique |= point(x);
        for (int i = 0; i < 4; ++i) {
            if (unique & point(plane[i])) need_this |= point(plane[i]);
            for (int j = 0; j < 4; ++j) only_here[i][j] = later[i][j] & unique;
        }
    }

    bool accepts(const Field& field, int a, int b, U64 group) const {
        for (U128 vertices = smaller[index[a]][index[b]]; vertices;)
            if (rank(field.matrix[take_point(vertices)] ^ group, 6) != 5) return false;
        for (U128 vertices = only_here[index[a]][index[b]]; vertices;)
            if (rank(field.matrix[take_point(vertices)] ^ group) != 6) return false;
        return true;
    }
};

template<class Emit>
void close_type_five(const Field& field, const AnchorRules& rules, std::array<int, 4> plane,
                     U64 anchor, const Exchange& exchange, Emit emit) {
    std::stable_partition(plane.begin(), plane.end(), [&](int x) {
        return rank(field.matrix[x] ^ anchor) == 6;
    });
    std::array<Endpoint, 4> residual{
        Endpoint(field, field.matrix[plane[0]] ^ anchor),
        Endpoint(field, field.matrix[plane[1]] ^ anchor),
        Endpoint(field, field.matrix[plane[2]] ^ anchor),
        Endpoint(field, field.matrix[plane[3]] ^ anchor)
    };
    auto edges = [&](int a, int b) {
        bool direct = rank(residual[b].matrix, 6) == 6;
        auto candidates = common_edges(field, residual[a], residual[b], 2, direct, 4);
        std::erase_if(candidates, [&](U64 e) { return !rules.accepts(field, plane[a], plane[b], e); });
        return candidates;
    };
    auto ab = edges(0, 1), ac = edges(0, 2);
    if (ab.empty() || ac.empty()) return;
    bool second_direct = rank(residual[1].matrix, 6) == 6;
    std::vector<U64> bc;
    if (second_direct) {
        bc = edges(1, 2);
        if (bc.empty()) return;
    }

    for (U64 a : ab) {
        int first = exchange.compare(a);
        if (first > 0) continue;
        U64 b_rest = residual[1].matrix ^ a;
        std::vector<U64> paired;
        if (second_direct) {
            for (U64 c : bc) {
                U64 bd = b_rest ^ c;
                if (rank(bd, 3) == 2 && rank(residual[3].matrix ^ bd, 5) <= 4
                    && rules.accepts(field, plane[1], plane[3], bd))
                    paired.push_back(c);
            }
            if (paired.empty()) continue;
        }
        for (U64 b : ac) {
            int second = first ? first : exchange.compare(b);
            if (second > 0) continue;
            U64 ad = residual[0].matrix ^ a ^ b;
            if (rank(ad, 3) != 2 || !rules.accepts(field, plane[0], plane[3], ad)) continue;

            std::array<U64, 3> rest{b_rest, residual[2].matrix ^ b, residual[3].matrix ^ ad};
            if (rank(rest[2], 5) > 4) continue;
            auto emit_triangle = [&](U64 bc, U64 bd, U64 cd) {
                if (!second && exchange.compare(bc) > 0) return;
                if (!rules.accepts(field, plane[2], plane[3], cd)) return;
                emit(Restriction{plane, {a, b, ad, bc, bd, cd, anchor}});
            };

            if (second_direct) {
                for (U64 c : paired) {
                    U64 cd = rest[1] ^ c;
                    if (rank(cd, 3) == 2) emit_triangle(c, rest[0] ^ c, cd);
                }
                continue;
            }
            int x = 0;
            while (x < 2 && rank(rest[x], 4) < 4) ++x;
            int y = (x + 1) % 3, z = (x + 2) % 3;
            Endpoint u(field, rest[x]), v(field, rest[y]);
            auto finish = [&](U64 edge) {
                std::array<std::array<U64, 3>, 3> triangle{};
                triangle[x][y] = triangle[y][x] = edge;
                triangle[x][z] = triangle[z][x] = rest[x] ^ edge;
                triangle[y][z] = triangle[z][y] = rest[y] ^ edge;
                if (rank(triangle[x][z], 3) != 2 || rank(triangle[y][z], 3) != 2) return;
                if (!rules.accepts(field, plane[1], plane[2], triangle[0][1])
                    || !rules.accepts(field, plane[1], plane[3], triangle[0][2])) return;
                emit_triangle(triangle[0][1], triangle[0][2], triangle[1][2]);
            };
            if (rank(rest[x], 4) == 4) {
                for (U64 e : common_edges(field, u, v, 2, rank(rest[y], 4) == 4, 2))
                    finish(e);
            } else {
                join_rank_three(u, v, finish);
            }
        }
    }
}

struct Anchors {
    const Field& field;
    const std::vector<std::array<int, 2>> images;
    std::array<std::array<U8, field_size>, field_size> normalize{};

    explicit Anchors(const Field& f) : field(f), images(f.image_planes()) {
        for (auto [a, b] : images)
            for (int scale = 1; scale < field_size; ++scale) {
                int x = field.products[scale][a], y = field.products[scale][b];
                for (int u : {x, y, x ^ y})
                    for (int v : {x, y, x ^ y})
                        if (u != v) {
                            require(!normalize[u][v]);
                            normalize[u][v] = field.inverse[scale];
                        }
            }
    }

    template<class Emit>
    void enumerate(const std::array<int, 4>& plane, int shard, int shards, Emit emit) const {
        AnchorRules rules(field, plane);
        if (!rules.possible) return;
        int offset = 0;
        for (auto [a, b] : images) {
            std::array<int, 4> preimage_a{}, preimage_b{};
            for (int i = 0; i < 4; ++i) {
                preimage_a[i] = field.products[field.inverse[plane[i]]][a];
                preimage_b[i] = field.products[field.inverse[plane[i]]][b];
            }
            for (int l = 1; l < field_size; ++l, ++offset) {
                if (offset % shards != shard) continue;
                U128 forms = ~U128{1} & ~point(l);
                for (int i = 0; i < 4; ++i) {
                    int p = parity(l & preimage_a[i]), q = parity(l & preimage_b[i]);
                    int equation = ((1 - p) * preimage_b[i]) ^ (q * preimage_a[i]);
                    forms &= p ? ~field.evaluates[equation] : field.evaluates[equation];
                }
                while (forms) {
                    int r = take_point(forms);
                    U64 anchor = outer(a, l) ^ outer(b, r);
                    U128 eligible = 0;
                    for (int x : plane)
                        if (rank(field.matrix[x] ^ anchor, 6) == 6) eligible |= point(x);
                    if (!eligible || (rules.need_this & eligible) != rules.need_this) continue;

                    int scale = normalize[field.trace_element[l]][field.trace_element[r]];
                    require(scale);
                    auto swapped = [&](int col, int row) {
                        return outer(field.products[scale][field.trace_element[row]],
                                     field.form[field.products[field.inverse[scale]][col]]);
                    };
                    U64 dual = swapped(a, l) ^ swapped(b, r);
                    if (anchor > dual) continue;
                    Exchange exchange(field, anchor == dual ? scale : 0);
                    close_type_five(field, rules, plane, anchor, exchange, emit);
                }
            }
        }
    }
};

using Split = std::array<U16, 3>;
using Choice = std::pair<U64, U32>;

struct Summands {
    U64 matrix;
    int dimension;
    std::vector<Split> splits;
    U32 allowed = 0;
    std::vector<Choice> subsums;

    Summands(U64 m, int dimension) : matrix(m), dimension(dimension) {
        U128 columns = row_space(transpose(m));
        auto enumerate = [&](auto&& recurse, int i, U128 unused, U128 span, Split output) -> void {
            if (i == dimension) {
                std::array<U8, field_size> coordinates{};
                std::array<U8, 8> elements{};
                for (unsigned code = 1; code < (1U << dimension); ++code) {
                    int j = std::countr_zero(code);
                    elements[code] = elements[code & (code - 1)] ^ output[j];
                    coordinates[elements[code]] = code;
                }
                std::array<int, 3> input{};
                U64 transposed = transpose(m);
                for (int j = 0; j < degree; ++j) {
                    int value = transposed >> (degree * j) & 127;
                    int code = coordinates[value];
                    require(elements[code] == value);
                    for (int k = 0; k < dimension; ++k)
                        input[k] |= (code >> k & 1) << j;
                }
                for (int j = 0; j < dimension; ++j)
                    output[j] = (output[j] << degree) | input[j];
                splits.push_back(output);
                return;
            }
            while (unused) {
                int column = take_point(unused);
                if (span & point(column)) continue;
                output.at(i) = column;
                recurse(recurse, i + 1, unused, extend(span, column), output);
            }
        };
        enumerate(enumerate, 0, columns & ~U128{1}, 1, {});
        constexpr std::array<int, 4> expected{0, 1, 3, 28};
        require(int(splits.size()) == expected[dimension]);
        allowed = (U32{1} << splits.size()) - 1;
    }

    void collect_subsums() {
        std::unordered_map<U64, U32> distinct;
        for (U32 list = allowed; list; list &= list - 1) {
            unsigned k = std::countr_zero(list);
            std::array<U64, 8> values{};
            for (unsigned subset = 0; subset < (1U << dimension); ++subset) {
                if (subset)
                    values[subset] = values[subset & (subset - 1)]
                        ^ rank_one[splits[k][std::countr_zero(subset)]];
                distinct[values[subset]] |= U32{1} << k;
            }
        }
        subsums.assign(distinct.begin(), distinct.end());
    }
};

std::array<U64, 16> complement(const Field& f, const std::array<int, 4>& plane) {
    Basis<degree> basis;
    for (int i = 0; i < 3; ++i) require(basis.insert(plane[i]));
    std::array<U64, 16> result{};
    int n = 1;
    for (int i = 0; i < degree; ++i)
        if (basis.insert(1 << i)) {
            for (int j = 0; j < n; ++j) result[n + j] = result[j] ^ f.matrix[1 << i];
            n *= 2;
        }
    require(n == 16);
    return result;
}

template<std::size_t N>
std::pair<Basis<matrix_bits>, Basis<matrix_bits>>
spaces(const Field& f, const std::array<U16, N>& terms) {
    Basis<matrix_bits> known;
    for (U16 term : terms) require(known.insert(rank_one[term]));
    auto sum = known;
    for (int i = 0; i < degree; ++i) sum.insert(f.matrix[1 << i]);
    require(sum.dimension() == int(N) + 4);
    return {known, sum};
}

void check_distinct(const Field& field, const std::array<U16, 13>& terms) {
    const auto [known, sum] = spaces(field, terms);
    struct Lift { U64 direction, value; };
    std::vector<Lift> lifts;
    std::unordered_map<U64, int> index;
    index.reserve(16200);
    for (int a = 1; a < field_size; ++a)
        for (int b = 1; b < field_size; ++b) {
            U64 matrix = rank_one[(a << degree) | b];
            U64 direction = sum.reduce(matrix);
            U64 lift = known.reduce(matrix);
            if (!direction) {
                require(!lift);
                continue;
            }
            auto [entry, fresh] = index.try_emplace(direction, lifts.size());
            if (fresh) lifts.push_back({direction, lift});
            else require(lifts[entry->second].value == lift);
        }

    using Pair = std::array<int, 2>;
    std::vector<std::vector<Pair>> lines(lifts.size());
    auto find = [&](U64 direction) {
        auto i = index.find(direction);
        return i == index.end() ? -1 : i->second;
    };
    for (int i = 0; i < int(lifts.size()); ++i)
        for (int j = i + 1; j < int(lifts.size()); ++j) {
            int k = find(lifts[i].direction ^ lifts[j].direction);
            if (k <= j || !(lifts[i].value ^ lifts[j].value ^ lifts[k].value)) continue;
            lines[i].push_back({j, k});
            lines[j].push_back({i, k});
            lines[k].push_back({i, j});
        }
    for (int p = 0; p < int(lifts.size()); ++p) {
        const auto& around = lines[p];
        for (std::size_t i = 0; i < around.size(); ++i)
            for (std::size_t j = 0; j < i; ++j) {
                U64 a = lifts[p].direction;
                U64 b = lifts[around[i][0]].direction, c = lifts[around[j][0]].direction;
                std::array<int, 8> points{0, p, around[i][0], around[i][1],
                                         around[j][0], around[j][1], find(b ^ c), find(a ^ b ^ c)};
                if (points[6] < 0 || points[7] < 0) continue;
                bool zero_line = false;
                for (int u = 1; u < 8; ++u)
                    for (int v = u + 1; v < 8; ++v)
                        if ((u ^ v) > v && !(lifts[points[u]].value ^ lifts[points[v]].value ^ lifts[points[u ^ v]].value))
                            zero_line = true;
                require(zero_line);
            }
    }
}

bool repeated_profile(U16 pairs, U16 triples) {
    int n = std::popcount(pairs), m = std::popcount(triples);
    if (n >= 3 || (n == 2 && m >= 6)) return true;
    if (n != 1 || m < 7) return false;
    int t = 1 + std::countr_zero(pairs);
    auto contains = [&](int a) { return a && (triples >> (a - 1) & 1); };
    for (int a = 1; a < 16; ++a) {
        int at = a ^ t;
        if (a >= at || !contains(a) || !contains(at)) continue;
        for (int b = a + 1; b < 16; ++b) {
            int bt = b ^ t;
            if (b >= bt || !contains(b) || !contains(bt)) continue;
            auto available = [&](int p) {
                return p != t && p != a && p != at && p != b && p != bt && contains(p);
            };
            for (int x = 1; x < 16; ++x)
                if (available(x))
                    for (int y : {a ^ b ^ x, a ^ b ^ x ^ t})
                        if (x != y && available(y)) return true;
        }
    }
    return false;
}

bool distinct_profile(U16 triples) {
    for (int form = 1; form < 16; ++form) {
        int affine = 0;
        for (U16 list = triples; list; list &= list - 1)
            affine += parity(form & (1 + std::countr_zero(list)));
        if (affine >= 7) return true;
    }
    return false;
}

std::vector<Choice> half_subsums(const std::vector<Summands>& groups, int offset) {
    std::vector<Choice> half{{0, 1}};
    int stride = 1;
    for (int i = offset; i < offset + 3; ++i) {
        std::unordered_map<U64, U32> sums;
        for (const auto& [prefix, mask] : half)
            for (const auto& [suffix, splits] : groups[i].subsums) {
                auto& combined = sums[prefix ^ suffix];
                for (U32 list = splits; list; list &= list - 1)
                    combined |= mask << (stride * std::countr_zero(list));
            }
        half.assign(sums.begin(), sums.end());
        stride *= 3;
    }
    return half;
}

void check_rank_thirteen(const Field& f, const Restriction& record) {
    std::vector<Summands> edges;
    for (int i = 0; i < 6; ++i) {
        auto& e = edges.emplace_back(record.groups[i], 2);
        e.collect_subsums();
    }
    Summands common(record.groups[6], 1);
    auto left = half_subsums(edges, 0), right = half_subsums(edges, 3);
    auto shifts = complement(f, record.vertices);

    std::array<std::array<U16, 4>, 729> tags{};
    for (int tag = 1; tag < 16; ++tag) {
        U16 bit = U16{1} << (tag - 1);
        for (U64 anchor : {U64{0}, common.matrix})
            for (const auto& [m, a] : left) {
                U64 prefix = m ^ anchor ^ shifts[tag];
                for (const auto& [n, b] : right) {
                    int r = rank(prefix ^ n, 4);
                    if (r >= 4) continue;
                    require(r != 0);
                    for (U32 high = b; high; high &= high - 1)
                        for (U32 low = a; low; low &= low - 1) {
                            int index = 27 * std::countr_zero(high) + std::countr_zero(low);
                            tags[index][r] |= bit;
                        }
                }
            }
    }

    for (int k = 0; k < 729; ++k) {
        require(!tags[k][1]);
        U16 pairs = tags[k][2], triples = pairs | tags[k][3];
        require(!repeated_profile(pairs, triples));
        if (std::popcount(triples) < 7 || !distinct_profile(triples)) continue;
        require(!pairs);
        std::array<U16, 13> terms;
        terms[0] = common.splits.front()[0];
        int selection = k;
        for (int j = 0; j < 6; ++j, selection /= 3) {
            terms[2 * j + 1] = edges[j].splits[selection % 3][0];
            terms[2 * j + 2] = edges[j].splits[selection % 3][1];
        }
        check_distinct(f, terms);
    }
}

void check_pairs(const Field& field, const std::array<U16, 14>& terms) {
    const auto [known, sum] = spaces(field, terms);
    struct Pair { U64 reference, difference = 0; };
    std::unordered_map<U64, Pair> lifts;
    std::vector<U64> repeated;
    lifts.reserve(16200);

    // All quotient images for rank-one matrices with the same first factor
    // are XORs of seven projections.
    std::array<U64, field_size> projected{};
    for (int a = 1; a < field_size; ++a) {
        for (int b = 0; b < degree; ++b)
            projected[1 << b] = sum.reduce(outer(a, 1 << b));
        for (unsigned b = 1; b < field_size; ++b)
            if (!std::has_single_bit(b)) projected[b] = projected[b & (b - 1)] ^ projected[b & -b];
        for (int b = 1; b < field_size; ++b) {
            U64 direction = projected[b];
            U64 raw = rank_one[(a << degree) | b];
            if (!direction) {
                require(!known.reduce(raw));
                continue;
            }
            auto [entry, fresh] = lifts.try_emplace(direction, Pair{raw, 0});
            if (fresh) continue;
            auto& lift = entry->second;
            U64 difference = known.reduce(raw ^ lift.reference);
            if (!difference) continue;
            if (!lift.difference) {
                lift.difference = difference;
                repeated.push_back(direction);
            } else {
                require(lift.difference == difference);
            }
        }
    }

    for (std::size_t i = 0; i < repeated.size(); ++i)
        for (std::size_t j = 0; j < i; ++j) {
            U64 a = repeated[i], b = repeated[j];
            auto match = lifts.find(a ^ b);
            if (match == lifts.end() || !match->second.difference) continue;
            U64 x = lifts.at(a).difference, y = lifts.at(b).difference, z = match->second.difference;
            require(x == y || x == z || y == z || (x ^ y ^ z) == 0);
        }
}

bool restrict_splits(std::vector<Summands>& groups, bool use_rows) {
    std::array<std::vector<int>, 7> spaces;
    for (int i = 0; i < 7; ++i)
        spaces[i] = independent_rows(use_rows ? groups[i].matrix : transpose(groups[i].matrix));
    for (int a = 0; a < 7; ++a)
        for (int b = 0; b < a; ++b)
            for (int c = 0; c < b; ++c) {
                Basis<degree> common;
                for (int i : {a, b, c})
                    for (int v : spaces[i]) common.insert(v);
                if (common.dimension() > 4) continue;
                if (common.dimension() < 4) return false;
                for (int i = 0; i < 7; ++i) {
                    if (i == a || i == b || i == c) continue;
                    auto& group = groups[i];
                    for (U32 available = group.allowed; available; available &= available - 1) {
                        int j = std::countr_zero(available);
                        for (int k = 0; k < group.dimension; ++k) {
                            U16 atom = group.splits[j][k];
                            int v = use_rows ? atom & 127 : atom >> degree;
                            if (!common.reduce(v)) {
                                group.allowed &= ~(U32{1} << j);
                                break;
                            }
                        }
                    }
                    if (!group.allowed) return false;
                }
            }
    return true;
}

struct Quotient {
    Basis<degree> basis;
    std::array<U8, field_size> image{};

    explicit Quotient(const Basis<degree>& basis) : basis(basis) {
        for (int i = 0; i < degree; ++i) {
            U64 remainder = basis.reduce(1 << i);
            int k = 0, packed = 0;
            for (int j = 0; j < degree; ++j)
                if (!(basis.pivots >> j & 1)) packed |= (remainder >> j & 1) << k++;
            image[1 << i] = packed;
        }
        for (unsigned v = 1; v < field_size; ++v)
            if (!std::has_single_bit(v)) image[v] = image[v & (v - 1)] ^ image[v & -v];
    }

    int dimension() const { return degree - basis.dimension(); }
};

const auto compact_rows = [] {
    std::array<U64, 16> result{};
    for (unsigned v = 1; v < result.size(); ++v)
        result[v] = result[v & (v - 1)] | (U64{1} << (4 * std::countr_zero(v)));
    return result;
}();

const auto compact_ranks = [] {
    std::array<U64, 1024> result{};
    for (unsigned v = 0; v < 65536; ++v) {
        U64 matrix = 0;
        for (int i = 0; i < 4; ++i) matrix |= U64(v >> (4 * i) & 15) << (degree * i);
        if (rank(matrix, 3) == 3) result[v / 64] |= U64{1} << (v % 64);
    }
    return result;
}();

struct CutTest {
    bool compact;
    std::array<U8, field_size> rows;
    std::array<U64, degree> columns;
    std::array<std::vector<U64>, 7> values;
    std::array<U64, 16> start;

    CutTest(const Quotient& column, const Quotient& row, const std::vector<Summands>& groups,
            int depth, const std::array<U64, 16>& shifts)
        : compact(column.dimension() <= 4 && row.dimension() <= 4), rows(row.image) {
        for (int i = 0; i < degree; ++i) {
            int v = column.image[1 << i];
            columns[i] = compact ? compact_rows[v] : row_positions[v];
        }
        for (int i = 0; i < depth; ++i) {
            values[i].reserve(groups[i].subsums.size());
            for (const Choice& choice : groups[i].subsums)
                values[i].push_back(project(choice.first));
        }
        for (int i = 0; i < 16; ++i) start[i] = project(shifts[i]);
    }

    U64 project(U64 matrix) const {
        U64 output = 0;
        for (int i = 0; i < degree; ++i)
            output ^= columns[i] * rows[matrix >> (degree * i) & 127];
        return output;
    }

    bool rejects(U64 matrix) const {
        if (compact) return (compact_ranks[matrix / 64] >> (matrix % 64)) & 1;
        return rank(matrix, 3) == 3;
    }
};

struct LowRankSums {
    const std::vector<Summands>& groups;
    std::array<std::vector<CutTest>, 7> tests;
    const std::array<U64, 16> shifts;
    std::array<int, 7> selected{};
    std::vector<U16> tags;
    std::vector<int> touched;

    LowRankSums(const Field& field, const std::array<int, 4>& plane, const std::vector<Summands>& groups)
        : groups(groups), shifts(complement(field, plane)) {
        int variants = 1;
        std::array<std::vector<int>, 7> column, row;
        for (int i = 0; i < 7; ++i) {
            column[i] = independent_rows(transpose(groups[i].matrix));
            row[i] = independent_rows(groups[i].matrix);
            variants *= groups[i].splits.size();
        }
        tags.resize(variants);

        for (int depth = 0; depth < 7; ++depth) {
            int remaining = 7 - depth;
            for (int subset = 0; subset < (1 << remaining); ++subset) {
                int column_bound = 0, row_bound = 0;
                for (int i = depth; i < 7; ++i) {
                    if (subset >> (i - depth) & 1) column_bound += groups[i].dimension;
                    else row_bound += groups[i].dimension;
                }
                if (column_bound > 4 || row_bound > 4) continue;
                Basis<degree> c, r;
                for (int i = depth; i < 7; ++i) {
                    if (subset >> (i - depth) & 1) {
                        for (int v : column[i]) c.insert(v);
                    } else {
                        for (int v : row[i]) r.insert(v);
                    }
                }
                tests[depth].emplace_back(Quotient(c), Quotient(r), groups, depth, shifts);
            }
        }
    }

    void mark(int depth, int split, U16 bit) {
        if (depth == 7) {
            if (!tags[split]) touched.push_back(split);
            tags[split] |= bit;
            return;
        }
        const Summands& group = groups[depth];
        int offset = split * group.splits.size();
        for (U32 candidates = group.subsums[selected[depth]].second; candidates; candidates &= candidates - 1)
            mark(depth + 1, offset + std::countr_zero(candidates), bit);
    }

    bool survives_projection(int depth, int tag) const {
        for (const CutTest& test : tests[depth]) {
            U64 matrix = test.start[tag];
            for (int i = 0; i < depth; ++i) matrix ^= test.values[i][selected[i]];
            if (test.rejects(matrix)) return false;
        }
        return true;
    }

    void enumerate(int depth, int tag, U64 matrix) {
        if (depth == 7) {
            if (rank(matrix, 3) <= 2) mark(0, 0, U16{1} << tag);
            return;
        }
        if (!survives_projection(depth, tag)) return;
        const auto& options = groups[depth].subsums;
        for (int i = 0; i < int(options.size()); ++i) {
            selected[depth] = i;
            enumerate(depth + 1, tag, matrix ^ options[i].first);
        }
    }

    template<class Emit>
    void candidates(Emit emit) {
        for (int tag = 1; tag < 16; ++tag) enumerate(0, tag, shifts[tag]);
        for (int index : touched) {
            Basis<4> tested;
            for (U16 mask = tags[index]; mask && tested.dimension() < 3; mask &= mask - 1)
                tested.insert(std::countr_zero(mask));
            if (tested.dimension() < 3) continue;

            std::array<U16, 14> basis{};
            int position = basis.size();
            int split = index;
            for (int i = 6; i >= 0; --i) {
                const auto& group = groups[i];
                auto terms = group.splits[split % group.splits.size()];
                split /= group.splits.size();
                for (int j = 0; j < group.dimension; ++j) basis[--position] = terms[j];
            }
            require(!position);

            Basis<matrix_bits> independent;
            for (U16 a : basis) independent.insert(rank_one[a]);
            if (independent.dimension() == 14) emit(basis);
        }
    }
};

template<class Emit>
void fourteen_seeds(const Field& field, const Restriction& record, bool uniform, Emit emit) {
    constexpr std::array<int, 7> type3{2, 2, 2, 1, 3, 3, 1};
    std::array<U64, 4> slices;
    slices.fill(record.groups[6]);
    int edge = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j) {
            slices[i] ^= record.groups[edge];
            slices[j] ^= record.groups[edge++];
        }
    for (int i = 0; i < 4; ++i) require(slices[i] == field.matrix[record.vertices[i]]);

    std::vector<Summands> groups;
    groups.reserve(7);
    for (int i = 0; i < 7; ++i) {
        int size = uniform ? 2 : type3[i];
        require(rank(record.groups[i], size + 1) == size);
        groups.emplace_back(record.groups[i], size);
    }
    if (uniform) {
        if (!restrict_splits(groups, false) || !restrict_splits(groups, true)) return;
    } else {
        std::stable_sort(groups.begin(), groups.end(), [](const Summands& a, const Summands& b) {
            constexpr std::array<int, 4> order{3, 1, 0, 2};
            return order[a.dimension] < order[b.dimension];
        });
    }
    for (auto& group : groups) group.collect_subsums();
    LowRankSums(field, record.vertices, groups).candidates(emit);
}

template<class Function>
void check_parallel(std::size_t count, unsigned workers, Function check) {
    std::atomic<std::size_t> next{0};
    std::atomic<bool> ok{true};
    const auto run = [&] {
        try {
            while (ok.load(std::memory_order_relaxed)) {
                std::size_t i = next.fetch_add(1, std::memory_order_relaxed);
                if (i >= count) return;
                check(i);
            }
        } catch (...) {
            ok.store(false, std::memory_order_relaxed);
        }
    };
    {
        std::vector<std::jthread> threads;
        for (std::size_t i = 1; i < std::min<std::size_t>(workers, count); ++i)
            threads.emplace_back(run);
        run();
    }
    require(ok);
}

void verify(unsigned workers) {
    const Field field;
    const auto planes = field.planes();
    std::vector<Restriction> tight;
    for (const auto& plane : planes)
        rank_thirteen(field, plane, [&](const Restriction& record) { tight.push_back(record); });
    require(tight.size() == 6928);
    check_parallel(tight.size(), workers, [&](std::size_t i) { check_rank_thirteen(field, tight[i]); });

    const CutPatterns patterns;
    const auto residuals = residual_thirteen();
    check_parallel(residuals.size(), workers, [&](std::size_t i) {
        RestrictionLift(patterns, residuals[i]).check();
    });

    constexpr int shards = 6;
    const Anchors anchors(field);
    check_parallel(planes.size() * (shards + 1), workers, [&](std::size_t job) {
        const auto& plane = planes[job / (shards + 1)];
        int shard = job % (shards + 1);
        auto emit = [&](const Restriction& record) {
            fourteen_seeds(field, record, shard < shards,
                           [&](const std::array<U16, 14>& basis) { check_pairs(field, basis); });
        };
        if (shard < shards) anchors.enumerate(plane, shard, shards, emit);
        else type_three(field, plane, emit);
    });
}

int main(int argc, char** argv) {
    try {
        require(argc <= 2);
        unsigned workers = 1;
        if (argc == 2) {
            std::string_view text(argv[1]);
            auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), workers);
            require(error == std::errc{} && end == text.data() + text.size() && workers > 0);
        }
        verify(workers);
        std::cout << "PASS\n";
        return 0;
    } catch (...) {
        std::cout << "FAIL\n";
        return 1;
    }
}
