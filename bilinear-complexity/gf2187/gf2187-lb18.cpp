// Exhaustive checks for the lower bound of 18 for multiplication in GF(3^7) modulo t^7+t^2+2t+1.
// C++20 program by Kirill Khoruzhii, Jakob Moosbauer, and Isaac Wood, Dec 9 2026, v1.
//
// Build: g++ -std=c++20 -O3 -pthread gf2187-lb18.cpp -o gf2187-lb18
// Usage: ./gf2187-lb18 [threads]
// Uses one thread by default and prints PASS or FAIL. See gf3-lb.md for the proof.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <unordered_map>
#include <vector>

using I32 = std::int32_t;
using U8 = std::uint8_t;
using U16 = std::uint16_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;

void require(bool condition) {
    if (!condition) throw std::runtime_error("finite check failed");
}

constexpr I32 power3(I32 n) {
    I32 result = 1;
    while (n-- > 0) result *= 3;
    return result;
}

// A small vector over F3 uses one bit plane for each nonzero coefficient.
template<I32 N> constexpr U16 digit_mask = (1U << N) - 1;

template<I32 N>
U16 decode(I32 digits) {
    U16 result = 0;
    for (I32 i = 0; i < N; ++i, digits /= 3) {
        const I32 c = digits % 3;
        if (c) result |= U16{1} << (i + N * (c - 1));
    }
    return result;
}

template<I32 N>
I32 encode(U16 v) {
    I32 result = 0;
    for (I32 i = N - 1; i >= 0; --i)
        result = 3 * result + (v >> i & 1) + 2 * (v >> (N + i) & 1);
    return result;
}

template<I32 N>
U16 negative(U16 a) {
    return U16((a & digit_mask<N>) << N) | (a >> N);
}

template<I32 N>
U16 sum(U16 a, U16 b) {
    const U16 a1 = a & digit_mask<N>, a2 = a >> N;
    const U16 b1 = b & digit_mask<N>, b2 = b >> N;
    const U16 a0 = ~(a1 | a2), b0 = ~(b1 | b2);
    return (a1 & b0) | (a0 & b1) | (a2 & b2)
        | U16(((a2 & b0) | (a0 & b2) | (a1 & b1)) << N);
}

template<I32 N>
U16 difference(U16 a, U16 b) {
    return sum<N>(a, negative<N>(b));
}

template<I32 N>
U16 support(U16 v) {
    return (v | (v >> N)) & digit_mask<N>;
}

template<I32 N>
U16 projective(U16 v) {
    return (v >> N) & std::bit_floor(support<N>(v)) ? negative<N>(v) : v;
}

template<I32 N>
struct SmallBasis {
    std::array<U16, N> rows{};
    U16 pivots = 0;

    I32 rank() const { return std::popcount(pivots); }

    U16 reduce(U16 v) const {
        for (U16 pending = support<N>(v) & pivots; pending;) {
            const I32 i = std::bit_width(pending) - 1;
            const U16 row = rows[i];
            v = sum<N>(v, v >> i & 1 ? negative<N>(row) : row);
            pending = support<N>(v) & pivots & ((1U << i) - 1);
        }
        return v;
    }

    bool insert(U16 v) {
        while (v) {
            const I32 i = std::bit_width(support<N>(v)) - 1;
            v = projective<N>(v);
            if (!rows[i]) {
                rows[i] = v;
                pivots |= U16{1} << i;
                return true;
            }
            v = difference<N>(v, rows[i]);
        }
        return false;
    }
};

template<I32 N>
auto projective_points() {
    std::array<U16, (power3(N) - 1) / 2> result{};
    I32 i = 0;
    for (I32 place = 1; place < power3(N); place *= 3)
        for (I32 k = place; k < 2 * place; ++k)
            result[i++] = decode<N>(k);
    return result;
}

template<I32 N, std::size_t M>
U16 combine(const std::array<U16, M>& columns, U16 coefficients) {
    U16 result = 0;
    for (std::size_t i = 0; i < M; ++i) {
        if (coefficients >> i & 1) result = sum<N>(result, columns[i]);
        if (coefficients >> (N + i) & 1) result = difference<N>(result, columns[i]);
    }
    return result;
}

// Code distance at least eight.
I32 dot_digits(I32 a, I32 b) {
    I32 result = 0;
    for (; a && b; a /= 3, b /= 3) result += (a % 3) * (b % 3);
    return result % 3;
}

struct DistanceEightLift {
    static constexpr I32 labels = power3(5);
    std::vector<I32> limits;
    std::array<std::array<U8, 121>, labels> values{};
    std::array<std::array<U8, 3>, 121> counts{};

    explicit DistanceEightLift(const std::vector<std::pair<I32, I32>>& tests) {
        for (const auto& [weight, message] : tests) {
            I32 k = limits.size();
            limits.push_back(weight);
            counts[k][0] = 1;
            for (I32 label = 0; label < labels; ++label)
                values[label][k] = dot_digits(label, message);
        }
    }

    bool extends(I32 length, I32 first) {
        if (length == 8) return true;
        for (I32 label = first; label < labels; ++label) {
            const auto& row = values[label];
            std::size_t used = 0;
            while (used < limits.size() && counts[used][row[used]] < limits[used]) {
                ++counts[used][row[used]];
                ++used;
            }
            if (used == limits.size() && extends(length + 1, label)) return true;
            while (used) {
                --used;
                --counts[used][row[used]];
            }
        }
        return false;
    }
};

void exclude_distance_eight() {
    const auto points = projective_points<3>();
    std::array<I32, 64> index{};
    for (I32 i = 0; i < I32(points.size()); ++i)
        index[points[i]] = index[negative<3>(points[i])] = i;

    std::vector<std::array<I32, 13>> actions;
    for (I32 a = 1; a < 27; ++a)
        for (I32 b = 1; b < 27; ++b)
            for (I32 c = 1; c < 27; ++c) {
                std::array<U16, 3> columns{decode<3>(a), decode<3>(b), decode<3>(c)};
                SmallBasis<3> frame;
                for (U16 v : columns) frame.insert(v);
                if (frame.rank() != 3) continue;
                std::array<I32, 13> action;
                for (I32 i = 0; i < 13; ++i) action[i] = index[combine<3>(columns, points[i])];
                actions.push_back(action);
            }
    require(actions.size() == 11232);

    std::array<bool, 1 << 13> covered{};
    for (U32 subset = 0; subset < covered.size(); ++subset) {
        if (std::popcount(subset) != 8 || covered[subset]) continue;
        for (const auto& action : actions) {
            U32 image = 0;
            for (U32 bits = subset; bits; bits &= bits - 1)
                image |= U32{1} << action[std::countr_zero(bits)];
            covered[image] = true;
        }

        SmallBasis<3> basis;
        std::array<U16, 3> pivots{};
        std::array<U16, 5> free{};
        I32 n = 0;
        for (U32 bits = subset; bits; bits &= bits - 1) {
            U16 point = points[std::countr_zero(bits)];
            I32 position = basis.rank();
            if (basis.insert(point)) pivots[position] = point;
            else free[n++] = point;
        }
        require(basis.rank() == 3 && n == 5);
        std::array<I32, 64> pivot_weight{};
        for (I32 c = 0; c < 27; ++c) {
            U16 coefficients = decode<3>(c);
            pivot_weight[combine<3>(pivots, coefficients)] = std::popcount(support<3>(coefficients));
        }

        std::vector<std::pair<I32, I32>> tests;
        for (U16 message : projective_points<5>()) {
            U16 syndrome = 0;
            for (I32 i = 0; i < 5; ++i) {
                if (message >> i & 1) syndrome = sum<3>(syndrome, free[i]);
                if (message >> (5 + i) & 1) syndrome = difference<3>(syndrome, free[i]);
            }
            I32 weight = std::popcount(support<5>(message)) + pivot_weight[syndrome];
            if (weight < 8) tests.emplace_back(weight, encode<5>(message));
        }
        std::sort(tests.begin(), tests.end());
        require(!DistanceEightLift(tests).extends(1, 0));
    }
}

// The cap and its framed copies in PG(3,3).
struct CapGeometry {
    const std::array<U16, 40> points = projective_points<4>();
    std::array<I32, 256> index{};
    std::array<std::array<U64, 40>, 40> third{};
    std::array<U16, 10> cap{};

    CapGeometry() {
        I32 count = 0;
        for (I32 i = 0; i < 40; ++i) {
            U16 v = points[i];
            index[v] = index[negative<4>(v)] = i;
            I32 digits = encode<4>(v);
            I32 a = digits % 3, b = digits / 3 % 3, c = digits / 9 % 3, d = digits / 27;
            if ((a * b + c * c + d * d) % 3 == 0) {
                require(count < 10);
                cap[count++] = v;
            }
        }
        require(count == 10);
        for (I32 i = 0; i < 40; ++i)
            for (I32 j = 0; j < i; ++j) {
                U64 p = U64{1} << index[sum<4>(points[i], points[j])];
                U64 q = U64{1} << index[difference<4>(points[i], points[j])];
                third[i][j] = third[j][i] = p | q;
            }
    }

    std::set<U64> framed_copies() const {
        std::set<U64> copies;
        for (U16 a : cap)
            for (U16 b : cap)
                for (U16 c : cap)
                    for (U16 d : cap) {
                        SmallBasis<4> basis;
                        for (U16 p : {a, b, c, d}) basis.insert(p);
                        if (basis.rank() != 4) continue;
                        for (I32 signs = 0; signs < 8; ++signs) {
                            std::array<U16, 4> frame{a, b, c, d};
                            for (I32 i = 1; i < 4; ++i)
                                if (signs >> (i - 1) & 1) frame[i] = negative<4>(frame[i]);
                            U64 image = 0;
                            for (I32 i = 0; i < 40; ++i) {
                                U16 point = projective<4>(combine<4>(frame, points[i]));
                                if (std::find(cap.begin(), cap.end(), point) != cap.end())
                                    image |= U64{1} << i;
                            }
                            require(std::popcount(image) == 10);
                            copies.insert(image);
                        }
                    }
        return copies;
    }

    void enumerate(U64 selected, U64 available, std::set<U64>& expected) const {
        I32 missing = 10 - std::popcount(selected);
        if (!missing) {
            require(expected.erase(selected) == 1);
            return;
        }
        while (std::popcount(available) >= missing) {
            I32 i = std::countr_zero(available);
            U64 bit = U64{1} << i;
            available ^= bit;
            U64 next = available;
            for (U64 bits = selected; bits; bits &= bits - 1)
                next &= ~third[i][std::countr_zero(bits)];
            enumerate(selected | bit, next, expected);
        }
    }

    void check() const {
        auto expected = framed_copies();
        require(expected.size() == 24);
        U64 selected = 0;
        for (I32 i = 0; i < 4; ++i) selected |= U64{1} << index[U16{1} << i];
        U64 available = ((U64{1} << 40) - 1) ^ selected;
        for (U64 a = selected; a; a &= a - 1)
            for (U64 b = a & (a - 1); b; b &= b - 1)
                available &= ~third[std::countr_zero(a)][std::countr_zero(b)];
        enumerate(selected, available, expected);
        require(expected.empty());
    }
};

std::array<U16, 10> ovoid_code(const CapGeometry& geometry) {
    // Row-reduce the four parity equations and use the six free coordinates.
    std::array<std::array<I32, 10>, 4> parity{};
    for (I32 i = 0; i < 10; ++i)
        for (I32 j = 0; j < 4; ++j)
            parity[j][i] = (geometry.cap[i] >> j & 1) + 2 * (geometry.cap[i] >> (4 + j) & 1);
    std::array<I32, 4> pivot{};
    I32 rank = 0;
    for (I32 i = 0; i < 10 && rank < 4; ++i) {
        I32 j = rank;
        while (j < 4 && !parity[j][i]) ++j;
        if (j == 4) continue;
        std::swap(parity[j], parity[rank]);
        I32 scale = parity[rank][i];
        for (I32& x : parity[rank]) x = x * scale % 3;
        for (j = 0; j < 4; ++j)
            if (j != rank) {
                I32 scale = 3 - parity[j][i];
                for (I32 k = 0; k < 10; ++k)
                    parity[j][k] = (parity[j][k] + scale * parity[rank][k]) % 3;
            }
        pivot[rank++] = i;
    }
    require(rank == 4);
    std::array<U16, 10> columns{};
    I32 j = 0;
    for (I32 i = 0; i < 10; ++i) {
        if (std::find(pivot.begin(), pivot.end(), i) != pivot.end()) continue;
        columns[i] = U16{1} << j;
        for (I32 k = 0; k < 4; ++k) {
            I32 c = (3 - parity[k][i]) % 3;
            if (c) columns[pivot[k]] |= U16{1} << (j + 6 * (c - 1));
        }
        ++j;
    }
    return columns;
}

struct OvoidLift {
    static constexpr I32 size = power3(6);
    using Set = std::array<U64, (size + 63) / 64>;
    using Residues = std::array<U16, size>;
    std::array<std::vector<Residues>, 5> quotient;
    std::array<Set, size> incompatible{}, after{};
    std::array<std::array<U16, size>, size> delta{};
    std::array<I32, 7> chosen{};

    explicit OvoidLift(const std::array<U16, 10>& columns) {
        std::array<U16, size> values{};
        for (I32 i = 0; i < size; ++i) values[i] = decode<6>(i);
        for (I32 i = 0; i < size; ++i)
            for (I32 j = 0; j < size; ++j)
                delta[i][j] = encode<6>(difference<6>(values[i], values[j]));

        for (U32 selection = 0; selection < 1024; ++selection) {
            I32 count = std::popcount(selection);
            if (count > 4) continue;
            SmallBasis<6> basis;
            for (U32 bits = selection; bits; bits &= bits - 1)
                basis.insert(columns[std::countr_zero(bits)]);
            require(basis.rank() == count);
            auto& rem = quotient[count].emplace_back();
            Set contained{};
            for (I32 i = 0; i < size; ++i) {
                rem[i] = basis.reduce(values[i]);
                if (!rem[i]) contained[i / 64] |= U64{1} << (i % 64);
            }
            if (count == 4)
                for (I32 i = 0; i < size; ++i)
                    if (!rem[i])
                        for (std::size_t k = 0; k < contained.size(); ++k)
                            incompatible[i][k] |= contained[k];
        }
        for (I32 i = 0; i < size; ++i)
            for (I32 j = i; j < size; ++j)
                if (!has(incompatible[i], j)) after[i][j / 64] |= U64{1} << (j % 64);
    }

    static bool has(const Set& set, I32 i) { return (set[i / 64] >> (i % 64)) & 1; }

    bool admissible(I32 length, I32 v) const {
        for (I32 i = 1; i < length; ++i)
            for (I32 j = 0; j < i; ++j)
                if (has(incompatible[delta[chosen[i]][chosen[j]]], delta[v][chosen[j]]))
                    return false;

        for (U32 subset = 1; subset < (U32{1} << length); ++subset) {
            I32 k = std::popcount(subset) + 1;
            if (k < 4) continue;
            I32 origin = chosen[std::countr_zero(subset)];
            std::array<I32, 6> differences{delta[v][origin]};
            I32 n = 1;
            for (U32 bits = subset & (subset - 1); bits; bits &= bits - 1)
                differences[n++] = delta[chosen[std::countr_zero(bits)]][origin];
            for (const auto& rem : quotient[7 - k]) {
                SmallBasis<6> basis;
                for (I32 i = 0; i < n && basis.rank() < k - 2; ++i) {
                    basis.insert(rem[differences[i]]);
                    if (basis.rank() + n - i - 1 < k - 2) return false;
                }
            }
        }
        return true;
    }

    bool extends(I32 length, const Set& candidates) {
        if (length == 7) return true;
        for (std::size_t block = 0; block < candidates.size(); ++block)
            for (U64 bits = candidates[block]; bits; bits &= bits - 1) {
                I32 v = 64 * block + std::countr_zero(bits);
                if (!admissible(length, v)) continue;
                Set next;
                for (std::size_t i = 0; i < next.size(); ++i)
                    next[i] = candidates[i] & after[v][i];
                chosen[length] = v;
                if (extends(length + 1, next)) return true;
            }
        return false;
    }

    void check() {
        Set all;
        all.fill(~U64{0});
        all.back() = (U64{1} << (size % 64)) - 1;
        require(!extends(1, all));
    }
};

void check_support_ten() {
    const CapGeometry geometry;
    geometry.check();
    auto lift = std::make_unique<OvoidLift>(ovoid_code(geometry));
    lift->check();
}

constexpr I32 degree = 7;
constexpr I32 field_size = power3(degree);
constexpr I32 num_points = (field_size - 1) / 2;
constexpr I32 no_point = num_points;
using Triple = std::array<U16, 3>;
using ProjectiveLine = std::array<U16, 4>;

struct Field {
    const std::array<U16, num_points> points = projective_points<degree>();
    std::array<U16, field_size - 1> power{};
    std::array<U16, 1 << (2 * degree)> logarithm{}, point_id{}, digits{};
    std::vector<std::array<U16, 2>> line_other;

    Field() : line_other(num_points * num_points) {
        // Multiply by t using t^7 = 2t^2 + t + 2.
        constexpr U16 reduction = (1 << 1) | (1 << degree) | (1 << (degree + 2));
        U16 value = 1;
        for (I32 i = 0; i < field_size - 1; ++i) {
            power[i] = value;
            logarithm[value] = i;
            U16 leading = (value >> 6 & 1) + 2 * (value >> 13 & 1);
            constexpr U16 lower_coefficients = digit_mask<6> | (digit_mask<6> << degree);
            value = (value & lower_coefficients) << 1;
            if (leading == 1) value = sum<degree>(value, reduction);
            if (leading == 2) value = difference<degree>(value, reduction);
            require(value && (value == 1) == (i == field_size - 2));
        }
        for (I32 i = 0; i < field_size; ++i) digits[decode<degree>(i)] = i;
        for (I32 i = 0; i < num_points; ++i)
            point_id[points[i]] = point_id[negative<degree>(points[i])] = i;
        for (I32 p = 0; p < num_points; ++p)
            for (I32 q = 0; q < num_points; ++q)
                line_other[p * num_points + q] = {
                    point_id[sum<degree>(points[p], points[q])],
                    point_id[difference<degree>(points[p], points[q])]
                };
    }

    U16 multiply(U16 a, U16 b) const {
        if (!a || !b) return 0;
        I32 exponent = logarithm[a] + logarithm[b];
        if (exponent >= field_size - 1) exponent -= field_size - 1;
        return power[exponent];
    }

    U16 inverse(U16 v) const {
        require(v);
        return logarithm[v] ? power[field_size - 1 - logarithm[v]] : U16{1};
    }

    U16 cube(U16 v) const { return multiply(v, multiply(v, v)); }

    ProjectiveLine line(U16 p, U16 q) const {
        if (p == q) return {p, no_point, no_point, no_point};
        auto [r, s] = line_other[p * num_points + q];
        return {p, q, r, s};
    }

    U16 canonical_generator(U16 v) const {
        constexpr U16 nonconstant = U16(~(1U | (1U << degree)));
        auto normalize = [=](U16 w) { return projective<degree>(w & nonconstant); };
        U16 least = normalize(v);
        for (U16 w = cube(v); w != v; w = cube(w))
            least = std::min(least, normalize(w));
        return least;
    }

    std::vector<U16> generators() const {
        std::vector<U16> representatives;
        for (U16 v : points)
            if (v == canonical_generator(v)) representatives.push_back(v);
        require(representatives.size() == 52);
        return representatives;
    }

    // At X - lambda a three-dimensional block vanishes, giving another
    // weight-seven slice. Using it as the identity changes X to 1/(X - lambda).
    // Keep only blocks compatible with the least canonical generator.
    std::array<bool, 3> basis_gate(U16 x) const {
        std::array<bool, 3> keep{};
        for (I32 lambda = 0; lambda < 3; ++lambda)
            keep[lambda] = x <= canonical_generator(inverse(
                difference<degree>(x, decode<degree>(lambda))));
        return keep;
    }

    std::vector<U16> generator_complement(U16 x) const {
        U16 forbidden = 1 | std::bit_floor(support<degree>(x));
        std::vector<U16> result;
        for (U16 v : points)
            if (!(support<degree>(v) & forbidden)) result.push_back(v);
        require(result.size() == 121);
        return result;
    }

    std::vector<Triple> image_spaces() const {
        std::vector<Triple> representatives;
        const auto coordinates = projective_points<3>();
        // Reduced echelon bases through 1, with pivots taken from high to low.
        for (U16 a : points) {
            U16 support_a = support<degree>(a);
            if (support_a == 1 || (support_a & 1)) continue;
            U16 pivot = std::bit_floor(support_a);
            for (U16 b : points) {
                U16 support_b = support<degree>(b);
                if (support_b & (1 | pivot) || std::bit_floor(support_b) <= pivot) continue;
                Triple basis{1, a, b};
                auto values = coordinates;
                for (U16& v : values)
                    v = projective<degree>(combine<degree>(basis, lift_coordinate(v)));
                std::sort(values.begin(), values.end());
                bool keep = true;
                for (U16 scale : values) {
                    U16 multiplier = inverse(scale);
                    auto translated = values;
                    for (U16& v : translated) v = projective<degree>(multiply(v, multiplier));
                    std::sort(translated.begin(), translated.end());
                    if (translated < values) {
                        keep = false;
                        break;
                    }
                }
                if (keep) representatives.push_back(basis);
            }
        }
        require(representatives.size() == 847);
        return representatives;
    }

    static U16 lift_coordinate(U16 v) {
        return (v & 7) | ((v >> 3) << degree);
    }
};

Field check_field() { return Field{}; }

U16 scaled(U16 v, I32 coefficient) {
    if (coefficient == 1) return v;
    if (coefficient == 2) return negative<degree>(v);
    return 0;
}

struct DiagonalMaps {
    struct Frame {
        Triple axes;
        std::array<U16, 64> coordinates;
    };

    const std::array<U16, 13> points = projective_points<3>();
    std::array<U8, 1 << 13> ranks{};
    std::vector<Frame> frames;
    std::vector<Triple> maps;
    std::vector<std::vector<U16>> frames_for_map;

    DiagonalMaps() {
        for (U32 subset = 1; subset < ranks.size(); ++subset) {
            SmallBasis<3> basis;
            for (U32 bits = subset; bits; bits &= bits - 1)
                basis.insert(points[std::countr_zero(bits)]);
            ranks[subset] = basis.rank();
        }

        std::vector<std::pair<Triple, U16>> recipes;
        for (I32 i = 0; i < 13; ++i)
            for (I32 j = 0; j < i; ++j)
                for (I32 k = 0; k < j; ++k) {
                    if (ranks[(1U << i) | (1U << j) | (1U << k)] != 3) continue;
                    Frame frame{{U16(i), U16(j), U16(k)}, {}};
                    const Triple vectors{points[i], points[j], points[k]};
                    for (I32 digits = 0; digits < 27; ++digits) {
                        U16 v = decode<3>(digits);
                        frame.coordinates[combine<3>(vectors, v)] = v;
                    }
                    U16 id = frames.size();
                    frames.push_back(frame);
                    for (I32 eigenvalues = 0; eigenvalues < 27; ++eigenvalues) {
                        Triple scaled_vectors{};
                        for (I32 axis = 0, e = eigenvalues; axis < 3; ++axis, e /= 3) {
                            if (e % 3 == 1) scaled_vectors[axis] = vectors[axis];
                            if (e % 3 == 2) scaled_vectors[axis] = negative<3>(vectors[axis]);
                        }
                        Triple matrix;
                        for (I32 c = 0; c < 3; ++c)
                            matrix[c] = combine<3>(scaled_vectors, frame.coordinates[U16{1} << c]);
                        recipes.emplace_back(matrix, id);
                    }
                }
        std::sort(recipes.begin(), recipes.end());
        for (const auto& [matrix, frame] : recipes) {
            if (maps.empty() || maps.back() != matrix) {
                maps.push_back(matrix);
                frames_for_map.emplace_back();
            }
            frames_for_map.back().push_back(frame);
        }
        require(maps.size() == 2109 && frames.size() == 234);
    }
};

constexpr I32 chart_columns = 39;
using ChartImages = std::array<U16, 13>;
using ColumnValues = std::array<std::array<U16, 3>, chart_columns>;

struct Occurrence {
    U16 y, map, p, q;
};

struct ShortWords {
    I32 last = -1, directions = 0;
    std::vector<Occurrence> entries;
};

struct PencilScan {
    const Field& field;
    const DiagonalMaps& maps;
    const std::vector<U16> complement;
    const std::array<bool, 3> gate;
    ChartImages u{};
    std::array<U16, chart_columns> g{};
    std::vector<ChartImages> values;

    std::array<U64, num_points> bucket{};
    std::array<U8, num_points> count{};
    std::vector<U16> occupied, repeated;
    U64 zero = 0;
    SmallBasis<degree> zero_basis;
    std::unordered_map<U64, ShortWords> hits;

    PencilScan(const Field& f, const DiagonalMaps& d, U16 x, const Triple& image,
               std::array<bool, 3> allowed)
        : field(f), maps(d), complement(f.generator_complement(x)), gate(allowed) {
        for (I32 i = 0; i < 13; ++i)
            u[i] = combine<degree>(image, Field::lift_coordinate(maps.points[i]));
        for (I32 lambda = 0; lambda < 3; ++lambda) {
            U16 inverse = f.inverse(difference<degree>(x, decode<degree>(lambda)));
            for (I32 i = 0; i < 13; ++i) g[13 * lambda + i] = f.multiply(u[i], inverse);
        }
        values.reserve(d.maps.size());
        for (const Triple& matrix : d.maps) {
            auto& out = values.emplace_back();
            for (I32 i = 0; i < 13; ++i) {
                U16 v = combine<3>(matrix, maps.points[i]);
                out[i] = combine<degree>(image, Field::lift_coordinate(v));
            }
        }
        occupied.reserve(117);
        repeated.reserve(117);
    }

    ColumnValues columns(U16 y) const {
        ColumnValues result;
        for (I32 mu = 0; mu < 3; ++mu) {
            U16 factor = difference<degree>(y, decode<degree>(mu));
            for (I32 i = 0; i < chart_columns; ++i) result[i][mu] = field.multiply(factor, g[i]);
        }
        return result;
    }

    I32 place_columns(const ColumnValues& columns, const ChartImages& coefficient) {
        for (U16 id : occupied) {
            bucket[id] = 0;
            count[id] = 0;
        }
        occupied.clear();
        repeated.clear();
        zero = 0;
        zero_basis = {};
        I32 maximum = 0;
        for (I32 i = 0; i < chart_columns; ++i) {
            U64 bit = U64{1} << i;
            for (U16 c : columns[i]) {
                U16 image = difference<degree>(c, coefficient[i % 13]);
                if (!image) {
                    zero |= bit;
                    continue;
                }
                U16 id = field.point_id[image];
                if (bucket[id] & bit) continue;
                bucket[id] |= bit;
                if (++count[id] == 1) occupied.push_back(id);
                if (count[id] == 2) repeated.push_back(id);
                maximum = std::max(maximum, I32(count[id]));
            }
        }
        for (U64 bits = zero; bits; bits &= bits - 1)
            zero_basis.insert(g[std::countr_zero(bits)]);
        return maximum;
    }

    void record(U64 available, Occurrence entry) {
        U64 all = available | zero;
        if (std::popcount(all) < degree) return;
        constexpr U64 block = (U64{1} << 13) - 1;
        if (maps.ranks[all & block] + maps.ranks[(all >> 13) & block]
            + maps.ranks[all >> 26] < degree)
            return;

        SmallBasis<degree> basis = zero_basis;
        for (U64 bits = available & ~zero; bits && basis.rank() < degree; bits &= bits - 1)
            basis.insert(g[std::countr_zero(bits)]);
        if (basis.rank() != degree) return;

        for (U64 subset = all; subset; subset = (subset - 1) & all) {
            if (std::popcount(subset) != degree) continue;
            if ((!gate[0] && std::popcount(subset & block) == 3)
                || (!gate[1] && std::popcount((subset >> 13) & block) == 3)
                || (!gate[2] && std::popcount(subset >> 26) == 3))
                continue;
            SmallBasis<degree> selection;
            for (U64 bits = subset; bits; bits &= bits - 1)
                selection.insert(g[std::countr_zero(bits)]);
            if (selection.rank() != degree) continue;
            auto& hit = hits[subset];
            if (hit.last != entry.y) {
                hit.last = entry.y;
                ++hit.directions;
            }
            hit.entries.push_back(entry);
        }
    }

    void scan(U16 y, U16 map, const ColumnValues& columns) {
        const I32 maximum = place_columns(columns, values[map]);
        const I32 needed = degree - zero_basis.rank();
        if (!needed) record(0, {y, map, no_point, no_point});
        if (4 * maximum < needed) return;

        if (maximum >= needed)
            for (U16 p : occupied)
                if (count[p] >= needed) record(bucket[p], {y, map, p, p});

        // With four points on a line, this many buckets must contain
        // at least two labels for the line to reach the rank bound.
        I32 necessary = 0;
        while (necessary < 4 && necessary * maximum + 4 - necessary < needed)
            ++necessary;
        if (I32(repeated.size()) < necessary) return;

        auto test_line = [&](U16 p, U16 q) {
            if (p == q) return;
            const auto line = field.line(p, q);
            U64 available = 0;
            I32 upper = 0;
            U16 first = no_point, second = no_point, first_repeated = no_point;
            for (U16 id : line) {
                available |= bucket[id];
                upper += count[id];
                if (count[id] >= 2) first_repeated = std::min(first_repeated, id);
                if (count[id] < (necessary >= 2 ? 2 : 1)) continue;
                if (id < first) {
                    second = first;
                    first = id;
                } else {
                    second = std::min(second, id);
                }
            }
            if (upper < needed) return;
            // Every pair on this line yields the same set of labels.
            if (necessary == 1) {
                if (p != first_repeated || q != (first == p ? second : first)) return;
            } else if (std::min(p, q) != first || std::max(p, q) != second) {
                return;
            }
            record(available, {y, map, p, q});
        };
        auto pairs = [&](const std::vector<U16>& list) {
            for (std::size_t i = 0; i < list.size(); ++i)
                for (std::size_t j = 0; j < i; ++j) test_line(list[i], list[j]);
        };

        if (necessary >= 2) pairs(repeated);
        else if (necessary == 1) {
            for (U16 p : repeated)
                for (U16 q : occupied)
                    if (count[q] == 1 || p < q) test_line(p, q);
        } else {
            pairs(occupied);
        }
    }

    void run() {
        for (U16 y = 0; y < complement.size(); ++y) {
            const ColumnValues candidates = columns(complement[y]);
            for (U16 map = 0; map < values.size(); ++map) scan(y, map, candidates);
        }
    }
};

struct Matrix {
    U64 one = 0, two = 0;

    bool operator==(const Matrix&) const = default;
    U64 support() const { return one | two; }

    Matrix operator+(Matrix b) const {
        U64 a0 = ~support(), b0 = ~b.support();
        return {(one & b0) | (a0 & b.one) | (two & b.two),
                (two & b0) | (a0 & b.two) | (one & b.one)};
    }

    Matrix operator-() const { return {two, one}; }

    Matrix direction() const {
        return two & std::bit_floor(support()) ? -*this : *this;
    }

    void column(I32 j, U16 v) {
        const I32 offset = degree * j;
        const U64 mask = U64(digit_mask<degree>) << offset;
        one = (one & ~mask) | (U64(v & digit_mask<degree>) << offset);
        two = (two & ~mask) | (U64(v >> degree) << offset);
    }

    U16 column(I32 j) const {
        const I32 offset = degree * j;
        return U16(one >> offset & digit_mask<degree>)
            | U16((two >> offset & digit_mask<degree>) << degree);
    }
};

struct MatrixBasis {
    static constexpr I32 entries = degree * degree;
    std::array<Matrix, entries> rows{};
    U64 pivots = 0;

    I32 rank() const { return std::popcount(pivots); }

    Matrix reduce(Matrix v) const {
        for (U64 pending = v.support() & pivots; pending;) {
            I32 i = std::bit_width(pending) - 1;
            v = v + (v.one >> i & 1 ? -rows[i] : rows[i]);
            pending = v.support() & pivots & ((U64{1} << i) - 1);
        }
        return v;
    }

    void insert(Matrix v) {
        v = reduce(v);
        if (!v.support()) return;
        I32 i = std::bit_width(v.support()) - 1;
        rows[i] = v.direction();
        pivots |= U64{1} << i;
    }
};

Matrix rank_one(U16 image, U16 form) {
    Matrix result;
    for (I32 j = 0; j < degree; ++j) {
        I32 coefficient = (form >> j & 1) + 2 * (form >> (degree + j) & 1);
        result.column(j, scaled(image, coefficient));
    }
    return result;
}

struct MatrixDirection {
    Matrix matrix;

    bool operator<(const MatrixDirection& other) const {
        if (matrix.one != other.matrix.one) return matrix.one < other.matrix.one;
        return matrix.two < other.matrix.two;
    }
};

struct Projection {
    std::array<Matrix, 27> low{};
    std::array<Matrix, 81> high{};

    Projection(const MatrixBasis& space, I32 j) {
        std::array<Matrix, degree> unit{};
        for (I32 i = 0; i < degree; ++i) {
            Matrix matrix;
            matrix.column(j, U16{1} << i);
            unit[i] = space.reduce(matrix);
        }
        auto fill = [&](auto& table, I32 offset) {
            for (std::size_t n = 1; n < table.size(); ++n) {
                Matrix value;
                for (I32 index = n, i = offset; index; index /= 3, ++i) {
                    if (index % 3 == 1) value = value + unit[i];
                    if (index % 3 == 2) value = value + -unit[i];
                }
                table[n] = value;
            }
        };
        fill(low, 0);
        fill(high, 3);
    }

    Matrix operator()(I32 digits) const { return low[digits % 27] + high[digits / 27]; }
};

bool has_rank_one_basis(const Field& field, const MatrixBasis& pencil,
                        MatrixBasis space, Matrix p, Matrix q) {
    space.insert(p);
    space.insert(q);
    require(space.rank() == 17);
    std::vector<Projection> projected;
    projected.reserve(degree);
    for (I32 j = 0; j < degree; ++j) projected.emplace_back(space, j);

    MatrixBasis span = pencil;
    std::array<Matrix, MatrixBasis::entries> image{};
    std::array<U16, MatrixBasis::entries> form{};
    std::array<I32, MatrixBasis::entries> stamp{};
    I32 iteration = 0;
    for (U16 c : field.points) {
        ++iteration;
        for (I32 j = 0; j < degree; ++j) {
            Matrix v = projected[j](field.digits[c]);
            U16 b = U16{1} << j;
            while (v.support()) {
                I32 i = std::bit_width(v.support()) - 1;
                if (stamp[i] != iteration) {
                    stamp[i] = iteration;
                    bool minus = (v.two >> i & 1) != 0;
                    image[i] = minus ? -v : v;
                    form[i] = minus ? negative<degree>(b) : b;
                    break;
                }
                if (v.one >> i & 1) {
                    v = v + -image[i];
                    b = difference<degree>(b, form[i]);
                } else {
                    v = v + image[i];
                    b = sum<degree>(b, form[i]);
                }
            }
            if (!v.support()) {
                Matrix term = rank_one(c, b);
                require(!space.reduce(term).support());
                span.insert(term);
                if (span.rank() == 17) return true;
            }
        }
    }
    return false;
}

struct Pencil {
    const PencilScan& scan;
    std::array<I32, degree> labels{};
    MatrixBasis terms, with_field;
    std::vector<Matrix> corrections;

    Pencil(const PencilScan& context, U64 selected, const DiagonalMaps::Frame& frame)
        : scan(context) {
        I32 n = 0;
        for (U64 bits = selected; bits; bits &= bits - 1)
            labels[n++] = std::countr_zero(bits);
        require(n == degree);

        std::array<Matrix, 3> extra{};
        for (I32 j = 0; j < degree; ++j) {
            const I32 point = labels[j] % 13;
            Matrix diagonal;
            diagonal.column(j, scan.g[labels[j]]);
            terms.insert(diagonal);
            U16 coordinates = frame.coordinates[scan.maps.points[point]];
            for (I32 i = 0; i < 3; ++i) {
                I32 a = (coordinates >> i & 1) + 2 * (coordinates >> (3 + i) & 1);
                extra[i].column(j, scaled(scan.u[frame.axes[i]], a));
            }
        }
        for (Matrix m : extra) terms.insert(m);
        with_field = terms;
        for (I32 i = 0; i < degree; ++i) {
            Matrix m;
            for (I32 j = 0; j < degree; ++j)
                m.column(j, scan.field.multiply(U16{1} << i, scan.g[labels[j]]));
            with_field.insert(m);
        }
    }

    void collect(const Occurrence& occurrence) {
        ProjectiveLine line = scan.field.line(occurrence.p, occurrence.q);
        U16 y = scan.complement[occurrence.y];
        const ChartImages& e = scan.values[occurrence.map];
        std::array<std::array<U16, 3>, degree> choices{};
        std::array<I32, degree> counts{};
        for (I32 j = 0; j < degree; ++j) {
            I32 label = labels[j];
            U16 g = scan.g[label];
            U16 first = difference<degree>(scan.field.multiply(y, g), e[label % 13]);
            for (U16 v : {first, difference<degree>(first, g), sum<degree>(first, g)}) {
                if (!v || std::find(line.begin(), line.end(), scan.field.point_id[v]) != line.end())
                    choices[j][counts[j]++] = v;
            }
            require(counts[j]);
        }
        auto enumerate = [&](auto&& recurse, I32 j, Matrix m) -> void {
            if (j == degree) {
                m = m.direction();
                if (std::find(corrections.begin(), corrections.end(), m) == corrections.end())
                    corrections.push_back(m);
                return;
            }
            for (I32 i = 0; i < counts[j]; ++i) {
                m.column(j, choices[j][i]);
                recurse(recurse, j + 1, m);
            }
        };
        enumerate(enumerate, 0, {});
    }

    bool excludes_completion() const {
        // Store the span of each group modulo the pencil space S.
        MatrixBasis zero;
        std::map<MatrixDirection, MatrixBasis> repeated;
        for (Matrix correction : corrections) {
            SmallBasis<degree> image;
            for (I32 j = 0; j < degree; ++j) image.insert(correction.column(j));
            if (image.rank() == 1) {
                require(!with_field.reduce(correction).support());
                zero.insert(terms.reduce(correction));
                continue;
            }

            require(image.rank() == 2);
            std::array<U16, 2> columns;
            I32 n = 0;
            for (U16 v : image.rows)
                if (v) columns[n++] = v;
            std::array<U16, 4> axis{
                columns[0], columns[1], sum<degree>(columns[0], columns[1]),
                difference<degree>(columns[0], columns[1])
            };
            for (I32 i = 0; i < 4; ++i)
                for (I32 j = 0; j < i; ++j) {
                    std::array<U16, 9> preimage;
                    U16 a = axis[i], b = axis[j];
                    for (I32 k = 0; k < 9; ++k)
                        preimage[k] = sum<degree>(scaled(a, k % 3), scaled(b, k / 3));
                    Matrix first;
                    for (I32 k = 0; k < degree; ++k) {
                        auto position = std::find(preimage.begin(), preimage.end(), correction.column(k));
                        require(position != preimage.end());
                        first.column(k, scaled(a, (position - preimage.begin()) % 3));
                    }
                    Matrix second = correction + -first;
                    Matrix direction = with_field.reduce(first).direction();
                    require(direction == with_field.reduce(second).direction());
                    MatrixBasis& bucket = direction.support() ? repeated[{direction}] : zero;
                    bucket.insert(terms.reduce(first));
                    bucket.insert(terms.reduce(second));
                }
        }

        // Seven terms extend the pencil. At most four can be singletons
        // modulo Q, and each repeated direction displaces one singleton.
        if (zero.rank() >= 3) return false;
        auto merge = [](MatrixBasis& target, const MatrixBasis& basis) {
            for (Matrix row : basis.rows) target.insert(row);
        };
        std::vector<Matrix> directions;
        for (const auto& [direction, span] : repeated) {
            MatrixBasis available = zero;
            merge(available, span);
            if (available.rank() >= 4) return false;
            directions.push_back(direction.matrix);
        }

        std::set<std::array<MatrixDirection, 4>> checked;
        for (std::size_t i = 0; i < directions.size(); ++i)
            for (std::size_t j = 0; j < i; ++j) {
                Matrix p = directions[i], q = directions[j];
                std::array<MatrixDirection, 4> line{{{p}, {q}, {(p + q).direction()},
                                                    {(p + -q).direction()}}};
                std::sort(line.begin(), line.end());
                if (!checked.insert(line).second) continue;
                std::array<const MatrixBasis*, 4> spans{};
                U32 available = 0;
                for (I32 k = 0; k < 4; ++k) {
                    auto bucket = repeated.find(line[k]);
                    if (bucket == repeated.end()) continue;
                    spans[k] = &bucket->second;
                    available |= U32{1} << k;
                }
                for (U32 subset = available; subset; subset = (subset - 1) & available) {
                    I32 d = std::popcount(subset);
                    if (d < 2) continue;
                    MatrixBasis span = zero;
                    for (U32 bits = subset; bits; bits &= bits - 1)
                        merge(span, *spans[std::countr_zero(bits)]);
                    if (span.rank() < 3 + d) continue;
                    if (has_rank_one_basis(scan.field, terms, with_field, p, q)) return false;
                    break;
                }
            }
        return true;
    }
};

void check_chart(const Field& field, const DiagonalMaps& maps, U16 x, const Triple& image) {
    const auto gate = field.basis_gate(x);
    if (std::none_of(gate.begin(), gate.end(), [](bool keep) { return keep; })) return;
    PencilScan scan(field, maps, x, image, gate);
    scan.run();
    for (const auto& [support, words] : scan.hits) {
        if (words.directions < 3) continue;
        std::array<I32, 234> last, count{};
        last.fill(-1);
        for (const Occurrence& occurrence : words.entries)
            for (U16 frame : maps.frames_for_map[occurrence.map])
                if (last[frame] != occurrence.y) {
                    last[frame] = occurrence.y;
                    ++count[frame];
                }

        for (I32 frame = 0; frame < I32(maps.frames.size()); ++frame) {
            if (count[frame] < 3) continue;
            Pencil pencil(scan, support, maps.frames[frame]);
            if (pencil.terms.rank() != 10 || pencil.with_field.rank() != 15) continue;
            for (const Occurrence& occurrence : words.entries) {
                const auto& eigenbases = maps.frames_for_map[occurrence.map];
                if (std::binary_search(eigenbases.begin(), eigenbases.end(), frame))
                    pencil.collect(occurrence);
            }
            require(pencil.excludes_completion());
        }
    }
}

template<class Function>
void check_parallel(std::size_t size, U32 workers, Function check) {
    std::atomic<std::size_t> next{0};
    std::atomic<bool> ok{true};
    const auto run = [&] {
        try {
            while (ok.load(std::memory_order_relaxed)) {
                std::size_t i = next.fetch_add(1, std::memory_order_relaxed);
                if (i >= size) return;
                check(i);
            }
        } catch (...) {
            ok.store(false, std::memory_order_relaxed);
        }
    };
    {
        std::vector<std::jthread> threads;
        for (std::size_t i = 1; i < std::min<std::size_t>(workers, size); ++i)
            threads.emplace_back(run);
        run();
    }
    require(ok);
}

void check_pencils(const Field& field, U32 workers) {
    const DiagonalMaps maps;
    const auto x = field.generators();
    const auto u = field.image_spaces();
    check_parallel(x.size() * u.size(), workers, [&](std::size_t i) {
        check_chart(field, maps, x[i / u.size()], u[i % u.size()]);
    });
}

I32 main(I32 argc, char** argv) {
    try {
        require(argc <= 2);
        U32 workers = 1;
        if (argc == 2) {
            std::string_view text(argv[1]);
            auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), workers);
            require(error == std::errc{} && end == text.data() + text.size() && workers > 0);
        }
        const Field field = check_field();

        // Find a support-ten pencil through a weight-seven slice.
        exclude_distance_eight();
        check_support_ten();

        // Enumerate the pencil corrections and exclude extensions to length 17.
        check_pencils(field, workers);
        std::cout << "PASS\n";
        return 0;
    } catch (...) {
        std::cout << "FAIL\n";
        return 1;
    }
}
