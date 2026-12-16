// Exhaustive checks for the lower bound of 15 for multiplication in GF(3^6).
// C++20 program by Kirill Khoruzhii, Jakob Moosbauer, and Isaac Wood, Dec 9 2026, v1.
//
// Build: g++ -std=c++20 -O3 -pthread gf729-lb15.cpp -o gf729-lb15
// Usage: ./gf729-lb15 [threads]
// Uses one thread by default and prints PASS or FAIL. See gf3-lb.md for the proof.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <charconv>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <set>
#include <span>
#include <stdexcept>
#include <string_view>
#include <system_error>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

using I32 = std::int32_t;
using U8 = std::uint8_t;
using U16 = std::uint16_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;

void require(bool condition) {
    if (!condition) throw std::runtime_error("finite check failed");
}

namespace support_eight {

// Exclude a length-14 formula with a pencil on eight coordinates.

constexpr I32 degree = 6, order = 729;
using Plane = std::array<U16, 9>;
using BasisChoices = std::array<std::bitset<130>, 6>;

struct Field {
    std::array<std::array<U16, order>, order> add{}, mul{};
    std::array<U16, order> inv{};

    Field() {
        std::array<std::array<I32, degree>, order> digits{};
        for (I32 x = 0; x < order; ++x) {
            I32 r = x;
            for (I32& v : digits[x]) {
                v = r % 3;
                r /= 3;
            }
        }
        for (I32 x = 0; x < order; ++x)
            for (I32 y = 0; y < order; ++y) {
                std::array<I32, 11> coefficients{};
                I32 place = 1;
                for (I32 i = 0; i < degree; ++i) {
                    add[x][y] += place * ((digits[x][i] + digits[y][i]) % 3);
                    for (I32 j = 0; j < degree; ++j)
                        coefficients[i + j] += digits[x][i] * digits[y][j];
                    place *= 3;
                }
                // t^6 = 2t^5 + 2t^4 + 2.
                for (I32 d = 10; d >= degree; --d)
                    for (I32 i : {0, 4, 5})
                        coefficients[d - degree + i] += 2 * (coefficients[d] % 3);
                place = 1;
                for (I32 i = 0; i < degree; ++i) {
                    mul[x][y] += place * (coefficients[i] % 3);
                    place *= 3;
                }
                if (mul[x][y] == 1) inv[x] = y;
            }
    }

    Plane span(U16 a, U16 b) const {
        Plane words{};
        for (I32 i = 0; i < 3; ++i)
            for (I32 j = 0; j < 3; ++j)
                words[3 * i + j] = add[mul[i][a]][mul[j][b]];
        std::sort(words.begin(), words.end());
        return words;
    }
};

struct Quotient {
    std::array<U16, order> direction{};
    std::vector<U16> representatives;

    Quotient(const Field& f, const Plane& plane) {
        std::array<U16, order> coset{};
        for (I32 x = 0; x < order; ++x) {
            coset[x] = x;
            for (auto u : plane)
                coset[x] = std::min(coset[x], f.add[x][u]);
        }
        for (I32 x = 0; x < order; ++x) {
            direction[x] = std::min(coset[x], coset[f.mul[2][x]]);
            if (x != 0 && x == direction[x]) representatives.push_back(x);
        }
    }
};

using Pair = std::array<I32, 2>;
constexpr std::array<Pair, 6> pairs{{{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}};

struct SmallSpan {
    std::array<U16, 9> members{0};
    I32 size = 1;
    bool insert(const Field& f, U16 v) {
        for (I32 i = 0; i < size; ++i)
            if (members[i] == v) return true;
        if (size == 9) return false;
        for (I32 i = 0; i < size; ++i) {
            members[size + i] = f.add[members[i]][v];
            members[2 * size + i] = f.add[members[i]][f.mul[2][v]];
        }
        size *= 3;
        return true;
    }
};
using Columns = std::array<U16, 6>;

struct Correction {
    U16 y;
    Columns columns;
};
using ShortWords = std::array<std::vector<Correction>, 6>;

void test_direction(const Field& f, U16 y, const std::array<std::array<U16, 4>, 3>& rays,
                    const std::array<U16, 4>& domain, const std::array<I32, 3>& basis,
                    ShortWords& short_words) {
    std::array<std::array<std::array<U16, 3>, 2>, 3> block{};
    // Each map is represented by its values at the first two projective
    // representatives of U, even when its eigenbasis uses different lines.
    for (I32 l = 0; l < 3; ++l) {
        auto [a, b] = pairs[basis[l]];
        for (I32 i = 0; i < 2; ++i)
            for (I32 j = 0; j < 3; ++j) {
                I32 k = i == 0 ? a : b;
                block[l][i][j] = f.mul[f.add[y][(3 - j) % 3]][rays[l][k]];
            }
    }
    std::array<std::array<Pair, 2>, 6> coordinates{};
    for (I32 k = 0; k < 6; ++k) {
        auto [a, b] = pairs[k];
        for (I32 i = 0; i < 2; ++i)
            for (I32 j = 0; j < 3; ++j)
                for (I32 h = 0; h < 3; ++h)
                    if (f.add[f.mul[j][domain[a]]][f.mul[h][domain[b]]] == domain[i])
                        coordinates[k][i] = {j, h};
    }
    auto convert = [&](I32 k, U16 a, U16 b) {
        std::array<U16, 2> result{};
        for (I32 i = 0; i < 2; ++i) {
            auto [j, h] = coordinates[k][i];
            result[i] = f.add[f.mul[j][a]][f.mul[h][b]];
        }
        return result;
    };
    using BlockTables = std::array<std::array<U16, 2>, 9>;
    std::array<BlockTables, 3> maps{};
    std::array<BlockTables, 6> projections{};
    for (I32 j = 0; j < 3; ++j)
        for (I32 h = 0; h < 3; ++h) {
            for (I32 l = 0; l < 3; ++l)
                maps[l][3 * j + h] = convert(basis[l], block[l][0][j], block[l][1][h]);
            for (I32 k = 0; k < 6; ++k) {
                auto [a, b] = pairs[k];
                projections[k][3 * j + h] = convert(k, f.mul[j][domain[a]], f.mul[h][domain[b]]);
            }
        }
    auto sub = [&](U16 a, U16 b) { return f.add[a][f.mul[2][b]]; };
    for (I32 i = 0; i < 9; ++i)
        for (I32 j = 0; j < 9; ++j) {
            SmallSpan initial;
            initial.insert(f, sub(maps[1][j][0], maps[0][i][0]));
            initial.insert(f, sub(maps[1][j][1], maps[0][i][1]));
            for (I32 h = 0; h < 9; ++h) {
                SmallSpan difference = initial;
                if (!difference.insert(f, sub(maps[2][h][0], maps[0][i][0])) ||
                    !difference.insert(f, sub(maps[2][h][1], maps[0][i][1])))
                    continue;
                for (I32 k = 0; k < 6; ++k)
                    for (const auto& e : projections[k]) {
                        SmallSpan image = difference;
                        if (!image.insert(f, sub(maps[0][i][0], e[0])) ||
                            !image.insert(f, sub(maps[0][i][1], e[1])))
                            continue;
                        short_words[k].push_back(
                            {y,
                             {sub(maps[0][i][0], e[0]), sub(maps[0][i][1], e[1]),
                              sub(maps[1][j][0], e[0]), sub(maps[1][j][1], e[1]),
                              sub(maps[2][h][0], e[0]), sub(maps[2][h][1], e[1])}});
                    }
            }
        }
}

struct Mat {
    U64 one = 0, two = 0;
    bool operator==(const Mat&) const = default;
    explicit operator bool() const { return (one | two) != 0; }
    I32 pivot() const { return std::countr_zero(one | two); }
    Mat neg() const { return {two, one}; }
    Mat canonical() const { return *this && ((two >> pivot()) & 1) ? neg() : *this; }
    Mat operator+(Mat b) const {
        const auto az = ~(one | two), bz = ~(b.one | b.two);
        return {(one & bz) | (az & b.one) | (two & b.two),
                (two & bz) | (az & b.two) | (one & b.one)};
    }
    Mat operator-(Mat b) const { return *this + b.neg(); }
};
struct MatHash {
    std::size_t operator()(Mat m) const {
        U64 z = m.one ^ std::rotl(m.two, 31);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
};
struct MatrixCodec {
    std::array<Mat, order> col{};
    MatrixCodec() {
        for (I32 x = 0; x < order; ++x)
            for (I32 j = 0, v = x; j < 6; ++j, v /= 3) {
                if (v % 3 == 1) col[x].one |= 1u << j;
                if (v % 3 == 2) col[x].two |= 1u << j;
            }
    }
    Mat operator()(const Columns& a) const {
        Mat m;
        for (I32 j = 0; j < 6; ++j) {
            m.one |= col[a[j]].one << (6 * j);
            m.two |= col[a[j]].two << (6 * j);
        }
        return m;
    }
};
struct MatSpan {
    std::array<Mat, 36> basis{};
    U64 pivots = 0;
    I32 dimension() const { return std::popcount(pivots); }
    Mat reduce(Mat m) const {
        auto check = pivots;
        while (check) {
            I32 p = std::countr_zero(check);
            check &= check - 1;
            if ((m.one >> p) & 1)
                m = m - basis[p];
            else if ((m.two >> p) & 1)
                m = m + basis[p];
        }
        return m;
    }
    bool insert(Mat m) {
        m = reduce(m);
        if (!m) return false;
        I32 p = m.pivot();
        basis[p] = m.canonical();
        pivots |= 1ull << p;
        return true;
    }
};

SmallSpan image_span(const Field& f, const Columns& columns) {
    SmallSpan s;
    for (U16 v : columns)
        if (!s.insert(f, v)) throw std::runtime_error("inconsistent matrix space");
    return s;
}

std::vector<std::pair<U16, U16>> split(const Field& f, const Columns& columns) {
    const auto image = image_span(f, columns);
    std::vector<std::pair<U16, U16>> result;
    for (I32 i = 1; i < image.size; ++i) {
        auto a = image.members[i];
        if (a > f.mul[2][a]) continue;
        for (I32 j = i + 1; j < image.size; ++j) {
            auto b = image.members[j];
            if (b > f.mul[2][b] || b == a || b == f.mul[2][a]) continue;
            result.emplace_back(a, b);
        }
    }
    return result;
}

Columns project_onto(const Field& f, const Columns& columns, U16 a, U16 b) {
    Columns result{};
    for (I32 i = 0; i < 3; ++i)
        for (I32 j = 0; j < 3; ++j) {
            auto v = f.add[f.mul[i][a]][f.mul[j][b]];
            for (I32 k = 0; k < 6; ++k)
                if (columns[k] == v) result[k] = f.mul[i][a];
        }
    return result;
}

struct PencilSpaces {
    Columns domain;
    MatSpan s, q;
    PencilSpaces(const Field& f, const MatrixCodec& codec, U16 x, const std::array<U16, 4>& u,
                 const std::array<I32, 3>& basis, I32 k) {
        for (I32 l = 0; l < 3; ++l) {
            auto [i, j] = pairs[basis[l]];
            auto scale = f.inv[f.add[x][(3 - l) % 3]];
            for (I32 d = 0; d < 2; ++d)
                domain[2 * l + d] = f.mul[scale][u[d]];
            Columns block{};
            block[2 * l] = u[0];
            block[2 * l + 1] = u[1];
            auto first = project_onto(f, block, u[i], u[j]);
            auto second = project_onto(f, block, u[j], u[i]);
            for (auto& v : first)
                v = f.mul[scale][v];
            for (auto& v : second)
                v = f.mul[scale][v];
            s.insert(codec(first));
            s.insert(codec(second));
        }
        auto [i, j] = pairs[k];
        const Columns a{u[0], u[1], u[0], u[1], u[0], u[1]};
        s.insert(codec(project_onto(f, a, u[i], u[j])));
        s.insert(codec(project_onto(f, a, u[j], u[i])));
        q = s;
        for (I32 y = 1; y < order; y *= 3) {
            Columns m{};
            for (I32 d = 0; d < 6; ++d)
                m[d] = f.mul[y][domain[d]];
            q.insert(codec(m));
        }
        if (s.dimension() != 8 || q.dimension() != 12)
            throw std::runtime_error("inconsistent matrix space");
    }
};

I32 rank_one_span(const Field& f, const MatrixCodec& codec, const MatSpan& w) {
    MatSpan result;
    for (I32 c = 1; c < order; ++c) {
        if (c > f.mul[2][c]) continue;
        MatSpan eliminated;
        std::array<Mat, 36> lift{};
        for (I32 i = 0; i < 6; ++i) {
            Columns col{};
            col[i] = c;
            Mat orig = codec(col), m = w.reduce(orig);
            auto check = eliminated.pivots;
            while (check) {
                I32 p = std::countr_zero(check);
                check &= check - 1;
                if ((m.one >> p) & 1) {
                    m = m - eliminated.basis[p];
                    orig = orig - lift[p];
                } else if ((m.two >> p) & 1) {
                    m = m + eliminated.basis[p];
                    orig = orig + lift[p];
                }
            }
            if (!m) {
                result.insert(orig);
                if (result.dimension() == w.dimension()) return result.dimension();
            } else {
                I32 p = m.pivot();
                lift[p] = (m == m.canonical()) ? orig : orig.neg();
                eliminated.insert(m);
            }
        }
    }
    return result.dimension();
}

void completion(const Field& f, const MatrixCodec& codec, U16 x, const std::array<U16, 4>& u,
                const std::array<I32, 3>& basis, I32 k,
                const std::vector<Correction>& corrections) {
    PencilSpaces pencil(f, codec, x, u, basis, k);
    const auto& with_field = pencil.q;
    const auto& terms = pencil.s;
    std::unordered_map<Mat, std::vector<Mat>, MatHash> split_groups;
    MatSpan zero_span = terms;
    for (const auto& correction : corrections) {
        auto m = codec(correction.columns);
        if (with_field.reduce(m) || !terms.reduce(m))
            throw std::runtime_error("inconsistent matrix space");
        if (image_span(f, correction.columns).size == 3) {
            zero_span.insert(m);
            continue;
        }
        for (const auto& [a, b] : split(f, correction.columns)) {
            auto first = codec(project_onto(f, correction.columns, a, b)), second = m - first;
            if (auto direction = with_field.reduce(first).canonical()) {
                auto& group = split_groups[direction];
                group.push_back(first);
                group.push_back(second);
            } else {
                zero_span.insert(first);
                zero_span.insert(second);
            }
        }
    }
    // With no repeated direction, at least two extra terms must lie in Q.
    require(zero_span.dimension() < 10);
    std::vector<Mat> directions;
    for (const auto& [direction, group] : split_groups) {
        directions.push_back(direction);
        auto available = zero_span;
        for (auto m : group)
            available.insert(m);
        // With one repeated direction, at least three extra terms are covered.
        require(available.dimension() < 11);
    }
    for (I32 i = 0; i < I32(directions.size()); ++i)
        for (I32 j = i + 1; j < I32(directions.size()); ++j) {
            auto candidate = with_field;
            candidate.insert(directions[i]);
            candidate.insert(directions[j]);
            if (candidate.dimension() != 14) throw std::runtime_error("inconsistent matrix space");
            auto available = zero_span;
            for (auto a :
                 {directions[i], directions[j], (directions[i] + directions[j]).canonical(),
                  (directions[i] - directions[j]).canonical()}) {
                if (auto it = split_groups.find(a); it != split_groups.end())
                    for (auto m : it->second)
                        available.insert(m);
            }
            if (available.dimension() < 12) continue;
            require(rank_one_span(f, codec, candidate) < 14);
        }
}

void exclude() {
    static const MatrixCodec codec;
    static const Field f;
    for (I32 x = 1; x < order; ++x)
        require(f.inv[x] != 0);

    std::set<Plane> planes;
    for (I32 a = 3; a < order; ++a) {
        const Plane u = f.span(1, a);
        Plane canonical = u;
        for (auto d : u)
            if (d) {
                Plane rescaled = u;
                for (auto& v : rescaled)
                    v = f.mul[v][f.inv[d]];
                std::sort(rescaled.begin(), rescaled.end());
                canonical = std::min(canonical, rescaled);
            }
        planes.insert(canonical);
    }
    std::vector<U16> x_reps;
    for (I32 x = 3; x < order; ++x) {
        U16 z = x, canonical = x;
        for (I32 s = 0; s < degree; ++s) {
            for (auto a : {z, f.mul[2][z]})
                for (I32 b = 0; b < 3; ++b)
                    canonical = std::min(canonical, f.add[a][b]);
            z = f.mul[z][f.mul[z][z]];
        }
        if (x == canonical) x_reps.push_back(x);
    }

    require(planes.size() == 31 && x_reps.size() == 25);
    for (const Plane& u : planes) {
        const Quotient quotient(f, u);
        std::set<std::array<U16, 4>> lines;
        for (auto a : quotient.representatives)
            for (auto b : quotient.representatives)
                if (a < b) {
                    std::array<U16, 4> line{a, b, quotient.direction[f.add[a][b]],
                                               quotient.direction[f.add[a][f.mul[2][b]]]};
                    std::sort(line.begin(), line.end());
                    lines.insert(line);
                }
        require(lines.size() == 130);
        std::array<std::bitset<130>, order> containing{};
        containing[0].set();
        I32 i = 0;
        for (const auto& line : lines) {
            for (auto v : line)
                containing[v].set(i);
            ++i;
        }
        for (auto x : x_reps) {
            std::array<Plane, 3> w{};
            std::array<std::array<U16, 4>, 3> rays{};
            for (I32 lambda = 0; lambda < 3; ++lambda) {
                U16 scale = f.inv[f.add[x][(3 - lambda) % 3]];
                I32 j = 0;
                for (I32 k = 0; k < 9; ++k) {
                    const U16 v = u[k];
                    w[lambda][k] = f.mul[scale][v];
                    if (v && v < f.mul[2][v]) rays[lambda][j++] = w[lambda][k];
                }
            }
            std::bitset<order> sums;
            for (auto a : w[0])
                for (auto b : w[1])
                    for (auto c : w[2])
                        sums.set(f.add[f.add[a][b]][c]);
            if (sums.count() != order) continue;
            std::array<std::vector<U16>, 216> passed{};
            for (auto y : Quotient(f, f.span(1, x)).representatives) {
                std::array<BasisChoices, 3> choices{};
                for (I32 lambda = 0; lambda < 3; ++lambda) {
                    std::array<std::bitset<130>, 4> allowed{};
                    for (I32 g = 0; g < 4; ++g)
                        for (I32 mu = 0; mu < 3; ++mu)
                            allowed[g] |=
                                containing[quotient.direction[f.mul[f.add[y][(3 - mu) % 3]]
                                                                   [rays[lambda][g]]]];
                    I32 pair = 0;
                    for (I32 a = 0; a < 4; ++a)
                        for (I32 b = a + 1; b < 4; ++b)
                            choices[lambda][pair++] = allowed[a] & allowed[b];
                }
                I32 pencil = 0;
                for (auto a : choices[0])
                    for (auto b : choices[1])
                        for (auto c : choices[2]) {
                            if ((a & b & c).any()) passed[pencil].push_back(y);
                            ++pencil;
                        }
            }
            std::array<U16, 4> domain{};
            I32 d = 0;
            for (U16 v : u)
                if (v && v < f.mul[2][v]) domain[d++] = v;
            for (I32 p = 0; p < 216; ++p) {
                if (passed[p].size() < 2) continue;
                std::array<I32, 3> basis{p / 36, (p / 6) % 6, p % 6};
                ShortWords words;
                for (auto y : passed[p])
                    test_direction(f, y, rays, domain, basis, words);
                for (I32 k = 0; k < 6; ++k) {
                    I32 count = 0, y = -1;
                    for (const auto& correction : words[k])
                        if (correction.y != y) {
                            ++count;
                            y = correction.y;
                        }
                    if (count >= 2) {
                        completion(f, codec, x, domain, basis, k, words[k]);
                    }
                }
            }
        }
    }
}

} // namespace support_eight

namespace two_minimum_words {

// Certify a support-nine pencil with two weight-six words in any ternary
// [14,6,6] code without a two-space supported on eight coordinates.

constexpr I32 size = 243;
constexpr I32 point_count = 121;
constexpr std::array<I32, 9> power{1, 3, 9, 27, 81, 243, 729, 2187, 6561};

struct Arithmetic {
    std::array<std::array<U8, size>, size> sum{}, dot{};
    std::array<I32, size> neg{}, proj{};
    std::vector<I32> points;
    Arithmetic() {
        for (I32 a = 0; a < size; ++a) {
            for (I32 b = 0; b < size; ++b) {
                I32 s = 0, d = 0;
                for (I32 i = 0, x = a, y = b; i < 5; ++i, x /= 3, y /= 3) {
                    s += power[i] * ((x % 3 + y % 3) % 3);
                    d += (x % 3) * (y % 3);
                }
                sum[a][b] = s;
                dot[a][b] = d % 3;
            }
            neg[a] = sum[a][a];
            proj[a] = std::min(a, neg[a]);
            if (a && proj[a] == a) points.push_back(a);
        }
        require(points.size() == point_count);
    }
    I32 apply3(const std::array<I32, 3>& col, I32 v) const {
        I32 result = 0;
        for (I32 i = 0; i < 3; ++i, v /= 3) {
            if (v % 3 == 1) result = sum[result][col[i]];
            if (v % 3 == 2) result = sum[result][neg[col[i]]];
        }
        return result;
    }
};

std::vector<std::array<I32, 8>> parity_reps(const Arithmetic& f) {
    std::array<I32, 13> points{};
    std::array<I32, 27> index{};
    for (I32 i = 0, n = 0; i < 27; ++i)
        if (i && f.proj[i] == i) {
            index[i] = index[f.neg[i]] = n;
            points[n++] = i;
        }
    std::vector<std::array<I32, 13>> permutations;
    for (I32 a = 1; a < 27; ++a)
        for (I32 b = 1; b < 27; ++b)
            for (I32 c = 1; c < 27; ++c) {
                std::array<I32, 13> target{};
                I32 j = 0;
                for (I32 v : points) {
                    const I32 w = f.apply3({a, b, c}, v);
                    if (!w) break;
                    target[j++] = index[w];
                }
                if (j == 13) permutations.push_back(target);
            }
    require(permutations.size() == 11232);
    std::array<bool, 8192> covered{};
    std::vector<std::array<I32, 8>> checks;
    for (U32 mask = 0; mask < 8192; ++mask) {
        if (std::popcount(mask) != 8 || covered[mask]) continue;
        for (const auto& map : permutations) {
            U32 dest = 0;
            for (I32 j = 0; j < 13; ++j)
                if (mask >> j & 1) dest |= 1u << map[j];
            covered[dest] = true;
        }
        std::array<I32, 8> check{};
        I32 i = 0;
        for (I32 j = 0; j < 13; ++j)
            if (mask >> j & 1) check[i++] = points[j];
        checks.push_back(check);
    }
    return checks;
}

std::array<U8, size> residual_zero_masks(const Arithmetic& f, std::array<I32, 8> check) {
    // Put the first independent triple of check columns in positions 0,1,2.
    bool reordered = false;
    for (I32 a = 0; a < 8 && !reordered; ++a)
        for (I32 b = a + 1; b < 8 && !reordered; ++b)
            for (I32 c = b + 1; c < 8 && !reordered; ++c) {
                const std::array<I32, 3> pivot{check[a], check[b], check[c]};
                bool independent = true;
                for (I32 v = 1; v < 27; ++v)
                    if (!f.apply3(pivot, v)) independent = false;
                if (!independent) continue;
                auto old = check;
                std::copy(pivot.begin(), pivot.end(), check.begin());
                I32 j = 3;
                for (I32 i = 0; i < 8; ++i)
                    if (i != a && i != b && i != c) check[j++] = old[i];
                reordered = true;
            }
    require(reordered);
    std::array<I32, 27> inverse{};
    for (I32 i = 0; i < 27; ++i)
        inverse[f.apply3({check[0], check[1], check[2]}, i)] = i;
    std::array<U8, size> result{};
    for (I32 x = 0; x < size; ++x) {
        I32 syndrome = 0, mask = 0;
        for (I32 j = 3, v = x; j < 8; ++j, v /= 3) {
            if (v % 3 == 0) mask |= 1 << j;
            if (v % 3 == 1) syndrome = f.sum[syndrome][check[j]];
            if (v % 3 == 2) syndrome = f.sum[syndrome][f.neg[check[j]]];
        }
        for (I32 j = 0, v = inverse[f.neg[syndrome]]; j < 3; ++j, v /= 3)
            if (v % 3 == 0) mask |= 1 << j;
        result[x] = mask;
        require(!x || std::popcount(U32(mask)) <= 5);
    }
    return result;
}

struct Test {
    std::array<U8, size> values{};
    U8 limit = 0;
};

using Bits = std::array<U64, 4>;

struct Extension {
    const Arithmetic& arithmetic;
    std::array<U8, size> outer;
    std::vector<Test> tests;
    std::array<Bits, size> compatible{};
    std::vector<std::array<U8, 9>> counts;
    std::array<I32, 6> chosen{};
    bool repeated_points = false;

    Extension(const Arithmetic& f, std::array<U8, size> outer) : arithmetic(f), outer(outer) {
        std::vector<Test> pair_tests;
        for (I32 a : f.points) {
            I32 residual_weight = 8 - std::popcount(U32(outer[a]));
            if (residual_weight >= 6) continue;
            tests.push_back({f.dot[a], U8(residual_weight == 3 ? 2 : residual_weight)});
        }
        for (I32 a : f.points)
            for (I32 b : f.points)
                if (b > a) {
                    I32 c = f.proj[f.sum[a][b]], d = f.proj[f.sum[a][f.neg[b]]];
                    // Enumerate each two-space once, using its two smallest points.
                    if (c < b || d < b) continue;
                    const I32 lim = 5 - std::popcount(U32(outer[a] & outer[b]));
                    require(lim >= 1 && lim <= 5);
                    Test t;
                    t.limit = lim;
                    for (I32 p = 0; p < size; ++p)
                        t.values[p] = f.dot[a][p] + 3 * f.dot[b][p];
                    (lim == 1 ? pair_tests : tests).push_back(t);
                }
        repeated_points = pair_tests.empty();
        for (I32 a = 0; a < size; ++a)
            for (I32 b = a; b < size; ++b) {
                bool valid = true;
                for (const auto& t : pair_tests)
                    if (t.values[a] == t.values[b]) {
                        valid = false;
                        break;
                    }
                if (valid) {
                    compatible[a][b / 64] |= 1ull << (b % 64);
                }
            }
        std::stable_sort(tests.begin(), tests.end(),
                         [](auto& a, auto& b) { return a.limit < b.limit; });
        counts.resize(tests.size());
        for (std::size_t t = 0; t < tests.size(); ++t)
            ++counts[t][0];
    }

    bool has_pair() const {
        std::vector<U32> supports{63};
        for (I32 x : arithmetic.points) {
            U32 outside = 255 ^ outer[x];
            const I32 h = std::popcount(outside);
            if (h > 6) continue;
            std::array<U32, 3> zeros{};
            for (I32 i = 0; i < 6; ++i)
                zeros[arithmetic.dot[x][chosen[i]]] |= 1u << i;
            for (auto z : zeros)
                if (std::popcount(z) == h) supports.push_back((outside << 6) | (63 ^ z));
        }
        for (U32 i = 0; i < supports.size(); ++i)
            for (U32 j = 0; j < i; ++j)
                if (std::popcount(supports[i] | supports[j]) == 9) return true;
        return false;
    }

    void search(I32 depth, Bits candidates) {
        if (depth == 6) {
            require(has_pair());
            return;
        }
        for (I32 b = 0; b < 4; ++b)
            while (candidates[b]) {
                const I32 i = std::countr_zero(candidates[b]);
                candidates[b] &= candidates[b] - 1;
                const I32 p = 64 * b + i;
                std::size_t t = 0;
                for (; t < tests.size() && tests[t].limit <= depth; ++t) {
                    if (counts[t][tests[t].values[p]] == tests[t].limit) break;
                }
                if (t < tests.size() && tests[t].limit <= depth) continue;
                Bits next{};
                I32 remaining = 0;
                for (I32 k = b; k < 4; ++k) {
                    next[k] = candidates[k] & compatible[p][k];
                    remaining += std::popcount(next[k]);
                }
                if (repeated_points)
                    next[b] |= 1ull << i;
                else if (remaining < 5 - depth)
                    continue;
                for (std::size_t k = 0; k < tests.size(); ++k)
                    ++counts[k][tests[k].values[p]];
                chosen[depth] = p;
                search(depth + 1, next);
                for (std::size_t k = 0; k < tests.size(); ++k)
                    --counts[k][tests[k].values[p]];
            }
    }
};

void check() {
    const Arithmetic f;
    const auto checks = parity_reps(f);
    require(checks.size() == 3);
    for (U32 i = 0; i < checks.size(); ++i) {
        const auto masks = residual_zero_masks(f, checks[i]);
        Extension e(f, masks);
        e.search(1, e.compatible[0]);
    }
}

} // namespace two_minimum_words

namespace support_nine {

// Length-14 exclusion, support-nine pencil and three independent output lines.
// The rank-two image search is adapted from the degree-seven LB18 checker.

namespace {
// Six trits stored in two seven-bit lanes.
constexpr U16 mask = 127; // Seven-bit lanes, with only six field coordinates used.
constexpr I32 num_proj = 364;

U16 neg(U16 x) { return ((x & mask) << 7) | (x >> 7); }
U16 add(U16 x, U16 y) {
    U16 a = x & mask, b = x >> 7, c = y & mask, d = y >> 7;
    return ((a & ~(c | d)) | (c & ~(a | b)) | (b & d)) |
           (((b & ~(c | d)) | (d & ~(a | b)) | (a & c)) << 7);
}
U16 sub(U16 x, U16 y) { return add(x, neg(y)); }
U16 proj(U16 x) {
    if (!x) return 0;
    return ((x >> 7) & std::bit_floor(static_cast<U32>((x | (x >> 7)) & mask))) ? neg(x) : x;
}

struct Basis {
    std::array<U16, 7> row{};
    I32 rank = 0;
    void insert(U16 v) {
        while (v) {
            U32 i = std::bit_width(static_cast<U32>((v | (v >> 7)) & mask)) - 1;
            v = proj(v);
            if (!row[i]) {
                row[i] = v;
                ++rank;
                return;
            }
            v = sub(v, row[i]);
        }
    }
};

std::array<U16, 728> power;
std::array<I32, 16384> power_index;
std::array<I32, 16384> proj_index;
std::array<U16, num_proj> point;
std::array<U16, 729> from_ternary;
std::array<I32, 16384> to_ternary;
std::array<std::array<std::array<I32, 2>, num_proj>, num_proj> line_end;
std::array<std::array<U16, num_proj>, num_proj> line_id;
constexpr I32 num_lines = 11011;
constexpr U64 block_mask = (1 << 13) - 1;

U16 times_t(U16 x) {
    constexpr U16 factor = (1 | (1 << 4) | (1 << 5)) << 7;
    U16 shifted = ((x & 31) << 1) | (((x >> 7) & 31) << 8);
    if (x & 32) shifted = add(shifted, factor);
    if (x & (32 << 7)) shifted = sub(shifted, factor);
    return shifted;
}
U16 mul(U16 x, U16 y) {
    if (!x || !y) return 0;
    I32 i = power_index[x] + power_index[y];
    return power[i >= 728 ? i - 728 : i];
}
U16 inv(U16 x) {
    I32 i = power_index[x];
    return power[i ? 728 - i : 0];
}
U16 cube(U16 x) { return mul(mul(x, x), x); }

void init_field() {
    U16 x = 1;
    for (I32 i = 0; i < 728; ++i) {
        power[i] = x;
        power_index[x] = i;
        x = add(times_t(x), x); // t+1 generates K^*.
        require(x != 0 && (x == 1) == (i == 727));
    }
    I32 p = 0;
    for (I32 i = 0; i < 729; ++i) {
        I32 n = i;
        U16 x = 0;
        for (I32 j = 0; j < 6; ++j, n /= 3) {
            if (n % 3 == 1) x |= 1 << j;
            if (n % 3 == 2) x |= 1 << (j + 7);
        }
        from_ternary[i] = x;
        to_ternary[x] = i;
        if (x && x == proj(x)) {
            proj_index[x] = proj_index[neg(x)] = p;
            point[p++] = x;
        }
    }
    require(p == num_proj);
    for (I32 i = 0; i < num_proj; ++i)
        for (I32 j = 0; j < num_proj; ++j) {
            line_end[i][j] = {proj_index[add(point[i], point[j])],
                              proj_index[sub(point[i], point[j])]};
        }
    I32 next_line = 0;
    for (I32 p = 0; p < num_proj; ++p)
        for (I32 q = p + 1; q < num_proj; ++q) {
            const auto [r, s] = line_end[p][q];
            if (r < q || s < q) continue;
            ++next_line;
            std::array<I32, 4> labels{p, q, r, s};
            for (I32 a : labels)
                for (I32 b : labels)
                    if (a != b) line_id[a][b] = next_line;
        }
    require(next_line == num_lines);
}
std::vector<U16> extend_projective(std::span<const U16> previous, U16 v) {
    std::vector<U16> extended(previous.begin(), previous.end());
    extended.push_back(proj(v));
    for (U16 p : previous) {
        extended.push_back(proj(add(v, p)));
        extended.push_back(proj(sub(v, p)));
    }
    return extended;
}

std::vector<std::array<U16, 3>> spaces_through_one() {
    std::vector<std::array<U16, 3>> bases;
    // RREF on the five coordinates above the constant term; pivot positions p<q.
    for (I32 p = 1; p < 6; ++p)
        for (I32 q = p + 1; q < 6; ++q)
            for (U16 u : point) {
                if (((u | (u >> 7)) & 1) ||
                    std::bit_width(static_cast<U32>((u | (u >> 7)) & mask)) != p + 1)
                    continue;
                for (U16 v : point) {
                    if (((v | (v >> 7)) & ((1 << p) | 1)) ||
                        std::bit_width(static_cast<U32>((v | (v >> 7)) & mask)) != q + 1)
                        continue;
                    bases.push_back({1, u, v});
                }
            }
    return bases;
}
std::vector<std::array<U16, 3>> scalar_reps(std::vector<std::array<U16, 3>> all) {
    std::vector<std::array<U16, 3>> result;
    for (auto b : all) {
        auto u = extend_projective(std::span(b).first(1), b[1]);
        auto pts = extend_projective(u, b[2]);
        std::sort(pts.begin(), pts.end());
        bool smallest = true;
        for (U16 a : pts) {
            U16 uinv = inv(a);
            auto copy = pts;
            for (U16& v : copy)
                v = proj(mul(v, uinv));
            std::sort(copy.begin(), copy.end());
            if (copy < pts) {
                smallest = false;
                break;
            }
        }
        if (smallest) result.push_back(b);
    }
    return result;
}

std::array<U16, 13> coordinate_points() {
    std::array<U16, 13> p{};
    I32 j = 0;
    for (I32 i = 1; i < 27; ++i)
        if (from_ternary[i] == proj(from_ternary[i])) p[j++] = from_ternary[i];
    require(j == 13);
    return p;
}
const auto apply = [](std::array<U16, 3> m, U16 v) {
    U16 out = 0;
    for (I32 i = 0; i < 3; ++i) {
        if (v & (1 << i)) out = add(out, m[i]);
        if (v & (1 << (i + 7))) out = sub(out, m[i]);
    }
    return out;
};
std::vector<std::array<U16, 3>> diagonalizable() {
    auto coords = coordinate_points();
    std::vector<std::array<U16, 3>> mats;
    for (U16 p : coords)
        for (U16 q : coords)
            for (U16 r : coords) {
                Basis b;
                b.insert(p);
                b.insert(q);
                b.insert(r);
                if (b.rank != 3) continue;
                // Solve for eigenvectors first; then enumerate eigenvalues.
                std::array<U16, 3> in_basis{};
                for (I32 t = 0; t < 27; ++t) {
                    U16 img = apply({p, q, r}, from_ternary[t]);
                    if (std::popcount(img) == 1 && img < 8)
                        in_basis[std::countr_zero(img)] = from_ternary[t];
                }
                for (I32 d0 = 0; d0 < 3; ++d0)
                    for (I32 d1 = 0; d1 < 3; ++d1)
                        for (I32 d2 = 0; d2 < 3; ++d2) {
                            std::array<U16, 3> diag{d0 == 0   ? U16(0)
                                                    : d0 == 1 ? p
                                                              : neg(p),
                                                    d1 == 0   ? U16(0)
                                                    : d1 == 1 ? q
                                                              : neg(q),
                                                    d2 == 0   ? U16(0)
                                                    : d2 == 1 ? r
                                                              : neg(r)};
                            std::array<U16, 3> m{};
                            for (I32 k = 0; k < 3; ++k)
                                m[k] = apply(diag, in_basis[k]);
                            mats.push_back(m);
                        }
            }
    std::sort(mats.begin(), mats.end());
    mats.erase(std::unique(mats.begin(), mats.end()), mats.end());
    require(mats.size() == 2109);
    // A scalar E would repeat a column three times in a subcode on at most
    // eleven coordinates and force a pencil on at most eight coordinates.
    std::erase_if(mats, [](const auto& m) {
        return m == std::array<U16, 3>{} || m == std::array<U16, 3>{1, 2, 4} ||
               m == std::array<U16, 3>{neg(1), neg(2), neg(4)};
    });
    require(mats.size() == 2106);
    return mats;
}

// Screen a chart for possible short words in the projected evaluation code.
struct Search {
    std::array<U16, 13> u{};
    std::vector<std::array<U16, 13>> d;
    std::array<U8, num_proj> n{};
    std::array<U64, num_proj> bucket{};
    std::array<U16, 39> g_flat{};
    std::array<U8, 1 << 13> rank3{};
    std::array<I32, 117> used{};
    I32 num_used = 0;
    I32 current_y = 0, current_d = 0;
    U32 stamp = 0;
    std::array<U32, num_lines + 1> visited{};
    struct Choice {
        I32 y, d, p, q;
        auto operator<=>(const Choice&) const = default;
    };
    struct Counts {
        I32 last = -1, count = 0;
        std::vector<Choice> choices;
    };
    std::unordered_map<U64, Counts> compatible;
    void record(U64 all, I32 p, I32 q) {
        for (U64 bits = all; bits; bits = (bits - 1) & all) {
            if (std::popcount(bits) != 6) continue;
            if (std::popcount(bits & block_mask) != 3 &&
                std::popcount((bits >> 13) & block_mask) != 3 && std::popcount(bits >> 26) != 3)
                continue;
            Basis b;
            for (U64 m = bits; m; m &= m - 1)
                b.insert(g_flat[std::countr_zero(m)]);
            if (b.rank != 6) continue;
            auto& state = compatible[bits];
            if (state.last != current_y) {
                ++state.count;
                state.last = current_y;
            }
            auto entry = Choice{current_y, current_d, p, q};
            if (state.choices.empty() || state.choices.back() != entry)
                state.choices.push_back(entry);
        }
    }

    Search(U16 x, std::array<U16, 3> u_basis, const std::vector<std::array<U16, 3>>& diags) {
        auto coords = coordinate_points();
        for (I32 i = 0; i < 13; ++i)
            u[i] = apply(u_basis, coords[i]);
        U16 scalar[3] = {0, 1, neg(1)};
        for (I32 a = 0; a < 3; ++a)
            for (I32 i = 0; i < 13; ++i)
                g_flat[13 * a + i] = mul(u[i], inv(sub(x, scalar[a])));
        for (I32 selected = 1; selected < (1 << 13); ++selected) {
            Basis b;
            for (U32 m = selected; m; m &= m - 1)
                b.insert(coords[std::countr_zero(m)]);
            rank3[selected] = b.rank;
        }
        for (auto mat : diags) {
            std::array<U16, 13> vals;
            for (I32 i = 0; i < 13; ++i)
                vals[i] = apply(u_basis, apply(mat, coords[i]));
            d.push_back(vals);
        }
    }

    void fill_and_test(const std::array<std::array<std::array<U16, 13>, 3>, 3>& yg, I32 diagonal) {
        Basis zero;
        U64 zero_mask = 0;
        for (I32 i = 0; i < num_used; ++i) {
            n[used[i]] = 0;
            bucket[used[i]] = 0;
        }
        num_used = 0;
        const auto& du = d[diagonal];
        I32 max_count = 0;
        for (I32 a = 0; a < 3; ++a)
            for (I32 b = 0; b < 3; ++b)
                for (I32 i = 0; i < 13; ++i) {
                    U16 v = sub(yg[a][b][i], du[i]);
                    if (!v) {
                        zero_mask |= U64(1) << (13 * a + i);
                        zero.insert(g_flat[13 * a + i]);
                        continue;
                    }
                    I32 id = proj_index[v];
                    U64 bit = U64(1) << (13 * a + i);
                    if (bucket[id] & bit) continue;
                    if (n[id] == 0) used[num_used++] = id;
                    bucket[id] |= bit;
                    ++n[id];
                    max_count = std::max(max_count, I32(n[id]));
                }
        if (zero.rank == 6) record(zero_mask, -1, -1);
        I32 needed = 6 - zero.rank;
        if (4 * max_count < needed) return;

        auto examine = [&](U64 bits, I32 p, I32 q) {
            U64 all = bits | zero_mask;
            if (std::popcount(all) < 6) return;
            const I32 rank_a = rank3[all & block_mask];
            const I32 rank_b = rank3[(all >> 13) & block_mask];
            const I32 rank_c = rank3[all >> 26];
            if (rank_a + rank_b + rank_c < 6) return;
            if (rank_a != 3 && rank_b != 3 && rank_c != 3) return;
            Basis b = zero;
            for (U64 m = bits & ~zero_mask; m; m &= m - 1)
                b.insert(g_flat[std::countr_zero(m)]);
            if (b.rank == 6) record(all, p, q);
        };
        ++stamp;
        auto test = [&](I32 p, I32 q) {
            if (p == q) return;
            auto [r, s] = line_end[p][q];
            if (n[p] + n[q] + n[r] + n[s] < needed) return;
            auto& seen = visited[line_id[p][q]];
            if (seen == stamp) return;
            seen = stamp;
            examine(bucket[p] | bucket[q] | bucket[r] | bucket[s], p, q);
        };
        // At least two occupied points suffice to describe a line unless a
        // single bucket already spans, which can be tested independently.
        if (max_count >= needed) {
            for (I32 j = 0; j < num_used; ++j) {
                I32 p = used[j];
                if (n[p] < needed) continue;
                examine(bucket[p], p, p);
            }
        }

        // If a rank-three input block is killed by the correction, its
        // image supplies no points, so fall back to all occupied pairs.
        for (I32 a = 0; a < 3; ++a) {
            if (rank3[(zero_mask >> (13 * a)) & block_mask] != 3) continue;
            for (I32 i = 0; i < num_used; ++i)
                for (I32 j = 0; j < i; ++j)
                    test(used[i], used[j]);
            return;
        }

        for (I32 a = 0; a < 3; ++a) {
            const U64 block = block_mask << (13 * a);
            std::array<I32, 39> occupied{};
            I32 count = 0;
            for (I32 i = 0; i < num_used; ++i) {
                const I32 p = used[i];
                if (bucket[p] & block) occupied[count++] = p;
            }
            for (I32 i = 0; i < count; ++i) {
                const I32 p = occupied[i];
                // A rank-one restriction can be completed using an image
                // point from a different input block.
                if (rank3[((bucket[p] | zero_mask) & block) >> (13 * a)] == 3)
                    for (I32 j = 0; j < num_used; ++j)
                        test(p, used[j]);
                for (I32 j = 0; j < i; ++j)
                    test(p, occupied[j]);
            }
        }
    }

    bool possible() const {
        Basis span;
        for (auto v : g_flat)
            span.insert(v);
        return span.rank == 6;
    }
    void run(std::span<const U16> ys) {
        for (U16 y : ys) {
            std::array<std::array<std::array<U16, 13>, 3>, 3> yg;
            U16 scalar[3] = {0, 1, neg(1)};
            for (I32 a = 0; a < 3; ++a)
                for (I32 b = 0; b < 3; ++b)
                    for (I32 i = 0; i < 13; ++i)
                        yg[a][b][i] = mul(sub(y, scalar[b]), g_flat[13 * a + i]);
            ++current_y;
            for (I32 m = 0; m < I32(d.size()); ++m) {
                current_d = m;
                fill_and_test(yg, m);
            }
        }
    }
};

std::vector<U16> x_reps() {
    std::vector<U16> xs;
    auto canonical = [](U16 x) { return proj(x & ~(1 | (1 << 7))); };
    for (U16 x : point) {
        if (x == 1 || canonical(x) != x) continue;
        U16 y = x;
        bool smallest = true;
        for (I32 i = 0; i < 6; ++i) {
            y = cube(y);
            if (canonical(y) < x) {
                smallest = false;
                break;
            }
        }
        if (smallest) xs.push_back(x);
    }
    return xs;
}
std::vector<U16> y_reps(U16 x) {
    const U32 pivot = std::bit_floor(static_cast<U32>((x | (x >> 7)) & mask));
    std::vector<U16> ys;
    for (U16 y : point)
        if (!((y | (y >> 7)) & (1 | pivot))) ys.push_back(y);
    require(ys.size() == 40);
    return ys;
}
struct EigenBases {
    std::vector<std::array<I32, 3>> choices;
    std::vector<std::vector<I32>> by_diag;
};
EigenBases eigen_bases(const std::vector<std::array<U16, 3>>& ds) {
    auto coords = coordinate_points();
    EigenBases result{{}, std::vector<std::vector<I32>>(ds.size())};
    I32 id = 0;
    for (I32 i = 0; i < 13; ++i)
        for (I32 j = 0; j < i; ++j)
            for (I32 k = 0; k < j; ++k) {
                Basis b;
                b.insert(coords[i]);
                b.insert(coords[j]);
                b.insert(coords[k]);
                if (b.rank != 3) continue;
                result.choices.push_back({i, j, k});
                for (I32 d = 0; d < I32(ds.size()); ++d) {
                    bool diagonal = true;
                    for (I32 l : {i, j, k}) {
                        U16 image = apply(ds[d], coords[l]);
                        if (image && proj(image) != coords[l]) {
                            diagonal = false;
                            break;
                        }
                    }
                    if (diagonal) result.by_diag[d].push_back(id);
                }
                ++id;
            }
    require(id == 234);
    return result;
}

// Six matrix columns packed into two bit planes with stride seven.
struct Mat {
    U64 one = 0, two = 0;
    explicit operator bool() const { return bool(one | two); }
    auto operator<=>(const Mat&) const = default;
    void set(I32 i, U16 v) {
        U64 m = U64(127) << (7 * i);
        one = (one & ~m) | (U64(v & 127) << (7 * i));
        two = (two & ~m) | (U64(v >> 7) << (7 * i));
    }
    U16 col(I32 i) const { return ((one >> (7 * i)) & 127) | (((two >> (7 * i)) & 127) << 7); }
};
Mat neg(Mat x) { return {x.two, x.one}; }
Mat add(Mat x, Mat y) {
    auto [a, b] = x;
    auto [c, d] = y;
    return {(a & ~(c | d)) | (c & ~(a | b)) | (b & d), (b & ~(c | d)) | (d & ~(a | b)) | (a & c)};
}
Mat sub(Mat a, Mat b) { return add(a, neg(b)); }
Mat proj(Mat a) { return (a.two & std::bit_floor(a.one | a.two)) ? neg(a) : a; }

struct MatBasis {
    std::array<Mat, 49> row{};
    I32 rank = 0;
    void insert(Mat v) {
        while (v) {
            U32 i = std::bit_width(v.one | v.two) - 1;
            if (v.two >> i & 1) v = neg(v);
            if (!row[i]) {
                row[i] = v;
                ++rank;
                return;
            }
            v = sub(v, row[i]);
        }
    }
    Mat reduce(Mat v) const {
        for (I32 i = 48; i >= 0 && v; --i) {
            if (!row[i]) continue;
            if (v.one >> i & 1)
                v = sub(v, row[i]);
            else if (v.two >> i & 1)
                v = add(v, row[i]);
        }
        return v;
    }
};

struct DirectionGroup {
    Mat direction;
    std::vector<Mat> generators;
    void add(Mat m) {
        if (!m || std::find(generators.begin(), generators.end(), m) != generators.end()) return;
        generators.push_back(m);
    }
};

// Reconstruct the pencil and test the possible 14-dimensional covers.
struct FullPencil {
    const Search& search;
    std::array<I32, 6> index;
    MatBasis pencil, quotient;
    std::vector<Mat> corrections;
    std::vector<DirectionGroup> repeated;
    DirectionGroup zero{};
    bool valid = false;

    FullPencil(const Search& search, U64 key, std::array<I32, 3> eigen) : search(search) {
        I32 next = 0;
        for (U64 bits = key; bits; bits &= bits - 1)
            index[next++] = std::countr_zero(bits);
        require(next == 6);
        U16 c[3] = {search.u[eigen[0]], search.u[eigen[1]], search.u[eigen[2]]};
        std::array<U16, 16384> coordinates{};
        for (I32 i = 0; i < 27; ++i)
            coordinates[apply({c[0], c[1], c[2]}, from_ternary[i])] = from_ternary[i];
        std::array<Mat, 3> extra{};
        for (I32 i = 0; i < 6; ++i) {
            Mat diagonal;
            diagonal.set(i, search.g_flat[index[i]]);
            pencil.insert(diagonal);
            U16 coeff = coordinates[search.u[index[i] % 13]];
            for (I32 j = 0; j < 3; ++j) {
                if (coeff >> j & 1) {
                    extra[j].set(i, c[j]);
                }
                if (coeff >> (j + 7) & 1) {
                    extra[j].set(i, neg(c[j]));
                }
            }
        }
        for (I32 j = 0; j < 3; ++j)
            pencil.insert(extra[j]);
        if (pencil.rank != 9) return;
        quotient = pencil;
        for (I32 i = 0; i < 6; ++i) {
            Mat m;
            for (I32 j = 0; j < 6; ++j)
                m.set(j, mul(1 << i, search.g_flat[index[j]]));
            quotient.insert(m);
        }
        valid = quotient.rank == 13;
    }

    void collect(Search::Choice c, U16 y) {
        std::array<I32, 4> allowed{c.p, c.q, -1, -1};
        if (c.p != c.q) {
            auto [r, s] = line_end[c.p][c.q];
            allowed[2] = r;
            allowed[3] = s;
        }
        std::array<std::array<U16, 3>, 6> options{};
        std::array<I32, 6> n{};
        for (I32 i = 0; i < 6; ++i) {
            I32 k = index[i];
            U16 g = search.g_flat[k];
            U16 rem = sub(mul(y, g), search.d[c.d][k % 13]);
            for (U16 v : {rem, sub(rem, g), add(rem, g)}) {
                if (!v || std::find(allowed.begin(), allowed.end(), proj_index[v]) != allowed.end())
                    options[i][n[i]++] = v;
            }
            require(n[i] > 0);
        }
        auto loop = [&](auto& self, I32 i, Mat m) -> void {
            if (i == 6) {
                m = proj(m);
                if (std::find(corrections.begin(), corrections.end(), m) == corrections.end())
                    corrections.push_back(m);
                return;
            }
            for (I32 j = 0; j < n[i]; ++j) {
                m.set(i, options[i][j]);
                self(self, i + 1, m);
            }
        };
        loop(loop, 0, {});
    }

    void gather() {
        for (Mat n : corrections) {
            Basis columns;
            for (I32 j = 0; j < 6; ++j)
                columns.insert(n.col(j));
            require(columns.rank == 1 || columns.rank == 2);
            require(!quotient.reduce(n) && bool(pencil.reduce(n)));
            if (columns.rank == 1) {
                zero.add(proj(pencil.reduce(n)));
                continue;
            }
            I32 k = 0;
            U16 basis[2];
            for (U16 v : columns.row)
                if (v) basis[k++] = v;
            std::array<U16, 4> pts{basis[0], basis[1], add(basis[0], basis[1]),
                                   sub(basis[0], basis[1])};
            for (I32 a = 0; a < 4; ++a)
                for (I32 b = 0; b < a; ++b) {
                    U16 p = pts[a], q = pts[b];
                    U16 combos[9] = {0,      p,         neg(p),        q, add(p, q), sub(q, p),
                                     neg(q), sub(p, q), neg(add(p, q))};
                    Mat left;
                    for (I32 j = 0; j < 6; ++j) {
                        I32 d = std::find(combos, combos + 9, n.col(j)) - combos;
                        require(d < 9);
                        left.set(j, combos[d % 3]);
                    }
                    Mat right = sub(n, left);
                    Mat dir = proj(quotient.reduce(left));
                    require(dir == proj(quotient.reduce(right)));
                    Mat l = proj(pencil.reduce(left)), r = proj(pencil.reduce(right));
                    if (!dir) {
                        zero.add(l);
                        zero.add(r);
                        continue;
                    }
                    auto it =
                        std::find_if(repeated.begin(), repeated.end(),
                                     [&](const auto& bucket) { return bucket.direction == dir; });
                    if (it == repeated.end()) {
                        repeated.push_back({dir, {}});
                        it = repeated.end() - 1;
                    }
                    it->add(l);
                    it->add(r);
                }
        }
    }

    bool excludes_completion() const {
        MatBasis in_q = pencil;
        for (auto m : zero.generators)
            in_q.insert(m);
        for (const auto& collision : repeated) {
            MatBasis r = in_q;
            for (auto m : collision.generators)
                r.insert(m);
            if (r.rank == 14) return false;
        }
        return true;
    }
};

// Feasible projective directions of weight at most two in a [5,4] code.
struct ShortPattern {
    std::array<U16, 40> points{};
    std::array<std::array<U64, 40>, 40> sum{}, difference{};
    ShortPattern() {
        for (I32 i = 0; i < 40; ++i) {
            points[i] = point[i];
            require(to_ternary[points[i]] < 81);
        }
        for (I32 i = 0; i < 40; ++i)
            for (I32 j = 0; j < 40; ++j)
                if (i != j) {
                    sum[i][j] = U64{1} << proj_index[add(points[i], points[j])];
                    difference[i][j] = U64{1} << proj_index[sub(points[i], points[j])];
                }
    }

    bool possible(U64 all, U64 rank_one) const {
        const I32 count = std::popcount(all);
        std::array<I32, 4> special{}, ordinary{};
        // The ordinary vectors correspond to differences with one fixed
        // nonzero parity-check column. Select their signs consistently.
        auto extend_ordinary = [&](auto& self, I32 depth, I32 total, U64 candidates,
                                   const Basis& span) -> bool {
            if (depth == total) return true;
            require(depth >= 0 && depth < 4 && total <= 4);
            if (std::popcount(candidates) < total - depth) return false;
            while (candidates) {
                I32 i = std::countr_zero(candidates);
                candidates &= candidates - 1;
                Basis next = span;
                next.insert(points[i]);
                if (next.rank != span.rank + 1) continue;
                for (I32 sign = 0; sign < (depth ? 2 : 1); ++sign) {
                    bool allowed = true;
                    for (I32 j = 0; j < depth; ++j) {
                        auto required = ordinary.at(j) / 40 == sign
                                            ? difference[i][ordinary.at(j) % 40]
                                            : sum[i][ordinary.at(j) % 40];
                        if (!(required & all)) {
                            allowed = false;
                            break;
                        }
                    }
                    ordinary.at(depth) = i + 40 * sign;
                    if (allowed && self(self, depth + 1, total, candidates, next)) return true;
                }
            }
            return false;
        };

        // Each zero parity-check column gives a rank-one direction. Sums
        // and differences of two such directions give weight-two words.
        auto extend_special = [&](auto& self, I32 depth, I32 total, U64 candidates,
                                  const Basis& span) -> bool {
            if (depth == total) return extend_ordinary(extend_ordinary, 0, 4 - total, all, span);
            require(depth >= 0 && depth < 4 && total <= 3);
            if (std::popcount(candidates) < total - depth) return false;
            while (candidates) {
                I32 i = std::countr_zero(candidates);
                candidates &= candidates - 1;
                Basis next = span;
                next.insert(points[i]);
                if (next.rank != span.rank + 1) continue;
                bool allowed = true;
                for (I32 j = 0; j < depth; ++j) {
                    auto required = sum[i][special.at(j)] | difference[i][special.at(j)];
                    if ((required & all) != required) {
                        allowed = false;
                        break;
                    }
                }
                special.at(depth) = i;
                if (allowed && self(self, depth + 1, total, candidates, next)) return true;
            }
            return false;
        };
        for (I32 zeros = 0; zeros <= 3; ++zeros) {
            I32 need = zeros * zeros + (5 - zeros) * (4 - zeros) / 2;
            if (count >= need && extend_special(extend_special, 0, zeros, rank_one, Basis{}))
                return true;
        }
        return false;
    }
};

void check_chart(U16 x, const std::array<U16, 3>& u,
                 const std::vector<std::array<U16, 3>>& diagonals, const EigenBases& eigenbases) {
    const auto ys = y_reps(x);
    static const ShortPattern pattern;
    const U32 pivot = std::bit_floor(static_cast<U32>((x | (x >> 7)) & mask));
    for (U32 i = 0; i < ys.size(); ++i) {
        U16 compressed = 0;
        I32 target = 0;
        for (I32 j = 1; j < 6; ++j) {
            if ((1u << j) == pivot) continue;
            if (ys[i] >> j & 1) compressed |= 1 << target;
            if (ys[i] >> (j + 7) & 1) compressed |= 1 << (target + 7);
            ++target;
        }
        require(compressed == pattern.points[i]);
    }
    Search search(x, u, diagonals);
    if (!search.possible()) return;
    search.run(ys);
    for (const auto& [basis, count] : search.compatible) {
        if (count.count < 7) continue;
        std::array<I32, 234> last{}, n{};
        std::array<U64, 234> possible_short{}, possible_weight_one{};
        for (auto [y, d, p, q] : count.choices) {
            for (I32 e : eigenbases.by_diag[d]) {
                possible_short[e] |= U64{1} << (y - 1);
                if (p == q && p >= 0) possible_weight_one[e] |= U64{1} << (y - 1);
                if (last[e] != y) {
                    ++n[e];
                    last[e] = y;
                }
            }
        }
        for (I32 e = 0; e < 234; ++e) {
            if (n[e] < 7) continue;
            FullPencil pencil(search, basis, eigenbases.choices[e]);
            if (!pencil.valid) continue;
            if (!pattern.possible(possible_short[e], possible_weight_one[e])) continue;
            for (auto choice : count.choices) {
                const auto& frames = eigenbases.by_diag[choice.d];
                if (std::binary_search(frames.begin(), frames.end(), e))
                    pencil.collect(choice, ys[choice.y - 1]);
            }
            pencil.gather();
            require(pencil.excludes_completion());
        }
    }
}

} // namespace

void exclude(U32 workers) {
    init_field();
    const auto generators = x_reps();
    const auto images = scalar_reps(spaces_through_one());
    const auto diagonals = diagonalizable();
    const auto eigenbases = eigen_bases(diagonals);
    require(generators.size() == 25 && images.size() == 94);

    const std::size_t charts = generators.size() * images.size();
    std::atomic<std::size_t> next{0};
    std::atomic<bool> passed{true};
    const auto worker = [&] {
        try {
            while (passed.load(std::memory_order_relaxed)) {
                const std::size_t i = next.fetch_add(1, std::memory_order_relaxed);
                if (i >= charts) return;
                check_chart(generators[i / images.size()], images[i % images.size()], diagonals,
                            eigenbases);
            }
        } catch (...) {
            passed.store(false, std::memory_order_relaxed);
        }
    };
    {
        std::vector<std::jthread> threads;
        for (std::size_t i = 1; i < std::min<std::size_t>(workers, charts); ++i)
            threads.emplace_back(worker);
        worker();
    }
    require(passed.load(std::memory_order_relaxed));
}

} // namespace support_nine

I32 main(I32 argc, char** argv) {
    try {
        require(argc <= 2);
        U32 workers = 1;
        if (argc == 2) {
            const std::string_view text(argv[1]);
            const auto [end, error] =
                std::from_chars(text.data(), text.data() + text.size(), workers);
            require(error == std::errc{} && end == text.data() + text.size() && workers > 0);
        }
        // Exclude support eight. This also excludes every length at most thirteen.
        support_eight::exclude();

        // Select a support-nine pencil through two weight-six words.
        two_minimum_words::check();

        // Exclude support-nine pencils with a three-dimensional eigenspace.
        support_nine::exclude(workers);
        std::cout << "PASS\n";
        return 0;
    } catch (...) {
        std::cout << "FAIL\n";
        return 1;
    }
}
