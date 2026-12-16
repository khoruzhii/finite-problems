// Exhaustive checks for the lower bound of 24 for multiplication in GF(2^8).
// C++20 program by Kirill Khoruzhii, Jakob Moosbauer, and Isaac Wood, Dec 9 2026, v1.
//
// Build: g++ -std=c++20 -O3 -march=native -pthread gf256-lb24.cpp -o gf256-lb24
// Usage: ./gf256-lb24 [threads]
// Uses one thread by default and prints PASS or FAIL. See gf256-lb24.md for the proof.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <iostream>
#include <optional>
#include <set>
#include <source_location>
#include <stdexcept>
#include <string_view>
#include <syncstream>
#include <system_error>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using I16 = std::int16_t;
using I32 = std::int32_t;
using U8 = std::uint8_t;
using U16 = std::uint16_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using U128 = unsigned __int128;

void invariant_failed(std::source_location where = std::source_location::current()) {
    std::cerr << "Internal check failed in " << where.function_name() << " at line " << where.line() << '\n';
    std::cout << "FAIL\n" << std::flush;
    std::exit(1);
}

// Field tables, packed matrices and the geometry of a fourteen-coordinate restriction.

bool dot(unsigned a, unsigned b) {
    return std::popcount(a & b) % 2;
}

U8 column(U64 m, unsigned j) {
    return U8(m >> (8 * j));
}
U64 outer(U8 u, U8 v) {
    U64 result = 0;
    for (unsigned j = 0; j < 8; ++j)
        if ((v >> j) & 1) result |= U64(u) << (8 * j);
    return result;
}

U8 apply(U64 m, unsigned x) {
    U8 result = 0;
    for (; x; x &= x - 1) result ^= column(m, std::countr_zero(x));
    return result;
}
using Triple = std::array<U8, 3>;
using Four = std::array<U8, 16>;
using Cut = std::array<U8, 8>;
using ProjectedLine = std::array<U64, 3>;
std::array<std::array<U8, 256>, 256> product;
std::array<U8, 256> inverse;
std::array<U64, 256> multiply;
std::array<U8, 256> trace_forms, trace_dual;
std::vector<Four> four_orbits;
std::vector<Triple> planes;
std::array<U16, 1 << 16> closed_subspace;

void setup() {
    for (int a = 0; a < 256; ++a) {
        for (int b = 0; b < 256; ++b) {
            unsigned x = a, y = b, result = 0;
            while (y) {
                if (y & 1) result ^= x;
                y >>= 1;
                x <<= 1;
                if (x & 256) x ^= 283;
            }
            product[a][b] = result;
            if (result == 1) inverse[a] = b;
        }
        for (int j = 0; j < 8; ++j) multiply[a] |= U64(product[a][1 << j]) << (8 * j);
        if (a && !inverse[a]) invariant_failed();
    }
    std::array<U8, 256> trace{};
    for (unsigned a = 0; a < 256; ++a) {
        unsigned conjugate = a;
        for (unsigned j = 0; j < 8; ++j) {
            trace[a] ^= conjugate;
            conjugate = product[conjugate][conjugate];
        }
        if (trace[a] > 1) invariant_failed();
    }
    std::array<bool, 256> seen{};
    for (unsigned a = 0; a < 256; ++a) {
        for (unsigned j = 0; j < 8; ++j) trace_forms[a] |= trace[product[a][1u << j]] << j;
        if (seen[trace_forms[a]]) invariant_failed();
        seen[trace_forms[a]] = true;
        trace_dual[trace_forms[a]] = a;
    }
    for (int a = 1; a < 16; ++a)
        for (int b = a + 1; b < 16; ++b)
            if ((a ^ b) > b) planes.push_back({U8(a), U8(b), U8(a ^ b)});
    closed_subspace[0] = 1;
    for (unsigned mask = 1; mask < closed_subspace.size(); ++mask) {
        unsigned vector = std::countr_zero(mask);
        unsigned previous = closed_subspace[mask & (mask - 1)];
        unsigned result = previous;
        while (previous) {
            result |= 1u << (std::countr_zero(previous) ^ vector);
            previous &= previous - 1;
        }
        closed_subspace[mask] = result;
    }
}

// Enumerate subspaces once by extending the unique reduced basis with increasing pivots.
template <int Dimension, typename Visit> void subspaces(Visit visit) {
    std::array<U8, 1 << Dimension> span{};
    auto recurse = [&](auto &&recurse, int depth, unsigned pivots) -> void {
        if (depth >= Dimension) {
            visit(span);
            return;
        }
        const unsigned limit = 1u << (8 - Dimension + depth + 1);
        for (unsigned v = pivots ? std::bit_ceil(pivots + 1) : 1; v < limit; ++v) {
            if (v & pivots) continue;
            const int count = 1 << depth;
            for (int j = 0; j < count; ++j) span.at(count + j) = span[j] ^ v;
            recurse(recurse, depth + 1, pivots | std::bit_floor(v));
        }
    };
    recurse(recurse, 0, 0);
}

template <size_t Size> std::array<U8, Size> scaled(std::array<U8, Size> values, U8 scale) {
    for (U8 &entry : values) entry = product[scale][entry];
    std::sort(values.begin(), values.end());
    return values;
}
void make_four_orbits() {
    size_t count = 0;
    subspaces<4>([&](Four space) {
        ++count;
        std::sort(space.begin(), space.end());
        if (space[1] != 1) return;
        for (int j = 2; j < 16; ++j)
            if (scaled(space, inverse[space[j]]) < space) return;
        four_orbits.push_back(space);
    });
    if (count != 200787) invariant_failed();
}

std::vector<Cut> make_cuts() {
    size_t count = 0;
    std::vector<Cut> cuts;
    subspaces<3>([&](Cut cut) {
        ++count;
        std::sort(cut.begin(), cut.end());
        if (cut[1] != 1) return;
        Cut conjugate = cut;
        for (int k = 0; k < 8; ++k) {
            for (int j = 1; j < 8; ++j)
                if (scaled(conjugate, inverse[conjugate[j]]) < cut) return;
            for (U8 &x : conjugate) x = product[x][x];
        }
        cuts.push_back(cut);
    });
    if (count != 97155) invariant_failed();
    std::sort(cuts.begin(), cuts.end());
    return cuts;
}

Triple image_plane(const Four &values, Triple coordinates) {
    Triple p{values[coordinates[0]], values[coordinates[1]], values[coordinates[2]]};
    std::sort(p.begin(), p.end());
    return p;
}

struct Group {
    Triple image;
    U64 matrix;
};

bool fill_groups(std::array<Group, 7> &groups, U8 y, U8 z) {
    for (unsigned x = 1; x < 8; ++x) {
        unsigned value = (x & 1 ? 1 : 0) ^ (x & 2 ? y : 0) ^ (x & 4 ? z : 0);
        std::array<unsigned, 4> active{};
        std::array<U8, 8> basis{};
        unsigned index = 0;
        for (unsigned a = 1; a < 8; ++a) {
            if (!(std::popcount(a & x) & 1)) continue;
            const Triple &p = groups[a - 1].image;
            active[index] = a - 1;
            basis[2 * index] = p[0];
            basis[2 * index + 1] = p[1];
            ++index;
        }
        std::array<I16, 256> decoding;
        decoding.fill(-1);
        decoding[0] = 0;
        std::array<U8, 256> encoding{};
        for (unsigned j = 0; j < 8; ++j) {
            const unsigned size = 1u << j;
            for (unsigned i = 0; i < size; ++i) {
                const U8 element = encoding[i] ^ basis[j];
                if (decoding[element] != -1) return false;
                encoding[size + i] = element;
                decoding[element] = size + i;
            }
        }
        for (unsigned i = 0; i < 4; ++i) {
            auto &g = groups[active[i]];
            U64 m = 0;
            for (unsigned j = 0; j < 8; ++j) {
                const unsigned coeff = decoding[product[value][1 << j]] >> (2 * i);
                if (coeff & 1) m ^= U64(basis[2 * i]) << (8 * j);
                if (coeff & 2) m ^= U64(basis[2 * i + 1]) << (8 * j);
            }
            if (g.matrix && g.matrix != m) return false;
            g.matrix = m;
        }
    }
    return true;
}

template <typename Visit> U64 search_cut(Cut cut, Visit visit) {
    const U8 y = cut[2], z = cut[4];
    const U8 ky = 1 ^ inverse[y], kz = 1 ^ inverse[z], kw = inverse[1 ^ inverse[y ^ z]];
    U64 count = 0;
    for (const Four &U : four_orbits) {
        Four V{};
        for (unsigned j = 0; j < 16; ++j) V[j] = product[ky][U[j]];
        bool disjoint = true;
        for (unsigned j = 1; j < 16; ++j)
            if (std::binary_search(U.begin(), U.end(), V[j])) disjoint = false;
        if (!disjoint) continue;
        std::array<U8, 256> coordinates{};
        for (unsigned i = 0; i < 16; ++i)
            for (unsigned j = 0; j < 16; ++j) coordinates[U[i] ^ V[j]] = i | (j << 4);
        std::array<unsigned, 16> project_u{}, project_v{};
        for (unsigned i = 0; i < 16; ++i) {
            project_u[i] = coordinates[product[kz][U[i]]];
            project_v[i] = coordinates[product[kz][V[i]]];
        }
        for (Triple A : planes) {
            unsigned b_a = 0, d_a = 0;
            for (U8 a : A) {
                b_a |= 1u << (project_u[a] & 15);
                d_a |= 1u << (project_u[a] >> 4);
            }
            unsigned a_mask = (1u << A[0]) | (1u << A[1]) | (1u << A[2]);
            if (b_a & a_mask) continue;
            for (Triple C : planes) {
                unsigned c_mask = (1u << C[0]) | (1u << C[1]) | (1u << C[2]);
                if (d_a & c_mask) continue;
                unsigned b_mask = b_a, d_mask = d_a;
                for (U8 c : C) {
                    b_mask |= 1u << (project_v[c] & 15);
                    d_mask |= 1u << (project_v[c] >> 4);
                }
                b_mask = closed_subspace[b_mask] & ~1u;
                d_mask = closed_subspace[d_mask] & ~1u;
                if ((b_mask & a_mask) || (d_mask & c_mask)) continue;
                if (std::popcount(b_mask) != 3 || std::popcount(d_mask) != 3) continue;
                const unsigned b0 = std::countr_zero(b_mask), b1 = std::countr_zero(b_mask & (b_mask - 1));
                const unsigned d0 = std::countr_zero(d_mask), d1 = std::countr_zero(d_mask & (d_mask - 1));
                Triple B{U8(b0), U8(b1), U8(b0 ^ b1)}, D{U8(d0), U8(d1), U8(d0 ^ d1)};
                bool opposite = true;
                for (U8 x : A) {
                    U8 bv = coordinates[product[kw][U[x]]];
                    if (!(((1 | b_mask) >> (bv & 15)) & ((1 | c_mask) >> (bv >> 4)) & 1)) opposite = false;
                }
                for (U8 x : D) {
                    U8 bv = coordinates[product[kw][V[x]]];
                    if (!(((1 | b_mask) >> (bv & 15)) & ((1 | c_mask) >> (bv >> 4)) & 1)) opposite = false;
                }
                if (!opposite) continue;
                std::array<Group, 7> groups{};
                groups[6].image = image_plane(U, A); // 111
                groups[2].image = image_plane(U, B); // 011
                groups[4].image = image_plane(V, C); // 101
                groups[0].image = image_plane(V, D); // 001
                // The inactive image at 1 for direction k is the image of M_k+P_k.
                // Its complementary plane sum equals k times the kernel of P_k.
                std::array<std::array<bool, 256>, 3> residual{};
                for (U8 v : V) residual[0][product[y][v]] = true;
                for (U8 b : B)
                    for (U8 d : D) {
                        residual[1][product[z][U[b] ^ V[d]]] = true;
                        residual[1][product[z][U[b]]] = true;
                        residual[1][product[z][V[d]]] = true;
                    }
                for (U8 a : A)
                    for (U8 d : D) {
                        residual[2][product[y ^ z][U[a] ^ V[d]]] = true;
                        residual[2][product[y ^ z][U[a]]] = true;
                        residual[2][product[y ^ z][V[d]]] = true;
                    }
                std::array<std::vector<Triple>, 3> inactive;
                constexpr std::array<unsigned, 3> labels{4, 2, 6};
                for (unsigned i = 0; i < 3; ++i) {
                    const unsigned j = (i + 1) % 3, k = (i + 2) % 3;
                    std::vector<U8> points;
                    for (int x = 1; x < 256; ++x)
                        if (residual[j][x] && residual[k][x]) points.push_back(x);
                    for (size_t u = 0; u < points.size(); ++u)
                        for (size_t v = u + 1; v < points.size(); ++v)
                            if ((points[u] ^ points[v]) > points[v])
                                inactive[i].push_back({points[u], points[v], U8(points[u] ^ points[v])});
                }
                for (Triple p : inactive[0])
                    for (Triple q : inactive[1])
                        for (Triple r : inactive[2]) {
                            auto candidate = groups;
                            candidate[labels[0] - 1].image = p;
                            candidate[labels[1] - 1].image = q;
                            candidate[labels[2] - 1].image = r;
                            if (!fill_groups(candidate, y, z)) continue;
                            ++count;
                            visit(y, z, candidate);
                        }
            }
        }
    }
    return count;
}

struct Basis {
    std::array<U64, 64> row{};
    std::array<U8, 64> label{};
    U64 pivots = 0;

    std::pair<U64, U8> reduce(U64 m, U8 tag = 0) const {
        U64 remaining = m & pivots;
        while (remaining) {
            unsigned bit = 63 - std::countl_zero(remaining);
            m ^= row[bit];
            tag ^= label[bit];
            remaining = m & pivots;
        }
        return {m, tag};
    }

    bool insert(U64 m, U8 tag = 0) {
        auto [reduced, new_tag] = reduce(m, tag);
        if (!reduced) return false;
        int bit = 63 - std::countl_zero(reduced);
        row[bit] = reduced;
        label[bit] = new_tag;
        pivots |= U64(1) << bit;
        return true;
    }
};

bool rank_at_most(U64 matrix, unsigned maximum) {
    constexpr U64 low_bits = 0x0101010101010101ull;
    for (unsigned step = 0; step < maximum && matrix; ++step) {
        const unsigned bit = std::countr_zero(matrix);
        const U8 column = matrix >> (bit & ~7u);
        const U64 selected = (matrix >> (bit & 7u)) & low_bits;
        matrix ^= selected * column;
    }
    return matrix == 0;
}

// Options for subsums and projected rank tests.

struct Option {
    U64 matrix;
    unsigned split_mask;
};

template <unsigned Rank> std::vector<std::pair<unsigned, unsigned>> projector_options() {
    // Enumerate all unordered bases of GF(2)^Rank. Each subset of a basis
    // determines the projection onto its span along the complementary subset.
    std::array<unsigned, 1u << (Rank * Rank)> masks{};
    std::array<unsigned, Rank> basis{};
    unsigned index = 0;
    auto visit = [&](auto &&visit, unsigned depth, unsigned minimum, unsigned span) -> void {
        if (depth == Rank) {
            for (unsigned select = 0; select < (1u << Rank); ++select) {
                unsigned projection = 0;
                for (unsigned j = 0; j < Rank; ++j) {
                    unsigned unit = 1u << j;
                    unsigned value = 0;
                    for (unsigned i = 0; i < (1u << Rank); ++i) {
                        unsigned v = 0, selected = 0;
                        for (unsigned k = 0; k < Rank; ++k)
                            if ((i >> k) & 1) {
                                v ^= basis[k];
                                if ((select >> k) & 1) selected ^= basis[k];
                            }
                        if (v == unit) value = selected;
                    }
                    projection |= value << (j * Rank);
                }
                masks[projection] |= 1u << index;
            }
            ++index;
            return;
        }
        for (unsigned v = minimum; v < (1u << Rank); ++v) {
            if ((span >> v) & 1) continue;
            unsigned new_span = span;
            for (unsigned bits = span; bits; bits &= bits - 1) new_span |= 1u << (v ^ std::countr_zero(bits));
            basis[depth] = v;
            visit(visit, depth + 1, v + 1, new_span);
        }
    };
    visit(visit, 0, 1, 1);
    unsigned expected = Rank == 3 ? 28 : (Rank == 2 ? 3 : 1);
    if (index != expected) invariant_failed();
    std::vector<std::pair<unsigned, unsigned>> options;
    for (unsigned i = 0; i < masks.size(); ++i)
        if (masks[i]) options.emplace_back(i, masks[i]);
    return options;
}

std::vector<std::pair<unsigned, unsigned>> relaxed_rank4_options() {
    std::vector<std::pair<unsigned, unsigned>> options;
    for (unsigned m = 0; m < 65536; ++m) {
        std::array<unsigned, 16> images{};
        for (unsigned j = 0; j < 4; ++j)
            for (unsigned i = 0; i < (1u << j); ++i)
                images[(1u << j) + i] = images[i] ^ ((m >> (4 * j)) & 15);
        bool idempotent = true;
        for (unsigned v : images)
            if (images[v] != v) {
                idempotent = false;
                break;
            }
        if (idempotent) options.emplace_back(m, ~0u);
    }
    if (options.size() != 802) invariant_failed();
    return options;
}

struct LocalGroup {
    U64 matrix = 0;
    unsigned rank = 0;
    std::array<U8, 4> col{}, row{};
    std::vector<Option> options;

    void initialize(U64 m) {
        matrix = m;
        std::array<U8, 8> coordinates{};
        std::array<I32, 256> encode{};
        encode.fill(-1);
        encode[0] = 0;
        std::array<U8, 16> decode{};
        for (unsigned j = 0; j < 8; ++j) {
            U8 x = m >> (8 * j);
            if (encode[x] == -1) {
                if (rank >= 4) invariant_failed();
                col[rank] = x;
                const unsigned size = 1u << rank++;
                for (unsigned i = 0; i < size; ++i) {
                    decode[size + i] = decode[i] ^ x;
                    encode[decode[size + i]] = size + i;
                }
            }
            coordinates[j] = encode[x];
            for (unsigned k = 0; k < 4; ++k)
                if ((coordinates[j] >> k) & 1) row[k] |= 1u << j;
        }
        static const std::array opts{projector_options<1>(), projector_options<2>(), projector_options<3>(),
                                     relaxed_rank4_options()};
        if (!rank) invariant_failed();
        for (auto [bits, mask] : opts[rank - 1]) {
            U64 option = 0;
            const unsigned coord_mask = (1u << rank) - 1;
            for (unsigned j = 0; j < rank; ++j) {
                U8 image = decode[(bits >> (rank * j)) & coord_mask];
                for (unsigned k = 0; k < 8; ++k)
                    if ((row[j] >> k) & 1) option ^= U64(image) << (8 * k);
            }
            options.push_back({option, mask});
        }
    }
};

struct ImageQuotient {
    std::array<U8, 256> reduced{};
    unsigned dimension = 8;
    ImageQuotient(const std::vector<U8> &generators) {
        std::array<unsigned, 8> pivots{};
        unsigned pivot_mask = 0;
        for (unsigned v : generators) {
            while (v) {
                unsigned i = 7 - std::countl_zero(U8(v));
                if (!pivots[i]) {
                    pivots[i] = v;
                    pivot_mask |= 1u << i;
                    --dimension;
                    break;
                }
                v ^= pivots[i];
            }
        }
        for (unsigned x = 0; x < 256; ++x) {
            unsigned v = x;
            for (int i = 7; i >= 0; --i)
                if ((v >> i) & 1) v ^= pivots[i];
            unsigned shift = 0, result = 0;
            for (unsigned i = 0; i < 8; ++i) {
                if ((pivot_mask >> i) & 1) continue;
                result |= ((v >> i) & 1) << shift++;
            }
            reduced[x] = result;
        }
    }
};

struct ProjectedRank {
    std::array<std::array<U64, 256>, 8> lookup{};
    ProjectedRank(const ImageQuotient &col, const ImageQuotient &row) {
        for (unsigned j = 0; j < 8; ++j) {
            const unsigned right = row.reduced[1 << j];
            for (unsigned a = 0; a < 256; ++a) {
                U64 value = 0;
                for (unsigned k = 0; k < 8; ++k)
                    if ((right >> k) & 1) value |= U64(col.reduced[a]) << (8 * k);
                lookup[j][a] = value;
            }
        }
    }

    U64 map(U64 m) const {
        U64 result = 0;
        for (unsigned j = 0; j < 8; ++j) result ^= lookup[j][U8(m >> (8 * j))];
        return result;
    }
};

U64 transpose8(U64 m) {
    U64 t = (m ^ (m >> 7)) & 0x00aa00aa00aa00aaULL;
    m ^= t ^ (t << 7);
    t = (m ^ (m >> 14)) & 0x0000cccc0000ccccULL;
    m ^= t ^ (t << 14);
    t = (m ^ (m >> 28)) & 0x00000000f0f0f0f0ULL;
    return m ^ t ^ (t << 28);
}

using SplitChoice = std::array<unsigned, 7>;
using Buckets = std::array<std::vector<SplitChoice>, 32>;

// The three geometries on fifteen coordinates.

using Points = std::bitset<256>;
struct Restriction {
    U8 y, z;
    std::array<U64, 7> map{};
};

Points row_space(U64 m) {
    std::array<U8, 8> rows{};
    for (unsigned j = 0; j < 8; ++j)
        for (unsigned i = 0; i < 8; ++i) rows[i] |= ((m >> (j * 8 + i)) & 1) << j;
    Points image;
    image.set(0);
    for (U8 u : rows) {
        const auto old = image;
        for (unsigned x = 0; x < 256; ++x)
            if (old[x]) image.set(x ^ u);
    }
    return image;
}

Points column_space(U64 m) {
    Points image;
    image.set(0);
    for (unsigned j = 0; j < 8; ++j) {
        const U8 u = m >> (8 * j);
        const auto old = image;
        for (unsigned x = 0; x < 256; ++x)
            if (old[x]) image.set(x ^ u);
    }
    return image;
}

template <typename Process> void finish_weighted(Restriction &configuration, int kind, Process process) {
    auto &m = configuration.map;
    const U8 y = configuration.y, z = configuration.z;
    const U64 ry = multiply[y] ^ m[2] ^ m[6], rz = multiply[z] ^ m[4] ^ m[6];
    auto columns = column_space(ry) & column_space(rz);
    if (columns.count() == 1) return;
    auto rows = row_space(ry) & row_space(rz);
    if (rows.count() == 1) return;
    for (unsigned u = 1; u < 256; ++u)
        if (columns[u])
            for (unsigned v = 1; v < 256; ++v)
                if (rows[v]) {
                    m[5] = outer(u, v);
                    m[1] = ry ^ m[5];
                    if (!rank_at_most(m[1], 3)) continue;
                    m[3] = rz ^ m[5];
                    if (!rank_at_most(m[3], 3)) continue;
                    // Group ranks and the three basis equations certify every slice.
                    process(configuration, kind);
                }
}

template <typename Process> void weighted(U8 y, U8 z, int kind, Process process) {
    const U8 ky = 1 ^ inverse[y], kz = 1 ^ inverse[z], kw = 1 ^ inverse[y ^ z];
    std::vector<unsigned> candidates_a, candidates_c;
    for (unsigned mask = 1; mask < 65536; ++mask) {
        if (!(mask & 1) || closed_subspace[mask] != mask) continue;
        if (std::popcount(mask) == (kind == 12 ? 8 : 4)) candidates_a.push_back(mask);
        if (std::popcount(mask) == (kind == 12 ? 2 : 4)) candidates_c.push_back(mask);
    }
    for (const Four &U : four_orbits) {
        Four V{};
        for (unsigned j = 0; j < 16; ++j) V[j] = product[ky][U[j]];
        bool disjoint = true;
        for (unsigned j = 1; j < 16; ++j)
            if (std::binary_search(U.begin(), U.end(), V[j])) disjoint = false;
        if (!disjoint) continue;
        std::array<U8, 256> coordinates{};
        for (unsigned i = 0; i < 16; ++i)
            for (unsigned j = 0; j < 16; ++j) coordinates[U[i] ^ V[j]] = i | (j << 4);
        std::array<unsigned, 16> project_u{}, project_v{};
        for (unsigned i = 0; i < 16; ++i) {
            project_u[i] = coordinates[product[kz][U[i]]];
            project_v[i] = coordinates[product[kz][V[i]]];
        }
        for (unsigned A : candidates_a) {
            unsigned b_a = 0, d_a = 0;
            for (unsigned bits = A; bits; bits &= bits - 1) {
                unsigned v = project_u[std::countr_zero(bits)];
                b_a |= 1u << (v & 15);
                d_a |= 1u << (v >> 4);
            }
            if ((b_a & A) != 1) continue;
            for (unsigned C : candidates_c) {
                if ((d_a & C) != 1) continue;
                unsigned B = b_a, D = d_a;
                for (unsigned bits = C; bits; bits &= bits - 1) {
                    unsigned v = project_v[std::countr_zero(bits)];
                    B |= 1u << (v & 15);
                    D |= 1u << (v >> 4);
                }
                B = closed_subspace[B];
                D = closed_subspace[D];
                if ((B & A) != 1 || (D & C) != 1) continue;
                if (std::popcount(B) != (kind == 12 ? 2 : 4) || std::popcount(D) != (kind == 12 ? 8 : 4))
                    continue;
                if (kind == 12) {
                    bool passes = true;
                    for (unsigned bits = B; bits; bits &= bits - 1) {
                        U8 v = coordinates[product[kw][U[std::countr_zero(bits)]]];
                        if (!((A >> (v & 15)) & (D >> (v >> 4)) & 1)) passes = false;
                    }
                    for (unsigned bits = C; bits; bits &= bits - 1) {
                        U8 v = coordinates[product[kw][V[std::countr_zero(bits)]]];
                        if (!((A >> (v & 15)) & (D >> (v >> 4)) & 1)) passes = false;
                    }
                    if (!passes) continue;
                }
                auto projection = [](unsigned image, unsigned kernel) {
                    std::array<U8, 16> result{};
                    for (unsigned a = image; a; a &= a - 1)
                        for (unsigned b = kernel; b; b &= b - 1)
                            result[std::countr_zero(a) ^ std::countr_zero(b)] = std::countr_zero(a);
                    return result;
                };
                auto a = projection(A, B), c = projection(C, D);
                Restriction configuration{y, z};
                for (unsigned j = 0; j < 8; ++j) {
                    U8 pq = coordinates[1 << j];
                    unsigned p = pq & 15, q = pq >> 4;
                    configuration.map[6] |= U64(U[a[p]]) << (8 * j);
                    configuration.map[2] |= U64(U[p ^ a[p]]) << (8 * j);
                    configuration.map[4] |= U64(V[c[q]]) << (8 * j);
                    configuration.map[0] |= U64(V[q ^ c[q]]) << (8 * j);
                }
                finish_weighted(configuration, kind, process);
            }
        }
    }
}

std::vector<U16> rank4_projectors() {
    std::vector<U16> options;
    for (unsigned m = 1; m < 65536; ++m) {
        std::array<unsigned, 16> images{};
        for (unsigned j = 0; j < 4; ++j)
            for (unsigned i = 0; i < (1u << j); ++i)
                images[(1u << j) + i] = images[i] ^ ((m >> (4 * j)) & 15);
        unsigned image = 0;
        for (unsigned v : images) image |= 1u << v;
        if (std::popcount(image) != 4) continue;
        bool idempotent = true;
        for (unsigned v : images)
            if (images[v] != v) idempotent = false;
        if (idempotent) options.push_back(m);
    }
    if (options.size() != 560) invariant_failed();
    return options;
}

struct RankFourGroup {
    U64 matrix;
    std::array<U8, 16> image{};
    std::array<U8, 8> coordinates{};
    std::array<U8, 4> row{};

    explicit RankFourGroup(U64 m) : matrix(m) {
        unsigned rank = 0;
        std::array<I32, 256> encode{};
        encode.fill(-1);
        encode[0] = 0;
        for (unsigned j = 0; j < 8; ++j) {
            U8 x = m >> (8 * j);
            if (encode[x] == -1) {
                if (rank >= 4) invariant_failed();
                unsigned count = 1u << rank++;
                for (unsigned i = 0; i < count; ++i) {
                    image[count + i] = image[i] ^ x;
                    encode[image[count + i]] = count + i;
                }
            }
            coordinates[j] = encode[x];
            for (unsigned k = 0; k < rank; ++k)
                if ((coordinates[j] >> k) & 1) row[k] |= 1u << j;
        }
        if (rank != 4) invariant_failed();
    }

    std::vector<U64> projector_sums() const {
        static const auto projectors = rank4_projectors();
        std::vector<U64> choice;
        for (unsigned p : projectors) {
            std::array<unsigned, 16> images{};
            for (unsigned j = 0; j < 4; ++j)
                for (unsigned i = 0; i < (1u << j); ++i)
                    images[(1u << j) + i] = images[i] ^ ((p >> (4 * j)) & 15);
            U64 part = 0;
            for (unsigned j = 0; j < 8; ++j) part |= U64(image[images[coordinates[j]]]) << (8 * j);
            choice.push_back(part);
        }
        return choice;
    }
};

template <typename Process> void odd_weighted(U8 y, U8 z, Process process) {
    const U8 ky = 1 ^ inverse[y];
    for (const Four &U : four_orbits) {
        Four V{};
        for (unsigned j = 0; j < 16; ++j) V[j] = product[ky][U[j]];
        bool disjoint = true;
        for (unsigned j = 1; j < 16; ++j)
            if (std::binary_search(U.begin(), U.end(), V[j])) disjoint = false;
        if (!disjoint) continue;
        std::array<U8, 256> coordinates{};
        for (unsigned i = 0; i < 16; ++i)
            for (unsigned j = 0; j < 16; ++j) coordinates[U[i] ^ V[j]] = i | (j << 4);
        U64 projection = 0;
        for (unsigned j = 0; j < 8; ++j) projection |= U64(U[coordinates[1 << j] & 15]) << (8 * j);
        const std::array groups{RankFourGroup(projection), RankFourGroup(multiply[1] ^ projection),
                                RankFourGroup(multiply[y] ^ projection)};
        auto p = groups[0].projector_sums(), q = groups[1].projector_sums(), r = groups[2].projector_sums();
        std::vector<U8> col, row;
        for (unsigned j : {1, 2, 4, 8}) col.push_back(groups[2].image[j]);
        row.assign(groups[2].row.begin(), groups[2].row.end());
        ImageQuotient whole({}), cq(col), rq(row);
        ProjectedRank left(cq, whole), right(whole, rq);
        std::vector<U64> left_q, right_q;
        for (U64 m : q) {
            left_q.push_back(left.map(m));
            right_q.push_back(right.map(m));
        }
        for (U64 a : p) {
            U64 start = multiply[z] ^ a;
            U64 l = left.map(start), rr = right.map(start);
            for (unsigned j = 0; j < q.size(); ++j) {
                if (!rank_at_most(l ^ left_q[j], 3) || !rank_at_most(rr ^ right_q[j], 3)) continue;
                U64 middle = start ^ q[j];
                for (U64 c : r) {
                    U64 extra = middle ^ c;
                    if (!rank_at_most(extra, 3)) continue;
                    Restriction restriction{y, z};
                    restriction.map = {groups[1].matrix ^ q[j],
                                       groups[2].matrix ^ c,
                                       groups[0].matrix ^ a,
                                       extra,
                                       q[j],
                                       c,
                                       a};
                    if (rank_at_most(extra, 1)) invariant_failed();
                    process(restriction, 9);
                }
            }
        }
    }
}

std::vector<std::pair<U8, U8>> odd_parameters() {
    std::set<std::pair<U8, U8>> cases;
    for (const auto &cut : make_cuts()) {
        for (unsigned i = 1; i < 8; ++i) {
            for (unsigned j = i + 1; j < 8; ++j) {
                unsigned a = cut[i], b = cut[j], c = a ^ b;
                if (c < b) continue;
                auto conjugate = cut;
                std::pair<U8, U8> representative{255, 255};
                for (unsigned k = 0; k < 8; ++k) {
                    for (unsigned x : {a, b, c})
                        for (unsigned y : {a, b, c})
                            if (x != y) {
                                for (unsigned z : conjugate)
                                    if (z && z != a && z != b && z != c) {
                                        representative =
                                            std::min(representative, std::pair{product[inverse[x]][y],
                                                                               product[inverse[x]][z]});
                                    }
                            }
                    a = product[a][a];
                    b = product[b][b];
                    c = product[c][c];
                    for (U8 &x : conjugate) x = product[x][x];
                }
                if (representative.first == 255) invariant_failed();
                cases.insert(representative);
            }
        }
    }
    return {cases.begin(), cases.end()};
}

std::vector<std::pair<U8, U8>> type_parameters(int kind) {
    std::set<std::pair<U8, U8>> cases;
    for (const auto &cut : make_cuts()) {
        for (unsigned i = 1; i < 8; ++i) {
            for (unsigned j = (kind == 12 ? i : i + 1); j < (kind == 12 ? i + 1 : 8); ++j) {
                unsigned x = kind == 12 ? cut[i == 1 ? 2 : 1] : cut[i] ^ cut[j];
                std::pair<U8, U8> representative{255, 255};
                unsigned h1 = cut[i], h2 = cut[j];
                auto conjugate = cut;
                for (unsigned k = 0; k < 8; ++k) {
                    for (unsigned u : conjugate) {
                        if (!u || u == h1 || u == h2 || (kind == 10 && u != x)) continue;
                        const U8 inv = inverse[u];
                        for (unsigned v : conjugate) {
                            if (!v || v == u || v == h1 || v == h2 || (v ^ u) == h1 || (v ^ u) == h2)
                                continue;
                            unsigned w = h1 ^ v ^ (kind == 12 ? u : 0);
                            representative =
                                std::min(representative, std::pair{product[inv][v], product[inv][w]});
                        }
                    }
                    for (U8 &a : conjugate) a = product[a][a];
                    h1 = product[h1][h1];
                    h2 = product[h2][h2];
                    x = product[x][x];
                }
                if (representative.first == 255) invariant_failed();
                cases.insert(representative);
            }
        }
    }
    return {cases.begin(), cases.end()};
}
// Rank-two catalogue and compatibility screen on sixteen coordinates.

namespace rank_two {

inline U64 spread(U8 v, unsigned stride) {
    U64 bits = 0;
    for (unsigned j = 0; j < 8; ++j) bits |= U64((v >> j) & 1) << (stride * j);
    return bits;
}

struct Catalog {
    std::vector<std::vector<U64>> split_bases;
    std::vector<std::pair<unsigned, unsigned>> slots;
    static unsigned apply(unsigned p, unsigned v, unsigned k) {
        unsigned result = 0;
        for (; v; v &= v - 1) result ^= (p >> (k * std::countr_zero(v))) & ((1u << k) - 1);
        return result;
    }

    explicit Catalog(unsigned k) {
        unsigned limit = 1u << k;
        std::vector<U64> vectors;
        auto enumerate = [&](auto &&enumerate, unsigned least, unsigned span) -> void {
            if (vectors.size() == k) {
                split_bases.push_back(vectors);
                return;
            }
            for (unsigned v = least; v < limit; ++v) {
                if (span & (1u << v)) continue;
                unsigned expanded = span;
                for (unsigned s = span; s; s &= s - 1) expanded |= 1u << (v ^ std::countr_zero(s));
                vectors.push_back(v);
                enumerate(enumerate, v + 1, expanded);
                vectors.pop_back();
            }
        };
        enumerate(enumerate, 1, 1);
        for (unsigned p = 0; p < (1u << (k * k)); ++p) {
            bool idempotent = true;
            for (unsigned j = 0; j < k; ++j) {
                unsigned v = apply(p, 1u << j, k);
                if (apply(p, v, k) != v) {
                    idempotent = false;
                    break;
                }
            }
            if (!idempotent) continue;
            unsigned mask = k == 4 ? ~0u : 0;
            for (unsigned i = 0; k < 4 && i < split_bases.size(); ++i) {
                bool direct = true;
                for (unsigned v : split_bases[i]) {
                    unsigned w = apply(p, v, k);
                    if (w && w != v) {
                        direct = false;
                        break;
                    }
                }
                if (direct) mask |= 1u << i;
            }
            if (!mask) invariant_failed();
            slots.emplace_back(p, mask);
        }
        constexpr unsigned counts[] = {0, 2, 8, 58, 802};
        if (slots.size() != counts[k]) invariant_failed();
    }
};

inline const std::array catalogs{Catalog(1), Catalog(2), Catalog(3), Catalog(4)};

inline LocalGroup factor(U64 m) {
    LocalGroup g;
    g.matrix = m;
    std::array<U8, 16> images{};
    std::array<I32, 256> label;
    label.fill(-1);
    label[0] = 0;
    for (unsigned j = 0; j < 8; ++j) {
        U8 u = m >> (8 * j);
        if (label[u] < 0) {
            if (g.rank >= 4) invariant_failed();
            g.col[g.rank] = u;
            unsigned n = 1u << g.rank++;
            for (unsigned i = 0; i < n; ++i) {
                images[i + n] = images[i] ^ u;
                label[images[i + n]] = i + n;
            }
        }
        unsigned v = label[u];
        for (; v; v &= v - 1) g.row[std::countr_zero(v)] |= 1u << j;
    }
    if (!g.rank) invariant_failed();
    std::array<U64, 4> scattered{};
    for (unsigned j = 0; j < g.rank; ++j) scattered[j] = spread(g.row[j], 8);
    for (auto [p, mask] : catalogs[g.rank - 1].slots) {
        U64 m = 0;
        for (unsigned j = 0; j < g.rank; ++j) m ^= scattered[j] * images[Catalog::apply(p, 1u << j, g.rank)];
        g.options.push_back({m, mask});
    }
    return g;
}

struct ByteBasis {
    std::array<U8, 8> pivot{};
    unsigned rank = 0;
    U8 reduce(U8 v) const {
        for (int j = 7; j >= 0; --j)
            if ((v >> j) & 1) v ^= pivot[j];
        return v;
    }
    bool insert(U8 v) {
        v = reduce(v);
        if (!v) return false;
        pivot[std::bit_width(v) - 1] = v;
        ++rank;
        return true;
    }
    std::array<U8, 256> quotient() const {
        std::array<U8, 256> map{};
        U8 free_bits = 0;
        for (unsigned j = 0; j < 8; ++j)
            if (!pivot[j]) free_bits |= 1u << j;
        for (unsigned j = 0; j < 8; ++j) {
            U8 v = reduce(1u << j);
            U8 u = 0;
            unsigned out = 0;
            for (unsigned bits = free_bits; bits; bits &= bits - 1)
                u |= ((v >> std::countr_zero(bits)) & 1) << (out++);
            for (unsigned i = 0; i < (1u << j); ++i) map[(1u << j) + i] = map[i] ^ u;
        }
        return map;
    }
};

// Estimate pruning from the fraction of matrices of each size with rank at most two.
// This integer score only orders the groups. No case is rejected by the score.
std::vector<unsigned> search_order(const std::vector<LocalGroup> &groups,
                                   const std::array<ByteBasis, 128> &columns,
                                   const std::array<ByteBasis, 128> &rows) {
    constexpr unsigned scale = 40;
    static const auto scores = [] {
        struct Score {
            U64 probability, root;
        };
        std::array<std::array<Score, 9>, 9> table{};
        for (unsigned a = 0; a <= 8; ++a)
            for (unsigned b = 0; b <= 8; ++b) {
                U64 x = (1u << a) - 1, y = (1u << b) - 1;
                U64 count = 1 + x * y + x * (x ? x - 1 : 0) * y * (y ? y - 1 : 0) / 6;
                U64 probability = (U128(count) << scale) >> (a * b);
                U64 root = 0;
                const U128 target = U128(probability) << scale;
                for (U64 bit = U64(1) << scale; bit; bit >>= 1) {
                    U64 trial = root | bit;
                    if (U128(trial) * trial <= target) root = trial;
                }
                table[a][b] = {probability, root};
            }
        return table;
    }();
    const unsigned all = (1u << groups.size()) - 1;
    std::array<U128, 128> cost{};
    std::array<unsigned, 128> first{};
    std::array<U64, 128> remaining_fraction{};
    for (unsigned mask = 1; mask <= all; ++mask) {
        U64 smallest = U64(1) << scale, second = smallest, second_root = smallest;
        U64 first_root = smallest;
        for (unsigned left = mask;; left = (left - 1) & mask) {
            auto [probability, root] = scores[8 - columns[left].rank][8 - rows[mask ^ left].rank];
            if (probability < smallest) {
                second = smallest;
                second_root = first_root;
                smallest = probability;
                first_root = root;
            } else if (probability < second) {
                second = probability;
                second_root = root;
            }
            if (!left) break;
        }
        const U64 fraction = (U128(smallest) * second_root) >> scale;
        remaining_fraction[mask] = fraction;
        cost[mask] = ~U128(0);
        for (unsigned scan = mask; scan; scan &= scan - 1) {
            unsigned j = std::countr_zero(scan), rest = mask ^ (1u << j);
            U64 options = groups[j].options.size();
            U64 work = (rest && remaining_fraction[rest] == (U64(1) << scale) ? 2 : 5) * options + 60;
            U128 value = U128(work) * fraction + options * cost[rest];
            if (value < cost[mask]) {
                cost[mask] = value;
                first[mask] = j;
            }
        }
    }
    std::vector<unsigned> order;
    for (unsigned rest = all; rest; rest ^= 1u << first[rest]) order.push_back(first[rest]);
    return order;
}

struct Terminal {
    using WordSet = std::array<U64, 13>;
    using Masks = std::array<std::array<WordSet, 16>, 16>;

    struct Tables {
        std::vector<U64> projectors;
        std::array<Masks, 2> masks{};
        explicit Tables(unsigned k) {
            for (auto [p, mask] : catalogs[k - 1].slots) {
                unsigned index = projectors.size();
                U64 matrix = 0;
                for (unsigned j = 0; j < k; ++j) matrix |= U64(Catalog::apply(p, 1u << j, k)) << (8 * j);
                projectors.push_back(matrix);
                for (unsigned side = 0; side < 2; ++side) {
                    std::array<U8, 16> value{};
                    for (unsigned v = 1; v < (1u << k); ++v) {
                        auto b = std::countr_zero(v);
                        value[v] = value[v & (v - 1)] ^ U8(matrix >> (8 * b));
                        masks[side][v][value[v]][index / 64] |= 1ull << (index % 64);
                    }
                    matrix = transpose8(matrix);
                }
            }
        }
    };

    static const Tables &data(unsigned k) {
        static const std::array tables{Tables(1), Tables(2), Tables(3), Tables(4)};
        return tables.at(k - 1);
    }

    unsigned dimension;
    const Tables &tables;
    std::array<U8, 256> col_coordinates;
    std::array<U64, 8> row_factors{};

    static std::array<U8, 256> coords(const std::array<U8, 4> &columns, unsigned k) {
        std::array<U8, 256> table{}, values{};
        std::array<bool, 256> seen{};
        seen[0] = true;
        unsigned n = 1;
        auto insert = [&](U8 v) {
            if (seen[v]) return;
            for (unsigned j = 0; j < n; ++j) {
                values[n + j] = values[j] ^ v;
                seen[values[n + j]] = true;
                table[values[n + j]] = n + j;
            }
            n += n;
        };
        for (unsigned j = 0; j < k; ++j) insert(columns[j]);
        if (n != (1u << k)) invariant_failed();
        for (unsigned j = 0; j < 8; ++j) insert(1u << j);
        if (n != 256) invariant_failed();
        return table;
    }

    explicit Terminal(const LocalGroup &group)
        : dimension(group.rank), tables(data(dimension)), col_coordinates(coords(group.col, dimension)) {
        auto row = coords(group.row, dimension);
        for (unsigned j = 0; j < 8; ++j) row_factors[j] = spread(row[1u << j], 8);
    }

    U64 map(U64 m) const {
        U64 transformed = 0;
        for (unsigned j = 0; j < 8; ++j) transformed ^= row_factors[j] * col_coordinates[U8(m >> (8 * j))];
        return transformed;
    }

    template <class Hit> bool eliminate(U64 m, unsigned side, Hit &&hit) const {
        // First quotient by the columns outside the variable block. They are
        // fixed, and the rank of the resulting columns adds to their rank.
        ByteBasis outside;
        const unsigned k = dimension, limit = 1u << k;
        for (unsigned j = k; j < 8; ++j) {
            outside.insert(U8(m >> (8 * j)));
            if (outside.rank > 2) return true;
        }

        // Highest-bit pivots ensure that reducing a vector in the variable
        // block cannot create a lower-block component. Eliminate those lower
        // components on the remaining columns, tracking the input relation.
        std::array<U8, 8> lower{}, relations{};
        unsigned needed = 2 - outside.rank;
        std::array<std::pair<U8, U8>, 4> constraints{};
        unsigned count = 0;
        for (unsigned j = 0; j < k; ++j) {
            U8 v = outside.reduce(U8(m >> (8 * j)));
            U8 relation = 1u << j;
            while (v >= limit) {
                unsigned bit = std::bit_width(v) - 1;
                if (!lower[bit]) {
                    if (!needed) return true;
                    --needed;
                    lower[bit] = v;
                    relations[bit] = relation;
                    break;
                }
                v ^= lower[bit];
                relation ^= relations[bit];
            }
            if (v < limit) constraints[count++] = {relation, v};
        }
        if (needed) return false;

        // The fixed columns and lower components account for rank two.
        // On each lower-block relation, the top components must agree
        // modulo the fixed outside span.
        if (count == 0) {
            for (unsigned i = 0; i < tables.projectors.size(); ++i) hit(i);
            return true;
        }
        std::array<unsigned, 16> matching{};
        for (unsigned j = 0; j < limit; ++j) matching[outside.reduce(j)] |= 1u << j;
        const unsigned size = tables.projectors.size();
        for (unsigned w = 0; w < (size + 63) / 64; ++w) {
            U64 accepted = ~U64(0);
            for (unsigned j = 0; j < count && accepted; ++j) {
                const auto [v, a] = constraints[j];
                U64 matching_word = 0;
                for (unsigned b = matching[a]; b; b &= b - 1)
                    matching_word |= tables.masks[side][v][std::countr_zero(b)][w];
                accepted &= matching_word;
            }
            for (; accepted; accepted &= accepted - 1) hit(64 * w + std::countr_zero(accepted));
        }
        return true;
    }

    template <class Hit> void enumerate(U64 input, Hit &&hit) const {
        U64 m = map(input);
        if (eliminate(m, 0, hit) || eliminate(transpose8(m), 1, hit)) return;
        for (unsigned j = 0; j < tables.projectors.size(); ++j)
            if (rank_at_most(m ^ tables.projectors[j], 2)) hit(j);
    }
};

struct Projection {
    std::array<U8, 256> vector{};
    std::array<U64, 8> lanes{};
    bool reverse = false, packed = false;
    static const std::array<U64, 256> &scatter(unsigned stride) {
        static const auto nibble = [] {
            std::array<U64, 256> table{};
            for (unsigned i = 0; i < 256; ++i) table[i] = spread(i, 4);
            return table;
        }();
        static const auto byte = [] {
            std::array<U64, 256> table{};
            for (unsigned i = 0; i < 256; ++i) table[i] = spread(i, 8);
            return table;
        }();
        return stride == 4 ? nibble : byte;
    }
    Projection(const ByteBasis &col, const ByteBasis &row) {
        unsigned a = 8 - col.rank, b = 8 - row.rank;
        reverse = a > b;
        packed = std::min(a, b) <= 4;
        auto u = col.quotient(), v = row.quotient();
        unsigned stride = packed ? 4 : 8;
        if (reverse) {
            vector = u;
            for (unsigned j = 0; j < 8; ++j) lanes[j] = v[1u << j];
        } else {
            vector = u;
            for (unsigned j = 0; j < 8; ++j) lanes[j] = spread(v[1u << j], stride);
        }
    }
    U64 map(U64 m) const {
        U64 answer = 0;
        if (reverse) {
            const auto &table = scatter(packed ? 4 : 8);
            for (unsigned j = 0; j < 8; ++j) answer ^= table[vector[U8(m >> (8 * j))]] * lanes[j];
        } else {
            for (unsigned j = 0; j < 8; ++j) answer ^= vector[U8(m >> (8 * j))] * lanes[j];
        }
        return answer;
    }

    bool accepts(U64 v) const {
        if (!packed) return rank_at_most(v, 2);
        // Joining two column spans of at most four elements gives a span
        // of dimension at most two exactly when their union has size <= 4.
        static const auto spans = [] {
            std::array<U16, 65536> table{};
            for (unsigned word = 0; word < 65536; ++word) {
                unsigned span = 1;
                for (unsigned j = 0; j < 4; ++j) {
                    unsigned v = (word >> (4 * j)) & 15;
                    unsigned old = span;
                    for (; old; old &= old - 1) span |= 1u << (v ^ std::countr_zero(old));
                }
                table[word] = span;
            }
            return table;
        }();
        return std::popcount(unsigned(spans[v & 65535] | spans[v >> 16])) <= 4;
    }
};

struct Filter {
    Projection projection;
    std::vector<U64> option;
    Filter(const ByteBasis &col, const ByteBasis &row, const LocalGroup &group) : projection(col, row) {
        for (const auto &a : group.options) option.push_back(projection.map(a.matrix));
    }
};

struct RecordedHit {
    U64 matrix;
    SplitChoice choices;
    U8 tag;
};

struct Census {
    bool passed = false;

    bool compatible(const Buckets &hits, unsigned first, unsigned size, const ByteBasis &tags,
                    SplitChoice allowed) {
        if (size == 4) return true;
        for (unsigned t = first; t < 32; ++t) {
            if (hits[t].empty()) continue;
            auto basis = tags;
            if (!basis.insert(t)) continue;
            for (const auto &option : hits[t]) {
                SplitChoice next{};
                bool admissible = true;
                for (unsigned j = 0; j < next.size(); ++j) {
                    next[j] = option[j] & allowed[j];
                    if (!next[j]) {
                        admissible = false;
                        break;
                    }
                }
                if (admissible && compatible(hits, t + 1, size + 1, basis, next)) return true;
            }
        }
        return false;
    }

    void evaluate(const Restriction &w, std::vector<RecordedHit> *records = nullptr,
                  std::vector<LocalGroup> *ordered_groups = nullptr,
                  std::array<U8, 32> *field_complement = nullptr) {
        std::vector<LocalGroup> groups;
        for (U64 m : w.map)
            if (m) groups.push_back(factor(m));
        std::stable_sort(groups.begin(), groups.end(), [](auto &a, auto &b) { return a.rank < b.rank; });
        const unsigned n = groups.size(), all = (1u << n) - 1;

        std::array<ByteBasis, 128> cols{}, rows{};
        for (unsigned mask = 1; mask <= all; ++mask) {
            const unsigned j = std::countr_zero(mask), rest = mask & (mask - 1);
            cols[mask] = cols[rest];
            rows[mask] = rows[rest];
            for (unsigned k = 0; k < groups[j].rank; ++k) {
                cols[mask].insert(groups[j].col[k]);
                rows[mask].insert(groups[j].row[k]);
            }
        }
        const auto order = search_order(groups, cols, rows);
        const Terminal last(groups[order.back()]);
        unsigned tail = all;
        std::array<std::vector<Filter>, 7> tests;
        for (unsigned d = 0; d + 1 < n; ++d) {
            tail ^= 1u << order[d];
            std::vector<std::pair<unsigned, unsigned>> scores;
            for (unsigned left = tail;; left = (left - 1) & tail) {
                unsigned a = 8 - cols[left].rank, b = 8 - rows[tail ^ left].rank;
                if (a > 2 && b > 2) scores.emplace_back((a - 2) * (b - 2), left);
                if (!left) break;
            }
            std::sort(scores.rbegin(), scores.rend());
            for (unsigned j = 0; j < std::min<size_t>(4, scores.size()); ++j) {
                unsigned left = scores[j].second;
                tests[d].emplace_back(cols[left], rows[tail ^ left], groups[order[d]]);
            }
        }

        ByteBasis field;
        for (U8 u : {U8(1), w.y, w.z})
            if (!field.insert(u)) invariant_failed();
        std::array<U8, 32> shifts{};
        unsigned count = 1;
        for (unsigned j = 0; j < 8; ++j)
            if (field.insert(1u << j)) {
                for (unsigned i = 0; i < count; ++i) shifts[count + i] = shifts[i] ^ (1u << j);
                count *= 2;
            }
        if (count != 32) invariant_failed();
        if (field_complement) *field_complement = shifts;

        Buckets catalog;
        SplitChoice selected, indices{};
        selected.fill(~0u);
        ByteBasis tags;
        for (unsigned tag = 1; tag < 32; ++tag) {
            auto visit = [&](auto &&visit, U64 m, unsigned d) -> void {
                const auto &group = groups[order[d]];
                if (d + 1 == n) {
                    last.enumerate(m, [&](unsigned j) {
                        selected[d] = group.options[j].split_mask;
                        catalog[tag].push_back(selected);
                        if (records) {
                            indices[d] = j;
                            records->push_back({m ^ group.options[j].matrix, indices, U8(tag)});
                        }
                    });
                    return;
                }
                const auto &filters = tests[d];
                std::array<U64, 4> fixed{};
                for (unsigned j = 0; j < filters.size(); ++j) fixed[j] = filters[j].projection.map(m);
                auto branch = [&](unsigned j) {
                    const auto &option = group.options[j];
                    selected[d] = option.split_mask;
                    if (records) indices[d] = j;
                    visit(visit, m ^ option.matrix, d + 1);
                };
                for (unsigned j = 0; j < group.options.size(); ++j) {
                    bool accepted = true;
                    for (unsigned k = 0; k < filters.size(); ++k)
                        if (!filters[k].projection.accepts(fixed[k] ^ filters[k].option[j])) {
                            accepted = false;
                            break;
                        }
                    if (accepted) branch(j);
                }
            };
            visit(visit, multiply[shifts[tag]], 0);
            if (!catalog[tag].empty()) tags.insert(tag);
        }
        SplitChoice all_splits;
        all_splits.fill(~0u);
        if (tags.rank >= 4 && compatible(catalog, 1, 0, ByteBasis{}, all_splits)) passed = true;
        if (ordered_groups)
            for (unsigned j : order) ordered_groups->push_back(std::move(groups[j]));
    }
};

} // namespace rank_two

// Projected ranks two and three on fifteen coordinates.

struct WeightedCensus {
    bool passed = false;
    unsigned threshold = 4;
    unsigned max_rank = 2;


    bool compatible(const Buckets &buckets, unsigned tag, unsigned selected, Basis labels,
                    SplitChoice allowed) {
        if (selected >= threshold) return true;
        if (tag >= 32) return false;
        for (; tag < 32; ++tag) {
            if (buckets[tag].empty()) continue;
            Basis next = labels;
            if (!next.insert(tag)) continue;
            for (const auto &partial : buckets[tag]) {
                SplitChoice intersection{};
                bool good = true;
                for (unsigned j = 0; j < 7; ++j) {
                    intersection[j] = allowed[j] & partial[j];
                    if (!intersection[j]) {
                        good = false;
                        break;
                    }
                }
                if (good && compatible(buckets, tag + 1, selected + 1, next, intersection)) return true;
            }
        }
        return false;
    }

    unsigned evaluate_branch(const Restriction &configuration, bool deficient, bool kill_left) {
        std::vector<LocalGroup> groups;
        std::vector<U8> fixed_col, fixed_row;
        for (unsigned i = 0; i < 7; ++i) {
            if (!configuration.map[i]) continue;
            LocalGroup group;
            group.initialize(configuration.map[i]);
            if (deficient && i == 3) {
                if (group.rank != 2) invariant_failed();
                if (kill_left)
                    fixed_col.assign(group.col.begin(), group.col.begin() + 2);
                else
                    fixed_row.assign(group.row.begin(), group.row.begin() + 2);
            } else {
                groups.push_back(std::move(group));
            }
        }
        const unsigned group_count = groups.size();
        const ProjectedRank base{ImageQuotient(fixed_col), ImageQuotient(fixed_row)};
        std::stable_sort(groups.begin(), groups.end(), [](auto &a, auto &b) { return a.rank < b.rank; });
        std::optional<rank_two::Terminal> last;
        if (max_rank == 2 && !deficient) last.emplace(groups.back());
        std::array<std::vector<ProjectedRank>, 7> projections;
        for (unsigned depth = 0; depth < group_count - (last ? 1 : 0); ++depth) {
            struct Candidate {
                ImageQuotient c, r;
                unsigned area;
            };
            std::vector<Candidate> candidates;
            for (unsigned left = 0; left < (1u << (group_count - depth)); ++left) {
                std::vector<U8> col = fixed_col, row = fixed_row;
                for (unsigned j = depth; j < group_count; ++j) {
                    const auto &g = groups[j];
                    if ((left >> (j - depth)) & 1)
                        col.insert(col.end(), g.col.begin(), g.col.begin() + g.rank);
                    else
                        row.insert(row.end(), g.row.begin(), g.row.begin() + g.rank);
                }
                ImageQuotient cq(col), rq(row);
                if (std::min(cq.dimension, rq.dimension) <= max_rank) continue;
                unsigned area = (cq.dimension - max_rank) * (rq.dimension - max_rank);
                candidates.push_back({cq, rq, area});
            }
            std::stable_sort(candidates.begin(), candidates.end(),
                             [](auto &a, auto &b) { return a.area > b.area; });
            for (unsigned i = 0; i < std::min<size_t>(4, candidates.size()); ++i)
                projections[depth].emplace_back(candidates[i].c, candidates[i].r);
        }

        unsigned y = configuration.y, z = configuration.z;
        std::array<unsigned, 32> shifts{};
        std::array<bool, 256> covered{};
        for (unsigned x : {0u, 1u, y, z, 1 ^ y, 1 ^ z, y ^ z, 1 ^ y ^ z}) covered[x] = true;
        unsigned n = 1;
        for (unsigned a = 1; a < 256; a <<= 1) {
            if (covered[a]) continue;
            for (unsigned j = 0; j < n; ++j) shifts[n + j] = shifts[j] ^ a;
            auto next = covered;
            for (unsigned j = 0; j < 256; ++j)
                if (covered[j]) next[j ^ a] = true;
            covered = next;
            n *= 2;
        }
        if (n != 32) invariant_failed();

        Buckets buckets;
        SplitChoice choices;
        choices.fill(~0u);
        Basis labels;
        for (unsigned tag = 1; tag < 32; ++tag) {
            auto visit = [&](auto &&visit, U64 m, unsigned depth) -> void {
                if (last && depth + 1 == group_count) {
                    last->enumerate(m, [&](unsigned index) {
                        choices[depth] = groups[depth].options[index].split_mask;
                        buckets[tag].push_back(choices);
                    });
                    return;
                }
                if (depth == group_count) {
                    if (rank_at_most(deficient ? base.map(m) : m, max_rank)) {
                        buckets[tag].push_back(choices);
                    }
                    return;
                }
                for (const auto &projection : projections[depth])
                    if (!rank_at_most(projection.map(m), max_rank)) return;
                for (auto option : groups[depth].options) {
                    choices[depth] = option.split_mask;
                    visit(visit, m ^ option.matrix, depth + 1);
                }
            };

            visit(visit, multiply[shifts[tag]], 0);
            if (!buckets[tag].empty()) labels.insert(tag);
        }
        const unsigned dim = std::popcount(labels.pivots);
        SplitChoice all;
        all.fill(~0u);
        if (dim >= threshold && compatible(buckets, 1, 0, Basis{}, all)) passed = true;
        return dim;
    }
};

// Extension on fourteen coordinates.

namespace support14 {
using Groups = std::array<U64, 7>;

constexpr unsigned split_count = 2187;
constexpr std::array<unsigned, 7> place{1, 3, 9, 27, 81, 243, 729};

struct MatrixFactor {
    std::array<U8, 16> images{}, rows{};
    unsigned size = 1;

    explicit MatrixFactor(U64 matrix) {
        std::array<U8, 256> encode;
        encode.fill(255);
        encode[0] = 0;
        std::array<U8, 4> coordinate_rows{};
        for (unsigned j = 0; j < 8; ++j) {
            U8 u = column(matrix, j);
            if (encode[u] == 255) {
                if (size == 16) invariant_failed();
                for (unsigned i = 0; i < size; ++i) {
                    images[i + size] = images[i] ^ u;
                    encode[images[i + size]] = i + size;
                }
                size *= 2;
            }
            for (unsigned mask = encode[u]; mask; mask &= mask - 1)
                coordinate_rows[std::countr_zero(mask)] |= 1u << j;
        }
        for (unsigned i = 1; i < size; ++i)
            rows[i] = rows[i & (i - 1)] ^ coordinate_rows[std::countr_zero(i)];
    }

    template <class Visit> void direct_atoms(Visit visit) const {
        for (unsigned u = 1; u < size; ++u)
            for (unsigned v = 1; v < size; ++v)
                if (dot(u, v)) visit(images[u], rows[v]);
    }
};

template <unsigned dimension>
const auto factor_bases = [] {
    std::vector<std::array<std::pair<U8, U8>, dimension>> result;
    for (const auto &basis : rank_two::catalogs[dimension - 1].split_bases) {
        std::array<std::pair<U8, U8>, dimension> factors{};
        for (unsigned j = 0; j < dimension; ++j) {
            unsigned dual = 0;
            for (unsigned form = 1; form < (1u << dimension); ++form) {
                bool works = true;
                for (unsigned i = 0; i < dimension; ++i)
                    if (dot(basis[i], form) != (i == j)) works = false;
                if (works) dual = form;
            }
            if (!dual) invariant_failed();
            factors[j] = {U8(basis[j]), U8(dual)};
        }
        result.push_back(factors);
    }
    return result;
}();

struct Quotient {
    std::array<U64, 64> pivot{};
    U64 pivots = 0;

    U64 reduce(U64 m) const {
        for (U64 bits = m & pivots; bits; bits &= bits - 1) m ^= pivot[std::countr_zero(bits)];
        return m;
    }

    bool add(U64 m) {
        m = reduce(m);
        if (!m) return false;
        unsigned lead = std::countr_zero(m);
        for (U64 bits = pivots; bits; bits &= bits - 1) {
            unsigned i = std::countr_zero(bits);
            if ((pivot[i] >> lead) & 1) pivot[i] ^= m;
        }
        pivots |= U64(1) << lead;
        pivot[lead] = m;
        return true;
    }
};

struct ProjectionTable {
    std::array<std::array<U64, 256>, 8> cols{};
    explicit ProjectionTable(const Quotient &quotient) {
        for (unsigned j = 0; j < 8; ++j)
            for (unsigned b = 0; b < 8; ++b) {
                unsigned step = 1u << b;
                U64 e = quotient.reduce(U64(step) << (8 * j));
                for (unsigned x = 0; x < step; ++x) cols[j][x + step] = cols[j][x] ^ e;
            }
    }
    U64 reduce(U64 m) const {
        U64 result = 0;
        for (unsigned j = 0; j < 8; ++j) result ^= cols[j][column(m, j)];
        return result;
    }
};

template <unsigned maximum> bool small_rank(U64 m) {
    constexpr U64 starts = 0x0101010101010101ull;
    for (unsigned j = 0; j < maximum && m; ++j) {
        unsigned lead = std::countr_zero(m);
        U8 pivot = column(m, lead / 8);
        m ^= ((m >> (lead % 8)) & starts) * pivot;
    }
    return m == 0;
}

unsigned tag_rank(U32 tags) {
    rank_two::ByteBasis basis;
    for (; tags; tags &= tags - 1) basis.insert(std::countr_zero(tags));
    return basis.rank;
}

ProjectedLine ordered_line(U64 a, U64 b) {
    ProjectedLine points{a, b, a ^ b};
    std::sort(points.begin(), points.end());
    return points;
}

bool plane_exists(std::vector<ProjectedLine> &lines) {
    std::sort(lines.begin(), lines.end());
    lines.erase(std::unique(lines.begin(), lines.end()), lines.end());
    auto contains = [&](U64 a, U64 b) {
        return std::binary_search(lines.begin(), lines.end(), ordered_line(a, b));
    };
    // Choose the minimum point of the plane. Its three incident lines
    // have that point first, so they occur together in the sorted list.
    for (auto i = lines.begin(); i != lines.end(); ++i) {
        auto [p, a, unused] = *i;
        for (auto j = std::next(i); j != lines.end() && (*j)[0] == p; ++j) {
            U64 b = (*j)[1];
            if (contains(p, a ^ b) && contains(a, b) && contains(a, p ^ b) && contains(p ^ a, b) &&
                contains(p ^ a, p ^ b))
                return true;
        }
    }
    return false;
}

struct Hit {
    U64 value;
    unsigned tag;
};

struct CapCounts {
    U64 ordinary = 0, special = 0, dependent = 0, zero_cases = 0, anchors = 0, unresolved = 0;
    void add(const CapCounts &c) {
        ordinary += c.ordinary;
        special += c.special;
        dependent += c.dependent;
        zero_cases += c.zero_cases;
        anchors += c.anchors;
        unresolved += c.unresolved;
    }
};

struct Anchor {
    U64 direction;
    std::vector<ProjectedLine> lines;
};

void special_split(unsigned tag, const std::vector<Hit> &short_hits, const Quotient &local,
                   const ProjectionTable &directions, const std::array<U64, 14> &atoms,
                   const std::array<U64, 32> &shifts, CapCounts &counts) {
    std::array<bool, 65536> repeated{};
    bool zero = false;
    for (const auto &h : short_hits) {
        if (h.tag != tag) invariant_failed();
        MatrixFactor factor(h.value);
        if (factor.size == 2)
            zero = true;
        else if (factor.size == 4)
            factor.direct_atoms([&](U8 u, U8 v) { repeated[(unsigned(u) << 8) | v] = true; });
        else
            invariant_failed();
    }
    counts.zero_cases += zero;
    std::array<U64, 1 << 14> subsums{};
    for (unsigned i = 1; i < subsums.size(); ++i)
        subsums[i] = subsums[i & (i - 1)] ^ atoms[std::countr_zero(i)];
    std::vector<Hit> faces;
    U32 all_tags = 0;
    for (unsigned t = 1; t < 32; ++t) {
        unsigned label = std::min(t, t ^ tag);
        if (!label) continue;
        for (U64 sum : subsums) {
            U64 candidate = shifts[t] ^ sum;
            if (!small_rank<4>(candidate)) continue;
            faces.push_back({candidate, label});
            all_tags |= 1u << label;
        }
    }
    if (std::popcount(all_tags) < 14) return;

    std::array<U32, 65536> tags{};
    for (const auto &face : faces) {
        MatrixFactor factor(face.value);
        if (factor.size != 16) invariant_failed();
        factor.direct_atoms([&](U8 u, U8 v) {
            unsigned key = (unsigned(u) << 8) | v;
            if (zero || repeated[key]) tags[key] |= 1u << face.tag;
        });
    }
    std::vector<Anchor> anchors;
    std::array<unsigned, 65536> indices{};
    std::unordered_set<U64> classes;
    for (unsigned key = 257; key < tags.size(); ++key) {
        if (std::popcount(tags[key]) < 7) continue;
        U64 rank_one = outer(key >> 8, key & 255), dir = directions.reduce(rank_one);
        if (!dir || !classes.insert(local.reduce(rank_one)).second) continue;
        indices[key] = anchors.size() + 1;
        anchors.push_back({dir, {}});
    }
    counts.anchors += anchors.size();
    if (anchors.empty()) return;

    for (const auto &face : faces) {
        MatrixFactor factor(face.value);
        factor.direct_atoms([&](U8 u, U8 v) {
            unsigned index = indices[(unsigned(u) << 8) | v];
            if (!index) return;
            auto &target = anchors[index - 1];
            MatrixFactor rest(face.value ^ outer(u, v));
            if (rest.size != 8) invariant_failed();
            for (const auto &basis : factor_bases<3>) {
                ProjectedLine line{};
                for (unsigned j = 0; j < 3; ++j) {
                    auto [a, b] = basis[j];
                    line[j] = directions.reduce(outer(rest.images[a], rest.rows[b])) ^ target.direction;
                }
                if ((line[0] ^ line[1] ^ line[2]) != 0) invariant_failed();
                if (line[0] && line[1] && line[2]) {
                    std::sort(line.begin(), line.end());
                    target.lines.push_back(line);
                }
            }
        });
    }
    for (auto &anchor : anchors)
        if (plane_exists(anchor.lines)) ++counts.unresolved;
}

CapCounts check_cut(U8 y, U8 z, const Groups &matrices) {
    std::array<U64, 32> shifts{};
    rank_two::ByteBasis field_span;
    for (U8 u : {U8(1), y, z})
        if (!field_span.insert(u)) invariant_failed();
    unsigned size = 1;
    for (unsigned j = 0; j < 8; ++j)
        if (field_span.insert(1u << j)) {
            for (unsigned i = 0; i < size; ++i) shifts[i + size] = shifts[i] ^ multiply[1u << j];
            size *= 2;
        }
    if (size != 32) invariant_failed();

    std::array<std::array<U64, 8>, 7> options{}, mapped{};
    rank_two::Terminal block(rank_two::factor(matrices[6]));
    for (unsigned i = 0; i < 7; ++i) {
        MatrixFactor factor(matrices[i]);
        if (factor.size != 4 || factor_bases<2>.size() != 3) invariant_failed();
        options[i][1] = matrices[i];
        for (unsigned j = 0; j < 3; ++j) {
            auto [u, v] = factor_bases<2>[j][0];
            options[i][2 + 2 * j] = outer(factor.images[u], factor.rows[v]);
            options[i][3 + 2 * j] = options[i][2 + 2 * j] ^ matrices[i];
        }
        for (unsigned j = 0; j < 8; ++j) mapped[i][j] = block.map(options[i][j]);
    }

    std::array<U32, split_count> tags{};
    std::array<std::vector<Hit>, split_count> short_hits;
    std::array<unsigned, 7> choice{};
    for (unsigned tag = 1; tag < 32; ++tag) {
        auto record = [&](auto &&record, unsigned j, unsigned index, U64 raw, bool low) -> void {
            if (j == 7) {
                tags[index] |= 1u << tag;
                if (low) short_hits[index].push_back({raw, tag});
                return;
            }
            if (choice[j] < 2) {
                for (unsigned s = 0; s < 3; ++s) record(record, j + 1, index + s * place[j], raw, low);
            } else
                record(record, j + 1, index + ((choice[j] - 2) / 2) * place[j], raw, low);
        };
        auto search = [&](auto &&search, unsigned j, U64 m, U64 raw) -> void {
            if (j == 7) {
                if (small_rank<3>(m)) record(record, 0, 0, raw, small_rank<2>(m));
                return;
            }
            if (j == 6 &&
                (!small_rank<3>(m & 0xffffffffffff0000ull) || !small_rank<3>(m & 0xfcfcfcfcfcfcfcfcull)))
                return;
            for (unsigned s = 0; s < 8; ++s) {
                choice[j] = s;
                search(search, j + 1, m ^ mapped[j][s], raw ^ options[j][s]);
            }
        };
        search(search, 0, block.map(shifts[tag]), shifts[tag]);
    }

    CapCounts counts;
    for (unsigned i = 0; i < split_count; ++i) {
        std::array<U64, 14> atoms{};
        Quotient local;
        for (unsigned j = 0; j < 7; ++j) {
            unsigned s = (i / place[j]) % 3;
            atoms[2 * j] = options[j][2 + 2 * s];
            atoms[2 * j + 1] = options[j][3 + 2 * s];
        }
        bool independent = true;
        for (U64 a : atoms) independent &= local.add(a);
        if (!independent) {
            ++counts.dependent;
            continue;
        }
        if (short_hits[i].empty()) {
            ++counts.ordinary;
            if (tag_rank(tags[i]) >= 4) ++counts.unresolved;
            continue;
        }
        ++counts.special;
        unsigned t = short_hits[i].front().tag;
        if (tags[i] != (1u << t)) {
            ++counts.unresolved;
            continue;
        }
        Quotient full = local;
        for (unsigned j = 0; j < 5; ++j)
            if (!full.add(shifts[1u << j])) invariant_failed();
        ProjectionTable directions(full);
        special_split(t, short_hits[i], local, directions, atoms, shifts, counts);
    }
    return counts;
}

} // namespace support14

// Exact splits and three-dimensional quotient extensions on fifteen coordinates.

template <unsigned Rank, typename Visit> void rank_factors(U64 matrix, Visit visit) {
    LocalGroup g;
    g.initialize(matrix);
    if (g.rank != Rank) invariant_failed();
    std::array<U8, 1 << Rank> image{};
    for (unsigned j = 0; j < Rank; ++j)
        for (unsigned i = 0; i < (1u << j); ++i) image[(1u << j) + i] = image[i] ^ g.col[j];
    std::array<unsigned, Rank> basis{};
    auto enumerate = [&](auto &&enumerate, unsigned depth, unsigned minimum, unsigned span) -> void {
        if (depth == Rank) {
            std::array<unsigned, 1 << Rank> vectors{}, inverse_vectors{};
            for (unsigned j = 0; j < Rank; ++j)
                for (unsigned i = 0; i < (1u << j); ++i) vectors[(1u << j) + i] = vectors[i] ^ basis[j];
            for (unsigned i = 0; i < (1u << Rank); ++i) inverse_vectors[vectors[i]] = i;
            std::array<U64, Rank> atoms{};
            for (unsigned j = 0; j < Rank; ++j) {
                unsigned coefficients = inverse_vectors[1 << j];
                for (unsigned k = 0; k < Rank; ++k)
                    if ((coefficients >> k) & 1) atoms[k] ^= outer(image[basis[k]], g.row[j]);
            }
            visit(atoms);
            return;
        }
        for (unsigned v = minimum; v < (1u << Rank); ++v) {
            if ((span >> v) & 1) continue;
            unsigned next = span;
            for (unsigned bits = span; bits; bits &= bits - 1) next |= 1u << (v ^ std::countr_zero(bits));
            basis[depth] = v;
            enumerate(enumerate, depth + 1, v + 1, next);
        }
    };
    enumerate(enumerate, 0, 1, 1);
}

struct ExtendedOption {
    U64 matrix;
    unsigned allowed;
};

struct ExtendedGroup {
    LocalGroup group;
    std::vector<ExtendedOption> options;
    std::vector<std::vector<U64>> factors;
    bool deficient = false;
    bool left = false;
    std::vector<std::vector<unsigned>> four_splits;

    // For ordinary groups, the allowed field is a bitset of split indices.
    // For the deficient group, 0 means every index and otherwise selects index+1.
    void initialize(U64 m, bool special, bool col_side) {
        group.initialize(m);
        deficient = special;
        left = col_side;
        if (!special) {
            for (auto option : group.options) options.push_back({option.matrix, option.split_mask});
            if (group.rank == 4) {
                std::unordered_map<U64, unsigned> index;
                for (unsigned j = 0; j < options.size(); ++j) {
                    index.emplace(options[j].matrix, j);
                    options[j].allowed = j;
                }
                four_splits.resize(options.size());
                rank_factors<4>(m, [&](auto atoms) {
                    unsigned variant = factors.size();
                    factors.emplace_back(atoms.begin(), atoms.end());
                    std::array<U64, 16> sums{};
                    for (unsigned j = 0; j < 4; ++j)
                        for (unsigned i = 0; i < (1u << j); ++i) sums[(1u << j) + i] = sums[i] ^ atoms[j];
                    for (U64 sum : sums) four_splits[index.at(sum)].push_back(variant);
                });
                if (factors.size() != 840) invariant_failed();
                return;
            }
            auto add = [&](auto atoms) { factors.emplace_back(atoms.begin(), atoms.end()); };
            if (group.rank == 1)
                rank_factors<1>(m, add);
            else if (group.rank == 2)
                rank_factors<2>(m, add);
            else if (group.rank == 3)
                rank_factors<3>(m, add);
            else
                invariant_failed();
            // The projector and factor enumerations order the image bases identically.
            for (unsigned i = 0; i < factors.size(); ++i) {
                for (U64 atom : factors[i]) {
                    auto found = std::find_if(options.begin(), options.end(),
                                              [=](auto v) { return v.matrix == atom; });
                    if (found == options.end() || !(found->allowed & (1u << i))) invariant_failed();
                }
            }
            return;
        }
        if (group.rank != 2) invariant_failed();
        options.push_back({0, 0});
        options.push_back({m, 0});
        U8 u = group.col[0], v = group.col[1], a = group.row[0], b = group.row[1];
        if (!left) {
            std::swap(u, a);
            std::swap(v, b);
        }
        for (unsigned w = 1; w < 256; ++w) {
            if (w == a || w == b) continue;
            std::array<U64, 3> atoms{outer(u, a ^ w), outer(v, b ^ w), outer(u ^ v, w)};
            if (!left)
                for (U64 &atom : atoms) atom = transpose8(atom);
            if ((atoms[0] ^ atoms[1] ^ atoms[2]) != m) invariant_failed();
            const unsigned index = factors.size() + 1;
            factors.emplace_back(atoms.begin(), atoms.end());
            for (U64 atom : atoms) {
                options.push_back({atom, index});
                options.push_back({m ^ atom, index});
            }
        }
        if (factors.size() != 253) invariant_failed();
    }
};

struct LowHit {
    U64 matrix;
    SplitChoice choice;
    U8 tag, rank;
};

std::array<U8, 32> field_shifts(U8 y, U8 z) {
    std::array<U8, 32> tags{};
    std::array<bool, 256> covered{};
    for (unsigned x : {0, 1, int(y), int(z), 1 ^ y, 1 ^ z, y ^ z, 1 ^ y ^ z}) covered[x] = true;
    unsigned n = 1;
    for (unsigned a = 1; a < 256; a <<= 1) {
        if (covered[a]) continue;
        for (unsigned j = 0; j < n; ++j) tags[n + j] = tags[j] ^ a;
        auto next = covered;
        for (unsigned j = 0; j < 256; ++j)
            if (covered[j]) next[j ^ a] = true;
        covered = next;
        n *= 2;
    }
    if (n != 32) invariant_failed();
    return tags;
}

std::vector<LowHit> collect_hits(const std::array<ExtendedGroup, 7> &groups,
                                 const std::array<U8, 32> &shifts, unsigned target) {
    std::array<std::vector<ProjectedRank>, 7> projections;
    for (unsigned depth = 0; depth < 7; ++depth) {
        struct Candidate {
            ImageQuotient col, row;
            unsigned area;
        };
        std::vector<Candidate> tests;
        for (unsigned mask = 0; mask < (1u << (7 - depth)); ++mask) {
            std::vector<U8> col, row;
            bool valid = true;
            for (unsigned j = depth; j < 7; ++j) {
                const auto &g = groups[j];
                const bool left = (mask >> (j - depth)) & 1;
                if (g.deficient && g.left != left) {
                    valid = false;
                    break;
                }
                auto &vectors = left ? col : row;
                const auto &basis = left ? g.group.col : g.group.row;
                vectors.insert(vectors.end(), basis.begin(), basis.begin() + g.group.rank);
            }
            if (!valid) continue;
            ImageQuotient c(col), r(row);
            if (std::min(c.dimension, r.dimension) <= target) continue;
            unsigned area = (c.dimension - target) * (r.dimension - target);
            tests.push_back({c, r, area});
        }
        std::stable_sort(tests.begin(), tests.end(), [](auto &a, auto &b) { return a.area > b.area; });
        for (unsigned j = 0; j < std::min<size_t>(6, tests.size()); ++j)
            projections[depth].emplace_back(tests[j].col, tests[j].row);
    }
    std::vector<LowHit> hits;
    SplitChoice choices{};
    for (unsigned tag = 1; tag < 32; ++tag) {
        auto search = [&](auto &&search, U64 m, unsigned depth) -> void {
            if (depth == 7) {
                if (rank_at_most(m, target)) {
                    unsigned rank = target;
                    while (rank && rank_at_most(m, rank - 1)) --rank;
                    hits.push_back({m, choices, U8(tag), U8(rank)});
                }
                return;
            }
            for (const auto &test : projections[depth])
                if (!rank_at_most(test.map(m), target)) return;
            if (depth == 6 && groups[depth].deficient && !rank_at_most(m, target + 1) &&
                !rank_at_most(m ^ groups[depth].group.matrix, target + 1))
                return;
            for (auto option : groups[depth].options) {
                choices[depth] = option.allowed;
                search(search, m ^ option.matrix, depth + 1);
            }
        };
        search(search, multiply[shifts[tag]], 0);
    }
    return hits;
}

using ProjectionPlane = std::array<U64, 8>;

ProjectionPlane span3(U64 a, U64 b, U64 c) {
    ProjectionPlane points{0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c};
    std::sort(points.begin(), points.end());
    if (std::adjacent_find(points.begin(), points.end()) != points.end()) invariant_failed();
    return points;
}

struct ExtensionExact {
    U64 unhandled = 0, success = 0;

    struct SplitData {
        U32 b2 = 0, b3 = 0;
    };

    static Basis from_tags(U32 tags) {
        Basis span;
        for (; tags; tags &= tags - 1) span.insert(std::countr_zero(tags));
        return span;
    }

    bool check_planes(const Basis &quotient, const std::set<ProjectionPlane> &candidates) {
        if (candidates.empty()) return false;
        std::unordered_map<U64, U32> fibres;
        for (const auto &p : candidates)
            for (U64 q : p) fibres.try_emplace(q, 0);
        std::array<U64, 256> q{};
        std::array<U8, 256> v{};
        for (unsigned left = 1; left < 256; ++left) {
            for (unsigned j = 0; j < 8; ++j) {
                unsigned size = 1u << j;
                auto [direction, label] = quotient.reduce(U64(left) << (8 * j));
                for (unsigned i = 0; i < size; ++i) {
                    q[size + i] = q[i] ^ direction;
                    v[size + i] = v[i] ^ label;
                }
            }
            for (unsigned right = 1; right < 256; ++right) {
                auto i = fibres.find(q[right]);
                if (i != fibres.end()) i->second |= U32(1) << v[right];
            }
        }
        for (const auto &p : candidates) {
            Basis vectors;
            unsigned position = 0;
            for (unsigned j = 1; j < 8; ++j) {
                if (!vectors.insert(p[j], U8(1 << position))) continue;
                if (++position == 3) break;
            }
            if (position != 3) invariant_failed();
            Basis lifts;
            for (U64 q : p) {
                auto [rest, tag] = vectors.reduce(q);
                if (rest) invariant_failed();
                for (U32 bits = fibres.at(q); bits; bits &= bits - 1)
                    lifts.insert((unsigned(tag) << 5) | std::countr_zero(bits));
            }
            bool complete = true;
            for (unsigned j = 0; j < 5; ++j)
                if (lifts.reduce(1u << j).first) complete = false;
            if (complete) {
                return true;
            }
        }
        return false;
    }

    bool inspect(const std::array<ExtendedGroup, 7> &groups, const SplitChoice &variant,
                 const std::vector<LowHit> &catalogue, const std::array<U8, 32> &shifts,
                 const SplitData &data) {
        Basis low = from_tags(data.b2);
        unsigned rank2 = std::popcount(low.pivots);
        if (rank2 >= 4) {
            ++unhandled;
            return false;
        }
        Basis local;
        for (unsigned j = 0; j < 7; ++j) {
            for (U64 atom : groups[j].factors[variant[j]])
                if (!local.insert(atom)) return false;
        }
        for (unsigned j = 0; j < 5; ++j)
            if (!local.insert(multiply[shifts[1 << j]], 1u << j)) return false;
        std::set<ProjectedLine> lines;
        for (const auto &hit : catalogue) {
            if (hit.rank != 3 || !low.reduce(hit.tag).first) continue;
            bool valid = true;
            for (unsigned j = 0; j < 7; ++j) {
                if (groups[j].deficient) {
                    if (hit.choice[j] && hit.choice[j] != variant[j] + 1) valid = false;
                } else if (!((hit.choice[j] >> variant[j]) & 1))
                    valid = false;
            }
            if (!valid) continue;
            rank_factors<3>(hit.matrix, [&](auto atoms) {
                ProjectedLine line{};
                for (unsigned j = 0; j < 3; ++j) line[j] = local.reduce(atoms[j]).first;
                std::sort(line.begin(), line.end());
                if (line[0] && line[0] != line[1] && line[1] != line[2]) {
                    if (line[0] ^ line[1] ^ line[2]) invariant_failed();
                    lines.insert(line);
                }
            });
        }
        std::set<ProjectionPlane> candidates;
        for (auto a = lines.begin(); a != lines.end(); ++a) {
            for (auto b = std::next(a); b != lines.end(); ++b) {
                U64 common = 0;
                for (U64 left : *a)
                    for (U64 right : *b)
                        if (left == right) common = left;
                if (!common) continue;
                candidates.insert(span3((*a)[0], (*a)[1], (*b)[0] == common ? (*b)[1] : (*b)[0]));
            }
        }
        return check_planes(local, candidates);
    }

    void evaluate(const Restriction &restriction, bool deficient, bool left) {
        std::array<ExtendedGroup, 7> groups;
        for (unsigned j = 0; j < 7; ++j) groups[j].initialize(restriction.map[j], deficient && j == 3, left);
        std::stable_sort(groups.begin(), groups.end(), [](auto &a, auto &b) {
            if (a.deficient != b.deficient) return !a.deficient;
            return a.group.rank < b.group.rank;
        });
        auto shifts = field_shifts(restriction.y, restriction.z);
        auto rank2_hits = collect_hits(groups, shifts, 2);
        if (rank2_hits.empty()) return;
        auto catalogue = collect_hits(groups, shifts, 3);
        std::array<unsigned, 7> power{};
        unsigned variants = 1;
        for (unsigned j = 0; j < 7; ++j) {
            power[j] = variants;
            variants *= groups[j].factors.size();
        }
        std::vector<SplitData> data(variants);
        auto mark = [&](auto &&mark, const LowHit &hit, unsigned depth, unsigned index, bool low) -> void {
            if (depth == 7) {
                if (low)
                    data[index].b2 |= U32(1) << hit.tag;
                else if (data[index].b2)
                    data[index].b3 |= U32(1) << hit.tag;
                return;
            }
            const auto &group = groups[depth];
            if (group.deficient) {
                if (hit.choice[depth]) {
                    mark(mark, hit, depth + 1, index + (hit.choice[depth] - 1) * power[depth], low);
                } else {
                    for (unsigned i = 0; i < group.factors.size(); ++i)
                        mark(mark, hit, depth + 1, index + i * power[depth], low);
                }
            } else {
                for (unsigned choices = hit.choice[depth]; choices; choices &= choices - 1)
                    mark(mark, hit, depth + 1, index + std::countr_zero(choices) * power[depth], low);
            }
        };
        for (const auto &hit : rank2_hits) mark(mark, hit, 0, 0, true);
        for (const auto &hit : catalogue) mark(mark, hit, 0, 0, false);
        for (unsigned i = 0; i < data.size(); ++i) {
            if (!data[i].b2) continue;
            unsigned dim2 = std::popcount(from_tags(data[i].b2).pivots);
            unsigned dim3 = std::popcount(from_tags(data[i].b3).pivots);
            if (dim3 < (dim2 <= 3 ? 5 : 4)) continue;
            SplitChoice variant{};
            for (unsigned j = 0; j < 7; ++j) variant[j] = (i / power[j]) % groups[j].factors.size();
            if (inspect(groups, variant, catalogue, shifts, data[i])) ++success;
        }
    }
};

// The two geometries on sixteen coordinates.

namespace field_symmetry {

U64 scalar_conjugate(U64 m, U8 scale) {
    U64 result = 0;
    for (unsigned j = 0; j < 8; ++j)
        result |= U64(product[scale][apply(m, product[inverse[scale]][1u << j])]) << (8 * j);
    return result;
}

U64 scaled_adjoint(U64 m, U8 scale) {
    U64 result = 0;
    for (unsigned j = 0; j < 8; ++j) {
        U8 dual_row = trace_forms[product[inverse[scale]][1u << j]];
        unsigned transformed = 0;
        for (unsigned i = 0; i < 8; ++i) transformed |= unsigned(dot(dual_row, column(m, i))) << i;
        result |= U64(product[scale][trace_dual[transformed]]) << (8 * j);
    }
    return result;
}

std::vector<std::pair<U8, U8>> marked_pairs(bool affine) {
    std::array<bool, 65536> visited{};
    std::vector<std::pair<U8, U8>> cases;
    for (unsigned y = 2; y < 256; ++y)
        for (unsigned z = 2; z < 256; ++z) {
            if (z == y || z == (y ^ 1) || visited[256 * y + z]) continue;
            cases.emplace_back(y, z);
            auto mark = [&](U8 base, U8 partner, U8 third) {
                U8 b = product[inverse[base]][partner], c = product[inverse[base]][third];
                for (unsigned k = 0; k < 8; ++k) {
                    visited[256 * b + c] = true;
                    b = product[b][b];
                    c = product[c][c];
                }
            };
            mark(1, y, z);
            mark(y, 1, z);
            if (!affine) continue;
            unsigned direction = y ^ 1;
            const std::array<unsigned, 4> vertices{1, y, z, z ^ direction};
            for (unsigned x : vertices)
                for (unsigned w : vertices)
                    if (w != x && w != (x ^ direction)) mark(x, x ^ direction, w);
        }
    if (cases.size() != (affine ? 1023 : 4026)) invariant_failed();
    return cases;
}

} // namespace field_symmetry
namespace tight_line {

using namespace field_symmetry;


struct Image {
    Four space;
    std::array<U8, 4> basis;
};

std::vector<Image> four_spaces() {
    std::vector<Image> result;
    unsigned total = 0;
    for (unsigned pivots = 0; pivots < 256; ++pivots) {
        if (std::popcount(pivots) != 4) continue;
        std::array<U8, 4> basis{};
        auto enumerate = [&](auto &&extend, unsigned pending, unsigned i) -> void {
            if (!pending) {
                ++total;
                Four points{};
                for (unsigned j = 0; j < 4; ++j)
                    for (unsigned k = 0; k < (1u << j); ++k) points[(1u << j) + k] = points[k] ^ basis[j];
                std::sort(points.begin(), points.end());
                if (points[1] != 1) return;
                for (unsigned j = 2; j < 16; ++j)
                    if (scaled(points, inverse[points[j]]) < points) return;
                result.push_back({points, basis});
                return;
            }
            unsigned first = std::countr_zero(pending);
            unsigned free = (255 ^ pivots) & (255u << first);
            for (unsigned bits = free;; bits = (bits - 1) & free) {
                basis[i] = bits | (1u << first);
                extend(extend, pending & (pending - 1), i + 1);
                if (!bits) break;
            }
        };
        enumerate(enumerate, pivots, 0);
    }
    if (total != 200787 || result.size() != 791) invariant_failed();
    return result;
}

struct Projector {
    std::array<U8, 2> image{}, forms{};
};

const auto projectors = [] {
    std::array<std::vector<Projector>, 2> result;
    for (unsigned u = 1; u < 16; ++u) {
        for (unsigned a = 1; a < 16; ++a)
            if (dot(u, a)) result[0].push_back({{U8(u), 0}, {U8(a), 0}});
        for (unsigned v = u + 1; v < 16; ++v) {
            if ((u ^ v) < v) continue;
            for (unsigned a = 1; a < 16; ++a) {
                if (!dot(a, u) || dot(a, v)) continue;
                for (unsigned b = 1; b < 16; ++b)
                    if (!dot(b, u) && dot(b, v))
                        result[1].push_back({{U8(u), U8(v)}, {U8(a), U8(b)}});
            }
        }
    }
    if (result[0].size() != 120 || result[1].size() != 560) invariant_failed();
    return result;
}();

struct Choice {
    std::array<U8, 2> columns, rows, transport;
    bool vanishes_on(const Choice &other) const {
        for (U8 u : other.transport)
            for (U8 a : rows)
                if (dot(a, u)) return false;
        return true;
    }
    bool compatible(const Choice &other) const { return vanishes_on(other) && other.vanishes_on(*this); }
    U64 matrix() const {
        U64 result = 0;
        for (unsigned i = 0; i < 2; ++i)
            for (unsigned j = 0; j < 8; ++j)
                if ((rows[i] >> j) & 1) result ^= U64(columns[i]) << (8 * j);
        return result;
    }
};

struct Factor {
    Four columns{}, rows{};
    explicit Factor(U64 m) {
        std::array<U8, 256> coordinates{};
        coordinates.fill(255);
        coordinates[0] = 0;
        std::array<U8, 4> forms{};
        unsigned size = 1;
        for (unsigned j = 0; j < 8; ++j) {
            U8 u = column(m, j);
            if (coordinates[u] == 255) {
                if (size == 16) invariant_failed();
                for (unsigned x = 0; x < size; ++x) {
                    columns[size + x] = columns[x] ^ u;
                    coordinates[columns[size + x]] = size + x;
                }
                size *= 2;
            }
            unsigned mask = coordinates[u];
            for (; mask; mask &= mask - 1) forms[std::countr_zero(mask)] |= 1u << j;
        }
        if (size != 16) invariant_failed();
        for (unsigned i = 1; i < 16; ++i) rows[i] = rows[i & (i - 1)] ^ forms[std::countr_zero(i)];
    }
    std::vector<Choice> choices(U8 z, unsigned rank) const {
        Four transport{};
        for (unsigned i = 1; i < 16; ++i) transport[i] = product[inverse[z]][columns[i]];
        std::vector<Choice> result;
        for (const Projector &p : projectors[rank - 1]) {
            auto [u, v] = p.image;
            auto [a, b] = p.forms;
            U8 f = rows[a], g = rows[b], x = transport[u], y = transport[v];
            if (!dot(f, x) || (rank == 2 && (dot(f, y) || dot(g, x) || !dot(g, y)))) continue;
            result.push_back({{columns[u], columns[v]}, {f, g}, {x, y}});
        }
        return result;
    }
};

struct Line {
    U64 projection;
    Factor first, second, common;
    U8 self;
    Line(U64 p, U8 y, U8 scalar)
        : projection(p), first(multiply[1] ^ p), second(multiply[y] ^ p), common(p), self(scalar) {}
};

std::vector<Line> lines(U8 y, bool adjoint, const std::vector<Image> &images) {
    std::vector<Line> result;
    U8 scale = 1 ^ inverse[y];
    for (const Image &image : images) {
        std::array<U8, 256> projection{};
        bool disjoint = true;
        for (unsigned j = 1; j < 16; ++j) {
            U8 v = product[scale][image.space[j]];
            if (std::binary_search(image.space.begin(), image.space.end(), v)) {
                disjoint = false;
                break;
            }
        }
        if (!disjoint) continue;
        U8 self = 0;
        if (adjoint) {
            std::array<U8, 4> equations{};
            for (unsigned j = 0; j < 4; ++j) equations[j] = trace_forms[product[scale][image.basis[j]]];
            Four dual{};
            unsigned size = 0;
            for (unsigned x = 0; x < 256; ++x)
                if (std::none_of(equations.begin(), equations.end(), [&](U8 a) { return dot(a, x); }))
                    dual.at(size++) = x;
            if (size != 16) invariant_failed();
            bool keep = true;
            for (unsigned j = 1; j < 16; ++j) {
                U8 d = inverse[dual[j]];
                Four normalized = scaled(dual, d);
                if (normalized < image.space) {
                    keep = false;
                    break;
                }
                if (!self && normalized == image.space) self = d;
            }
            if (!keep) continue;
        }
        for (U8 u : image.space)
            for (U8 v : image.space) projection[u ^ product[scale][v]] = u;
        U64 p = 0;
        for (unsigned j = 0; j < 8; ++j) p |= U64(projection[1u << j]) << (8 * j);
        result.emplace_back(p, y, self);
    }
    return result;
}

template <class Visit> unsigned enumerate(const std::vector<Line> &lines, U8 z, Visit visit) {
    unsigned result = 0;
    for (const Line &line : lines) {
        auto first = line.first.choices(z, 1);
        auto second = line.second.choices(z, 1);
        auto common = line.common.choices(z, 2);
        for (const Choice &c : common)
            for (const Choice &a : first) {
                if (!c.compatible(a)) continue;
                for (const Choice &b : second) {
                    if (!c.compatible(b) || !a.compatible(b)) continue;
                    if (line.self) {
                        const std::array<U64, 3> m{a.matrix(), b.matrix(), c.matrix()};
                        std::array<U64, 3> dual{};
                        for (unsigned j = 0; j < 3; ++j) dual[j] = scaled_adjoint(m[j], line.self);
                        if (dual < m) continue;
                    }
                    ++result;
                    visit(line, a, b, c);
                }
            }
    }
    return result;
}

std::array<U64, 7> restriction(U8 y, U8 z, const Line &line, const Choice &a, const Choice &b,
                                  const Choice &c) {
    U64 p = line.projection, ma = a.matrix(), mb = b.matrix(), mc = c.matrix();
    return {multiply[1] ^ p ^ ma, multiply[y] ^ p ^ mb, p ^ mc, multiply[z] ^ ma ^ mb ^ mc, ma, mb, mc};
}

} // namespace tight_line
namespace tight_affine {

using namespace field_symmetry;

struct Points {
    std::array<U8, 256> value{};
    std::array<bool, 256> seen{};
    unsigned size = 1;

    Points() { seen[0] = true; }

    bool add(U8 v) {
        if (seen[v]) return false;
        for (unsigned j = 0; j < size; ++j) {
            value[size + j] = v ^ value[j];
            seen[value[size + j]] = true;
        }
        size *= 2;
        return true;
    }
};

struct Operator {
    Points image, rows;
    std::array<U8, 256> pull{};

    explicit Operator(U64 m) {
        std::array<U8, 8> row{};
        for (unsigned j = 0; j < 8; ++j) {
            U8 u = column(m, j);
            const unsigned size = image.size;
            if (image.add(u))
                for (unsigned i = 0; i < size; ++i)
                    pull[image.value[size + i]] = pull[image.value[i]] ^ (1u << j);
            for (unsigned a = u; a; a &= a - 1) row[std::countr_zero(a)] |= 1u << j;
        }
        for (U8 a : row) rows.add(a);
        if (rows.size != image.size) invariant_failed();
    }
};

const auto triples = [] {
    std::array<std::vector<Triple>, 7> result;
    for (unsigned d = 3; d <= 6; ++d)
        for (unsigned pivots = 0; pivots < (1u << d); ++pivots) {
            if (std::popcount(pivots) != 3) continue;
            Triple basis{};
            auto enumerate = [&](auto &&extend, unsigned pending, unsigned i) -> void {
                if (!pending) {
                    result[d].push_back(basis);
                    return;
                }
                unsigned first = std::countr_zero(pending);
                unsigned free = (((1u << d) - 1) ^ pivots) & (~0u << first);
                for (unsigned bits = free;; bits = (bits - 1) & free) {
                    basis.at(i) = bits | (1u << first);
                    extend(extend, pending & (pending - 1), i + 1);
                    if (!bits) return;
                }
            };
            enumerate(enumerate, pivots, 0);
        }
    constexpr unsigned expected[] = {1, 15, 155, 1395};
    for (unsigned d = 3; d <= 6; ++d)
        if (result[d].size() != expected[d - 3]) invariant_failed();
    return result;
}();

struct RowSets {
    std::array<U8, 64> forms{};
    std::array<U64, 64> left{}, right{};
    U64 all = 0;

    RowSets(const Points &shared, const Operator &a, const Operator &b) {
        unsigned size = 0;
        for (unsigned j = 0; j < a.rows.size; ++j) {
            U8 f = a.rows.value[j];
            if (b.rows.seen[f]) forms.at(size++) = f;
        }
        all = ~U64(0) >> (64 - size);
        for (unsigned k = 1; k < shared.size; k *= 2) {
            const U8 x = shared.value[k];
            for (unsigned i = 0; i < size; ++i) {
                left[k] |= U64(dot(forms[i], a.pull[x])) << i;
                right[k] |= U64(dot(forms[i], b.pull[x])) << i;
            }
            for (unsigned j = 1; j < k; ++j) {
                left[k + j] = left[k] ^ left[j];
                right[k + j] = right[k] ^ right[j];
            }
        }
    }

    template <class Visit> void edges(const Points &shared, Visit visit) const {
        for (auto [i, j, k] : triples[std::countr_zero(shared.size)]) {
            const U64 a = left[i], b = left[j], c = left[k];
            const U64 agree = all & ~((a ^ right[i]) | (b ^ right[j]) | (c ^ right[k]));
            U64 u = agree & a & ~(b | c), v = agree & b & ~(a | c), w = agree & c & ~(a | b);
            for (; u && v && w; u &= u - 1) {
                U64 first = outer(shared.value[i], forms[std::countr_zero(u)]);
                for (U64 t = v; t; t &= t - 1) {
                    U64 second = first ^ outer(shared.value[j], forms[std::countr_zero(t)]);
                    for (U64 s = w; s; s &= s - 1)
                        visit(second ^ outer(shared.value[k], forms[std::countr_zero(s)]));
                }
            }
        }
    }
};

std::array<U8, 3> pair_points(U8 u, U8 v) {
    std::array<U8, 3> result{u, v, U8(u ^ v)};
    std::sort(result.begin(), result.end());
    return result;
}

std::vector<std::array<U8, 3>> images() {
    std::vector<std::array<U8, 3>> result;
    for (unsigned v = 2; v < 256; v += 2) {
        auto points = pair_points(1, v);
        bool least = true;
        for (U8 x : points) {
            auto image = pair_points(inverse[x], product[inverse[x]][v]);
            if (image < points) least = false;
        }
        if (least) result.push_back(points);
    }
    if (result.size() != 43) invariant_failed();
    return result;
}

template <class Visit> void anchors(U8 y, Visit visit, bool normalize) {
    static const auto pairs = images();
    for (auto points : pairs) {
        U8 u = points[0], v = points[1];
        U8 s = product[inverse[y]][u], t = product[inverse[y]][v];
        std::vector<U8> first, second;
        for (unsigned a = 1; a < 256; ++a) {
            if (dot(a, u ^ s) || dot(a, v ^ t)) continue;
            if (dot(a, u) && !dot(a, v)) first.push_back(a);
            if (!dot(a, u) && dot(a, v)) second.push_back(a);
        }
        for (U8 a : first)
            for (U8 b : second) {
                U64 edge = outer(u, a) ^ outer(v, b);
                if (!normalize) {
                    visit(edge, 0);
                    continue;
                }
                bool keep = true;
                U8 self = 0;
                for (unsigned reflect = 0; reflect < 2 && keep; ++reflect) {
                    U64 transform = reflect ? scaled_adjoint(edge, 1) : edge;
                    std::array<U8, 2> basis{};
                    for (unsigned j = 0; j < 8; ++j) {
                        U8 x = column(transform, j);
                        if (!x || x == basis[0]) continue;
                        if (basis[0]) {
                            basis[1] = x;
                            break;
                        }
                        basis[0] = x;
                    }
                    for (U8 x : pair_points(basis[0], basis[1])) {
                        const U8 scale = inverse[x];
                        auto orbit = pair_points(product[scale][basis[0]], product[scale][basis[1]]);
                        if (orbit < points) {
                            keep = false;
                            break;
                        }
                        if (orbit != points) continue;
                        U64 conjugate = scalar_conjugate(transform, scale);
                        if (conjugate < edge) {
                            keep = false;
                            break;
                        }
                        if (reflect && conjugate == edge && !self) self = scale;
                    }
                }
                if (keep) visit(edge, self);
            }
    }
}

bool direct_at_invertible(U64 m, U8 inverse) {
    // On the image of m, m composed with the inverse must be the identity.
    for (unsigned j = 0; j < 8; ++j) {
        U8 x = column(m, j);
        if (apply(m, product[inverse][x]) != x) return false;
    }
    return true;
}

struct Counts {
    U64 xy = 0, xz = 0, yz = 0;
    bool operator==(const Counts &) const = default;
};

template <class Visit> Counts enumerate(U8 y, U8 z, Visit visit, bool normalize = true) {
    U64 mx = multiply[1], my = multiply[y], mz = multiply[z];
    const U8 inverse_w = inverse[1 ^ y ^ z];
    Operator dz(mz);
    Counts counts;
    anchors(
        y,
        [&](U64 xy, U8 self) {
            ++counts.xy;
            U64 x = mx ^ xy, yp = my ^ xy;
            Operator dx(x), dy(yp);
            RowSets second(dx.image, dx, dz);
            second.edges(dx.image, [&](U64 xz) {
                ++counts.xz;
                if (!direct_at_invertible(x ^ xz, inverse_w)) return;
                Operator zx(mz ^ xz);
                Points shared;
                for (unsigned i = 1; i < dy.image.size; ++i) {
                    U8 p = dy.image.value[i];
                    if (zx.image.seen[p]) shared.add(p);
                }
                if (shared.size < 8) return;
                RowSets last(shared, dy, zx);
                last.edges(shared, [&](U64 yz) {
                    if (self &&
                        std::pair{scaled_adjoint(xz, self), scaled_adjoint(yz, self)} < std::pair{xz, yz})
                        return;
                    ++counts.yz;
                    visit(std::array<U64, 7>{0, yp ^ yz, xz, mz ^ xz ^ yz, xy, yz, x ^ xz});
                });
            });
        },
        normalize);
    return counts;
}

} // namespace tight_affine

// Exact splits and two-dimensional quotient extensions on sixteen coordinates.

namespace support16 {
U64 simple_outer(U8 col, U8 row) {
    return rank_two::spread(row, 8) * col;
}

struct GroupSplits {
    std::vector<std::vector<U64>> atoms;
    std::vector<std::vector<unsigned>> compatible_options;
    static const std::array<std::vector<std::vector<unsigned>>, 4> &option_splits() {
        static const auto lists = [] {
            std::array<std::vector<std::vector<unsigned>>, 4> result;
            for (unsigned k = 1; k <= 4; ++k) {
                const auto &c = rank_two::catalogs[k - 1];
                auto &table = result[k - 1];
                table.resize(c.slots.size());
                for (unsigned j = 0; j < c.slots.size(); ++j) {
                    const unsigned p = c.slots[j].first;
                    for (unsigned i = 0; i < c.split_bases.size(); ++i) {
                        bool direct = true;
                        for (unsigned v : c.split_bases[i]) {
                            unsigned w = rank_two::Catalog::apply(p, v, k);
                            if (w && w != v) {
                                direct = false;
                                break;
                            }
                        }
                        if (direct) table[j].push_back(i);
                    }
                }
            }
            return result;
        }();
        return lists;
    }

    explicit GroupSplits(const LocalGroup &group) {
        const unsigned k = group.rank;
        compatible_options = option_splits()[k - 1];
        const auto &catalog = rank_two::catalogs[k - 1];
        for (const auto &basis : catalog.split_bases) {
            std::array<unsigned, 16> coefficients{};
            for (unsigned mask = 0; mask < (1u << k); ++mask) {
                unsigned v = 0;
                for (unsigned j = 0; j < k; ++j)
                    if ((mask >> j) & 1) v ^= basis[j];
                coefficients[v] = mask;
            }
            auto &decomposition = atoms.emplace_back();
            U64 check = 0;
            for (unsigned j = 0; j < k; ++j) {
                U8 col = 0, row = 0;
                for (unsigned b = 0; b < k; ++b) {
                    if ((basis[j] >> b) & 1) col ^= group.col[b];
                    if ((coefficients[1u << b] >> j) & 1) row ^= group.row[b];
                }
                check ^= decomposition.emplace_back(simple_outer(col, row));
            }
            if (check != group.matrix) invariant_failed();
        }
    }
};

struct PairOptions {
    SplitChoice choices;
    U8 tag, rank;
    std::vector<U64> first_atoms;
    PairOptions(const rank_two::RecordedHit &hit) : choices(hit.choices), tag(hit.tag) {
        U8 u = 0, v = 0, a = 0, b = 0;
        for (unsigned i = 0; i < 8; ++i) {
            U8 x = hit.matrix >> (8 * i);
            if (!x) continue;
            if (!u) u = x;
            if (x == u)
                a |= 1u << i;
            else {
                if (!v) v = x;
                if (x != v && x != (u ^ v)) invariant_failed();
                b |= 1u << i;
                if (x != v) a |= 1u << i;
            }
        }
        if (!u) invariant_failed();
        if (v) {
            rank = 2;
            first_atoms = {simple_outer(u, a), simple_outer(u, a ^ b), simple_outer(v, a ^ b)};
        } else {
            rank = 1;
            for (unsigned c = 1; c < 256; ++c) {
                if (c != a) first_atoms.push_back(simple_outer(u, c));
                if (c != u) first_atoms.push_back(simple_outer(c, a));
            }
        }
    }
};

// Maintain reduced echelon form. Each column marked as a pivot is zero
// in all other rows, so reducing a matrix uses exactly its initial pivots.
struct Quotient {
    U64 pivots = 0;
    std::array<U64, 64> row{};
    std::pair<U64, unsigned> subtract(U64 m, unsigned t = 0) const {
        for (U64 mask = m & pivots; mask; mask &= mask - 1) {
            unsigned j = std::countr_zero(mask);
            m ^= row[j];
            t ^= labels[j];
        }
        return {m, t};
    }
    bool insert(U64 m, unsigned t = 0) {
        auto [remain, label] = subtract(m, t);
        if (!remain) return false;
        unsigned index = std::bit_width(remain) - 1;
        for (U64 mask = pivots; mask; mask &= mask - 1) {
            unsigned j = std::countr_zero(mask);
            if ((row[j] >> index) & 1) {
                row[j] ^= remain;
                labels[j] ^= label;
            }
        }
        pivots |= 1ull << index;
        row[index] = remain;
        labels[index] = label;
        return true;
    }

  private:
    std::array<U8, 64> labels{};
};

unsigned rank_of_tags(U32 tags) {
    rank_two::ByteBasis basis;
    for (; tags; tags &= tags - 1) basis.insert(std::countr_zero(tags));
    return basis.rank;
}

struct Counters {
    U64 eligible = 0, independent = 0, unresolved = 0;
};

void examine(const Restriction &w, Counters &counts) {
    rank_two::Census census;
    std::vector<rank_two::RecordedHit> hits;
    std::vector<LocalGroup> groups;
    std::array<U8, 32> shifts{};
    census.evaluate(w, &hits, &groups, &shifts);
    if (!census.passed) throw std::runtime_error("survivor did not pass the rank-two screen");

    std::vector<GroupSplits> splits;
    for (const auto &g : groups) splits.emplace_back(g);
    const unsigned n = groups.size();
    std::array<unsigned, 7> place{};
    unsigned count = 1;
    for (unsigned d = 0; d < n; ++d) {
        place[d] = count;
        count *= splits[d].atoms.size();
    }
    std::vector<U32> field_tags(count);
    std::vector<PairOptions> pairs;
    for (const auto &hit : hits) {
        auto enumerate = [&](auto &&enumerate, unsigned d, unsigned i) -> void {
            if (d == n) {
                field_tags[i] |= 1u << hit.tag;
                return;
            }
            for (unsigned j : splits[d].compatible_options[hit.choices[d]])
                enumerate(enumerate, d + 1, i + j * place[d]);
        };
        enumerate(enumerate, 0, 0);
        pairs.emplace_back(hit);
    }

    // Only the rank of the pair-tag span matters. Record a field tag for
    // a fibre whenever a pair in that direction sums to its representative.
    std::unordered_map<U64, U32> pair_tags;
    for (unsigned i = 0; i < count; ++i) {
        if (std::popcount(field_tags[i]) < 4 || rank_of_tags(field_tags[i]) < 4) continue;
        ++counts.eligible;
        Quotient quotient;
        SplitChoice choice{};
        bool independent = true;
        for (unsigned d = 0; d < n; ++d) {
            choice[d] = (i / place[d]) % splits[d].atoms.size();
            for (U64 atom : splits[d].atoms[choice[d]]) independent &= quotient.insert(atom);
        }
        if (!independent) continue;
        for (unsigned j = 0; j < 5; ++j) independent &= quotient.insert(multiply[shifts[1 << j]], 1u << j);
        if (!independent) continue;
        ++counts.independent;

        U32 zero = 0;
        pair_tags.clear();
        for (const auto &pair : pairs) {
            if (!(field_tags[i] & (1u << pair.tag))) continue;
            bool matched = true;
            for (unsigned d = 0; d < n; ++d) {
                const auto &options = splits[d].compatible_options[pair.choices[d]];
                if (!std::binary_search(options.begin(), options.end(), choice[d])) {
                    matched = false;
                    break;
                }
            }
            if (!matched) continue;
            if (pair.rank == 1) zero |= 1u << pair.tag;
            for (U64 atom : pair.first_atoms) {
                U64 direction = quotient.subtract(atom).first;
                if (direction) pair_tags[direction] |= 1u << pair.tag;
            }
        }
        bool unresolved = rank_of_tags(zero) >= 4;
        for (auto u = pair_tags.begin(); u != pair_tags.end() && !unresolved; ++u) {
            if (rank_of_tags(zero | u->second) >= 4) {
                unresolved = true;
                break;
            }
            for (auto v = pair_tags.begin(); v != u; ++v) {
                U32 tags = zero | u->second | v->second;
                if (auto third = pair_tags.find(u->first ^ v->first); third != pair_tags.end())
                    tags |= third->second;
                if (rank_of_tags(tags) >= 4) {
                    unresolved = true;
                    break;
                }
            }
        }
        if (unresolved) ++counts.unresolved;
    }
}

} // namespace support16

// Residual codes and their eight-coordinate lifts.

namespace codes {
using Residual = std::array<U32, 7>;

template <unsigned R, unsigned N> std::vector<unsigned> parity_representatives(bool triangle_free) {
    constexpr unsigned max = (1u << R) - 1;
    std::unordered_set<unsigned> visited;
    std::vector<unsigned> representatives;
    unsigned required = 0;
    for (unsigned j = 0; j < R; ++j) required |= 1u << ((1u << j) - 1);

    // Every rank-R check matrix can be put in coordinates containing the units.
    auto enumerate = [&](auto &&enumerate, unsigned column, unsigned points, unsigned count) -> void {
        if (count == N) {
            if (visited.contains(points)) return;
            representatives.push_back(points);
            std::vector<unsigned> queue{points};
            visited.insert(points);
            for (size_t i = 0; i < queue.size(); ++i) {
                unsigned current = queue[i];
                for (unsigned a = 0; a < R; ++a)
                    for (unsigned b = 0; b < R; ++b) {
                        if (a == b) continue;
                        unsigned image = 0;
                        for (unsigned scan = current; scan; scan &= scan - 1) {
                            unsigned v = std::countr_zero(scan) + 1;
                            unsigned w = v ^ (((v >> a) & 1) << b);
                            image |= 1u << (w - 1);
                        }
                        if (visited.insert(image).second) queue.push_back(image);
                    }
            }
            return;
        }
        for (unsigned p = column; p <= max; ++p) {
            unsigned bit = 1u << (p - 1);
            if (required & bit) continue;
            bool valid = true;
            if (triangle_free) {
                for (unsigned scan = points; scan; scan &= scan - 1) {
                    unsigned v = std::countr_zero(scan) + 1;
                    unsigned w = v ^ p;
                    if ((points >> (w - 1)) & 1) {
                        valid = false;
                        break;
                    }
                }
            }
            if (valid) enumerate(enumerate, p + 1, points | bit, count + 1);
        }
    };
    enumerate(enumerate, 1, required, R);
    if (representatives.size() != (triangle_free ? 2 : 4)) invariant_failed();
    return representatives;
}

template <unsigned R> std::array<U32, 6> residual_basis(unsigned mask) {
    std::array<unsigned, R> pivots{};
    std::array<U32, R> expressions{};
    std::array<U32, 6> basis{};
    unsigned size = 0;
    for (unsigned scan = mask, j = 0; scan; scan &= scan - 1, ++j) {
        unsigned x = std::countr_zero(scan) + 1;
        U32 word = 1u << j;
        while (x) {
            unsigned i = std::bit_width(x) - 1;
            if (!pivots[i]) {
                pivots[i] = x;
                expressions[i] = word;
                break;
            }
            x ^= pivots[i];
            word ^= expressions[i];
        }
        if (!x) basis.at(size++) = word;
    }
    if (size != 6) invariant_failed();
    return basis;
}

template <size_t K> std::array<U32, 1 << K> words(const std::array<U32, K> &basis) {
    std::array<U32, 1 << K> result{};
    for (unsigned j = 0; j < K; ++j)
        for (unsigned i = 0; i < (1u << j); ++i) result[(1u << j) + i] = result[i] ^ basis[j];
    return result;
}

template <unsigned R>
std::vector<std::array<unsigned, 64>> label_automorphisms(unsigned parity, const std::array<U32, 6> &basis) {
    std::vector<unsigned> points;
    std::array<unsigned, 1 << R> indices{};
    for (unsigned scan = parity; scan; scan &= scan - 1) {
        unsigned x = std::countr_zero(scan) + 1;
        indices[x] = points.size();
        points.push_back(x);
    }
    const auto code = words(basis);
    std::array<unsigned, 1 << 11> inverse_code{};
    for (unsigned x = 0; x < 64; ++x) inverse_code[code[x]] = x;
    std::vector<std::array<unsigned, 64>> actions;
    std::array<unsigned, 1 << R> map{};
    auto enumerate = [&](auto &&enumerate, unsigned depth, unsigned span) -> void {
        if (depth == R) {
            for (unsigned x : points)
                if (!((parity >> (map[x] - 1)) & 1)) return;
            std::array<unsigned, 6> coordinates{};
            for (unsigned j = 0; j < 6; ++j) {
                unsigned image = 0;
                for (unsigned scan = basis[j]; scan; scan &= scan - 1) {
                    unsigned k = std::countr_zero(scan);
                    image |= 1u << indices[map[points[k]]];
                }
                coordinates[j] = inverse_code[image];
                if (!coordinates[j] || code[coordinates[j]] != image) invariant_failed();
            }
            std::array<unsigned, 64> action{};
            for (unsigned a = 0; a < 64; ++a)
                for (unsigned j = 0; j < 6; ++j) action[a] |= (std::popcount(a & coordinates[j]) & 1) << j;
            actions.push_back(action);
            return;
        }
        for (unsigned p : points) {
            if ((span >> p) & 1) continue;
            unsigned next = span;
            for (unsigned x = 0; x < (1u << depth); ++x) {
                unsigned v = map[x] ^ p;
                next |= 1u << v;
                map[(1u << depth) + x] = v;
            }
            enumerate(enumerate, depth + 1, next);
        }
    };
    enumerate(enumerate, 0, 1);
    if (actions.empty()) invariant_failed();
    return actions;
}

template <unsigned D, typename Process>
void restore(const std::array<U32, 6> &basis, const std::vector<std::array<unsigned, 64>> &actions,
             Process process) {
    constexpr unsigned tail = 15 - D;
    const auto code = words(basis);
    std::vector<std::pair<unsigned, unsigned>> tests;
    for (unsigned x = 1; x < 64; ++x) {
        unsigned wt = std::popcount(code[x]);
        if (wt < D) tests.emplace_back(x, D - wt);
    }
    std::array<unsigned, D> labels{};
    auto enumerate = [&](auto &&enumerate, unsigned depth, unsigned minimum) -> void {
        if (depth == D) {
            for (auto [x, bound] : tests) {
                unsigned w = 0;
                for (unsigned a : labels) w += std::popcount(a & x) & 1;
                if (w < bound || D - w < bound) return;
            }
            for (const auto &action : actions) {
                for (unsigned origin : labels) {
                    std::array<unsigned, D> image{};
                    for (unsigned j = 0; j < D; ++j) image[j] = action[labels[j] ^ origin];
                    std::sort(image.begin(), image.end());
                    if (image < labels) return;
                }
            }
            Residual restored{};
            for (unsigned j = 0; j < 6; ++j) {
                restored[j] = basis[j];
                for (unsigned k = 0; k < D; ++k) restored[j] |= ((labels[k] >> j) & 1) << (tail + k);
            }
            restored[6] = ((1u << D) - 1) << tail;
            process(restored);
            return;
        }
        for (unsigned a = minimum; a < 64; ++a) {
            labels[depth] = a;
            enumerate(enumerate, depth + 1, a);
        }
    };
    enumerate(enumerate, 1, 0);
}

struct LocalCut {
    std::array<unsigned, 3> basis;
    std::vector<unsigned> kernel;
    unsigned support;
};

std::vector<LocalCut> residual_cuts(const std::array<U32, 128> &code, unsigned max_support) {
    std::vector<LocalCut> cuts;
    for (unsigned a = 1; a < 128; ++a)
        for (unsigned b = a + 1; b < 128; ++b) {
            unsigned c = a ^ b;
            if (c < b) continue;
            U32 support = code[a] | code[b];
            for (unsigned d = c + 1; d < 128; ++d) {
                if (d >= (d ^ a) || d >= (d ^ b) || d >= (d ^ c)) continue;
                unsigned n = std::popcount(support | code[d]);
                if (n > max_support) continue;
                LocalCut cut{{a, b, d}, {}, n};
                if (n <= 10) {
                    for (unsigned x = 0; x < 128; ++x)
                        if (!(std::popcount(x & a) % 2 || std::popcount(x & b) % 2 ||
                              std::popcount(x & d) % 2))
                            cut.kernel.push_back(x);
                }
                cuts.push_back(std::move(cut));
            }
        }
    return cuts;
}

U128 position(unsigned x) {
    return U128(1) << x;
}

unsigned first(U128 b) {
    auto lo = U64(b);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(U64(b >> 64));
}
unsigned size(U128 b) {
    return std::popcount(U64(b)) + std::popcount(U64(b >> 64));
}
std::array<U128, 7> translation_masks() {
    std::array<U128, 7> masks{};
    for (unsigned j = 0; j < 7; ++j)
        for (unsigned x = 0; x < 128; ++x)
            if (!((x >> j) & 1)) masks[j] |= position(x);
    return masks;
}
U128 translate(U128 b, unsigned x) {
    static const auto masks = translation_masks();
    for (; x; x &= x - 1) {
        const unsigned j = std::countr_zero(x);
        const unsigned shift = 1u << j;
        const auto mask = masks[j];
        b = ((b & mask) << shift) | ((b >> shift) & mask);
    }
    return b;
}

struct Lift {
    std::array<U128, 128> forbidden{};
    std::array<U128, 128> opposite{};
    std::array<U128, 8> weights{};
    std::array<U128, 128> evaluations{};
    std::array<U32, 128> code;
    std::array<unsigned, 8> labels{};
    struct PlaneCheck {
        std::array<unsigned, 3> basis;
    };
    std::vector<PlaneCheck> potential_planes;
    const std::vector<LocalCut> &cuts;
    U128 differences = ~U128(0);
    U64 leaves = 0, counterexamples = 0;

    static bool is_preferred(std::array<unsigned, 7> w) {
        std::sort(w.begin(), w.end());
        return w == std::array<unsigned, 7>{8, 8, 8, 8, 10, 10, 12};
    }

    Lift(const std::array<U32, 128> &code, const std::vector<LocalCut> &cuts) : code(code), cuts(cuts) {
        for (const auto &cut : cuts) {
            U128 points = 0;
            for (unsigned x : cut.kernel) points |= position(x);
            if (cut.support == 9) {
                differences &= ~points;
            } else if (cut.support == 10) {
                for (unsigned v : cut.kernel) forbidden[v] |= points;
            }
        }
        for (unsigned x = 0; x < 128; ++x) {
            opposite[x] = translate(differences, x);
            unsigned w = std::popcount(code[x]);
            if (x && w < 8) weights[w] |= position(x);
            for (unsigned a = 0; a < 128; ++a)
                if (std::popcount(a & x) & 1) {
                    evaluations[a] |= position(x);
                }
        }
        for (unsigned x = 1; x < 128; ++x)
            for (unsigned y = x + 1; y < 128; ++y) {
                unsigned z = x ^ y;
                if (z < y) continue;
                if (std::popcount(code[x] | code[y]) != 8) continue;
                potential_planes.push_back({{x, y, z}});
            }
    }

    U128 at_least(const std::array<U128, 4> &count, unsigned n) {
        U128 greater = 0, equal = ~U128(0);
        for (int j = 3; j >= 0; --j) {
            if ((n >> j) & 1)
                equal &= count[j];
            else {
                greater |= equal & count[j];
                equal &= ~count[j];
            }
        }
        return greater | equal;
    }

    void inspect() {
        ++leaves;
        std::array<unsigned, 256> weight{};
        weight[128] = 8;
        for (unsigned x = 1; x < 128; ++x) {
            unsigned w = 0;
            for (unsigned a : labels) w += std::popcount(a & x) & 1;
            const unsigned r = std::popcount(code[x]);
            weight[x] = r + w;
            weight[128 + x] = r + 8 - w;
            if (weight[x] < 8 || weight[128 + x] < 8) invariant_failed();
        }
        for (const auto &plane : potential_planes) {
            const auto [a, b, c] = plane.basis;
            if (is_preferred({8, weight[a], weight[b], weight[c], weight[a ^ 128], weight[b ^ 128],
                              weight[c ^ 128]})) {
                return;
            }
        }
        for (const auto &cut : cuts) {
            const auto [a, b, c] = cut.basis;
            std::array<unsigned, 8> number{};
            for (unsigned p : labels) {
                unsigned v = (std::popcount(p & a) & 1) | ((std::popcount(p & b) & 1) << 1) |
                             ((std::popcount(p & c) & 1) << 2);
                ++number[v];
            }
            for (unsigned v = 0; v < 8; ++v) {
                unsigned support = cut.support + 8 - number[v];
                if (support <= 15) return;
                if (support != 16) continue;
                unsigned x = a | ((v & 1) << 7);
                unsigned y = b | ((v & 2) << 6);
                unsigned z = c | ((v & 4) << 5);
                if (is_preferred({weight[x], weight[y], weight[z], weight[x ^ y], weight[x ^ z],
                                  weight[y ^ z], weight[x ^ y ^ z]})) {
                    return;
                }
            }
        }
        ++counterexamples;
        if (counterexamples <= 3) {
            std::osyncstream out(std::cout);
            out << "uncovered code";
            for (unsigned j = 0; j < 7; ++j) {
                U32 row = code[1 << j];
                for (unsigned k = 0; k < 8; ++k) row |= ((labels[k] >> j) & 1) << (15 + k);
                out << " " << row;
            }
            out << " " << (255u << 15) << std::endl;
        }
    }

    void descend(unsigned depth, U128 eligible, std::array<U128, 4> count) {
        if (depth == 8) {
            inspect();
            return;
        }
        if (!(differences & 1) && depth + size(eligible) < 8) return;
        while (eligible) {
            unsigned label = first(eligible);
            const U128 repeat = eligible;
            eligible &= eligible - 1;
            auto next = count;
            U128 carry = evaluations[label];
            for (unsigned j = 0; j < 4; ++j) {
                U128 new_carry = next[j] & carry;
                next[j] ^= carry;
                carry = new_carry;
            }
            bool valid = true;
            for (unsigned w = 4; w <= 7 && w < depth + 1; ++w) {
                if (!weights[w]) continue;
                U128 bad = at_least(next, w + 1) | ~at_least(next, depth + 1 - w);
                if (bad & weights[w]) {
                    valid = false;
                    break;
                }
            }
            if (!valid) continue;
            labels[depth] = label;
            U128 follow = repeat & opposite[label];
            for (unsigned i = 0; i < depth && follow; ++i) {
                const unsigned x = labels[i];
                follow &= ~translate(forbidden[x ^ label], x);
            }
            descend(depth + 1, follow, next);
        }
    }
};

} // namespace codes

template <class Work> void parallel_for(unsigned count, unsigned threads, Work work) {
    if (threads == 1) {
        for (unsigned i = 0; i < count; ++i) work(i);
        return;
    }

    std::atomic<unsigned> next{0};
    std::atomic<bool> failed{false};
    std::vector<std::jthread> workers;
    for (unsigned j = 0; j < std::min(count, threads); ++j) {
        workers.emplace_back([&] {
            while (!failed) {
                unsigned i = next.fetch_add(1, std::memory_order_relaxed);
                if (i >= count) return;
                try {
                    work(i);
                } catch (const std::exception &e) {
                    std::osyncstream(std::cerr) << "Check failed: " << e.what() << '\n';
                    failed = true;
                } catch (...) {
                    failed = true;
                }
            }
        });
    }
    workers.clear();
    if (failed) throw std::runtime_error("worker did not complete");
}

void require(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

void check_witness() {
    constexpr std::array<std::pair<U8, U8>, 24> witness{
        {{49, 216},  {240, 197}, {193, 29}, {239, 144}, {80, 134},  {191, 22},  {13, 152}, {230, 17},
         {235, 137}, {43, 41},   {166, 65}, {141, 104}, {248, 145}, {224, 58},  {24, 171}, {65, 204},
         {252, 54},  {189, 250}, {62, 18},  {184, 86},  {134, 68},  {127, 136}, {68, 36},  {59, 172}}};
    for (unsigned x = 0; x < 256; ++x)
        for (unsigned y = 0; y < 256; ++y) {
            U8 result = 0;
            for (auto [form, coefficient] : witness)
                if (dot(x, form) && dot(y, form)) result ^= coefficient;
            require(result == product[x][y], "24-product witness");
        }
    std::cout << "Witness: 65,536 ordered pairs checked\n" << std::flush;
}

void check_code_reduction(unsigned threads) {
    using namespace codes;
    std::vector<Residual> residuals;
    auto keep = [&](Residual basis) {
        const auto code = words(basis);
        for (unsigned x = 1; x < 128; ++x)
            for (unsigned y = x + 1; y < 128; ++y)
                if (std::popcount(code[x] | code[y]) <= 7) return;
        for (const auto &cut : residual_cuts(code, 8))
            if (cut.support <= 8) return;
        residuals.push_back(basis);
    };
    for (unsigned mask : parity_representatives<5, 11>(true)) {
        auto basis = residual_basis<5>(mask);
        restore<4>(basis, label_automorphisms<5>(mask, basis), keep);
    }
    require(residuals.size() == 12, "distance-four residual count");
    for (unsigned mask : parity_representatives<4, 10>(false)) {
        auto basis = residual_basis<4>(mask);
        restore<5>(basis, label_automorphisms<4>(mask, basis), keep);
    }
    require(residuals.size() == 41, "distance-five residual count");
    std::atomic<U64> lifts{0};
    parallel_for(residuals.size(), threads, [&](unsigned i) {
        const auto code = words(residuals[i]);
        const auto cuts = residual_cuts(code, 16);
        Lift lift(code, cuts);
        lift.descend(1, lift.differences, {});
        require(lift.counterexamples == 0, "uncovered code lift");
        lifts += lift.leaves;
    });
    require(lifts == 103567, "completed lift count");
    std::cout << "Code reduction: 41 residuals, " << lifts << " completed lifts\n" << std::flush;
}

void check_support_14(unsigned threads) {
    const auto cuts = make_cuts();
    require(cuts.size() == 53, "unmarked cut count");
    std::atomic<U64> ordinary{0}, cap{0}, configurations{0};
    parallel_for(cuts.size(), threads, [&](unsigned i) {
        auto counts = search_cut(cuts[i], [&](U8 y, U8 z, const auto &groups) {
            support14::Groups matrices{};
            for (unsigned j = 0; j < 7; ++j) matrices[j] = groups[j].matrix;
            const auto checked = support14::check_cut(y, z, matrices);
            require(checked.unresolved == 0, "fourteen-coordinate extension");
            ordinary += checked.ordinary;
            cap += checked.special;
        });
        configurations += counts;
    });
    require(configurations == 227 && ordinary == 493290 && cap == 3159, "fourteen-coordinate census");
    std::cout << "Support 14: " << configurations << " configurations, " << ordinary << " ordinary splits, "
              << cap << " affine-hyperplane splits\n"
              << std::flush;
}

void check_support_15(unsigned threads, int kind) {
    auto parameters = kind == 9 ? odd_parameters() : type_parameters(kind);
    const unsigned expected_cases = kind == 10 ? 1056 : 347;
    const unsigned expected_configurations = kind == 12 ? 898 : kind == 10 ? 299380 : 1091735;
    const unsigned expected_candidates = kind == 12 ? 9 : kind == 10 ? 699 : 3154;
    require(parameters.size() == expected_cases, "fifteen-coordinate case count");
    std::atomic<U64> configurations{0}, candidates{0};
    parallel_for(parameters.size(), threads, [&](unsigned i) {
        const auto [y, z] = parameters[i];
        U64 count = 0, passed = 0;
        auto test = [&](const Restriction &restriction, int profile) {
            ++count;
            auto branch = [&](bool deficient, bool project_columns) {
                WeightedCensus rank2;
                unsigned dim = rank2.evaluate_branch(restriction, deficient, project_columns);
                if (!dim) return;
                WeightedCensus rank3;
                rank3.max_rank = 3;
                rank3.threshold = dim <= 3 ? 5 : 4;
                rank3.evaluate_branch(restriction, deficient, project_columns);
                if (!rank3.passed) return;
                ++passed;
                ExtensionExact exact;
                exact.evaluate(restriction, deficient, project_columns);
                require(exact.unhandled == 0 && exact.success == 0, "fifteen-coordinate extension");
            };
            if (profile == 9 && rank_at_most(restriction.map[3], 2)) {
                branch(true, true);
                branch(true, false);
            } else {
                branch(false, false);
            }
        };
        if (kind == 9)
            odd_weighted(y, z, test);
        else
            weighted(y, z, kind, test);
        configurations += count;
        candidates += passed;
    });
    require(configurations == expected_configurations && candidates == expected_candidates,
            "fifteen-coordinate census");
    std::cout << "Support 15, weight " << kind << " profile: " << parameters.size() << " cases, "
              << configurations << " configurations, " << candidates << " exact extension checks\n"
              << std::flush;
}

template <bool Affine> void check_support_16(unsigned threads) {
    using namespace field_symmetry;
    const auto parameters = marked_pairs(Affine);
    std::array<std::vector<tight_line::Line>, 256> lines;
    if constexpr (!Affine) {
        const auto images = tight_line::four_spaces();
        std::array<bool, 256> needed{};
        for (auto [y, z] : parameters) needed[y] = true;
        parallel_for(256, threads, [&](unsigned i) {
            if (needed[i]) lines[i] = tight_line::lines(i, true, images);
        });
    }
    std::cout << "Checking support 16, " << (Affine ? "tight affine plane" : "tight line") << '\n'
              << std::flush;
    std::atomic<U64> configurations{0}, candidates{0}, splits{0};
    parallel_for(parameters.size(), threads, [&](unsigned i) {
        const auto [y, z] = parameters[i];
        U64 count = 0, passed = 0, independent = 0;
        auto test = [&](const Restriction &restriction) {
            ++count;
            rank_two::Census screen;
            screen.evaluate(restriction);
            if (!screen.passed) return;
            ++passed;
            support16::Counters exact;
            support16::examine(restriction, exact);
            require(exact.unresolved == 0, "sixteen-coordinate extension");
            independent += exact.independent;
        };
        if constexpr (Affine) {
            tight_affine::enumerate(
                y, z, [&](const std::array<U64, 7> &groups) { test({U8(1 ^ y), U8(1 ^ z), groups}); });
        } else {
            tight_line::enumerate(lines[y], z,
                                  [&](const auto &line, const auto &a, const auto &b, const auto &c) {
                                      test({y, z, tight_line::restriction(y, z, line, a, b, c)});
                                  });
        }
        configurations += count;
        candidates += passed;
        splits += independent;
        static std::atomic<unsigned> done{0};
        unsigned n = ++done;
        if (n % 100 == 0)
            std::osyncstream(std::cerr) << (Affine ? "Affine " : "Line ") << n << "/" << parameters.size()
                                        << " cases, " << configurations << " configurations" << std::endl;
    });
    require(configurations == (Affine ? 10318332 : 64940051) && candidates == (Affine ? 0 : 19933) &&
                splits == (Affine ? 0 : 1080497),
            "sixteen-coordinate census");
    std::cout << "Support 16, " << (Affine ? "tight affine plane" : "tight line") << ": " << parameters.size()
              << " cases, " << configurations << " configurations, " << candidates << " candidates, "
              << splits << " independent splits\n"
              << std::flush;
}

int main(int argc, char **argv) {
    try {
        unsigned threads = 1;
        if (argc == 2) {
            std::string_view input(argv[1]);
            auto [end, error] = std::from_chars(input.data(), input.data() + input.size(), threads);
            require(error == std::errc{} && end == input.data() + input.size() && threads,
                    "thread count must be a positive integer");
        } else
            require(argc == 1, "usage: gf256-lb24 [threads]");
        setup();
        make_four_orbits();
        require(four_orbits.size() == 791, "four-space dilation orbit count");
        check_witness();
        check_code_reduction(threads);
        check_support_14(threads);
        for (int kind : {12, 10, 9}) check_support_15(threads, kind);
        check_support_16<false>(threads);
        check_support_16<true>(threads);
        std::cout << "PASS\n";
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        std::cout << "FAIL\n";
        return 1;
    }
}
