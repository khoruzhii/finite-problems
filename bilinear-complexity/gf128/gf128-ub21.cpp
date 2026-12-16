// Search for a symmetric rank-21 decomposition of multiplication in GF(2^7).
// C++20 companion to the record by Kirill Khoruzhii, Jakob Moosbauer, and Isaac Wood, v1.
//
// Build: g++ -std=c++20 -O3 gf128-ub21.cpp -o gf128-ub21
// Usage: ./gf128-ub21
// Prints U = V and W, separated by a blank line. Columns use the power basis
// 1, t, ..., t^6 modulo t^7+t+1.

#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <utility>
#include <vector>

using U32 = std::uint32_t;
using Forms = std::vector<int>;
constexpr int degree = 7, target = 21, quotient_dim = target - degree;
constexpr int forms = (1 << degree)-1;
constexpr int matrix_bits = degree*(degree+1)/2;

int multiply(int a, int b) {
    int c = 0;
    for (; b; b >>= 1) {
        if (b&1) c ^= a;
        a <<= 1;
        if (a >> degree) a ^= 0b10000011;
    }
    return c;
}

struct Span {
    std::array<U32,matrix_bits> pivot{}, label{};
    int rank = 0;

    U32 reduce(U32 x, U32* coefficients = nullptr) const {
        U32 c = 0;
        for (int i = std::bit_width(x)-1; i >= 0; --i) {
            if (!(x >> i & 1)) continue;
            x ^= pivot[i];
            c ^= label[i];
        }
        if (coefficients) *coefficients = c;
        return x;
    }

    bool add(U32 x) {
        U32 c;
        x = reduce(x,&c);
        if (!x) return false;
        int i = std::bit_width(x)-1;
        pivot[i] = x;
        label[i] = c ^ (U32{1} << rank++);
        return true;
    }
};

struct Search {
    std::array<U32,forms+1> square{}, projection{};
    std::array<U32,degree> slice{};
    std::mt19937 rng{3108};

    Search() {
        // Pack the upper triangle of a symmetric matrix into 28 bits.
        int bit = 0;
        for (int i = 0; i < degree; ++i)
            for (int j = i; j < degree; ++j, ++bit) {
                int product = multiply(1 << i,1 << j);
                for (int k = 0; k < degree; ++k)
                    if (product >> k & 1) slice[k] |= U32{1} << bit;
                for (int a = 1; a <= forms; ++a)
                    if ((a >> i) & (a >> j) & 1) square[a] |= U32{1} << bit;
            }
        Span slices;
        for (U32 s : slice) slices.add(s);
        for (int a = 1; a <= forms; ++a) projection[a] = slices.reduce(square[a]);
    }

    void shuffle(Forms& points) {
        for (int n = int(points.size()); n > 1; --n)
            std::swap(points[n-1],points[rng()%n]);
    }

    Forms basis_of(const Forms& points) const {
        Span space;
        Forms basis;
        for (int a : points)
            if (space.add(projection[a])) {
                basis.push_back(a);
                if (space.rank == quotient_dim) break;
            }
        return basis;
    }

    void move(Forms& basis) {
        bool explore = rng()%3 == 0;
        int best = 0, remove = 0, insert = 0, ties = 0;
        for (int i = 0; i < quotient_dim; ++i) {
            Span kept;
            for (int j = 0; j < quotient_dim; ++j)
                if (j != i) kept.add(projection[basis[j]]);
            U32 old = kept.reduce(projection[basis[i]]);

            // Over F2 each new direction adds exactly one coset to the kept space.
            std::map<U32,Forms> cosets;
            for (int a = 1; a <= forms; ++a)
                cosets[kept.reduce(projection[a])].push_back(a);
            const Forms& inside = cosets[0];
            Span base;
            for (int a : inside) base.add(square[a]);
            for (const auto& [remainder,points] : cosets) {
                if (!remainder || remainder == old) continue;
                Span span = base;
                for (int a : points) span.add(square[a]);
                if (span.rank == target) {
                    basis[i] = points.front();
                    return;
                }
                // The projected span has dimension 14, so rank - 14
                // counts the dimensions recovered in the slice space.
                int score = 12*(span.rank-quotient_dim) + int(inside.size()+points.size());
                if (score < best || (explore && rng()%7)) continue;
                if (score > best) ties = 0;
                best = score;
                if (rng()%++ties == 0) {
                    remove = i;
                    insert = points.front();
                }
            }
        }
        if (insert) basis[remove] = insert;
    }

    void print(const Forms& u, const Span& span) const {
        Forms w(target);
        for (int k = 0; k < degree; ++k) {
            U32 c;
            span.reduce(slice[k],&c);
            for (int i = 0; i < target; ++i) w[i] |= (c >> i & 1) << k;
        }
        auto matrix = [](const Forms& rows) {
            for (int a : rows)
                for (int j = 0; j < degree; ++j)
                    std::cout << (a >> j & 1) << (j == degree-1 ? '\n' : ' ');
        };
        matrix(u);
        std::cout << '\n';
        matrix(w);
    }

    int run() {
        // Input masks from the symmetric 22-product CRT construction.
        const Forms crt{64,1,2,3,85,42,127,109,54,91,105,58,116,83,29,78,57,114,92,75,101,46};
        for (int restart = 0; restart < 2000; ++restart) {
            Forms points = crt;
            if (rng()%4 == 0) {
                points.resize(forms);
                std::iota(points.begin(),points.end(),1);
            }
            shuffle(points);
            Forms basis = basis_of(points);
            for (int step = 0; step < 50; ++step) {
                Span quotient, span;
                for (int a : basis) quotient.add(projection[a]);
                Forms inside, independent;
                for (int a = 1; a <= forms; ++a)
                    if (!quotient.reduce(projection[a])) {
                        inside.push_back(a);
                        if (span.add(square[a])) independent.push_back(a);
                    }
                if (span.rank == target) {
                    print(independent,span);
                    return 0;
                }
                shuffle(inside);
                basis = basis_of(inside);
                move(basis);
            }
        }
        return 1;
    }
};

int main() { return Search{}.run(); }
