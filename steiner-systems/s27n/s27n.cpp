// Generate S(2,7,n). Run s27n N to print one septad per line.
// C++20 program by Kirill Khoruzhii, Dec 12 2026, v1.
// Labels are zero-based, increasing within each line, and comma-separated.

#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iterator>
#include <map>
#include <numeric>
#include <span>
#include <set>
#include <string_view>
#include <unordered_map>
#include <vector>

using U8 = std::uint8_t;
using U16 = std::uint16_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using PointBlock = std::array<U64, 7>;
using Emit = std::function<void(const PointBlock&)>;
using Block = std::array<U16, 7>;
using Blocks = std::vector<Block>;

using ArrayRow = std::array<U64, 13>;
using VisitRow = std::function<void(const ArrayRow&)>;

void td(int k, U64 q, const VisitRow& visit);
Blocks field_design(int n);

constexpr Block bases925[] = {
    {0,1,6,44,155,108,145},{0,10,23,662,514,340,784},{0,26,8,478,700,921,255},{0,2,9,273,865,536,610},
    {0,20,16,584,399,217,772},{0,15,12,327,845,431,727},{0,87,352,893,606,769,734},
    {0,124,796,227,532,214,438},{0,51,658,475,186,417,544},{0,162,510,697,741,713,618},
    {0,86,342,904,623,754,732},{0,123,786,238,549,199,436},{0,81,366,922,392,849,868},
    {0,118,810,256,577,331,276},{0,203,439,542,405,831,873},{0,758,735,616,590,313,281},
    {0,46,645,456,376,837,859},{0,157,497,678,561,319,267},{0,41,632,474,283,573,328},
    {0,152,484,696,875,388,846},{0,200,409,538,260,565,322},{0,755,705,612,852,380,840},
};
constexpr U16 bases1387[][2] = {
    {166,750},{231,665},{53,420},{65,67},{265,670},{335,647},{441,642},{55,155},{355,599},{89,135},
    {124,143},
};
constexpr int seeds715[][6] = {
    {1,1,0,7,9,0},{2,5,0,7,4,0},{2,0,0,7,13,2},{1,1,0,2,0,1},{1,2,0,2,4,2},{1,5,0,2,3,0},{1,4,0,2,2,1},
    {1,3,0,2,11,0},{1,10,0,4,0,1},{1,11,0,2,9,1},{2,1,0,4,12,0},{2,14,0,7,7,2},{1,0,0,4,4,2},{4,8,0,7,1,1},
    {1,14,0,7,12,0},{2,8,0,4,7,2},{4,3,0,7,13,0},{1,6,0,7,4,2},
};
constexpr int resolution715[][7] = {
    {1,5,1,8,3,0,-1},{2,7,1,12,1,2,-1},{3,8,1,2,0,2,-1},{9,10,5,10,0,2,-1},{11,13,1,2,0,0,-1},
    {12,14,7,9,0,2,-1},{0,4,5,10,0,1,0},{4,6,5,9,3,1,1},{6,0,5,10,0,1,1},
};
constexpr int short799[][9] = {
    {3,2,0,504,170,337,591,257,424},{1,1,0,207,418,572,291,502,656},{1,1,0,183,370,560,267,454,644},
    {2,2,0,180,362,553,183,365,556},{4,3,0,12,99,649,568,224,311},{4,3,0,48,135,157,76,656,575},
};
constexpr int full799[][6] = {
    {231,382,584,294,496,659},{180,361,554,111,142,104},{209,416,575,303,438,621},{240,397,542,9,7,5},
    {185,368,563,249,399,546},{220,355,538,233,380,587},{219,358,536,174,340,515},{15,34,56,393,523,197},
    {40,79,70,200,395,521},{12,24,48,247,406,544},{180,360,552,231,378,585},{197,392,527,237,375,582},
    {36,73,62,558,184,371},{39,82,68,318,460,671},{228,373,578,627,334,488},{186,364,563,285,475,605},
};
constexpr int bundles799[][4][2] = {
    {{6,5},{43,0},{7,7},{8,3}},{{32,1},{36,0},{30,1},{31,1}},{{25,4},{39,1},{24,2},{26,6}},
    {{21,0},{29,5},{27,7},{28,3}},{{3,1},{14,7},{12,3},{13,5}},{{17,0},{37,0},{15,0},{16,0}},
    {{34,1},{38,0},{33,1},{35,1}},{{9,0},{20,1},{0,0},{18,0}},{{23,0},{41,1},{1,0},{19,0}},
    {{4,1},{47,1},{5,0},{45,1}},{{10,0},{40,0},{-1,0},{-1,0}},{{22,0},{42,1},{44,1},{46,0}},
    {{2,0},{11,0},{-1,0},{-1,0}},
};
constexpr int scalars805[] = {9,6};
constexpr int seeds805[][13] = {
    {0,0,1,2,3,4,5,1,30,106,6,55,67},{85,1,1,1,2,2,4,0,110,54,85,84,32},
    {101,1,2,4,5,5,5,0,103,111,55,36,53},{58,2,2,3,3,4,4,0,9,18,58,63,94},{10,0,1,2,3,4,5,0,2,76,39,70,92},
    {66,0,1,2,3,4,5,0,6,52,112,83,29},
};
constexpr int seeds1135[][4] = {
    {4,4,2,4},{2,2,2,4},{1,0,0,1},{3,7,1,0},{0,2,2,1},{5,0,2,0},{6,2,1,2},{7,0,2,0},{1,4,2,2},{3,2,0,4},
    {0,6,0,4},{5,0,1,0},{6,5,0,1},{7,0,1,1},{4,7,0,4},{2,4,0,1},{0,5,1,4},{5,0,0,0},{6,4,2,2},{7,0,0,3},
    {4,7,1,1},{2,4,1,0},{1,3,1,1},{3,0,2,0},
};
constexpr int sites1555[][6] = {
    {1,6,36,2,12,29},{3,15,37,10,38,41},{18,4,7,17,13,31},{22,24,42,16,35,14},{5,9,19,34,25,27},
    {30,11,28,32,21,33},{8,23,39,20,40,26},
};
constexpr int heights1555[][6] = {
    {0,0,0,0,0,0},{0,2,2,4,1,3},{0,2,2,4,1,3},{0,2,2,4,1,3},{0,2,0,4,3,1},{0,2,0,4,3,1},{0,2,0,4,3,1},
};
constexpr int hexads1645[][6] = {
    {2,10,15,1,20,26},{5,22,19,17,13,35},{5,34,13,7,19,33},{6,5,8,19,23,13},{9,10,16,26,12,1},
    {11,14,36,29,27,31},
};
constexpr int ordinary1645[][7][2] = {
    {{0,1},{6,4},{23,4},{8,4},{18,0},{32,0},{24,0}},{{0,0},{2,4},{20,4},{15,4},{21,3},{25,3},{28,3}},
    {{0,1},{5,3},{13,3},{19,3},{9,0},{16,0},{12,0}},{{0,0},{6,3},{23,3},{8,3},{11,2},{36,2},{27,2}},
    {{0,0},{3,2},{30,2},{4,2},{2,1},{20,1},{15,1}},{{0,1},{1,5},{10,5},{26,5},{3,3},{30,3},{4,3}},
};
constexpr int lengths1765[] = {7,6,7,6,7,6,7,7,7,6,6,7,6,6,6,6,7,7};
constexpr int seeds1765[][7][5] = {
    {{1,0,0,0,1},{3,0,1,0,1},{9,0,2,1,1},{2,0,0,2,0},{6,0,0,2,0},{5,0,0,2,0},{0,0,0,0,0}},
    {{4,0,0,0,0},{12,0,1,0,0},{10,0,2,1,0},{7,0,1,2,1},{8,0,0,0,1},{11,0,2,0,1},{0,0,0,0,0}},
    {{2,0,0,2,1},{6,0,1,2,1},{5,0,2,0,1},{4,0,0,2,0},{12,0,0,2,0},{10,0,0,2,0},{0,0,0,0,0}},
    {{1,0,1,0,1},{3,0,0,1,1},{9,0,2,1,1},{7,0,0,2,0},{8,0,1,2,0},{11,0,2,0,0},{0,0,0,0,0}},
    {{1,0,2,0,1},{3,0,0,2,1},{9,0,1,2,1},{7,0,2,1,0},{8,0,2,0,0},{11,0,2,2,0},{0,0,0,0,0}},
    {{1,0,0,0,0},{3,0,1,0,0},{9,0,2,1,0},{2,0,2,2,0},{6,0,0,1,0},{5,0,1,1,0},{0,0,0,0,0}},
    {{1,1,0,0,0},{3,2,0,0,0},{9,4,0,0,0},{2,3,0,0,1},{6,6,1,0,1},{5,5,2,1,1},{0,0,0,0,0}},
    {{1,1,0,1,1},{3,2,1,1,1},{9,4,2,2,1},{2,3,1,0,0},{6,6,1,1,0},{5,5,1,2,0},{0,0,0,0,0}},
    {{1,1,1,0,1},{3,2,2,1,1},{9,4,0,0,1},{4,6,2,2,0},{12,5,2,1,0},{10,3,2,0,0},{0,0,0,0,0}},
    {{1,3,1,0,0},{3,6,2,1,0},{9,5,0,0,0},{7,1,0,0,1},{8,2,2,0,1},{11,4,1,2,1},{0,0,0,0,0}},
    {{1,1,1,0,1},{3,2,0,1,1},{9,4,2,1,1},{2,3,0,2,0},{6,6,1,2,0},{5,5,2,0,0},{0,0,0,0,0}},
    {{2,1,1,0,1},{6,2,2,1,1},{5,4,0,0,1},{7,6,0,1,0},{8,5,0,1,0},{11,3,0,1,0},{0,0,0,0,0}},
    {{2,1,1,0,0},{6,2,2,1,0},{5,4,0,0,0},{4,3,2,2,1},{12,6,1,1,1},{10,5,0,2,1},{0,0,0,0,0}},
    {{1,3,1,0,1},{3,6,0,1,1},{9,5,2,1,1},{4,4,2,0,0},{12,1,0,2,0},{10,2,1,2,0},{0,0,0,0,0}},
    {{2,3,1,0,1},{6,6,0,1,1},{5,5,2,1,1},{4,2,0,0,0},{12,4,1,0,0},{10,1,2,1,0},{0,0,0,0,0}},
    {{1,1,0,0,0},{3,2,1,0,0},{9,4,2,1,0},{2,6,2,2,1},{6,5,1,1,1},{5,3,0,2,1},{0,0,0,0,0}},
    {{2,1,2,1,1},{6,2,0,0,1},{5,4,1,0,1},{7,6,0,2,1},{8,5,1,2,1},{11,3,2,0,1},{0,0,0,0,0}},
    {{1,3,1,1,0},{3,6,1,2,0},{9,5,1,0,0},{4,2,1,0,0},{12,4,1,1,0},{10,1,1,2,0},{0,0,0,0,0}},
};
constexpr int abelColumns[][12] = {
    {0,9,9,0,9,9,9,0,0,0,9,0},{0,6,9,9,0,15,12,12,3,6,3,15},{0,9,8,11,14,1,10,15,16,1,6,2},
    {0,2,9,2,11,17,3,13,12,16,7,1},{0,7,0,9,6,14,9,7,14,11,11,5},{0,0,4,3,9,3,12,17,4,16,15,13},
    {0,9,2,8,4,16,6,17,9,3,14,14},
};
template<class T = U16> std::array<T, 7> block(auto label) {
    std::array<T, 7> result;
    for (int i = 0; i < 7; ++i) result[i] = T(label(i));
    return result;
}

void add_hexad(Blocks& out, int apex, auto label) {
    Block result;
    for (int i = 0; i < 6; ++i) result[i] = U16(label(i));
    result[6] = U16(apex);
    out.push_back(result);
}

void append(Blocks& out, const auto& rows, auto label) {
    for (const Block& row : rows)
        out.push_back(block([&](int i) { return label(row[i]); }));
}

int binary_product(int x, int y, int polynomial) {
    int result = 0;
    int q = int(std::bit_floor(unsigned(polynomial)));
    while (y) {
        if (y & 1) result ^= x;
        x <<= 1;
        if (x & q) x ^= polynomial;
        y >>= 1;
    }
    return result;
}

int f8(int x, int y) { return binary_product(x, y, 11); }

struct Field {
    int order, characteristic, reduction;

    explicit Field(int q) : order(q), characteristic(q), reduction(0) {
        switch (q) {
            case 8: characteristic = 2; reduction = 3; break;
            case 9: characteristic = 3; reduction = 2; break;
            case 16: characteristic = 2; reduction = 3; break;
            case 27: characteristic = 3; reduction = 5; break;
        }
    }

    int add(int x, int y) const {
        if (characteristic == 2) return x ^ y;
        int sum = 0;
        for (int place = 1; place < order; place *= characteristic)
            sum += ((x / place + y / place) % characteristic) * place;
        return sum;
    }

    int multiply(int x, int y) const {
        if (characteristic == order) return x*y % order;
        if (characteristic == 2) return binary_product(x, y, order + reduction);
        int value = 0;
        while (y) {
            for (int j = 0; j < y % characteristic; ++j) value = add(value, x);
            int carry = x / (order / characteristic);
            x = x * characteristic % order;
            for (int j = 0; j < carry; ++j) x = add(x, reduction);
            y /= characteristic;
        }
        return value;
    }
};

Blocks transversal(int q) {
    Field f(q);
    Blocks rows;
    for (int slope = 0; slope < q; ++slope)
        for (int intercept = 0; intercept < q; ++intercept)
            rows.push_back(block([&](int i) { return f.add(intercept, f.multiply(i, slope)); }));
    return rows;
}

Blocks abel18() {
    constexpr int slopes[][2] = {{0,0},{0,1},{1,0},{2,1},{2,2},{1,2},{0,2}};
    Blocks rows;
    for (int s = 0; s < 12; ++s) for (int t = 0; t < 3; ++t)
        for (int u = 0; u < 3; ++u) for (int v = 0; v < 3; ++v)
            rows.push_back(block([&](int i) {
                int x = abelColumns[i][s];
                return 9*(x/9) + 3*((x/3 + slopes[i][0]*t + u)%3) +
                       (x + slopes[i][1]*t + v)%3;
            }));
    return rows;
}

Blocks plane49() {
    Blocks rows;
    for (const Block& row : transversal(7))
        rows.push_back(block([&](int i) { return 7*i + row[i]; }));
    for (int x = 0; x < 7; ++x)
        rows.push_back(block([&](int i) { return 7*x + i; }));
    return rows;
}

Blocks filling175() {
    constexpr int bases175[][7] = {{0,10,31,104,126,414,446},{0,11,20,224,236,304,346},
                                   {0,13,113,120,202,314,422},{0,23,102,242,323,340,424}};
    Blocks rows;
    for (int a = 0; a < 25; ++a)
        rows.push_back(block([&](int i) { return 7*a+i; }));
    for (const auto& base : bases175) for (int a = 0; a < 5; ++a)
        for (int b = 0; b < 5; ++b) for (int c = 0; c < 7; ++c)
            rows.push_back(block([&](int i) {
                int x = base[i];
                return 35*((x/100+a)%5) + 7*((x/10+b)%5) + (x%10+c)%7;
            }));
    return rows;
}

// Map a local design onto an ordinary group and a set of special points.
void place(Blocks& out, const auto& local, int start, int ordinary, int shared,
           int private_count = 0, int private_start = 0) {
    append(out, local, [&](int x) {
        if (x < ordinary) return start+x;
        x -= ordinary;
        return x < private_count ? private_start+x : shared+x-private_count;
    });
}


// Kovaľ's published S(2,7,127) with its original point labels.
// https://doi.org/10.5281/zenodo.25012500
Blocks koval127() {
    constexpr Block bases[] = {
    {0,1,2,3,4,5,6},
    {0,7,8,45,48,99,108},
    {0,15,22,91,102,107,117},
    {0,17,31,34,39,47,52},
    {0,23,37,71,83,90,114},
    {0,51,70,72,76,78,85},
    {7,18,34,56,86,93,125},
    {15,20,52,62,82,100,125},
    {71,78,97,102,103,115,125}
    };
    constexpr U8 permutations[][127] = {
    {0,1,2,3,4,5,6,8,7,11,12,9,10,14,13,18,21,25,15,26,29,16,30,32,34,17,19,36,38,20,22,40,23,41,24,43,27,44,28,61,31,33,66,35,37,45,52,53,48,55,56,57,46,47,62,49,50,51,58,59,60,39,54,63,64,65,42,69,70,67,68,73,77,71,80,81,84,72,87,88,74,75,90,92,76,95,96,78,79,98,82,100,83,103,104,85,86,106,89,108,91,111,112,93,94,114,97,115,99,118,119,101,102,121,105,107,122,123,109,110,125,113,116,117,126,120,124},
    {1,2,3,4,5,6,0,7,9,10,12,13,14,8,11,20,17,27,28,29,23,24,25,35,37,44,38,31,33,41,34,42,43,50,36,39,40,47,32,48,49,56,45,46,53,54,64,66,51,59,61,16,65,55,15,60,52,22,68,70,62,63,19,67,69,57,58,21,18,30,26,88,106,98,77,72,103,96,95,85,87,78,79,113,92,114,105,84,76,97,89,108,102,101,111,104,94,93,86,116,118,119,110,91,100,121,83,75,107,124,126,125,120,99,112,82,71,73,117,123,122,109,74,80,81,115,90}
    };
    std::set<Block> seen;
    Blocks rows;
    auto visit = [&](Block b) {
        std::ranges::sort(b);
        if (seen.insert(b).second) rows.push_back(b);
    };
    for (Block b : bases) visit(b);
    for (std::size_t j = 0; j < rows.size(); ++j)
        for (const auto& p : permutations)
            visit(block([&](int i) { return p[rows[j][i]]; }));
    return rows;
}

Blocks design211() {
    constexpr Block bases[] = {
    {0,1,8,9,16,17,210},
    {168,169,170,171,172,173,210},
    {0,2,136,139,168,197,204},
    {0,25,52,75,101,126,146},
    {0,28,54,79,98,125,147},
    {0,11,24,45,81,94,209},
    {0,10,27,90,106,166,195}
    };
    constexpr int powers[] = {1,2,4,3,6,7,5};
    std::set<Block> rows;
    for (const Block& b : bases)
        for (int a = 0; a < 8; ++a) for (int f : {1,2,4})
            for (int c = 0; c < 7; ++c) for (int d = 0; d < 3; ++d) {
                Block image = block([&](int i) {
                    int x = b[i];
                    if (x == 210) return x;
                    int start = x < 168 ? 0 : 168, q = start ? 2 : 8;
                    int j = (x-start)/q/3, k = (x-start)/q%3;
                    int z = (x-start)%q ^ (f8(a,powers[(7-j)%7]) % q);
                    if (start) k += f == 4 ? 2 : f-1;
                    else for (int r = 1; r < f; r *= 2) z = f8(z,z);
                    return start+q*(3*((f*j+c)%7)+(k+d)%3)+z;
                });
                std::ranges::sort(image);
                rows.insert(image);
            }
    return Blocks(rows.begin(), rows.end());
}

// Abel's difference family on C7 × C37.
Blocks design259() {
    constexpr Block bases[] = {
    {0,37,74,111,148,185,222},
    {0,1,6,41,93,136,248},
    {0,10,23,77,153,186,250},
    {0,8,26,50,121,178,206},
    {0,4,62,71,107,109,158},
    {0,3,63,81,102,165,182},
    {0,30,44,59,75,169,181}
    };
    Blocks rows;
    for (int t = 0; t < 37; ++t)
        rows.push_back(block([&](int i) { return 37*i+t; }));
    for (std::size_t j = 1; j < std::size(bases); ++j)
        for (int a = 0; a < 7; ++a) for (int b = 0; b < 37; ++b)
            rows.push_back(block([&](int i) {
                int x = bases[j][i];
                return 37*((x/37+a)%7)+(x+b)%37;
            }));
    return rows;
}

Blocks cyclic(int n, std::span<const Block> bases) {
    Blocks rows;
    for (const Block& b : bases)
        for (int t = 0; t < n; ++t)
            rows.push_back(block([&](int i) { return (b[i]+t)%n; }));
    return rows;
}

constexpr Block bases505[] = {
    {0,1,3,7,47,133,284},
    {0,5,70,100,173,185,476},
    {0,8,82,199,248,391,474},
    {0,9,262,298,370,386,439},
    {0,10,137,156,213,233,246},
    {0,11,182,250,274,414,462},
    {0,14,78,172,366,421,477},
    {0,15,136,157,174,322,344},
    {0,18,181,304,330,371,442},
    {0,23,58,120,227,287,374},
    {0,25,105,150,209,260,310},
    {0,27,145,206,238,416,453}
};

constexpr Block bases589[] = {
    {0,1,4,258,357,455,572},
    {0,2,7,223,242,401,520},
    {0,6,73,102,112,393,534},
    {0,8,251,341,426,527,555},
    {0,9,103,118,316,330,523},
    {0,11,95,160,187,239,369},
    {0,12,237,267,318,390,501},
    {0,13,57,120,230,509,557},
    {0,16,124,177,263,443,558},
    {0,20,136,174,439,476,553},
    {0,22,68,127,272,312,463},
    {0,23,58,224,284,367,525},
    {0,24,78,121,203,421,563},
    {0,25,74,165,206,425,458}
};

Blocks design715() {
    using Site = std::array<int, 3>;
    Site starters[18][7]{};
    for (int i = 0; i < 18; ++i) {
        int k = i < 3;
        for (int g = 0; g < 2; ++g) {
            auto [x,y,z] = Site{seeds715[i][3*g],seeds715[i][3*g+1],seeds715[i][3*g+2]};
            for (int j = 0; j < 3; ++j) {
                starters[i][k++] = {x,y,z};
                x = 3*x%13;
                y = ((y&5)<<1) ^ ((y&10)>>1) ^ (y&10);
                z = (z+(i>=3))%3;
            }
        }
    }
    auto image = [&](int row, int i, int a, int b, int c) {
        auto [x,y,z] = starters[row][i];
        return (((x+a)%13)*16+(y^b))*3+(z+c)%3;
    };
    Blocks out;
    const Blocks local = plane49();
    for (int i = 0; i < 13; ++i) place(out, local, 48*i, 48, 714);
    for (int row = 0; row < 3; ++row) for (int a = 0; a < 13; ++a)
        for (int b = 0; b < 16; ++b) for (int c = 0; c < 3; ++c)
            out.push_back(block([&](int i) { return image(row,i,a,b,c); }));
    auto parity = [](int x) { return std::popcount(unsigned(x))%2; };
    int apex = 624;
    for (const auto& [first,second,g,h,offset,shift,half] : resolution715)
        for (int p = 0; p < 4; ++p) for (int q = 0; q < 3; ++q) {
            if (half >= 0 && p/2 != half) continue;
            for (int b = 0; b < 16; ++b) {
                int bits = 2*parity(g&b) + parity(h&b);
                for (int a = 0; a < 13; ++a) {
                    if (bits == p)
                        add_hexad(out,apex,[&](int i) { return image(first+3,i,a,b,q); });
                    if (bits == (p^offset))
                        add_hexad(out,apex,[&](int i) { return image(second+3,i,a,b,q+shift); });
                }
            }
            ++apex;
        }
    append(out, field_design(91), [](int x) { return 624+x; });
    return out;
}

Blocks design799() {
    auto label = [](int x, int k, int b, int e) { return ((x*7+k)*4+b)*3+e; };
    auto translate = [&](int q, int x, int k, int b, int e) {
        constexpr int power8[] = {1,2,4,3,6,7,5};
        constexpr int power4[] = {1,2,3};
        return label(x^f8(q/84,power8[k]), (k+q/12%7)%7,
                     b^binary_product(q/3%4,power4[e],7), (e+q%3)%3);
    };
    auto cosets = [&](const auto& seed, int apex, int parity) {
        std::set<Block> rows;
        for (int x = 0; x < 8; ++x) for (int k = 0; k < 7; ++k)
            for (int b = 0; b < 4; ++b) for (int e = 0; e < 3; ++e) {
                if (parity >= 0 && parity != e) continue;
                Block row = block([&](int i) {
                    return apex >= 0 && i == 6 ? apex : translate(seed[i],x,k,b,e);
                });
                std::ranges::sort(row);
                rows.insert(row);
            }
        return rows;
    };
    Blocks out;
    constexpr int powers[] = {1,2,4,3,6,7,5};
    for (int x = 2; x < 8; ++x) {
        Block seed = block([&](int i) { return label(x^f8(x,powers[i]),i,0,0); });
        auto rows = cosets(seed,-1,-1);
        out.insert(out.end(),rows.begin(),rows.end());
    }
    constexpr int short_group[] = {0,1,2,84,85,86};
    auto rows = cosets(short_group,798,-1);
    out.insert(out.end(),rows.begin(),rows.end());
    append(out,koval127(),[](int x) { return 672+x; });
    int apex = 672;
    for (const auto& seed : short799) {
        std::array<int,6> points;
        std::copy_n(seed+3,6,points.begin());
        for (int j = 0; j < (seed[0] == 4 ? 3 : 1); ++j) {
            for (int e = 0; e < 3; ++e) {
                auto parallel = cosets(points,apex++,e);
                out.insert(out.end(),parallel.begin(),parallel.end());
            }
            for (int& q : points) q = label(f8(q/84,q/84),2*(q/12%7)%7,
                                            binary_product(q/3%4,2,7),q%3);
        }
    }
    for (const auto& bundle : bundles799) {
        bool four = bundle[2][0] >= 0;
        for (int value = 0; value < (four ? 8 : 4); ++value) {
            for (int j = 0; j < (four ? 4 : 2); ++j) {
                const auto& [piece,u] = bundle[j];
                for (int k = 0; k < 7; ++k)
                    for (int free = 0; free < (four ? 4 : 8); ++free) {
                        int x = four ? value^f8(u,powers[k]) : free;
                        int b = four ? free : value^u;
                        add_hexad(out,apex,[&](int i) { return translate(full799[piece/3][i],x,k,b,piece%3); });
                    }
            }
            ++apex;
        }
    }
    return out;
}

Blocks design805() {
    int roots[7] = {1};
    for (int j = 1; j < 7; ++j) roots[j] = 16*roots[j-1]%113;
    Blocks out;
    for (int h = 0; h < 6; ++h) for (int a = 0; a < 113; ++a)
        out.push_back(block([&](int i) { return 6*((a+roots[i]*scalars805[h/3])%113)+h; }));
    auto translate = [&](int row, int i, int t, int a, int y) {
        const auto& r = seeds805[row];
        int h = r[1+i];
        return 6*((a+t*(r[7+i]+r[0]))%113) + 3*(h/3) + (h+y)%3;
    };
    for (int a = 0; a < 113; ++a) {
        add_hexad(out,678+a,[&](int i) { return 6*a+i; });
        for (int j = 0; j < 6; ++j) for (int t : roots)
            for (int y = 0; y < (j == 0 ? 1 : 3); ++y)
                add_hexad(out,678+a,[&](int i) { return translate(j,i,t,a,y); });
    }
    int apex = 791;
    for (int t : roots) for (int y : {1,2}) {
        for (int a = 0; a < 113; ++a)
            add_hexad(out,apex,[&](int i) { return translate(0,i,t,a,y); });
        ++apex;
    }
    append(out,koval127(),[](int x) { return 678+x; });
    return out;
}

Blocks design925() {
    Blocks out;
    for (const Block& base : bases925) for (int a = 0; a < 37; ++a)
        for (int b = 0; b < 5; ++b) for (int c = 0; c < 5; ++c)
            out.push_back(block([&](int i) {
                int x = base[i];
                return (x+a)%37 + 37*((x/37+b)%5) + 185*((x/185+c)%5);
            }));
    return out;
}

Blocks design1387() {
    // Multiplication by four has order nine. Its cube fixes each
    // centered starter and rotates both triples of nonzero points.
    Blocks out;
    for (const auto& pair : bases1387) for (int m : {1,4,16}) {
        Block base{};
        for (int j = 0; j < 2; ++j) {
            int x = m*pair[j]%1387;
            for (int i = 0; i < 3; ++i, x = 64*x%1387) base[1+3*j+i] = U16(x);
        }
        for (int t = 0; t < 1387; ++t)
            out.push_back(block([&](int i) { return (base[i]+t)%1387; }));
    }
    return out;
}

Blocks design1135() {
    const Blocks filling127 = koval127();
    Blocks out;
    auto product = [](int x, int y) { return f8(f8(x,x),y); };
    int apex = 960;
    for (int t = 1; t < 8; ++t) for (int a = 0; a < 8; ++a)
        for (int c = 0; c < 3; ++c) {
            for (int b = 0; b < 8; ++b) for (int d = 0; d < 5; ++d)
                for (int j = 0; j < 24; j += 6)
                    add_hexad(out,apex,[&](int i) {
                        const auto& [x,y,z,w] = seeds1135[j+i];
                        int u = f8(t,x);
                        int v = f8(product(t,t),y)^b^product(a,u);
                        return (((a^u)*8+v)*3+(z+c)%3)*5+(w+d)%5;
                    });
            ++apex;
        }
    append(out,filling175(),[](int x) { return 960+x; });
    for (int g = 0; g < 8; ++g)
        for (std::size_t j = 1; j < std::size(filling127); ++j)
            out.push_back(block([&](int i) {
                int x = filling127[j][i];
                return x < 7 ? 1128+x : 120*g+x-7;
            }));
    return out;
}

void resolution216(auto visit) {
    for (int a = 0; a < 43; ++a) {
        visit(a,[&](int i) { return i == 5 ? 215 : 5*a+i; });
        for (int j = 0; j < 7; ++j) for (int b = 0; b < 5; ++b)
            visit(a,[&](int i) {
                return 5*((a+sites1555[j][i])%43)+(b+heights1555[j][i])%5;
            });
    }
}

Blocks design1555() {
    Field f(27);
    Blocks out;
    for (int s = 0; s < 216; ++s) for (int t = 0; t < 216; ++t)
        add_hexad(out,1296+s,[&](int i) {
            return 216*i + 27*((t/27)^f8(i,s/27)) + f.add(t%27,f.multiply(i,s%27));
        });
    resolution216([&](int a, auto label) {
        for (int g = 0; g < 6; ++g)
            add_hexad(out,1512+a,[&](int i) { return 216*g+label(i); });
    });
    append(out,design259(),[](int x) { return 1296+x; });
    return out;
}

using Point1765 = std::array<int,5>;

Point1765 product1765(const Point1765& a, const Point1765& b) {
    auto [x,w,y,z,e] = a;
    auto [i,j,k,l,m] = b;
    int sign = 1-2*e;
    return {(x+i)%13,(w+j)%7,(y+sign*k+3)%3,(z+sign*l+3)%3,e^m};
}

int label1765(const Point1765& point) {
    auto [x,w,y,z,e] = point;
    return (((x*7+w)*3+y)*3+z)*2+e;
}

Blocks design1765() {
    using Starter = std::array<Point1765,7>;
    Blocks out;
    std::vector<Starter> mixed;
    auto translate = [](const Starter& base, int i, const Point1765& shift) {
        return label1765(product1765(shift,base[i]));
    };
    auto points = [](auto visit) {
        for (int x = 0; x < 13; ++x) for (int w = 0; w < 7; ++w)
            for (int y = 0; y < 3; ++y) for (int z = 0; z < 3; ++z)
                for (int e = 0; e < 2; ++e) visit(Point1765{x,w,y,z,e});
    };
    for (std::size_t j = 0; j < std::size(seeds1765); ++j)
        for (int t = 1; t <= (j < 6 ? 1 : 4); t *= 2) {
            Starter base;
            for (int i = 0; i < 7; ++i) {
                const auto& [x,w,y,z,e] = seeds1765[j][i];
                base[i] = {x,w*t%7,y,z,e};
            }
            if (lengths1765[j] == 6) mixed.push_back(base);
            else points([&](const Point1765& a) {
                out.push_back(block([&](int i) { return translate(base,i,a); }));
            });
        }
    auto same_parity = std::ranges::find_if(mixed, [](const Starter& base) {
        return std::all_of(base.begin(),base.begin()+6,[](const Point1765& p) { return p[4]==0; });
    });
    const Starter uniform = *same_parity;
    mixed.erase(same_parity);
    const Starter balanced = mixed.front();
    mixed.erase(mixed.begin());
    Point1765 shifts[2]{};
    auto quotient = [](const Point1765& p) { return 9*p[4]+3*p[2]+p[3]; };
    int taken = 0;
    for (int i = 0; i < 6; ++i) taken |= 1 << quotient(balanced[i]);
    for (int e = 0; e < 2; ++e)
        for (int y = 0; y < 3; ++y) for (int z = 0; z < 3; ++z) {
            Point1765 a{0,0,y,z,e};
            int sites = 0;
            for (int i = 0; i < 6; ++i) sites |= 1 << quotient(product1765(a,uniform[i]));
            if (!(sites&taken)) shifts[e] = a;
        }
    int apex = 1638;
    for (int y = 0; y < 3; ++y) for (int z = 0; z < 3; ++z) {
        for (int x = 0; x < 13; ++x) for (int w = 0; w < 7; ++w) {
            Point1765 a{x,w,y,z,0};
            add_hexad(out,apex,[&](int i) { return translate(balanced,i,a); });
            for (const Point1765& t : shifts) {
                Point1765 shifted = product1765(a,t);
                add_hexad(out,apex,[&](int i) { return translate(uniform,i,shifted); });
            }
        }
        ++apex;
    }
    points([&](const Point1765& a) {
        if (a[4]) add_hexad(out,apex+a[2],[&](int i) { return translate(balanced,i,a); });
    });
    apex += 3;
    for (const Starter& row : mixed) {
        points([&](const Point1765& a) {
            add_hexad(out,apex+2*a[2]+a[4],[&](int i) { return translate(row,i,a); });
        });
        apex += 6;
    }
    const Blocks filling127 = koval127();
    for (int g = 0; g < 13; ++g) place(out,filling127,126*g,126,1764);
    append(out,filling127,[](int x) { return 1638+x; });
    return out;
}

constexpr U8 dm24[][12] = {
    {0,0,0,0,0,0,0,0,0,0,0,0},
    {0,2,4,6,8,10,12,14,16,18,20,22},
    {0,3,9,22,7,19,23,8,4,12,13,18},
    {0,10,11,16,13,22,1,5,20,17,7,12},
    {0,1,18,15,23,20,13,3,10,21,8,6},
    {0,8,17,11,4,12,6,21,23,2,15,19},
    {0,9,7,20,16,2,14,19,12,11,5,23},
    {0,11,21,4,22,9,16,6,5,15,19,10}
};

constexpr U8 dm36[][12] = {
    {0,0,0,0,0,0,0,0,0,0,0,0},
    {0,1,2,3,4,5,6,7,8,9,10,11},
    {0,23,28,20,25,9,19,17,15,34,6,14},
    {0,12,14,1,3,26,2,25,27,24,15,13},
    {0,25,12,15,26,14,1,24,13,3,27,2},
    {0,13,25,27,11,20,35,10,6,18,28,17},
    {0,14,7,22,34,28,5,1,35,13,20,31},
    {0,3,13,30,9,34,32,15,18,29,19,8},
    {0,2,15,21,31,17,16,26,33,11,34,4}
};

constexpr U8 dm48[][12] = {
    {3,36,36,13,3,45,2,11,27,36,12,42},
    {43,10,43,40,8,10,31,12,15,41,43,14},
    {47,47,9,9,37,5,4,20,14,2,35,47},
    {24,4,7,9,10,24,15,45,34,42,33,27},
    {1,21,11,21,3,9,44,4,40,31,41,38},
    {15,6,29,3,29,10,37,46,11,39,20,35},
    {31,33,25,12,26,9,19,6,21,24,34,18},
    {19,20,38,3,14,25,29,26,7,28,21,44},
    {39,26,27,19,10,2,1,24,25,46,30,29}
};

constexpr U8 qdm42[][7] = {
    {18,17,11,24,5,30,4},
    {26,9,10,25,30,5,23},
    {20,15,3,32,33,2,23},
    {5,30,25,10,24,11,4},
    {17,18,4,31,22,13,0}
};

constexpr U8 mols12[][12] = {
    {0,1,2,3,4,5,6,7,8,9,10,11},
    {0,1,2,3,4,5,6,7,8,9,10,11},
    {0,1,2,3,4,5,6,7,8,9,10,11},
    {0,1,2,3,4,5,6,7,8,9,10,11},
    {0,1,2,3,4,5,6,7,8,9,10,11},
    {1,0,3,2,5,4,7,6,9,8,11,10},
    {6,7,4,5,10,11,8,9,2,3,0,1},
    {3,2,1,0,7,6,5,4,11,10,9,8},
    {9,8,11,10,1,0,3,2,5,4,7,6},
    {10,11,8,9,2,3,0,1,6,7,4,5},
    {2,3,0,1,6,7,4,5,10,11,8,9},
    {4,5,6,7,8,9,10,11,0,1,2,3},
    {11,10,9,8,3,2,1,0,7,6,5,4},
    {8,9,10,11,0,1,2,3,4,5,6,7},
    {5,4,7,6,9,8,11,10,1,0,3,2},
    {3,2,1,0,7,6,5,4,11,10,9,8},
    {2,3,0,1,6,7,4,5,10,11,8,9},
    {6,7,4,5,10,11,8,9,2,3,0,1},
    {1,0,3,2,5,4,7,6,9,8,11,10},
    {7,6,5,4,11,10,9,8,3,2,1,0},
    {8,9,10,11,0,1,2,3,4,5,6,7},
    {10,11,8,9,2,3,0,1,6,7,4,5},
    {4,5,6,7,8,9,10,11,0,1,2,3},
    {5,4,7,6,9,8,11,10,1,0,3,2},
    {9,8,11,10,1,0,3,2,5,4,7,6},
    {9,8,11,10,1,0,3,2,5,4,7,6},
    {5,4,7,6,9,8,11,10,1,0,3,2},
    {7,6,5,4,11,10,9,8,3,2,1,0},
    {3,2,1,0,7,6,5,4,11,10,9,8},
    {11,10,9,8,3,2,1,0,7,6,5,4},
    {10,11,8,9,2,3,0,1,6,7,4,5},
    {7,6,5,4,11,10,9,8,3,2,1,0},
    {9,8,11,10,1,0,3,2,5,4,7,6},
    {2,3,0,1,6,7,4,5,10,11,8,9},
    {3,2,1,0,7,6,5,4,11,10,9,8},
    {11,10,9,8,3,2,1,0,7,6,5,4},
    {8,9,10,11,0,1,2,3,4,5,6,7},
    {1,0,3,2,5,4,7,6,9,8,11,10},
    {4,5,6,7,8,9,10,11,0,1,2,3},
    {6,7,4,5,10,11,8,9,2,3,0,1},
    {4,5,6,7,8,9,10,11,0,1,2,3},
    {9,8,11,10,1,0,3,2,5,4,7,6},
    {5,4,7,6,9,8,11,10,1,0,3,2},
    {11,10,9,8,3,2,1,0,7,6,5,4},
    {2,3,0,1,6,7,4,5,10,11,8,9},
    {5,4,7,6,9,8,11,10,1,0,3,2},
    {3,2,1,0,7,6,5,4,11,10,9,8},
    {2,3,0,1,6,7,4,5,10,11,8,9},
    {6,7,4,5,10,11,8,9,2,3,0,1},
    {1,0,3,2,5,4,7,6,9,8,11,10},
    {6,7,4,5,10,11,8,9,2,3,0,1},
    {1,0,3,2,5,4,7,6,9,8,11,10},
    {10,11,8,9,2,3,0,1,6,7,4,5},
    {7,6,5,4,11,10,9,8,3,2,1,0},
    {8,9,10,11,0,1,2,3,4,5,6,7},
    {7,6,5,4,11,10,9,8,3,2,1,0},
    {11,10,9,8,3,2,1,0,7,6,5,4},
    {8,9,10,11,0,1,2,3,4,5,6,7},
    {10,11,8,9,2,3,0,1,6,7,4,5},
    {4,5,6,7,8,9,10,11,0,1,2,3}
};

constexpr int field_data[][3] = {
    {4,2,3},
    {8,2,3},
    {9,3,2},
    {16,2,3},
    {25,5,2},
    {27,3,4},
    {32,2,5},
    {49,7,3},
    {64,2,3},
    {81,3,4},
    {121,11,2},
    {125,5,7},
    {128,2,3},
    {169,13,2},
    {243,3,4},
    {256,2,27},
    {289,17,3},
    {343,7,2},
    {361,19,2},
    {512,2,3},
    {529,23,5},
    {625,5,2},
    {729,3,4},
    {841,29,2},
    {961,31,3},
    {1024,2,9},
    {1331,11,14},
    {1369,37,2},
    {1681,41,3},
    {1849,43,2},
    {2048,2,5},
    {2187,3,11},
    {2197,13,2},
    {2209,47,5},
    {2401,7,10},
    {2809,53,2},
    {3125,5,6}
};

Field small_field(int q) {
    Field f(q);
    for (const auto& data : field_data) if (data[0] == q) {
        f.characteristic = data[1];
        f.reduction = data[2];
        break;
    }
    return f;
}

int power(const Field& f, int x, int b) {
    int a = 1;
    for (; b; b /= 2, x = f.multiply(x,x))
        if (b % 2) a = f.multiply(a,x);
    return a;
}

struct Difference {
    int q{}, orbit_size{}, step{};
    std::array<Block,2> bases{};
};

bool is_prime(int n) {
    if (n < 2) return false;
    for (int p = 2; p <= n/p; ++p) if (n%p == 0) return false;
    return true;
}

constexpr int relative_layers[] = {0,1,1,2,2,4,4};

Difference search_difference(int q, bool relative) {
    Field f = small_field(q);
    if (f.characteristic == q && !is_prime(q)) return {};
    std::vector<int> neg(q), log(q);
    for (int x = 0; x < q; ++x) neg[x] = f.multiply(x,f.characteristic-1);
    int generator = 1;
    for (int length = 0; length < q-1;) {
        ++generator;
        int x = 1;
        length = 0;
        do {
            log[x] = length++;
            x = f.multiply(x,generator);
        } while (x != 1);
    }
    auto color = [&](int x, int y) { return log[f.add(x,neg[y])]; };

    Difference out{q,(q-1)/(relative ? 6 : 42),power(f,generator,relative ? 6 : 21),{}};
    Block& base = out.bases[0];
    if (relative && (q-1)%12 == 0) {
        // Each reflection-fixed starter supplies twelve colors,
        // six available for each of the four layer distances.
        std::unordered_map<U32,Block> options;
        constexpr U32 all = (U32{1}<<24)-1;
        for (int a = 1, j = 0; j < 6; ++j, a = f.multiply(a,generator))
            for (int b = 1; b < q; ++b) if (b < neg[b] && b != a && neg[b] != a)
                for (int c = 1; c < q; ++c) if (c < neg[c] && c != a && neg[c] != a && c != b) {
                    base = {0,U16(a),U16(neg[a]),U16(b),U16(neg[b]),U16(c),U16(neg[c])};
                    U32 mask = 0;
                    for (int i = 1; i < 7; ++i) for (int k = 0; k < i; ++k) {
                        int d = relative_layers[i]-relative_layers[k];
                        d = std::min(d,7-d);
                        mask |= U32{1}<<(6*d+color(base[i],base[k])%6);
                    }
                    if (std::popcount(mask) != 12) continue;
                    auto match = options.find(all^mask);
                    if (match != options.end()) {
                        out.orbit_size /= 2;
                        out.bases[1] = match->second;
                        return out;
                    }
                    options.try_emplace(mask,base);
                }
        return {};
    }

    auto pair_bit = [&](int i, int j, int x, int y) -> U32 {
        if (x == y) return 0;
        if (!relative) return U32{1}<<(color(x,y)%21);
        int d = relative_layers[i]-relative_layers[j];
        if (!d) return U32{1}<<(color(x,y)%3);
        if (d > 3) {
            d = 7-d;
            std::swap(x,y);
        }
        return U32{1}<<(3+6*(d-1)+color(x,y)%6);
    };
    base = {0,1};
    int budget = 100000;
    auto complete = [&](auto& self, int i, U32 used) -> bool {
        if (i == 7) return true;
        if (--budget <= 0) return false;
        int start = relative ? 2 : base[i-1]+1;
        for (int x = start; x < q && budget > 0; ++x) {
            U32 mask = used;
            int j = 0;
            for (; j < i; ++j) {
                U32 bit = pair_bit(i,j,x,base[j]);
                if (!bit || (mask & bit)) break;
                mask |= bit;
            }
            if (j < i) continue;
            base[i] = U16(x);
            if (self(self,i+1,mask)) return true;
        }
        return false;
    };
    return complete(complete,2,pair_bit(1,0,1,0)) ? out : Difference{};
}

const Difference& difference(U64 n) {
    static std::map<U64,Difference> cache;
    auto [it,fresh] = cache.try_emplace(n);
    if (fresh && n >= 91) {
        bool relative = n%42 == 7;
        it->second = search_difference(int(relative ? n/7 : n),relative);
    }
    return it->second;
}

Blocks field_design(int n) {
    const Difference& seed = difference(U64(n));
    auto [q,count,step,bases] = seed;
    Field f = small_field(q);
    Blocks out;
    bool relative = n != q;
    if (relative) for (int a = 0; a < q; ++a)
        out.push_back(block([&](int i) { return 7*a+i; }));
    int copies = bases[1][1] ? 2 : 1;
    for (int b = 0; b < copies; ++b)
        for (int j = 0, m = 1; j < count; ++j, m = f.multiply(m,step)) {
            Block x = block([&](int i) { return f.multiply(m,bases[b][i]); });
            for (int a = 0; a < q; ++a)
                for (int h = 0; h < (relative ? 7 : 1); ++h)
                    out.push_back(block([&](int i) {
                        int y = f.add(a,x[i]);
                        return relative ? 7*y+(h+relative_layers[i])%7 : y;
                    }));
        }
    return out;
}

int td_depth(U64 q) {
    switch (q) {
        case 1: return 100;
        case 12: case 18: case 42: return 7;
        case 24: return 9;
        case 36: case 48: return 10;
        default: return 0;
    }
}

U64 small_prime_product(int k) {
    U64 product = 1;
    for (int p : {2,3,5,7,11}) if (p < k-1) product *= U64(p);
    return product;
}

bool ring_td(int k, U64 q) {
    return q == 1 || (q >= U64(k-1) && std::gcd(q,small_prime_product(k)) == 1);
}

bool has_td(int k, U64 q);

struct ArrayPlan { int full{}, order{}, tail1{}, tail2{}, hole{}; };

ArrayPlan array_plan(int ordinary, int hole) {
    // All master blocks have size 7, 8 or 9. There is one extra
    // master group for the hole when the hole has positive size.
    for (int full : {7,8,9,6}) {
        for (int m = std::max({7,hole,(ordinary+8)/9}); m <= ordinary/full; ++m) {
            if (full == 6 && (!hole || hole != m)) continue;
            int extra = ordinary-full*m;
            if (extra > 2*m || !has_td(7,U64(m))) continue;
            for (int t = std::max(0,extra-m); t <= std::min(extra,m); ++t) {
                int u = extra-t;
                if (t > u) break;
                int depth = full+(t>0)+(u>0)+(hole>0);
                if (depth > 9 || !has_td(depth,U64(m))) continue;
                if ((!t || has_td(7,U64(t))) && (!u || has_td(7,U64(u))))
                    return {full,m,t,u,hole};
            }
        }
    }
    return {};
}

bool field_td(int k, U64 q) {
    return q >= U64(k-1) && std::ranges::any_of(field_data,
        [&](const auto& f) { return U64(f[0]) == q; });
}

U64 td_factor(int k, U64 q) {
    for (U64 d = U64(k-1); d <= q/d; ++d)
        if (q%d == 0 && has_td(k,d) && has_td(k,q/d)) return d;
    return 0;
}

const ArrayPlan& extended_td(U64 q) {
    static std::map<U64,ArrayPlan> cache;
    auto [it,fresh] = cache.try_emplace(q);
    if (fresh && q >= 49) it->second = array_plan(int(q),0);
    return it->second;
}

bool has_td(int k, U64 q) {
    if (td_depth(q) >= k || ring_td(k,q) || field_td(k,q)) return true;
    static std::map<std::pair<int,U64>,bool> cache;
    auto [it,fresh] = cache.try_emplace({k,q},false);
    if (fresh) it->second = td_factor(k,q) || (k == 7 && extended_td(q).full);
    return it->second;
}

void expanded_array(std::span<const int> sizes, int m, bool hole, const VisitRow& visit) {
    ArrayRow row{};
    int count = int(sizes.size());
    td(count,U64(m),[&](const ArrayRow& master) {
        ArrayRow sites{};
        int used = 0;
        for (int i = 0, offset = 0; i < count; ++i) {
            if (master[i] < U64(sizes[i])) sites[used++] = U64(offset)+master[i];
            offset += sizes[i];
        }
        // A diagonal is a parallel class when we use all finite slopes.
        Field f(used);
        for (int slope = 1; slope < used; ++slope)
            for (int intercept = 0; intercept < used; ++intercept) {
                for (int i = 0; i < 7; ++i)
                    row[i] = sites[f.add(intercept,f.multiply(i,slope))];
                visit(row);
            }
    });
    for (int i = 0, offset = 0; i < count-hole; ++i) {
        td(7,U64(sizes[i]),[&](const ArrayRow& b) {
            for (int j = 0; j < 7; ++j) row[j] = U64(offset)+b[j];
            visit(row);
        });
        offset += sizes[i];
    }
}

void expanded_array(ArrayPlan plan, const VisitRow& visit) {
    auto [full,m,t,u,hole] = plan;
    std::array<int,9> sizes{};
    int count = 0;
    for (; count < full; ++count) sizes[count] = m;
    for (int n : {t,u,hole}) if (n) sizes[count++] = n;
    expanded_array(std::span(sizes).first(count),m,hole > 0,visit);
}

// Small exceptional arrays from the Handbook, plus Abel's order 18.
void small_td(int k, int q, const VisitRow& visit) {
    ArrayRow row{};
    if (q == 12) {
        for (int x = 0; x < 12; ++x) for (int y = 0; y < 12; ++y) {
            row[0] = U64(x);
            row[1] = U64(y);
            for (int i = 2; i < k; ++i) row[i] = mols12[5*x+i-2][y];
            visit(row);
        }
    } else if (q == 18) {
        for (const Block& b : abel18()) {
            std::ranges::copy(b,row.begin());
            visit(row);
        }
    } else if (q == 42) {
        for (int col = 0; col < 7; ++col) for (int rot = 0; rot < 7; ++rot)
            for (int a = 0; a < 35; ++a) {
                for (int i = 0; i < k; ++i) {
                    int j = (i+rot)%7;
                    row[i] = U64(j == 0 ? 35+col : (a+(j == 1 ? 0 : qdm42[j-2][col]))%35);
                }
                visit(row);
            }
        td(k,7,[&](const ArrayRow& b) {
            for (int i = 0; i < k; ++i) row[i] = 35+b[i];
            visit(row);
        });
    } else {
        constexpr int v48[] = {12,2,7,0,5,10,3,8,13};
        constexpr int slopes36[] = {0,3,6,1,2,4,8,5,7};
        for (int col = 0; col < 12; ++col) for (int v = 0; v < q/12; ++v)
            for (int t = 0; t < q; ++t) {
                for (int i = 0; i < k-1; ++i) {
                    int x;
                    if (q == 24) {
                        x = dm24[i][col] ^ (i*v) ^ (t%8);
                        x = 8*((x/8+t/8)%3)+x%8;
                    } else if (q == 36) {
                        int s = slopes36[i], a = dm36[i][col];
                        int u = (a/12+s/3*v+t/12)%3;
                        int w = (a/4+s%3*v+t/4)%3;
                        x = 12*u+4*w+((a^t)%4);
                    } else {
                        int a = dm48[i][col];
                        int y = v == 0 ? 0 : power(Field(16),2,(v48[i]+(v==3?4:v-1))%15);
                        x = 16*((a/16+t/16)%3)+((a^y^t)%16);
                    }
                    row[i] = U64(x);
                }
                row[k-1] = U64(col*(q/12)+v);
                visit(row);
            }
    }
}

void td(int k, U64 q, const VisitRow& visit) {
    ArrayRow row{};
    if (q == 1) {
        visit(row);
        return;
    }
    if (ring_td(k,q)) {
        for (U64 y = 0; y < q; ++y) for (U64 x = 0; x < q; ++x) {
            U64 z = x;
            for (int i = 0; i < k-1; ++i) {
                row[i] = z;
                z = z >= q-y ? z-(q-y) : z+y;
            }
            row[k-1] = y;
            visit(row);
        }
        return;
    }
    if (td_depth(q) >= k) {
        small_td(k,int(q),visit);
        return;
    }
    if (q >= U64(k-1)) for (const auto& data : field_data) if (U64(data[0]) == q) {
        Field f = small_field(int(q));
        for (int y = 0; y < int(q); ++y) for (int x = 0; x < int(q); ++x) {
            for (int i = 0; i < k-1; ++i) row[i] = U64(f.add(x,f.multiply(i,y)));
            row[k-1] = U64(y);
            visit(row);
        }
        return;
    }
    if (U64 d = td_factor(k,q)) {
        td(k,d,[&](const ArrayRow& a) {
            td(k,q/d,[&](const ArrayRow& b) {
                for (int i = 0; i < k; ++i) row[i] = a[i]*(q/d)+b[i];
                visit(row);
            });
        });
        return;
    }
    if (k == 7 && extended_td(q).full) {
        expanded_array(extended_td(q),visit);
        return;
    }
    std::abort();
}

void punctured_plane(int q, const VisitRow& visit);

using Resolution = std::function<void(int,const Block&)>;

// A regular spread of PG(3,5) and its 31 images under multiplication
// on the affine coordinates. The last entry of each affine line is
// the point at infinity corresponding to its direction.
void resolution156(const Resolution& visit) {
    constexpr int sites[] = {12,15,20,11,3,24,10,9,7,23,19,1,16,5,14,6,21,13,18,0,2,17,8,4,22};
    Field f = small_field(125);
    std::array<int,31> directions{};
    int step = power(f,5,4);
    for (int j = 0, m = 1; j < 31; ++j, m = f.multiply(m,step)) directions[j] = m;
    for (int k = 0; k < 31; ++k) {
        Block infinity{};
        int used = 0, next = 0;
        for (int j = 0; j < 31; ++j) {
            int dir = (j+k)%31;
            if (directions[j] < 25) infinity[used++] = U16(125+dir);
            else {
                int site = 5*sites[next++];
                Block row{};
                for (int i = 0; i < 5; ++i) row[i] = U16(f.multiply(directions[dir],site+i));
                row[5] = U16(125+dir);
                visit(k,row);
            }
        }
        visit(k,infinity);
    }
}

// Greig's two reflected profiles on C5 × F_q. The translations
// in the field coordinate develop whole parallel classes.
void resolution_six(int n, const Resolution& visit) {
    if (n == 156) {
        resolution156(visit);
        return;
    }
    if (n == 216) {
        resolution216([&](int k, auto label) {
            visit(k,block([&](int i) { return i < 6 ? label(i) : 0; }));
        });
        return;
    }
    int q = (n-1)/5;
    Field f = small_field(q);
    constexpr int layers[][3] = {{0,1,4},{0,2,3}};
    constexpr int values[][2][3] = {
        {{1,12,13},{5,11,14}},{{1,8,25},{2,5,17}},{{1,20,77},{2,15,44}}
    };
    constexpr int exponents[][3] = {{0,4,17},{22,11,18}};
    int j = q == 25 ? 0 : q == 61 ? 1 : 2;
    constexpr int generators[] = {7,2,15};
    if (q == 49) {
        f = Field(49);
        f.characteristic = 7;
        f.reduction = 46;
    }
    std::vector<std::array<int,6>> bases;
    for (int b = 0; b < 2; ++b) {
        for (int i = 0; i < (q-1)/12; ++i) {
            constexpr int shifts[] = {0,3,12,15};
            std::array<int,6> row{};
            for (int h = 0; h < 3; ++h) {
                int x = q == 49 ? power(f,7,exponents[b][h]+shifts[i]) :
                    f.multiply(values[j][b][h],power(f,generators[j],6*i));
                row[2*h] = x;
                row[2*h+1] = f.multiply(f.characteristic-1,x);
            }
            bases.push_back(row);
        }
    }
    for (int k = 0; k < q; ++k) {
        for (std::size_t b = 0; b < bases.size(); ++b)
            for (int shift = 0; shift < 5; ++shift)
                visit(k,block([&](int i) {
                    int h = b < bases.size()/2 ? 0 : 1;
                    return i == 6 ? 0 : 5*f.add(k,bases[b][i])+(layers[h][i/2]+shift)%5;
                }));
        visit(k,block([&](int i) { return i < 5 ? 5*k+i : n-1; }));
    }
}

Blocks resolved_filling(int ordinary) {
    Blocks out;
    resolution_six(ordinary,[&](int a, Block row) {
        row[6] = U16(ordinary+a);
        out.push_back(row);
    });
    return out;
}

void generate(U64 n, const Emit& emit);

Blocks glue_hole(int ordinary, int f, int a, const Blocks& local,
                 std::span<const int> sizes = {}) {
    // Each of seven copies shares its last f-a hole points.
    int n = 7*ordinary+f+6*a;
    Blocks out;
    auto between = [&](const ArrayRow& row) {
        out.push_back(block([&](int i) {
            U64 x = row[i];
            return x < U64(ordinary) ? U64(ordinary*i)+x : U64(7*ordinary+a*i)+x-U64(ordinary);
        }));
    };
    if (!sizes.empty()) expanded_array(sizes,sizes.front(),true,between);
    else if (!a) td(7,U64(ordinary),between);
    else {
        ArrayPlan plan = array_plan(ordinary,a);
        assert(plan.full);
        expanded_array(plan,between);
    }
    for (int i = 0; i < 7; ++i) place(out,local,ordinary*i,ordinary,7*(ordinary+a),a,7*ordinary+a*i);
    generate(U64(n-7*ordinary),[&](const PointBlock& row) {
        out.push_back(block([&](int i) { return 7*ordinary+row[i]; }));
    });
    return out;
}

void fill_copies(Blocks& out, const Blocks& local, int count,
                 int ordinary, int shared, const Block& marked, bool emit_marked) {
    std::vector<int> names(ordinary+7);
    int next = 0;
    for (int x = 0; x < ordinary+7; ++x)
        if (std::ranges::find(marked,x) == marked.end()) names[x] = next++;
    for (int x : marked) names[x] = next++;
    for (int g = 0; g < count; ++g)
        for (const Block& b : local) if (b != marked)
            out.push_back(block([&](int i) {
                int x = names[b[i]];
                return x < ordinary ? ordinary*g+x : shared+x-ordinary;
            }));
    if (emit_marked) out.push_back(block([&](int i) { return shared+i; }));
}

Blocks joined_hole(int q) {
    Blocks rows;
    td(7,U64(q),[&](const ArrayRow& b) {
        rows.push_back(block([&](int i) { return q*i+b[i]; }));
    });
    Blocks local;
    generate(U64(q+7),[&](const PointBlock& b) {
        local.push_back(block([&](int i) { return b[i]; }));
    });
    fill_copies(rows,local,6,q,7*q,local.front(),false);
    return rows;
}

Blocks design1645() {
    Blocks local;
    for (int a = 0; a < 37; ++a)
        add_hexad(local,222,[&](int i) { return 6*a+i; });
    for (int j = 0; j < 6; ++j) for (int k = 0; k < 3; ++k)
        for (int a = 0; a < 37; ++a)
            add_hexad(local,223+3*j+k,[&](int i) {
                return 6*((a+hexads1645[j][i])%37)+(i+2*k)%6;
            });
    for (const auto& points : ordinary1645) for (int a = 0; a < 37; ++a)
        for (int k = 0; k < 3; ++k)
            local.push_back(block([&](int i) {
                const auto& [x,h] = points[i];
                return 6*((a+x)%37)+(h+2*k)%6;
            }));
    constexpr int sizes[] = {31,31,31,31,31,31,31,1,1,1,1,1,12};
    return glue_hole(222,19,12,local,sizes);
}

Blocks frame_filling(int size, int f) {
    // Use the first resolution class as groups, then adjoin one
    // ideal point to every other class and inflate by seven.
    Blocks out;
    std::vector<int> names(size);
    int next = 0;
    resolution_six(size,[&](int k, const Block& row) {
        if (k == 0) for (int i = 0; i < 6; ++i) names[row[i]] = next++;
    });
    resolution_six(size,[&](int k, const Block& row) {
        if (!k) return;
        td(7,7,[&](const ArrayRow& b) {
            out.push_back(block([&](int i) {
                int p = i < 6 ? names[row[i]] : size+k-1;
                return 7*p+b[i];
            }));
        });
    });
    Blocks plane = plane49();
    fill_copies(out,plane,size/6,42,7*(size+f-1),plane.front(),false);
    generate(U64(7*f),[&](const PointBlock& row) {
        out.push_back(block([&](int i) { return 7*size+row[i]; }));
    });
    return out;
}

enum class Rule {
    missing, direct, join, point, truncate, resolution, resolution_hole, joined_hole, frame
};
struct Plan { Rule rule{}; U64 a{}, b{}, c{}; };

bool archived(U64 n) {
    switch (n) {
        case 1: case 127: case 175:
        case 211: case 259: case 505: case 589:
        case 715: case 799: case 805: case 925: case 1135: case 1387:
        case 1555: case 1645: case 1765: return true;
        default: return false;
    }
}

Blocks finite(int n) {
    switch (n) {
        case 1: return {};
        case 127: return koval127();
        case 175: return filling175();
        case 211: return design211();
        case 259: return design259();
        case 505: return cyclic(n,bases505);
        case 589: return cyclic(n,bases589);
        case 715: return design715();
        case 799: return design799();
        case 805: return design805();
        case 925: return design925();
        case 1135: return design1135();
        case 1387: return design1387();
        case 1555: return design1555();
        case 1645: return design1645();
        case 1765: return design1765();
    }
    if (difference(U64(n)).q) return field_design(n);
    std::abort();
}

bool admissible(U64 n) {
    return (n%42 == 1 || n%42 == 7) && n != 43 && n != 85 && n != 133 && n != 253;
}

constexpr U64 first_large = 266;
constexpr int finite_limit = 42*first_large;
const auto& finite_plans() {
    static const auto plans = [] {
        std::array<Plan,finite_limit> out{};
        auto known = [&](U64 n) { return n < out.size() && out[n].rule != Rule::missing; };
        auto find = [&](U64 n) -> Plan {
            U64 e = n%42, s = n/42;
            for (U64 h : {0,1,7}) if ((n-h)%7 == 0) {
                U64 q = (n-h)/7;
                if (q && known(q+h) && has_td(7,q)) return {Rule::join,q,h};
            }
            for (U64 v = 7; v < n; ++v) if (known(v)) {
                if ((n-e)%(v-1) == 0) {
                    U64 q = (n-e)/(v-1);
                    if (q > 1 && known(6*q+e) && has_td(7,q)) return {Rule::point,v,q,e};
                }
            }
            for (U64 q = std::max(U64{1},(s+8)/9); q <= s/7; ++q) {
                if (!known(42*q+e)) continue;
                U64 tail = s-7*q;
                if (tail <= q && known(42*tail+e) && has_td(7+(tail != 0),q))
                    return {Rule::truncate,q,tail};
                if (tail < 2 || !has_td(9,q)) continue;
                for (U64 r = std::max(U64{1},tail > q ? tail-q : U64{0}); r <= tail/2; ++r) {
                    U64 t = tail-r;
                    if (known(42*r+e) && known(42*t+e)) return {Rule::truncate,q,r,t};
                }
            }
            for (U64 size : {126,156,216,246,306,846}) {
                U64 f = (size-1)/5;
                if (n == size+f && known(f)) return {Rule::resolution,size,f};
                if (n == 7*(size+f) && known(7*f)) return {Rule::frame,size,f};
                if (n < 7*size+f || n > 7*(size+f)) continue;
                U64 hole = n-7*size;
                if (!known(hole) || (hole-f)%6) continue;
                U64 a = (hole-f)/6;
                if (a ? array_plan(int(size),int(a)).full : has_td(7,size))
                    return {Rule::resolution_hole,size,f,a};
            }
            for (U64 q = std::max(U64{7},(n+48)/49-1); 43*q+7 <= n; ++q) {
                U64 f = q+7, size = 6*q, hole = n-7*size;
                if (!known(f) || !known(hole) || (hole-f)%6 || !has_td(7,q)) continue;
                U64 a = (hole-f)/6;
                if (a > f) continue;
                if (a ? array_plan(int(size),int(a)).full : has_td(7,size))
                    return {Rule::joined_hole,size,f,a};
            }
            if (archived(n) || difference(n).q) return {Rule::direct};
            return {};
        };
        for (int n = 1; n < finite_limit; ++n)
            if (admissible(U64(n))) out[n] = find(U64(n));
        return out;
    }();
    return plans;
}

constexpr Plan large_plan(U64 s) {
    U64 q = (s+7)/8;
    while (std::gcd(q,U64{30}) != 1) ++q;
    return {Rule::truncate,q,s-7*q};
}

// Shifting s by 240 increments both q and r by 30.
static_assert([] {
    for (U64 s = first_large; s < first_large+240; ++s) {
        Plan p = large_plan(s);
        if (p.b < 7 || p.b > p.a || p.a >= s || p.b >= s) return false;
    }
    return true;
}());

Plan construction(U64 n) {
    if (n < finite_limit) return finite_plans()[n];
    return large_plan(n/42);
}

void generate(U64 n, const Emit& emit);

void attach(U64 size, U64 shared, U64 h, auto foreach_offset, const Emit& emit) {
    // When h=7, relabel the first child block onto the common seven points.
    PointBlock from{}, to{};
    int swaps = 0;
    bool first = h == 7;
    generate(size+h,[&](const PointBlock& b) {
        if (first) {
            first = false;
            for (int i = 0; i < 7; ++i) {
                U64 x = b[i];
                for (int j = 0; j < swaps; ++j)
                    if (x == from[j]) x = to[j];
                    else if (x == to[j]) x = from[j];
                if (x != size+U64(i)) {
                    from[swaps] = x;
                    to[swaps++] = size+U64(i);
                }
            }
            return;
        }
        foreach_offset([&](U64 start) {
            emit(block<U64>([&](int i) {
                U64 x = b[i];
                for (int j = 0; j < swaps; ++j)
                    if (x == from[j]) x = to[j];
                    else if (x == to[j]) x = from[j];
                return x < size ? start+x : shared+(x-size);
            }));
        });
    });
}

void common_block(U64 shared, U64 h, const Emit& emit) {
    if (h == 7) emit(block<U64>([&](int i) { return shared+U64(i); }));
}

Blocks delete_point(int v) {
    Blocks rows;
    std::vector<U16> relabel(v);
    int pos = 0;
    generate(U64(v),[&](const PointBlock& b) {
        if (std::ranges::find(b,U64(v-1)) != b.end()) {
            for (U64 x : b) if (x != U64(v-1)) relabel[x] = U16(pos++);
        } else {
            rows.push_back(block([&](int i) { return b[i]; }));
        }
    });
    for (Block& b : rows) for (U16& x : b) x = relabel[x];
    return rows;
}

void punctured_plane(int q, const VisitRow& visit) {
    Field f(q);
    ArrayRow row{};
    for (int m = 0; m <= q; ++m) for (int t = 1; t < q; ++t) {
        for (int i = 0; i < q; ++i) {
            int x = m == q ? t : i, y = m == q ? i : f.add(f.multiply(m,i),t);
            int slope = q;
            if (x) for (slope = 0; f.multiply(slope,x) != y; ++slope) {}
            row[i] = U64((q-1)*slope+(x ? x : y)-1);
        }
        visit(row);
    }
}

const Blocks& link42(int k) {
    static std::map<int,Blocks> cache;
    auto [it, fresh] = cache.try_emplace(k);
    Blocks& rows = it->second;
    if (!fresh) return rows;
    assert(k == 7 || k == 8 || k == 9);
    if (k == 7) {
        td(7,42,[&](const ArrayRow& b) {
            rows.push_back(block([&](int i) { return 42*i+b[i]; }));
        });
    } else if (k == 9) {
        punctured_plane(8,[&](const ArrayRow& b) {
            punctured_plane(7,[&](const ArrayRow& inner) {
                rows.push_back(block([&](int i) { return 6*b[inner[i]/6]+inner[i]%6; }));
            });
        });
    } else {
        punctured_plane(7,[&](const ArrayRow& b) {
            td(7,7,[&](const ArrayRow& inner) {
                rows.push_back(block([&](int i) { return 7*b[i]+inner[i]; }));
            });
        });
    }
    return rows;
}

void weighted(U64 n, Plan plan, const Emit& emit) {
    auto [rule,q,r,t] = plan;
    U64 e = n%42, shared = n-e;
    common_block(shared,e,emit);
    U64 full = 42*q;
    attach(full,shared,e,[&](auto visit) {
        for (U64 i = 0; i < 7; ++i) visit(i*full);
    },emit);

    ArrayRow sizes{};
    std::ranges::fill(std::span(sizes).first(7),q);
    int depth = 7;
    U64 start = 7*full;
    for (U64 tail : {r,t}) if (tail) {
        attach(42*tail,shared,e,[&](auto visit) { visit(start); },emit);
        sizes[depth++] = tail;
        start += 42*tail;
    }

    td(depth,q,[&](const ArrayRow& row) {
        ArrayRow offsets{};
        int count = 0;
        U64 start = 0;
        for (int i = 0; i < depth; ++i) {
            if (row[i] < sizes[i]) offsets[count++] = start+42*row[i];
            start += 42*sizes[i];
        }
        for (const Block& b : link42(count))
            emit(block<U64>([&](int i) { return offsets[b[i]/42]+b[i]%42; }));
    });
}

void generate(U64 n, const Emit& emit) {
    Plan plan = construction(n);
    auto [rule,a,b,h] = plan;
    switch (rule) {
        case Rule::direct:
            for (const Block& row : finite(int(n)))
                emit(block<U64>([&](int i) { return row[i]; }));
            break;
        case Rule::join:
            common_block(n-b,b,emit);
            attach(a,n-b,b,[&](auto visit) {
                for (U64 i = 0; i < 7; ++i) visit(i*a);
            },emit);
            td(7,a,[&](const ArrayRow& row) {
                emit(block<U64>([&](int i) { return U64(i)*a+row[i]; }));
            });
            break;
        case Rule::point: {
            U64 size = 6*b;
            common_block(n-h,h,emit);
            attach(size,n-h,h,[&](auto visit) {
                for (U64 x = 0; x < n-h; x += size) visit(x);
            },emit);
            auto expand = [&](const auto& row) {
                td(7,b,[&](const ArrayRow& inner) {
                    emit(block<U64>([&](int i) { return b*row[i]+inner[i]; }));
                });
            };
            for (const Block& row : delete_point(int(a))) expand(row);
            break;
        }
        case Rule::truncate:
            weighted(n,plan,emit);
            break;
        case Rule::resolution:
            for (const Block& row : resolved_filling(int(a)))
                emit(block<U64>([&](int i) { return row[i]; }));
            generate(b,[&](const PointBlock& row) {
                emit(block<U64>([&](int i) { return a+row[i]; }));
            });
            break;
        case Rule::frame:
            for (const Block& row : frame_filling(int(a),int(b)))
                emit(block<U64>([&](int i) { return row[i]; }));
            break;
        case Rule::resolution_hole:
        case Rule::joined_hole: {
            Blocks local = rule == Rule::resolution_hole ? resolved_filling(int(a)) : joined_hole(int(a/6));
            for (const Block& row : glue_hole(int(a),int(b),int(h),local))
                emit(block<U64>([&](int i) { return row[i]; }));
            break;
        }
        case Rule::missing:
            std::abort();
    }
}

#ifndef S27N_NO_MAIN
int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::string_view input(argv[1]);
    U64 n = 0;
    auto [end,error] = std::from_chars(input.data(),input.data()+input.size(),n);
    if (error != std::errc{} || end != input.data()+input.size() ||
        n < 7 || !admissible(n) || construction(n).rule == Rule::missing) return 1;

    int width = 1;
    for (U64 x = n-1; x >= 10; x /= 10) ++width;
    generate(n,[&](PointBlock row) {
        std::ranges::sort(row);
        for (int i = 0; i < 7; ++i)
            if (std::printf("%0*" PRIu64 "%c",width,row[i],i == 6 ? '\n' : ',') < 0)
                std::exit(1);
    });
    return std::fflush(stdout) != 0;
}
#endif
