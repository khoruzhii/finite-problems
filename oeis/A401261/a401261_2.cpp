// Minimum number of clues in a 2n X 2n Takuzu puzzle with a unique solution (OEIS A401261).
// C++20 program by Kirill Khoruzhii, Oct 19 2026, v1.
// 
// Lower bound, n = 1..6.
// 
// Use rotations, reflections and complementation to reduce row prefixes.
// Complete them using an indexed four-row suffix search. Exclude smaller
// defining sets by disjoint trades and exact hitting-set refinement.
// 
// n	a(n)
// 1	1
// 2	4
// 3	5
// 4	7
// 5	8
// 6	10
//
// Check that every completion in the selected prefix range needs > a(n)-1 clues.
// Select prefixes from start% to finish% of the total, using integer percentages.
// With 0 100, OK confirms the lower bound for the chosen n.
// Usage: takuzu_lb n [threads] [start finish]
// Defaults: hardware thread count and range 0 100.
// Print OK if the bound holds throughout the range, otherwise FAIL.
// 
// Approximate single-thread times:
// a(5) > 7   in 1 hour
// a(6) > 9   in 12 years

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <compare>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <iostream>
#include <memory>
#include <mutex>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <utility>
#include <vector>

using U8 = std::uint8_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;

constexpr int max_side = 12;
constexpr int max_cells = max_side * max_side;
struct Bits {
    std::array<U64, 4> word{};
    auto operator<=>(const Bits&) const = default;
    bool any() const { return (word[0] | word[1] | word[2] | word[3]) != 0; }
    bool has(int i) const { return (word[i / 64] >> (i % 64)) & 1; }
    void set(int i) { word[i / 64] |= U64(1) << (i % 64); }
    void reset(int i) { word[i / 64] &= ~(U64(1) << (i % 64)); }
    int count() const {
        int result = 0;
        for (U64 value : word) result += std::popcount(value);
        return result;
    }
    int first() const {
        for (int j = 0; j < 4; ++j)
            if (word[j]) return 64 * j + std::countr_zero(word[j]);
        return -1;
    }
    int pop() { int i = first(); reset(i); return i; }
    Bits operator&(const Bits& other) const {
        Bits result;
        for (int j = 0; j < 4; ++j) result.word[j] = word[j] & other.word[j];
        return result;
    }
    Bits operator|(const Bits& other) const {
        Bits result;
        for (int j = 0; j < 4; ++j) result.word[j] = word[j] | other.word[j];
        return result;
    }
    Bits operator-(const Bits& other) const {
        Bits result;
        for (int j = 0; j < 4; ++j) result.word[j] = word[j] & ~other.word[j];
        return result;
    }
    bool meets(const Bits& other) const {
        for (int j = 0; j < 4; ++j) if (word[j] & other.word[j]) return true;
        return false;
    }
    bool subset(const Bits& other) const {
        for (int j = 0; j < 4; ++j) if (word[j] & ~other.word[j]) return false;
        return true;
    }
    static Bits all(int size) {
        Bits result;
        for (int i = 0; i < size; ++i) result.set(i);
        return result;
    }
    static Bits single(int i) { Bits result; result.set(i); return result; }
};

using State = std::array<Bits, 2 * max_side>;
using Supports = std::vector<Bits>;

struct Board {
    int side;
    std::array<U32, max_side> row{};
    int get(int r, int c) const { return (row[r] >> c) & 1; }
    std::array<U32, max_side> columns() const {
        std::array<U32, max_side> result{};
        for (int r = 0; r < side; ++r)
            for (int c = 0; c < side; ++c) result[c] |= get(r, c) << r;
        return result;
    }
    Board flip(Bits cells) const {
        Board result = *this;
        while (cells.any()) {
            int i = cells.pop();
            result.row[i / side] ^= 1u << (i % side);
        }
        return result;
    }
    Bits difference(const Board& other) const {
        Bits result;
        for (int r = 0; r < side; ++r)
            for (U32 changed = row[r] ^ other.row[r]; changed; changed &= changed - 1)
                result.set(r * side + std::countr_zero(changed));
        return result;
    }
};

struct Pair {
    int a, b;
    U32 mask;
};

struct Model {
    int side, count = 0, pair_count = 0;
    U32 full;
    std::vector<U32> patterns;
    std::array<int, 1 << max_side> index;
    std::array<std::array<Bits, 2>, max_side> cell{};
    Bits all;
    std::vector<Pair> pairs;
    std::vector<int> flip;
    std::vector<Bits> subset, pair_safe;

    explicit Model(int side) : side(side), full((1u << side) - 1) {
        index.fill(-1);
        for (U32 pattern = 0; pattern <= full; ++pattern) if (legal(pattern)) {
            index[pattern] = count++;
            patterns.push_back(pattern);
        }
        all = Bits::all(count);
        for (int i = 0; i < count; ++i)
            for (int c = 0; c < side; ++c) cell[c][(patterns[i] >> c) & 1].set(i);
        for (int i = 0; i < side; ++i)
            for (int j = i + 1; j < side; ++j) {
                pairs.push_back({i, j, (1u << i) | (1u << j)});
                ++pair_count;
            }
        std::vector<Bits> safe(count);
        flip.resize(count * pair_count);
        for (int i = 0; i < count; ++i)
            for (int j = 0; j < pair_count; ++j) {
                int next = index[patterns[i] ^ pairs[j].mask];
                flip[i * pair_count + j] = next;
                if (next >= 0) safe[i].set(j);
            }
        subset.resize(full + 1);
        for (U32 mask = 0; mask <= full; ++mask)
            for (int j = 0; j < pair_count; ++j)
                if ((mask & pairs[j].mask) == pairs[j].mask) subset[mask].set(j);
        pair_safe.resize(count * count);
        for (int i = 0; i < count; ++i)
            for (int j = 0; j < count; ++j)
                pair_safe[i * count + j] = safe[i] & safe[j] & subset[patterns[i] ^ patterns[j]];
    }

    bool legal(U32 pattern) const {
        U32 changes = pattern ^ (pattern >> 1), mask = (1u << (side - 2)) - 1;
        return std::popcount(pattern) == side / 2 && ((changes | (changes >> 1)) & mask) == mask;
    }

    bool valid(const Board& board) const {
        auto columns = board.columns();
        for (int i = 0; i < side; ++i) {
            if (!legal(board.row[i]) || !legal(columns[i])) return false;
            for (int j = 0; j < i; ++j)
                if (board.row[i] == board.row[j] || columns[i] == columns[j]) return false;
        }
        return true;
    }

    State initial() const {
        State state{};
        for (int line = 0; line < 2 * side; ++line) state[line] = all;
        return state;
    }

    bool propagate(State& state) const {
        U32 dirty = (1u << (2 * side)) - 1;
        while (dirty) {
            int line = std::countr_zero(dirty);
            dirty &= dirty - 1;
            Bits domain = state[line];
            if (!domain.any()) return false;
            int orientation = line / side, position = line % side;
            if (domain.count() == 1) {
                int pattern = domain.first();
                for (int j = 0; j < side; ++j) {
                    int other = orientation * side + j;
                    if (other != line && state[other].has(pattern)) {
                        state[other].reset(pattern);
                        if (!state[other].any()) return false;
                        dirty |= 1u << other;
                    }
                }
            }
            for (int j = 0; j < side; ++j) {
                bool zero = domain.meets(cell[j][0]), one = domain.meets(cell[j][1]);
                if (zero && one) continue;
                int other = (1 - orientation) * side + j;
                Bits narrowed = state[other] & cell[position][one];
                if (narrowed != state[other]) {
                    state[other] = narrowed;
                    if (!narrowed.any()) return false;
                    dirty |= 1u << other;
                }
            }
        }
        return true;
    }

    int branching(const State& state) const {
        int selected = -1, width = count + 1;
        for (int line = 0; line < 2 * side; ++line) {
            int size = state[line].count();
            if (size > 1 && size < width) { selected = line; width = size; }
        }
        return selected;
    }

    Board board(const State& state) const {
        Board result{side};
        for (int r = 0; r < side; ++r) result.row[r] = patterns[state[r].first()];
        return result;
    }
};

struct Oracle {
    const Model& model;
    const Board& target;
    std::array<U32, max_side> columns;
    Board answer;
    Oracle(const Model& model, const Board& target)
        : model(model), target(target), columns(target.columns()), answer{model.side} {}
    bool visit(State state) {
        if (!model.propagate(state)) return false;
        int selected = model.branching(state);
        if (selected < 0) {
            Board board = model.board(state);
            if (board.row == target.row) return false;
            answer = board;
            return true;
        }
        U32 wanted = selected < model.side ? target.row[selected] : columns[selected - model.side];
        std::vector<int> choices;
        Bits domain = state[selected];
        while (domain.any()) choices.push_back(domain.pop());
        std::stable_sort(choices.begin(), choices.end(), [&](int a, int b) {
            return std::popcount(model.patterns[a] ^ wanted) < std::popcount(model.patterns[b] ^ wanted);
        });
        for (int pattern : choices) {
            State next = state;
            next[selected] = Bits::single(pattern);
            if (visit(next)) return true;
        }
        return false;
    }
    bool alternate(Bits clues) {
        State state;
        state.fill(model.all);
        while (clues.any()) {
            int i = clues.pop(), r = i / model.side, c = i % model.side;
            int value = target.get(r, c);
            state[r] = state[r] & model.cell[c][value];
            state[model.side + c] = state[model.side + c] & model.cell[r][value];
        }
        return visit(state);
    }
};

Supports minimize(Supports supports) {
    std::sort(supports.begin(), supports.end(), [](const Bits& a, const Bits& b) {
        return a.count() != b.count() ? a.count() < b.count() : a < b;
    });
    Supports result;
    for (Bits support : supports) {
        bool redundant = false;
        for (Bits smaller : result) if (smaller.subset(support)) { redundant = true; break; }
        if (!redundant) result.push_back(support);
    }
    return result;
}

bool hitting_set(const Supports& supports, int cells, int limit, Bits& answer) {
    auto visit = [&](auto&& self, const Supports& edges, Bits allowed, Bits chosen, int left) -> bool {
        if (edges.empty()) { answer = chosen; return true; }
        if (left <= 0) return false;
        std::array<int, max_cells> score{};
        Supports remaining;
        Bits pick;
        int smallest = cells + 1;
        for (Bits edge : edges) {
            edge = edge & allowed;
            if (!edge.any()) return false;
            if (edge.count() < smallest) { smallest = edge.count(); pick = edge; }
            remaining.push_back(edge);
            while (edge.any()) ++score[edge.pop()];
        }
        int maximum = *std::max_element(score.begin(), score.begin() + cells);
        if (int(edges.size()) > left * maximum) return false;
        std::sort(remaining.begin(), remaining.end(), [](const Bits& a, const Bits& b) {
            return a.count() < b.count();
        });
        Bits used;
        int disjoint = 0;
        for (Bits edge : remaining) if (!used.meets(edge)) {
            used = used | edge;
            if (++disjoint > left) return false;
        }
        std::vector<int> choices;
        while (pick.any()) choices.push_back(pick.pop());
        std::sort(choices.begin(), choices.end(), [&](int a, int b) {
            return score[a] != score[b] ? score[a] > score[b] : a < b;
        });
        for (int cell : choices) {
            Supports next;
            next.reserve(edges.size());
            for (Bits edge : edges) if (!edge.has(cell)) next.push_back(edge);
            Bits selected = chosen;
            selected.set(cell);
            allowed.reset(cell);
            if (self(self, next, allowed, selected, left - 1)) return true;
        }
        return false;
    };
    return visit(visit, supports, Bits::all(cells), {}, limit);
}

bool packing(const Supports& edges, int need) {
    if (int(edges.size()) < need) return false;
    std::array<int, max_cells> frequency{};
    for (auto edge : edges) while (edge.any()) ++frequency[edge.pop()];
    std::vector<std::pair<int, int>> order;
    for (int i = 0; i < int(edges.size()); ++i) {
        int score = 0;
        auto edge = edges[i];
        while (edge.any()) score += frequency[edge.pop()];
        order.emplace_back(score, i);
    }
    std::sort(order.begin(), order.end());
    for (int offset = 0; offset < std::min(8, int(order.size())); ++offset) {
        Bits used;
        int count = 0;
        for (int i = 0; i < int(order.size()); ++i) {
            auto edge = edges[order[(i + offset) % order.size()].second];
            if (used.meets(edge)) continue;
            used = used | edge;
            if (++count == need) return true;
        }
    }
    return false;
}

bool rectangle_packing(const Model& model, const Board& board, int need, Supports& edges) {
    edges.clear();
    auto columns = board.columns();
    std::array<int, max_side> rows{}, cols{};
    std::array<int, 256> row_owner, col_owner;
    row_owner.fill(-1);
    col_owner.fill(-1);
    for (int i = 0; i < model.side; ++i) {
        rows[i] = model.index[board.row[i]];
        cols[i] = model.index[columns[i]];
        row_owner[rows[i]] = col_owner[cols[i]] = i;
    }
    auto valid = [&](int row_pair, int col_pair) {
        int a = model.pairs[row_pair].a, b = model.pairs[row_pair].b;
        int c = model.pairs[col_pair].a, d = model.pairs[col_pair].b;
        if (!model.pair_safe[cols[c] * model.count + cols[d]].has(row_pair)) return false;
        for (int r : {a, b}) {
            int owner = row_owner[model.flip[rows[r] * model.pair_count + col_pair]];
            if (owner >= 0 && owner != a && owner != b) return false;
        }
        for (int q : {c, d}) {
            int owner = col_owner[model.flip[cols[q] * model.pair_count + row_pair]];
            if (owner >= 0 && owner != c && owner != d) return false;
        }
        return true;
    };
    std::array<U32, max_side> used{};
    int count = 0;
    for (int pair = 0; pair < model.pair_count; ++pair) {
        int a = model.pairs[pair].a, b = model.pairs[pair].b;
        Bits choices = model.pair_safe[rows[a] * model.count + rows[b]] &
                       model.subset[model.full & ~(used[a] | used[b])];
        while (choices.any()) {
            int columns_pair = choices.pop();
            if (!valid(pair, columns_pair)) continue;
            used[a] |= model.pairs[columns_pair].mask;
            used[b] |= model.pairs[columns_pair].mask;
            if (++count == need) return true;
            choices = choices & model.subset[model.full & ~(used[a] | used[b])];
        }
    }
    for (int pair = 0; pair < model.pair_count; ++pair) {
        int a = model.pairs[pair].a, b = model.pairs[pair].b;
        Bits choices = model.pair_safe[rows[a] * model.count + rows[b]];
        while (choices.any()) {
            int columns_pair = choices.pop();
            if (!valid(pair, columns_pair)) continue;
            Bits edge;
            for (int r : {a, b})
                for (int c : {model.pairs[columns_pair].a, model.pairs[columns_pair].b}) edge.set(r * model.side + c);
            edges.push_back(edge);
        }
    }
    return packing(edges, need);
}

bool six_cycle_packing(const Model& model, const Board& board, int need, Supports& edges) {
    auto columns = board.columns();
    std::array<std::array<std::vector<int>, max_side>, max_side> arcs;
    for (int a = 0; a < model.side; ++a)
        for (int b = 0; b < model.side; ++b)
            for (int r = 0; r < model.side; ++r)
                if (!board.get(r, a) && board.get(r, b) &&
                    model.index[board.row[r] ^ (1u << a) ^ (1u << b)] >= 0) arcs[a][b].push_back(r);
    Bits used;
    int count = 0;
    for (auto edge : edges) if (!used.meets(edge)) {
        used = used | edge;
        ++count;
    }
    if (count >= need) return true;
    auto accept = [&](const std::array<int, 3>& rows, const std::array<int, 3>& cols) {
        Bits edge;
        for (int i = 0; i < 3; ++i) {
            edge.set(rows[i] * model.side + cols[i]);
            edge.set(rows[i] * model.side + cols[(i + 1) % 3]);
        }
        if (!model.valid(board.flip(edge))) return false;
        edges.push_back(edge);
        if (!used.meets(edge)) {
            used = used | edge;
            ++count;
        }
        return count >= need;
    };
    for (int a = 0; a < model.side; ++a)
        for (int b = a + 1; b < model.side; ++b)
            for (int c = a + 1; c < model.side; ++c) if (b != c)
                for (int r : arcs[a][b])
                    for (int s : arcs[b][c]) if (r != s && model.index[columns[b] ^ (1u << r) ^ (1u << s)] >= 0)
                        for (int t : arcs[c][a]) if (t != r && t != s && accept({r, s, t}, {a, b, c})) return true;
    return packing(edges, need);
}

void add_trades(const Model& model, const Board& board, Supports& edges) {
    auto columns = board.columns();
    auto accept = [&](Bits mask) {
        if (model.valid(board.flip(mask))) edges.push_back(mask);
    };
    for (int orientation = 0; orientation < 2; ++orientation) {
        auto lines = orientation ? columns : board.row;
        for (int a = 0; a < model.side; ++a)
            for (int b = a + 1; b < model.side; ++b) {
                U32 difference = lines[a] ^ lines[b];
                for (U32 pattern : model.patterns) {
                    U32 delta = pattern ^ lines[a];
                    if (!delta || (delta & ~difference) || !model.legal(lines[b] ^ delta)) continue;
                    Bits edge;
                    for (; delta; delta &= delta - 1) {
                        int c = std::countr_zero(delta);
                        edge.set(orientation ? c * model.side + a : a * model.side + c);
                        edge.set(orientation ? c * model.side + b : b * model.side + c);
                    }
                    accept(edge);
                }
            }
    }
    edges = minimize(std::move(edges));
}

U64 mix(U64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

std::vector<State> make_tasks(const Model& model) {
    if (model.side == 2) return {model.initial()};
    std::vector<U32> type;
    for (U32 pattern : model.patterns) {
        U32 reversed = 0;
        for (int c = 0; c < model.side; ++c)
            reversed |= ((pattern >> c) & 1u) << (model.side - 1 - c);
        type.push_back(std::min({pattern, reversed, pattern ^ model.full, reversed ^ model.full}));
    }
    std::vector<State> tasks;
    for (int first = 0; first < model.count; ++first) if (type[first] == model.patterns[first]) {
        Bits border;
        for (int i = 0; i < model.count; ++i) if (type[i] >= model.patterns[first]) border.set(i);
        for (int second = 0; second < model.count; ++second) if (first != second) {
            State state = model.initial();
            state[0] = Bits::single(first);
            state[1] = Bits::single(second);
            state[model.side - 1] = state[model.side] = state[2 * model.side - 1] = border;
            if (!model.propagate(state)) continue;
            int line = model.branching(state);
            if (line < 0) tasks.push_back(state);
            else {
                Bits choices = state[line];
                while (choices.any()) {
                    State child = state;
                    child[line] = Bits::single(choices.pop());
                    tasks.push_back(child);
                }
            }
        }
    }
    for (std::size_t i = tasks.size(); i > 1; --i)
        std::swap(tasks[i - 1], tasks[mix(i - 1) % i]);
    return tasks;
}

struct TailIndex {
    struct Entry {
        U32 key;
        std::array<U8, 4> rows;
        U32 orders;
    };

    const Model& model;
    std::vector<Bits> equal;
    Bits pairs;
    std::array<std::array<int, 4>, 24> permutations{};
    std::array<std::array<U32, 16>, 16> reorder{};
    std::array<std::array<U32, 16>, 4> placement{};
    std::vector<Entry> entries;
    std::vector<U32> begin;

    explicit TailIndex(const Model& model)
        : model(model), equal(model.count),
          pairs(Bits::all(model.pair_count)) {
        std::array<int, 4> permutation{0, 1, 2, 3};
        int order = 0;
        do {
            permutations[order] = permutation;
            U32 bit = U32(1) << order++;
            for (int input = 0; input < 16; ++input) {
                int output = 0;
                for (int row = 0; row < 4; ++row)
                    output |= ((input >> permutation[row]) & 1) << row;
                reorder[input][output] |= bit;
            }
            for (int row = 0; row < 4; ++row)
                for (int allowed = 0; allowed < 16; ++allowed)
                    if (allowed & (1 << row))
                        placement[permutation[row]][allowed] |= bit;
        } while (std::next_permutation(permutation.begin(), permutation.end()));

        for (int row = 0; row < model.count; ++row)
            for (int pair = 0; pair < model.pair_count; ++pair)
                if (((model.patterns[row] >> model.pairs[pair].a) & 1) ==
                    ((model.patterns[row] >> model.pairs[pair].b) & 1))
                    equal[row].set(pair);
        U32 keys = 1;
        for (int c = 0; c < model.side; ++c) keys *= 3;
        std::array<U32, 16> legal_orders{};
        for (int input = 0; input < 16; ++input)
            for (int output = 0; output < 16; ++output)
                if ((((output ^ (output >> 1)) | ((output >> 1) ^ (output >> 2))) & 3) == 3)
                    legal_orders[input] |= reorder[input][output];

        for (int a = 0; a < model.count; ++a)
            for (int b = a + 1; b < model.count; ++b)
                for (int c = b + 1; c < model.count; ++c)
                    for (int d = c + 1; d < model.count; ++d) {
                        U32 x = model.patterns[a], y = model.patterns[b];
                        U32 z = model.patterns[c], w = model.patterns[d];
                        if (((x & y & z & w) | (~x & ~y & ~z & ~w)) & model.full)
                            continue;
                        U32 orders = (U32(1) << 24) - 1;
                        for (int column = 0; column < model.side && orders; ++column) {
                            int pattern = ((x >> column) & 1) | (((y >> column) & 1) << 1) |
                                          (((z >> column) & 1) << 2) | (((w >> column) & 1) << 3);
                            orders &= legal_orders[pattern];
                        }
                        if (!orders)
                            continue;
                        U32 low = x ^ y ^ z ^ w;
                        U32 high = (x & y) | (x & z) | (y & z) | ((x ^ y ^ z) & w);
                        std::array<U8, 4> rows{U8(a), U8(b), U8(c), U8(d)};
                        entries.push_back({key(low, high), rows, orders});
                    }
        std::sort(entries.begin(), entries.end(), [](const Entry& a, const Entry& b) {
            return a.key != b.key ? a.key < b.key : a.rows < b.rows;
        });
        begin.resize(keys + 1);
        for (const Entry& entry : entries)
            ++begin[entry.key + 1];
        std::partial_sum(begin.begin(), begin.end(), begin.begin());
    }

    U32 key(U32 low, U32 high) const {
        U32 result = 0;
        for (int c = model.side - 1; c >= 0; --c)
            result = 3 * result + ((low >> c) & 1u) + 2 * ((high >> c) & 1u) - 1;
        return result;
    }
};

struct TailSearch {
    struct Rectangle {
        int row1, row2, column1, column2;
        U32 mask, penultimate, last;
        int forbidden1, forbidden2;
        Bits different;
    };

    const TailIndex& index;
    std::vector<Rectangle> rectangles;
    Bits equal_columns;

    explicit TailSearch(const TailIndex& index) : index(index) {}

    int pair_index(int a, int b) const {
        if (a > b)
            std::swap(a, b);
        return a * (2 * index.model.side - a - 1) / 2 + b - a - 1;
    }

    void prepare(const Board& prefix, const std::array<U32, max_side>& columns) {
        const Model& model = index.model;
        int depth = model.side - 4;
        rectangles.clear();
        equal_columns = {};
        std::array<int, 256> owner;
        owner.fill(-1);
        for (int row = 0; row < depth; ++row)
            owner[model.index[prefix.row[row]]] = row;
        for (int pair = 0; pair < model.pair_count; ++pair)
            if (columns[model.pairs[pair].a] == columns[model.pairs[pair].b])
                equal_columns.set(pair);
        U32 triple_mask = (U32(1) << (depth - 2)) - 1;
        for (int pair = 0; pair < model.pair_count; ++pair) {
            int a = model.pairs[pair].a, b = model.pairs[pair].b;
            if (b >= depth)
                continue;
            Bits choices = model.pair_safe[model.index[prefix.row[a]] * model.count +
                                           model.index[prefix.row[b]]];
            while (choices.any()) {
                int columns_pair = choices.pop();
                int c = model.pairs[columns_pair].a, d = model.pairs[columns_pair].b;
                int x = model.index[prefix.row[a] ^ model.pairs[columns_pair].mask];
                int y = model.index[prefix.row[b] ^ model.pairs[columns_pair].mask];
                if ((owner[x] >= 0 && owner[x] != a && owner[x] != b) ||
                    (owner[y] >= 0 && owner[y] != a && owner[y] != b))
                    continue;
                U32 changed_c = columns[c] ^ model.pairs[pair].mask;
                U32 changed_d = columns[d] ^ model.pairs[pair].mask;
                if ((((changed_c ^ (changed_c >> 1)) | ((changed_c >> 1) ^ (changed_c >> 2))) &
                     triple_mask) != triple_mask ||
                    (((changed_d ^ (changed_d >> 1)) | ((changed_d >> 1) ^ (changed_d >> 2))) &
                     triple_mask) != triple_mask)
                    continue;
                Rectangle rectangle{a, b, c, d, model.pairs[columns_pair].mask, prefix.row[depth - 2],
                                    prefix.row[depth - 1], owner[x] < 0 ? x : -1,
                                    owner[y] < 0 ? y : -1, {}};
                if (a == depth - 2 || b == depth - 2)
                    rectangle.penultimate ^= rectangle.mask;
                if (a == depth - 1 || b == depth - 1)
                    rectangle.last ^= rectangle.mask;
                for (int column = 0; column < model.side; ++column) {
                    if (column == c || column == d)
                        continue;
                    if (columns[column] == changed_c)
                        rectangle.different.set(pair_index(c, column));
                    if (columns[column] == changed_d)
                        rectangle.different.set(pair_index(d, column));
                }
                rectangles.push_back(rectangle);
            }
        }
    }

    bool packing(const std::array<U8, 4>& rows, Bits equal, U32 first_any, U32 first_all,
                 U32 first_pair_one, U32 first_pair_zero, int need) {
        const Model& model = index.model;
        Bits membership;
        for (int row : rows)
            membership.set(row);
        auto valid = [&](const Rectangle& rectangle) {
            return !(rectangle.forbidden1 >= 0 && membership.has(rectangle.forbidden1)) &&
                   !(rectangle.forbidden2 >= 0 && membership.has(rectangle.forbidden2)) &&
                   !rectangle.different.meets(equal) &&
                   !(rectangle.penultimate & rectangle.last & first_any) &&
                   !((~rectangle.penultimate & ~rectangle.last & ~first_all) & model.full) &&
                   !(rectangle.last & first_pair_one) &&
                   !((~rectangle.last & first_pair_zero) & model.full);
        };
        std::array<U32, max_side> used{};
        int count = 0;
        for (const Rectangle& rectangle : rectangles) {
            if (((used[rectangle.row1] | used[rectangle.row2]) & rectangle.mask) || !valid(rectangle))
                continue;
            used[rectangle.row1] |= rectangle.mask;
            used[rectangle.row2] |= rectangle.mask;
            if (++count == need)
                return true;
        }

        return false;
    }

    void run(const State& state, int limit, auto&& leaf) {
        const Model& model = index.model;
        int depth = model.side - 4;
        Board prefix;
        prefix.side = model.side;
        Bits used;
        std::array<U32, max_side> columns{};
        for (int row = 0; row < depth; ++row) {
            int id = state[row].first();
            used.set(id);
            prefix.row[row] = model.patterns[id];
            for (int column = 0; column < model.side; ++column)
                columns[column] |= prefix.get(row, column) << row;
        }
        U32 low = 0, high = 0;
        std::array<int, max_side> need{};
        for (int column = 0; column < model.side; ++column) {
            need[column] = model.side / 2 - std::popcount(columns[column]);
            if (need[column] < 1 || need[column] > 3)
                return;
            low |= U32(need[column] & 1) << column;
            high |= U32(need[column] >> 1) << column;
        }
        std::array<std::array<U32, 16>, max_side> compatible{};
        std::array<U8, 256> positions{};
        for (int id = 0; id < model.count; ++id)
            for (int row = 0; row < 4; ++row)
                if (state[depth + row].has(id))
                    positions[id] |= U8(1 << row);
        for (int column = 0; column < model.side; ++column) {
            U32 allowed = 0;
            for (int suffix = 0; suffix < 16; ++suffix) {
                int id = model.index[columns[column] | (U32(suffix) << depth)];
                if (id >= 0 && state[model.side + column].has(id))
                    allowed |= U32(1) << suffix;
            }
            if (!allowed)
                return;
            for (int pattern = 0; pattern < 16; ++pattern) {
                if (std::popcount(U32(pattern)) != need[column])
                    continue;
                for (U32 choices = allowed; choices; choices &= choices - 1)
                    compatible[column][pattern] |=
                        index.reorder[pattern][std::countr_zero(choices)];
            }
        }
        prepare(prefix, columns);

        U32 key = index.key(low, high);
        for (U32 at = index.begin[key]; at < index.begin[key + 1]; ++at) {
            const TailIndex::Entry& entry = index.entries[at];
            const auto& rows = entry.rows;
            U32 orders = entry.orders;
            for (int row = 0; row < 4; ++row) {
                if (used.has(rows[row])) {
                    orders = 0;
                    break;
                }
                orders &= index.placement[row][positions[rows[row]]];
            }
            if (!orders)
                continue;
            Bits equal = index.pairs;
            for (int row : rows)
                equal = equal & index.equal[row];
            if (equal.meets(equal_columns))
                continue;
            for (int column = 0; column < model.side && orders; ++column) {
                int pattern = 0;
                for (int row = 0; row < 4; ++row)
                    pattern |= ((model.patterns[rows[row]] >> column) & 1) << row;
                orders &= compatible[column][pattern];
            }
            if (!orders)
                continue;
            U32 first_any = 0, first_all = model.full, first_pair_one = 0, first_pair_zero = 0;
            for (U32 choices = orders; choices; choices &= choices - 1) {
                const auto& permutation = index.permutations[std::countr_zero(choices)];
                U32 first = model.patterns[rows[permutation[0]]];
                U32 second = model.patterns[rows[permutation[1]]];
                first_any |= first;
                first_all &= first;
                first_pair_one |= first & second;
                first_pair_zero |= (~first & ~second) & model.full;
            }
            if (packing(rows, equal, first_any, first_all, first_pair_one, first_pair_zero, limit + 1))
                continue;
            for (U32 choices = orders; choices; choices &= choices - 1) {
                const auto& permutation = index.permutations[std::countr_zero(choices)];
                Board board = prefix;
                for (int row = 0; row < 4; ++row)
                    board.row[depth + row] = model.patterns[rows[permutation[row]]];
                leaf(board);
            }
        }
    }
};

struct Worker {
    const Model& model;
    std::mutex& output_mutex;
    int limit;
    Supports trades;
    std::unique_ptr<TailSearch> tail;

    Worker(const Model& model, const TailIndex* index, std::mutex& output_mutex, int limit)
        : model(model), output_mutex(output_mutex), limit(limit) {
        if (index) tail = std::make_unique<TailSearch>(*index);
    }

    void leaf(const Board& board) {
        if (rectangle_packing(model, board, limit + 1, trades)) return;
        if (six_cycle_packing(model, board, limit + 1, trades)) return;
        add_trades(model, board, trades);
        if (packing(trades, limit + 1)) return;
        Oracle oracle(model, board);
        Bits clues;
        while (hitting_set(trades, model.side * model.side, limit, clues)) {
            if (!oracle.alternate(clues)) {
                std::lock_guard lock(output_mutex);
                std::cout << "FAIL\n";
                std::exit(1);
            }
            trades.push_back(board.difference(oracle.answer));
            trades = minimize(std::move(trades));
        }
    }

    void visit(State state) {
        if (!model.propagate(state)) return;
        int line = 0;
        if (tail) {
            while (line < model.side - 4 && state[line].count() == 1) ++line;
            if (line == model.side - 4) {
                tail->run(state, limit, [&](const Board& board) { leaf(board); });
                return;
            }
        } else {
            line = model.branching(state);
            if (line < 0) { leaf(model.board(state)); return; }
        }
        Bits choices = state[line];
        while (choices.any()) {
            State child = state;
            child[line] = Bits::single(choices.pop());
            visit(child);
        }
    }
};

void verify(const Model& model, const std::vector<State>& tasks, std::size_t first,
            std::size_t last, int limit, U32 threads) {
    if (first == last) return;
    std::unique_ptr<TailIndex> index;
    if (model.side >= 6) index = std::make_unique<TailIndex>(model);
    std::atomic<std::size_t> next{first};
    std::mutex output_mutex;
    std::vector<std::jthread> workers;
    try {
        for (U32 i = 0; i < threads; ++i) workers.emplace_back([&] {
            try {
                Worker worker(model, index.get(), output_mutex, limit);
                while (true) {
                    std::size_t i = next.fetch_add(1, std::memory_order_relaxed);
                    if (i >= last) break;
                    worker.visit(tasks[i]);
                }
            } catch (const std::exception& error) {
                std::lock_guard lock(output_mutex);
                std::cerr << "error: " << error.what() << '\n';
                std::exit(2);
            }
        });
    } catch (const std::exception& error) {
        std::lock_guard lock(output_mutex);
        std::cerr << "error: " << error.what() << '\n';
        std::exit(2);
    }
}

U32 argument(std::string_view text) {
    U32 value = 0;
    auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), value);
    if (error != std::errc{} || end != text.data() + text.size())
        throw std::runtime_error("invalid argument: " + std::string(text));
    return value;
}

int main(int argc, char** argv) {
    try {
        if (argc != 2 && argc != 3 && argc != 5)
            throw std::runtime_error("usage: takuzu_lb n [threads] [start finish]");
        U32 n = argument(argv[1]);
        if (n < 1 || n > 6) throw std::runtime_error("n must be between 1 and 6");
        U32 threads = argc >= 3 ? argument(argv[2]) : std::max(1u, std::thread::hardware_concurrency());
        if (!threads) throw std::runtime_error("threads must be positive");
        U32 start = argc == 5 ? argument(argv[3]) : 0, finish = argc == 5 ? argument(argv[4]) : 100;
        if (start > finish || finish > 100)
            throw std::runtime_error("percentages must satisfy 0 <= start <= finish <= 100");
        constexpr std::array<int, 6> thresholds{0, 3, 4, 6, 7, 9};
        if (start != finish) {
            Model model(2 * int(n));
            auto tasks = make_tasks(model);
            verify(model, tasks, tasks.size() * start / 100, tasks.size() * finish / 100,
                   thresholds[n - 1], threads);
        }
        std::cout << "OK\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "error: " << error.what() << '\n';
        return 2;
    }
}
