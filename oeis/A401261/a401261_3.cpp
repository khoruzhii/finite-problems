// Minimum number of defining clues for a completed 2n x 2n Takuzu grid (OEIS A401261).
// C++20 program by Kirill Khoruzhii, Oct 19 2026, v1.
// 
// Upper bound, n = 1..6.
// 
// Generate small trades, then search for a minimum hitting set of their supports.
// Test each candidate by solving the Takuzu constraints; alternative solutions
// add difference supports until the hitting set defines the given grid uniquely.
// 
// n	a(n)
// 1	1
// 2	4
// 3	5
// 4	7
// 5	8
// 6	10
//
// Compute the minimum clue count for the given board within seconds.
// A result < a(n)+1 confirms the upper bound for the chosen n.
// Usage: takuzu_ub n [board]
// The board consists of 4*n*n bits in row-major order.
// If omitted, use a built-in example whose minimum equals a(n).
// Print the minimum clue count for this board.

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <compare>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

using U32 = std::uint32_t;
using U64 = std::uint64_t;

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

using State = std::array<Bits, 24>;
using Supports = std::vector<Bits>;

struct Board {
    int side;
    std::array<U32, 12> row{};
    int get(int r, int c) const { return (row[r] >> c) & 1; }
    std::array<U32, 12> columns() const {
        std::array<U32, 12> result{};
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

struct Model {
    int side;
    std::vector<U32> patterns;
    std::array<std::array<Bits, 2>, 12> cell{};
    Bits all;
    explicit Model(int size) : side(size) {
        for (U32 pattern = 0; pattern < (1u << side); ++pattern) if (legal(pattern)) {
            int index = int(patterns.size());
            patterns.push_back(pattern);
            for (int c = 0; c < side; ++c) cell[c][(pattern >> c) & 1].set(index);
        }
        all = Bits::all(int(patterns.size()));
    }
    bool legal(U32 pattern) const {
        if (std::popcount(pattern) != side / 2) return false;
        U32 mask = (1u << (side - 2)) - 1;
        U32 changes = pattern ^ (pattern >> 1);
        return ((changes | (changes >> 1)) & mask) == mask;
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
};

struct Oracle {
    const Model& model;
    const Board& target;
    std::array<U32, 12> columns;
    Board answer;
    Oracle(const Model& model, const Board& target)
        : model(model), target(target), columns(target.columns()), answer{model.side} {}
    bool visit(State state) {
        if (!model.propagate(state)) return false;
        int selected = -1, width = int(model.patterns.size()) + 1;
        for (int line = 0; line < 2 * model.side; ++line) {
            int size = state[line].count();
            if (size > 1 && size < width) { selected = line; width = size; }
        }
        if (selected < 0) {
            Board board{model.side};
            for (int r = 0; r < model.side; ++r)
                board.row[r] = model.patterns[state[r].first()];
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

Supports local_trades(const Model& model, const Board& board) {
    Supports supports;
    auto columns = board.columns();
    auto accept = [&](Bits cells) {
        if (model.valid(board.flip(cells))) supports.push_back(cells);
    };
    for (int orientation = 0; orientation < 2; ++orientation) {
        const auto& lines = orientation ? columns : board.row;
        for (int a = 0; a < model.side; ++a)
            for (int b = a + 1; b < model.side; ++b) {
                U32 difference = lines[a] ^ lines[b];
                for (U32 pattern : model.patterns) {
                    U32 changed = pattern ^ lines[a];
                    if (!changed || (changed & ~difference) || !model.legal(lines[b] ^ changed)) continue;
                    Bits cells;
                    for (; changed; changed &= changed - 1) {
                        int c = std::countr_zero(changed);
                        cells.set(orientation ? c * model.side + a : a * model.side + c);
                        cells.set(orientation ? c * model.side + b : b * model.side + c);
                    }
                    accept(cells);
                }
            }
    }
    std::array<std::array<std::vector<int>, 12>, 12> arcs;
    for (int a = 0; a < model.side; ++a)
        for (int b = 0; b < model.side; ++b)
            for (int r = 0; r < model.side; ++r)
                if (!board.get(r, a) && board.get(r, b) &&
                    model.legal(board.row[r] ^ (1u << a) ^ (1u << b))) arcs[a][b].push_back(r);
    std::array<int, 4> rows{}, cols{};
    for (int start = 0; start < model.side; ++start) {
        cols[0] = start;
        auto walk = [&](auto&& self, int depth, U32 used_rows, U32 used_cols) -> void {
            int current = cols[depth];
            if (depth > 1) for (int r : arcs[current][start]) if (!(used_rows & (1u << r))) {
                if (!model.legal(columns[current] ^ (1u << rows[depth - 1]) ^ (1u << r)) ||
                    !model.legal(columns[start] ^ (1u << r) ^ (1u << rows[0]))) continue;
                rows[depth] = r;
                Bits cells;
                for (int j = 0; j <= depth; ++j) {
                    cells.set(rows[j] * model.side + cols[j]);
                    cells.set(rows[j] * model.side + (j == depth ? start : cols[j + 1]));
                }
                accept(cells);
            }
            if (depth == 3) return;
            for (int next = start + 1; next < model.side; ++next) if (!(used_cols & (1u << next)))
                for (int r : arcs[current][next]) if (!(used_rows & (1u << r))) {
                    if (depth && !model.legal(columns[current] ^ (1u << rows[depth - 1]) ^ (1u << r))) continue;
                    rows[depth] = r;
                    cols[depth + 1] = next;
                    self(self, depth + 1, used_rows | (1u << r), used_cols | (1u << next));
                }
        };
        walk(walk, 0, 0, 1u << start);
    }
    return minimize(std::move(supports));
}

bool hitting_set(const Supports& supports, int cells, int limit, Bits& answer) {
    auto visit = [&](auto&& self, const Supports& edges, Bits allowed, Bits chosen, int left) -> bool {
        if (edges.empty()) { answer = chosen; return true; }
        if (left <= 0) return false;
        std::array<int, 144> score{};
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

int minimum_clues(const Model& model, const Board& board) {
    int cells = model.side * model.side;
    Supports supports = local_trades(model, board);
    Oracle oracle(model, board);
    Bits best = Bits::all(cells);
    std::vector<int> order(cells);
    std::iota(order.begin(), order.end(), 0);
    std::array<int, 144> frequency{};
    for (Bits support : supports) while (support.any()) ++frequency[support.pop()];
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return frequency[a] < frequency[b]; });
    for (int cell : order) {
        best.reset(cell);
        if (oracle.alternate(best)) {
            best.set(cell);
            supports.push_back(board.difference(oracle.answer));
        }
    }
    supports = minimize(std::move(supports));
    while (best.any()) {
        Bits candidate;
        if (!hitting_set(supports, cells, best.count() - 1, candidate)) break;
        if (!oracle.alternate(candidate)) best = candidate;
        else {
            supports.push_back(board.difference(oracle.answer));
            supports = minimize(std::move(supports));
        }
    }
    return best.count();
}

constexpr std::array<std::string_view, 6> default_boards = {
    "0110",
    "1100101001010011",
    "110100011010101001010110001011100101",
    "1101010001101100001100111001101001001101101001011011001001001011",
    "0110110100100101101011001001010110011010001100101110011001011100110010011001100100110011011001100110",
    "100110100110011001001101001100110011100110011010110011001100011001100101101100110010010110011001010011001101101001100110100110110010011001011001"
};

int main(int argc, char** argv) {
    try {
        if (argc != 2 && argc != 3) throw std::runtime_error("usage: takuzu_ub n [board], n = 1,...,6");
        int n = 0;
        std::string_view text = argv[1];
        auto parsed = std::from_chars(text.data(), text.data() + text.size(), n);
        if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size() || n < 1 || n > 6)
            throw std::runtime_error("n must be an integer from 1 to 6");
        Model model(2 * n);
        int cells = model.side * model.side;
        std::string_view board_text = argc == 3 ? argv[2] : default_boards[n - 1];
        if (board_text.size() != std::size_t(cells)) throw std::runtime_error("board must have 4*n*n bits");
        Board board{model.side};
        for (int i = 0; i < cells; ++i) {
            if (board_text[i] != '0' && board_text[i] != '1')
                throw std::runtime_error("board must contain only 0 and 1");
            board.row[i / model.side] |= U32(board_text[i] - '0') << (i % model.side);
        }
        if (!model.valid(board)) throw std::runtime_error("board does not satisfy the Takuzu rules");
        std::cout << minimum_clues(model, board) << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "error: " << error.what() << '\n';
        return 1;
    }
}
