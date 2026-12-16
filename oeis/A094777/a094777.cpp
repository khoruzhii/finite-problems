// Number of legal positions in Go played on an n X n grid (OEIS A094777).
// C++20 program by Kirill Khoruzhii, Nov 26 2026, v1.
//
// Usage: a094777_n n [threads] (n=1..20)
//
// A group without a liberty may be marked at weight -1 or unmarked at weight +1.
// Thus only legal positions survive the sum over markings.
// Cut at a central face. Pair the forward transfer through two quadrants with
// the transposed transfer through the other two, and sum the exact inner products.
//
// Approximate single-thread times:
// a(9)  = 103919148791293834318983090438798793469 
//         in 0.1 second
// a(13) = 37249792307686396442294904767024517674249157948208717533254799550970595875237705 
//         in 30 seconds
// a(19) = 208168199381979984699478633344862770286522453884530548425639456820927419612738015378525648451698519643907259916015628128546089888314427129715319317557736620397247064840935 
//         in 10 months

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <compare>
#include <condition_variable>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <numeric>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <utility>
#include <vector>

using U32 = std::uint32_t;
using U64 = std::uint64_t;
using U128 = __uint128_t;
using I32 = std::int32_t;
using I64 = std::int64_t;
using I128 = __int128_t;

class Team {
    std::mutex lock;
    std::condition_variable start, finish;
    std::vector<std::thread> helpers;
    std::function<void(U32)> job;
    std::exception_ptr failure;
    std::atomic<U32> cursor{};
    U32 blocks = 0, pending = 0;
    U64 generation = 0;
    bool stopping = false;

    void consume() {
        try {
            for (U32 b; (b = cursor.fetch_add(1, std::memory_order_relaxed)) < blocks;)
                job(b);
        } catch (...) {
            std::lock_guard guard(lock);
            failure = std::current_exception();
        }
    }
    void serve() {
        U64 seen = 0;
        std::unique_lock guard(lock);
        for (;;) {
            start.wait(guard, [&] { return stopping || seen != generation; });
            if (stopping) return;
            seen = generation;
            guard.unlock();
            consume();
            guard.lock();
            if (--pending == 0) finish.notify_one();
        }
    }
    void close() {
        { std::lock_guard guard(lock); stopping = true; }
        start.notify_all();
        for (auto& h : helpers) h.join();
    }
public:
    explicit Team(U32 threads) {
        if (!threads) throw std::invalid_argument("threads must be positive");
        try { for (U32 i = 1; i < threads; ++i) helpers.emplace_back([this] { serve(); }); }
        catch (...) { close(); throw; }
    }
    ~Team() { close(); }
    template<class F> void each(U32 count, U32 grain, F fn) {
        if (helpers.empty() || count <= grain) { fn(0, count); return; }
        {
            std::lock_guard guard(lock);
            job = [&](U32 b) { fn(b*grain, std::min(count, (b+1)*grain)); };
            cursor = 0;
            blocks = (count-1)/grain+1;
            pending = U32(helpers.size());
            failure = nullptr;
            ++generation;
        }
        start.notify_all();
        consume();
        std::unique_lock guard(lock);
        finish.wait(guard, [&] { return !pending; });
        job = {};
        if (failure) std::rethrow_exception(failure);
    }
};

// A frontier word has five bits per site, low site first. Tokens 1,2,3
// denote empty, black and white. A mark has bit 3 set and its colour in
// bit 0. Bits 1 and 2 link to earlier and later members of its block.
// Bit 4 on the first member distinguishes a through-block.
U32 at(U64 word, int i) { return (word >> (5*i)) & 31; }
bool compatible(U32 x, U32 y) {
    if (((x|y) & 8) == 0 || (x&y&8)) return true;
    return x != 1 && y != 1 && ((x^y)&1);
}
struct Edge {
    int width, bonds;
    auto operator<=>(const Edge&) const = default;
};
Edge seam(int w) { return {w, (1 << (w-1))-1}; }

// Count completions of prefixes in a small layered automaton. This gives
// ranks in lexicographic token order without storing the frontier words.
class Words {
    struct Node {
        U32 size = 0;
        std::array<U32,32> next{}, begin{};
    };
    std::vector<std::vector<Node>> level;
public:
    Words(Edge e, U32 sector) : level(e.width+1) {
        using State = std::array<int,3>; // open colour stack, preceding token, tag count
        std::vector<State> states{{1,0,0}};
        level[0].resize(1);
        int tags = int(std::bit_width(sector))-1;
        for (int j = 0; j < e.width; ++j) {
            std::vector<State> next_states;
            std::map<State,U32> numbers;
            int left = e.width-j-1;
            for (U32 id = 0; id < states.size(); ++id) {
                auto [open, prior, used] = states[id];
                for (int t = 1; t < 32; ++t) {
                    int label = t&15, stack = open, k = used;
                    if (label == 0 || (label > 3 && label < 8)) continue;
                    if (j && (e.bonds & (1 << (j-1)))) {
                        if (!compatible(prior,label)) continue;
                        if ((prior & label & 8) && !((prior^label)&1)
                            && (!(prior&4) || !(label&2))) continue;
                    }
                    if (t&16) {
                        if (!(label&8) || (label&2) || stack != 1 || k >= tags) continue;
                        if (int((sector >> (tags-1-k)) & 1) != (label&1)) continue;
                        ++k;
                    }
                    if (label&8) {
                        if (label&2) {
                            if (stack == 1 || ((stack^label)&1)) continue;
                            stack /= 2;
                        }
                        if (label&4) stack = stack*2+(label&1);
                    }
                    if (tags-k > left || stack >= (2 << left)) continue;
                    State s{stack,label,k};
                    auto [it,fresh] = numbers.emplace(s,U32(next_states.size()));
                    if (fresh) next_states.push_back(s);
                    level[j][id].next[t] = it->second+1;
                }
            }
            states.swap(next_states);
            level[j+1].resize(states.size());
        }
        for (size_t i = 0; i < states.size(); ++i)
            level.back()[i].size = states[i][0] == 1 && states[i][2] == tags;
        for (int j = e.width; j--;) for (auto& v : level[j]) {
            U64 sum = 0;
            for (int t = 1; t < 32; ++t) {
                v.begin[t] = U32(sum);
                if (v.next[t]) sum += level[j+1][v.next[t]-1].size;
            }
            if (sum >= INT32_MAX) throw std::overflow_error("frontier dimension");
            v.size = U32(sum);
        }
    }
    U32 size() const { return level[0][0].size; }
    U32 rank(U64 word) const {
        U32 id = 0, value = 0;
        for (size_t j = 0; j+1 < level.size(); ++j) {
            const auto& node = level[j][id];
            U32 t = at(word,int(j));
            value += node.begin[t];
            id = node.next[t]-1;
        }
        return value;
    }
    template<class F> void scan(U32 lo, U32 hi, F fn) const {
        auto walk = [&](auto&& recur, size_t j, U32 id, U32 base, U64 word) -> void {
            const auto& node = level[j][id];
            if (base >= hi || base+node.size <= lo || !node.size) return;
            if (j+1 == level.size()) { fn(base,word); return; }
            for (U32 t = 1; t < 32; ++t) if (node.next[t])
                recur(recur,j+1,node.next[t]-1,base+node.begin[t],word+(U64(t) << (5*j)));
        };
        walk(walk,0,0,0,0);
    }
};

struct Move {
    Edge before, after;
    std::array<int,10> origin{};
    int fresh = 0, adjacent = 0;
};
using Point = std::pair<int,int>;
int distance(Point p, Point q) { return std::abs(p.first-q.first)+std::abs(p.second-q.second); }
struct Tile {
    int height;
    std::vector<Move> path;
    Tile(int h, int w, int radius) : height(h) {
        bool seen[11][10]{};
        for (int y = 0; y < h; ++y) seen[0][y] = true;
        auto cut = [&] {
            std::vector<Point> v;
            for (int x = 0; x <= w; ++x) for (int y = h; y--;) {
                if (seen[x][y] && ((y == h-1 && x) || (x < w && !seen[x+1][y])
                                    || (y+1 < h && !seen[x][y+1]))) v.emplace_back(x,y);
            }
            return v;
        };
        auto edge = [](const std::vector<Point>& v) {
            Edge e{int(v.size()),0};
            for (int i = 1; i < e.width; ++i)
                if (distance(v[i-1],v[i]) == 1) e.bonds |= 1 << (i-1);
            return e;
        };
        auto old = cut();
        auto insert = [&](int x, int y) {
            y -= radius-h;
            if (y < 0 || x > w) return;
            const Point p{x,y};
            seen[x][y] = true;
            auto now = cut();
            Move m{edge(old),edge(now)};
            for (int i = 0; i < m.before.width; ++i)
                if (distance(old[i],p) == 1) m.adjacent |= 1 << i;
            for (int j = 0; j < m.after.width; ++j) {
                if (now[j] == p) { m.fresh = j; m.origin[j] = -1; }
                else m.origin[j] = int(std::find(old.begin(),old.end(),now[j])-old.begin());
            }
            path.push_back(m);
            old.swap(now);
        };
        for (int x = 1; x <= radius; ++x) for (int y = 0; y <= radius-x; ++y) insert(x,y);
        for (int y = 0; y < radius; ++y) for (int x = radius-y+1; x <= radius; ++x) insert(x,y);
    }
};

U64 encode(U64 sites, U32 colour, bool through) {
    U64 first = sites & -sites;
    return sites*(8+colour) + ((sites^first)<<1) + ((sites^std::bit_floor(sites))<<2)
           + (through ? first<<4 : 0);
}
template<class F> void successors(const Move& m, U64 word, F emit) {
    struct Group { U64 kept = 0, code = 0; U32 colour = 0; bool tagged = false; };
    Group group[10]{};
    int stack[10], owner[10]{}, depth = 0, groups = 0;
    U32 labels[10]{};
    for (int i = 0; i < m.before.width; ++i) {
        U32 t = at(word,i);
        labels[i] = t;
        if (!(t&8)) continue;
        int g = (t&2) ? stack[--depth] : groups++;
        if (t&4) stack[depth++] = g;
        owner[i] = g;
        group[g].tagged |= bool(t&16);
        group[g].colour = t&1;
        labels[i] = 8+(t&1);
    }
    U64 base = 0;
    for (int j = 0; j < m.after.width; ++j) {
        int i = m.origin[j];
        if (i < 0) continue;
        U64 bit = U64(1) << (5*j);
        if (labels[i]&8) group[owner[i]].kept |= bit;
        else base += labels[i]*bit;
    }
    U32 lost = 0, tags = 0;
    for (int g = 0; g < groups; ++g) {
        auto& a = group[g];
        if (a.tagged) tags |= 1u << g;
        if (!a.kept) lost |= 1u << g;
        else { a.code = encode(a.kept,a.colour,a.tagged); base |= a.code; }
    }
    for (U32 t : {1u,2u,3u,8u,9u}) {
        U32 merge = 0;
        bool ok = true;
        for (U32 z = m.adjacent; z; z &= z-1) {
            int i = std::countr_zero(z);
            if (!compatible(t,labels[i])) { ok = false; break; }
            if ((t&8) && t == labels[i]) merge |= 1u << owner[i];
        }
        if (!ok || (lost & tags & ~merge) || std::popcount(merge & tags) > 1) continue;
        U64 sites = U64(1) << (5*m.fresh), dest = base;
        for (U32 z = merge; z; z &= z-1) {
            const auto& a = group[std::countr_zero(z)];
            sites |= a.kept;
            dest ^= a.code;
        }
        dest |= (t&8) ? encode(sites,t&1,merge&tags) : sites*t;
        emit(dest,std::popcount(lost & ~merge)%2);
    }
}

struct Boundary {
    U64 word;
    U32 free;
    int multiplicity;
};
// At free sites the primal basis is E, B-E, W-E. Opposite differences
// separated by an empty site annihilate a column. Count colour swaps once.
Boundary boundary(U64 word, int w, U32 sector) {
    U32 marks = 0;
    int mult = sector == 1 ? 1 : 2;
    for (int j = 0; j < w; ++j) {
        U32 t = at(word,j);
        if (t&8) marks |= 1u << j;
        if (mult == 1 && t != 1) mult = t&1 ? 0 : 2;
    }
    U32 free = ((1u << w)-1) & ~(marks | (marks<<1) | (marks>>1));
    for (int j = 0; j+2 < w; ++j) if (((free >> j)&7) == 7 && at(word,j+1) == 1) {
        U32 a = at(word,j), b = at(word,j+2);
        if ((a&2) && (a^b) == 1) mult = 0;
    }
    return {word,free,mult};
}
int trace_factor(U32 sector) {
    // A run of k like-coloured tags contributes F(2k+1) and k minus signs.
    int factor = 1;
    while (sector > 1) {
        U32 colour = sector&1;
        int a = 1, b = 2;
        do {
            int next = 3*b-a; a = b; b = next;
            sector >>= 1;
            factor = -factor;
        } while (sector > 1 && (sector&1) == colour);
        factor *= a;
    }
    return factor;
}
template<class F> void unpack(U64 word, U32 free, bool dual, int sign, F& emit) {
    if (!free) { emit(word,sign); return; }
    int i = std::countr_zero(free);
    U64 unit = U64(1) << (5*i);
    U32 t = at(word,i);
    free &= free-1;
    unpack(word,free,dual,sign,emit);
    if (!dual && t > 1) unpack(word-(t-1)*unit,free,dual,-sign,emit);
    if (dual && t == 1) {
        unpack(word+unit,free,dual,sign,emit);
        unpack(word+2*unit,free,dual,sign,emit);
    }
}

// Signed one-based indices encode unit coefficients, including repeats.
U32 index_of(I32 ref) { return U32(std::abs(ref)-1); }
struct Sparse {
    U32 inputs;
    std::vector<U32> start;
    std::vector<I32> entry;
    U32 size() const { return U32(start.size()-1); }
    Sparse transpose() const {
        Sparse t{size(),std::vector<U32>(size_t(inputs)+1),std::vector<I32>(entry.size())};
        for (auto r : entry) ++t.start[index_of(r)+1];
        std::partial_sum(t.start.begin(),t.start.end(),t.start.begin());
        auto put = t.start;
        for (U32 i = 0; i < size(); ++i) for (U32 k = start[i]; k < start[i+1]; ++k) {
            I32 r = entry[k], row = I32(i+1);
            t.entry[put[index_of(r)]++] = r > 0 ? row : -row;
        }
        return t;
    }
};
struct Bases {
    U32 sector;
    std::map<Edge,Words> cache;
    const Words& operator()(Edge edge) { return cache.try_emplace(edge,edge,sector).first->second; }
};
Sparse collect(const Move& m, Bases& bases, const std::vector<I32>& classes, U32 inputs, Team& team) {
    const Words& a = bases(m.before);
    const Words& b = bases(m.after);
    constexpr U32 batch = 512;
    U32 pieces = (a.size()+batch-1)/batch;
    using Arc = std::pair<U32,I32>;
    std::vector<std::vector<Arc>> chunks(pieces);
    team.each(pieces,1,[&](U32 lo, U32 hi) {
        for (U32 p = lo; p < hi; ++p) a.scan(p*batch,std::min((p+1)*batch,a.size()),[&](U32 i, U64 v) {
            if (I32 source = classes[i]) successors(m,v,[&](U64 w, bool minus) {
                chunks[p].emplace_back(b.rank(w),minus ? -source : source);
            });
        });
    });
    Sparse result{inputs,std::vector<U32>(size_t(b.size())+1),{}};
    U64 total = 0;
    for (const auto& piece : chunks) {
        total += piece.size();
        if (total > UINT32_MAX) throw std::overflow_error("sparse matrix size");
        for (auto arc : piece) ++result.start[arc.first+1];
    }
    std::partial_sum(result.start.begin(),result.start.end(),result.start.begin());
    result.entry.resize(total);
    auto cursor = result.start;
    for (auto& piece : chunks) {
        for (auto [row,ref] : piece) result.entry[cursor[row]++] = ref;
        std::vector<Arc>().swap(piece);
    }
    return result;
}

// Cancel opposite signs and identify proportional rows with ratio +/-1.
// A terminal row keeps its physical index, even when it vanishes.
Sparse reduce_rows(Sparse raw, std::vector<I32>& image, bool terminal, Team& team) {
    U32 n = raw.size();
    std::vector<I32> width(n);
    team.each(n,512,[&](U32 lo, U32 hi) {
        for (U32 i = lo; i < hi; ++i) {
            auto p = raw.entry.begin()+raw.start[i], end = raw.entry.begin()+raw.start[i+1];
            std::sort(p,end,[](I32 a, I32 b) { return std::abs(a) < std::abs(b); });
            auto out = p;
            for (auto q = p; q != end;) {
                I32 col = std::abs(*q);
                I64 count = 0;
                do { count += (*q++ > 0 ? 1 : -1); } while (q != end && std::abs(*q) == col);
                out = std::fill_n(out,std::abs(count),count > 0 ? col : -col);
            }
            width[i] = I32(out-p);
            if (!terminal && out != p && *p < 0) {
                width[i] = -width[i];
                for (; p != out; ++p) *p = -*p;
            }
        }
    });
    image.assign(n,0);
    if (!terminal) {
        std::vector<U32> table(std::bit_ceil(size_t(n)*2+1));
        team.each(n,512,[&](U32 lo, U32 hi) {
            for (U32 i = lo; i < hi; ++i) if (width[i]) {
                U32 length = std::abs(width[i]);
                auto first = raw.entry.begin()+raw.start[i];
                U64 hash = 1;
                for (U32 j = 0; j < length; ++j) hash = (hash ^ U32(first[j])) * 1099511628211ULL;
                size_t pos = (hash ^ (hash>>32)) & (table.size()-1);
                for (;;) {
                    std::atomic_ref<U32> slot(table[pos]);
                    U32 rep = 0;
                    if (slot.compare_exchange_strong(rep,i+1,std::memory_order_relaxed)) rep = i+1;
                    if (rep == i+1 || (U32(std::abs(width[rep-1])) == length &&
                        std::equal(first,first+length,raw.entry.begin()+raw.start[rep-1]))) {
                        image[i] = width[i] > 0 ? I32(rep) : -I32(rep);
                        break;
                    }
                    pos = (pos+1) & (table.size()-1);
                }
            }
        });
    }
    Sparse out{raw.inputs,{0},{}};
    std::vector<I32> row_id(n);
    for (U32 i = 0; i < n; ++i) if (terminal || std::abs(image[i]) == I32(i+1)) {
        row_id[i] = I32(out.start.size());
        out.start.push_back(out.start.back()+std::abs(width[i]));
    }
    out.entry.resize(out.start.back());
    team.each(n,512,[&](U32 lo, U32 hi) {
        for (U32 i = lo; i < hi; ++i) {
            if (row_id[i] && width[i])
                std::copy_n(raw.entry.begin()+raw.start[i],std::abs(width[i]),out.entry.begin()+out.start[row_id[i]-1]);
            if (image[i]) {
                I32 rep = row_id[index_of(image[i])];
                image[i] = image[i] < 0 ? -rep : rep;
            }
        }
    });
    return out;
}

std::vector<Sparse> make_graph(const Tile& tile, Bases& bases, Team& team) {
    std::vector<Sparse> graph;
    U32 dim = bases(tile.path.front().before).size();
    std::vector<I32> classes(dim);
    std::iota(classes.begin(),classes.end(),1);
    for (const Move& m : tile.path) {
        auto raw = collect(m,bases,classes,dim,team);
        graph.push_back(reduce_rows(std::move(raw),classes,&m == &tile.path.back(),team));
        dim = graph.back().size();
    }
    // Keep exactly the internal rows that reach a terminal coordinate.
    std::vector<U32> keep(dim,1);
    for (size_t j = graph.size(); j--;) {
        auto& m = graph[j];
        std::vector<U32> prev(m.inputs);
        for (U32 i = 0; i < m.size(); ++i) if (keep[i])
            for (U32 k = m.start[i]; k < m.start[i+1]; ++k) prev[index_of(m.entry[k])] = 1;
        U32 inputs = 0, rows = 0, used = 0;
        for (auto& v : prev) if (j == 0 || v) v = ++inputs;
        for (U32 i = 0; i < m.size(); ++i) if (keep[i]) {
            U32 a = m.start[i], b = m.start[i+1];
            m.start[rows++] = used;
            for (; a < b; ++a) {
                I32 ref = m.entry[a], target = I32(prev[index_of(ref)]);
                m.entry[used++] = ref < 0 ? -target : target;
            }
        }
        m.inputs = inputs;
        m.start.resize(rows+1);
        m.start.back() = used;
        m.entry.resize(used);
        m.entry.shrink_to_fit();
        m.start.shrink_to_fit();
        keep.swap(prev);
    }
    return graph;
}

constexpr U32 lanes = 16, radix_bits = 60;
constexpr I64 half = I64(1) << 59;
constexpr U64 mask = (U64(1) << 60)-1;
using Integer = std::array<I128,20>;
void normalize(Integer& p) {
    for (size_t i = 0; i+1 < p.size(); ++i) {
        I128 t = p[i]+half;
        p[i] = I64(U64(t)&mask)-half;
        p[i+1] += t >> radix_bits;
    }
}
std::string digits(Integer p) {
    normalize(p);
    size_t n = p.size();
    while (n && !p[n-1]) --n;
    if (!n) return "0";
    bool minus = p[n-1] < 0;
    I128 carry = 0;
    for (auto& v : p) {
        carry += minus ? -v : v;
        v = U64(carry)&mask;
        carry >>= radix_bits;
    }
    std::string text;
    do {
        U64 r = 0;
        for (size_t j = n; j--;) {
            U128 v = (U128(r)<<radix_bits)+U64(p[j]);
            p[j] = I128(v/10);
            r = U64(v%10);
        }
        text += char('0'+r);
        while (n && !p[n-1]) --n;
    } while (n);
    if (minus) text += '-';
    std::reverse(text.begin(),text.end());
    return text;
}

struct Layer { const Sparse* m; U32 in, out; };
struct Half {
    std::vector<Layer> path;
    U64 workspace = 0;
    void append(const Tile& tile, const std::vector<Sparse>& graph, bool dual, int part,
                int w, Bases& bases, std::vector<U64>& bound, U32& exponent) {
        for (size_t k = 0; k < graph.size(); ++k) {
            size_t j = dual ? graph.size()-1-k : k;
            const auto& m = graph[j];
            const auto& move = tile.path[j];
            U32 f = U32(path.size()+1);
            if (!dual) f -= move.after.width-std::max(0,tile.height-int(k+1));
            // The cube of the number of compatible free-site labellings is
            // bounded by both 2^(7f) and 2^(5f+11+10*part) for n <= 20.
            U32 bits = 1+(std::min(7*f,5*f+11+10*part)+2)/3;
            if (!dual) bits += w;
            else if (j && bases(move.before).size()) bits += std::bit_width(bases(move.before).size()-1);
            std::vector<U64> next(m.size());
            U64 peak = 0;
            for (U32 i = 0; i < m.size(); ++i) {
                U64 sum = 0;
                for (U32 t = m.start[i]; t < m.start[i+1]; ++t) sum += bound[index_of(m.entry[t])];
                next[i] = sum;
                peak = std::max(peak,sum);
            }
            U32 used = U32(std::bit_width(peak));
            bits = std::min(bits,peak ? exponent+used : 0u);
            U32 in = path.empty() ? 1 : path.back().out, out = std::max(1u,(bits+61)/60);
            if (out > 9) throw std::overflow_error("coordinate precision");
            workspace = std::max(workspace,U64(m.inputs)*in+U64(m.size())*out);
            path.push_back({&m,in,out});
            if (used > 29) {
                U32 shift = used-29;
                for (auto& x : next) x = (x+((U64(1)<<shift)-1)) >> shift;
                exponent += shift;
            }
            bound.swap(next);
        }
    }
};
template<class Wide> void gather(const Layer& l, std::span<const I32> refs, const I64* src, I64* dst) {
    std::array<Wide,lanes> carry{};
    U32 shared = std::min(l.in,l.out);
    for (U32 h = 0; h < shared; ++h) {
        auto acc = carry;
        for (I32 ref : refs) {
            auto x = src+(U64(index_of(ref))*l.in+h)*lanes;
            if (ref > 0) for (U32 s = 0; s < lanes; ++s) acc[s] += x[s];
            else for (U32 s = 0; s < lanes; ++s) acc[s] -= x[s];
        }
        if (h+1 == l.in && h+1 == l.out) {
            for (U32 s = 0; s < lanes; ++s) dst[s] = I64(acc[s]);
        } else for (U32 s = 0; s < lanes; ++s) {
            Wide v = acc[s]+half;
            dst[s] = I64(U64(v)&mask)-half;
            carry[s] = v >> radix_bits;
        }
        dst += lanes;
    }
    if (l.out > shared) {
        for (U32 s = 0; s < lanes; ++s) dst[s] = I64(carry[s]);
        std::fill_n(dst+lanes,(l.out-shared-1)*lanes,0);
    }
}
const I64* run_half(const Half& h, const Words& flat, std::span<const Boundary> seeds, bool dual,
                    I64* memory, I64* saved, Team& team) {
    std::fill_n(memory,U64(flat.size())*lanes,0);
    for (U32 j = 0; j < seeds.size(); ++j) {
        auto write = [&](U64 word, int sign) { memory[U64(flat.rank(word))*lanes+j] = sign; };
        unpack(seeds[j].word,seeds[j].free,dual,1,write);
    }
    I64* src = memory;
    bool high = true;
    for (const auto& l : h.path) {
        const auto& m = *l.m;
        I64* dst = memory+(high ? h.workspace-U64(m.size())*l.out : 0)*lanes;
        if (saved && &l == &h.path.back()) dst = saved;
        team.each(m.size(),512,[&](U32 lo, U32 hi) {
            for (U32 r = lo; r < hi; ++r) {
                auto row = std::span(m.entry).subspan(m.start[r],m.start[r+1]-m.start[r]);
                I64* out = dst+U64(r)*l.out*lanes;
                if (row.empty()) std::fill_n(out,l.out*lanes,0);
                else if (row.size() == 1 && row[0] > 0) {
                    U32 words = std::min(l.in,l.out)*lanes;
                    std::copy_n(src+U64(index_of(row[0]))*l.in*lanes,words,out);
                    std::fill(out+words,out+l.out*lanes,0);
                } else if (row.size() <= 14) gather<I64>(l,row,src,out);
                else gather<I128>(l,row,src,out);
            }
        });
        src = dst;
        high = !high;
    }
    return src;
}
void dot(Integer& total, U32 rows, const I64* x, U32 nx, const I64* y, U32 ny,
         std::span<const Boundary> seeds, int weight, Team& team) {
    // A coefficient receives at most 128 products of centred 60-bit digits
    // between normalisations. Their sum and the incoming carry fit in I128.
    constexpr U32 grain = 256;
    U32 pieces = (rows+grain-1)/grain, chunk = 128/std::min(nx,ny);
    std::vector<Integer> sums(pieces);
    team.each(pieces,1,[&](U32 lo, U32 hi) {
        for (U32 p = lo; p < hi; ++p) {
            for (U32 s = 0; s < seeds.size(); ++s) {
                Integer product{};
                U32 end = std::min(rows,(p+1)*grain);
                for (U32 r = p*grain; r < end;) {
                    U32 stop = std::min(end,r+chunk);
                    for (; r < stop; ++r) for (U32 i = 0; i < nx; ++i) {
                        I128 a = x[(U64(r)*nx+i)*lanes+s];
                        for (U32 j = 0; j < ny; ++j)
                            product[i+j] += a*y[(U64(r)*ny+j)*lanes+s];
                    }
                    normalize(product);
                }
                for (size_t i = 0; i < product.size(); ++i)
                    sums[p][i] += product[i]*(seeds[s].multiplicity*weight);
            }
            normalize(sums[p]);
        }
    });
    for (const auto& v : sums) {
        for (size_t i = 0; i < v.size(); ++i) total[i] += v[i];
        normalize(total);
    }
}
void count_sector(Integer& total, const std::vector<Tile>& tiles, int w, U32 sector, Team& team) {
    Bases bases{sector,{}};
    const auto& flat = bases(seam(w));
    if (!flat.size()) return;
    using Graph = std::vector<Sparse>;
    std::vector<Graph> forward(2), adjoint(2);
    bool square = tiles.size() == 1;
    for (size_t i = 0; i < tiles.size(); ++i) {
        Graph g = make_graph(tiles[i],bases,team);
        if (square) for (const auto& m : g) adjoint[0].push_back(m.transpose());
        if (i < 2) forward[i] = std::move(g);
        else {
            for (auto& m : g) m = m.transpose();
            adjoint[3-i] = std::move(g);
        }
    }
    Half half[2];
    for (int d = 0; d < 2; ++d) {
        std::vector<U64> bound(flat.size(),1);
        U32 exponent = 0;
        for (int part = 0; part < 2; ++part) {
            int k = square ? 0 : part;
            half[d].append(tiles[square ? 0 : (d ? 3-part : part)],
                           d ? adjoint[k] : forward[k],d,part,w,bases,bound,exponent);
        }
    }
    const Layer& end = half[0].path.back();
    auto mem = std::make_unique_for_overwrite<I64[]>(lanes*std::max(half[0].workspace,half[1].workspace));
    auto saved = std::make_unique_for_overwrite<I64[]>(U64(end.m->size())*end.out*lanes);
    std::array<Boundary,lanes> packet;
    U32 used = 0;
    auto flush = [&] {
        auto seeds = std::span(packet).first(used);
        run_half(half[0],flat,seeds,false,mem.get(),saved.get(),team);
        auto y = run_half(half[1],flat,seeds,true,mem.get(),nullptr,team);
        dot(total,end.m->size(),saved.get(),end.out,y,half[1].path.back().out,seeds,trace_factor(sector),team);
        used = 0;
    };
    flat.scan(0,flat.size(),[&](U32, U64 word) {
        auto seed = boundary(word,w,sector);
        if (seed.multiplicity) packet[used++] = seed;
        if (used == lanes) flush();
    });
    if (used) flush();
}
U32 number(std::string_view s) {
    U32 x;
    auto [end,ec] = std::from_chars(s.data(),s.data()+s.size(),x);
    if (ec != std::errc{} || end != s.data()+s.size()) throw std::invalid_argument("invalid unsigned integer");
    return x;
}
int main(int argc, char** argv) try {
    if (argc != 2 && argc != 3) throw std::invalid_argument("usage: a094777_n n [threads]");
    U32 n = number(argv[1]), threads = argc == 3 ? number(argv[2]) : 1;
    if (n < 1 || n > 20 || !threads) throw std::invalid_argument("expected n in 1..20 and positive threads");
    if (n == 1) { std::cout << "1\n"; return 0; }
    int w = int(n/2), r = int(n)-w;
    std::vector<Tile> tiles;
    tiles.emplace_back(w,w,r);
    if (w != r) {
        tiles.emplace_back(w,r,r);
        tiles.emplace_back(r,r,r);
        tiles.emplace_back(r,w,r);
    }
    Team team(threads);
    Integer answer{};
    for (U32 s = 1; s < (2u << w); ++s)
        if (!(s & (std::bit_floor(s)>>1))) count_sector(answer,tiles,w,s,team);
    std::cout << digits(answer) << '\n';
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
