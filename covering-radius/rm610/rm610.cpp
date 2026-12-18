// Finite checks for the proof that the covering radius of RM(6,10) is 32.
// C++20 program by Kirill Khoruzhii, Dec 18 2026, v2.
//
// Build: g++ -std=c++20 -O3 -march=native -pthread rm610.cpp -o rm610
// Usage: ./rm610 PART THREADS
// Run all parts from 0 to 1023. See rm610.md for the proof.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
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
using Word = std::vector<I32>;             // ordinary point numbers
using Rows = std::array<I32,11>;           // bit 0 denotes the constant reader
constexpr I32 bit(I32 i) { return 1 << i; }
I32 low(I32 x) { return std::countr_zero(U32(x)); }
I32 parity(I32 x) { return std::popcount(U32(x)) & 1; }
I32 point(I32 x) { return 2*x+1; }
[[noreturn]] void fail() {
    static std::atomic_flag failed;
    if (failed.test_and_set()) for (;;) std::this_thread::yield();
    std::puts("FAIL");
    std::fflush(stdout);
    std::_Exit(1);
}
void check(bool b) { if (!b) fail(); }
U32 workerCount;

template<class Fn> void parallelFor(U64 count, Fn fn, U64 block=1) {
    std::atomic<U64> next{0};
    std::vector<std::jthread> workers;
    for (U64 i=0;i<std::min<U64>(workerCount,(count+block-1)/block);++i) workers.emplace_back([&] {
        for (;;) {
            U64 first=next.fetch_add(block,std::memory_order_relaxed);
            if (first>=count) break;
            for (U64 j=first;j<std::min(count,first+block);++j) fn(j);
        }
    });
}

template<class A> I32 sumRows(const A& a,I32 x) {
    I32 b=0;
    for (;x;x&=x-1) b^=a[low(x)];
    return b;
}
bool insertRow(Rows& piv,I32 x) {
    while (x) {
        I32& y=piv[low(x)];
        if (!y) { y=x; return true; }
        x^=y;
    }
    return false;
}
I32 rankOf(const Rows& a,I32 d) {
    I32 r=0;
    Rows piv{};
    for (I32 i=0;i<d;i++) r+=insertRow(piv,a[i]);
    return r;
}
Word kernel(const Rows& a,I32 d) {
    Word out;
    Rows piv{},lift{};
    for (I32 i=0;i<d;i++) {
        I32 x=a[i],y=bit(i);
        while (x) {
            I32 k=low(x);
            if (!piv[k]) { piv[k]=x; lift[k]=y; break; }
            x^=piv[k]; y^=lift[k];
        }
        if (!x) out.push_back(y);
    }
    return out;
}
Rows inverse(const Rows& a,I32 d) {
    Rows b=a,c{};
    for (I32 i=0;i<d;i++) c[i]=bit(i);
    for (I32 i=0;i<d;i++) {
        I32 k=i;
        while (k<d && !(b[k]&bit(i))) ++k;
        check(k<d);
        std::swap(b[k],b[i]); std::swap(c[k],c[i]);
        for (I32 j=0;j<d;j++) if (i!=j && (b[j]&bit(i))) {
            b[j]^=b[i]; c[j]^=c[i];
        }
    }
    return c;
}
I32 readPoint(const Rows& a,I32 d,I32 p) {
    I32 v=0;
    for (I32 i=0;i<d;i++) v|=parity(a[i]&p)<<i;
    return v;
}
struct Tensor {
    Rows m[11]{};
    void toggle(I32 x) {
        I32 p=point(x);
        for (I32 i=p;i;i&=i-1)
            for (I32 j=p;j;j&=j-1) m[low(i)][low(j)]^=p;
    }
    // Toggle just one square-free moment. Sum point evaluations over
    // all subsets of its spatial indices, using reader 0 for constants.
    void flip(I32 i,I32 j=0,I32 k=0) {
        I32 mask=(bit(i)|bit(j)|bit(k))>>1;
        for (I32 x=mask;;x=(x-1)&mask) {
            toggle(x);
            if (!x) break;
        }
    }
    Rows cut(I32 y) const {
        Rows g{};
        for (;y;y&=y-1) {
            auto& row=m[low(y)];
            for (I32 i=0;i<11;i++) g[i]^=row[i];
        }
        return g;
    }
    I32 pairAt(I32 x,I32 y) const {
        I32 p=0;
        for (;x;x&=x-1) p^=sumRows(m[low(x)],y);
        return p;
    }
    Tensor restrictTo(const Rows& a,I32 d) const {
        Tensor b;
        for (I32 i=0;i<d;i++) for (I32 j=0;j<=i;j++)
            b.m[i][j]=b.m[j][i]=readPoint(a,d,pairAt(a[i],a[j]));
        return b;
    }
    bool operator==(const Tensor&) const = default;
};
Tensor moments(const Word& w) {
    Tensor t;
    for (I32 x:w) t.toggle(x);
    return t;
}
template<class T> void walsh(T* a,I32 n) {
    for (I32 h=1;h<n;h*=2) for (I32 k=0;k<n;k+=2*h)
        for (I32 i=k;i<k+h;i++) {
            T x=a[i],y=a[i+h]; a[i]=x+y; a[i+h]=x-y;
        }
}
U64 mix(U64 x) {
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}

// Affine equivalence. Colors order the search. Only a full basis
// comparison identifies two tensors. Sums for colors wrap modulo 2^32.
template<I32 d> struct Colors {
    static constexpr I32 n=bit(d);
    U32 c[n];
    U64 build(const Tensor& t) {
        U8 ranks[n];
        for (I32 i=0;i<n;i++) ranks[i]=rankOf(t.cut(i),d);
        static const auto weight=[] {
            std::array<U32,16> a{};
            std::mt19937 gen(3108);
            for (auto& x:a) x=gen();
            return a;
        }();
        for (I32 i=0;i<n;i++) c[i]=weight[ranks[i]];
        walsh(c,n);
        U64 key=0;
        for (I32 i=0;i<n;i++) {
            U32 x=c[i] ^ U32(i&1)*0xad231b09u;
            x=(x^(x>>16))*0x7feb352du;
            x=(x^(x>>15))*0x846ca68bu;
            c[i]=x^(x>>16);
            key+=U64(c[i])*c[i];
        }
        walsh(c,n);
        U64 extra=0;
        for (I32 i=0;i<n;i++) {
            c[i]^=weight[ranks[i]];
            extra+=U64(c[i])*c[i];
        }
        return key^mix(extra);
    }
};

// Fix the order independently of the library's shuffle implementation.
template<class T> void permute(std::vector<T>& v,std::mt19937& gen) {
    for (U32 i=1;i<v.size();i++) std::swap(v[i],v[gen()%(i+1)]);
}

template<I32 d> struct Match {
    const Tensor &a,&b;
    const Colors<d> &ca,&cb;
    Rows u{},v{};
    I32 us[1024]{},vs[1024]{},head[2048]{},link[1024]{};
    bool occupied[1024]{};
    U64 effort=0;
    // In long searches also compare all linear relations between
    // products of the chosen readers. The products live in the dual.
    bool compatible(I32 k) {
        Rows piv{},mate{},dual{};
        for (I32 i=0;i<=k;i++) for (I32 j=0;j<=i;j++) {
            I32 x=a.pairAt(u[i],u[j]),y=b.pairAt(v[i],v[j]);
            while (x && piv[low(x)]) {
                y^=mate[low(x)]; x^=piv[low(x)];
            }
            if (!x) { if (y) return false; }
            else {
                if (!insertRow(dual,y)) return false;
                piv[low(x)]=x; mate[low(x)]=y;
            }
        }
        return true;
    }
    // Verify all triples completed by the new reader.
    bool extend(I32 k) {
        ++effort;
        if (k==d) return true;
        I32 n=bit(k);
        for (I32 z=head[ca.c[u[k]]&2047];z;z=link[z]) {
            if (occupied[z]) continue;
            if ((z&1) && b.m[0]==Rows{}) continue;
            bool ok=true;
            for (I32 i=0;i<n;i++)
                if (ca.c[u[k]^us[i]]!=cb.c[z^vs[i]]) { ok=false; break; }
            if (!ok) continue;
            v[k]=z;
            for (I32 i=0;i<=k && ok;i++) {
                I32 x=a.pairAt(u[k],u[i]),y=b.pairAt(z,v[i]);
                if ((!x)!=(!y)) ok=false;
                for (I32 j=0;j<=i;j++) if (parity(x&u[j])!=parity(y&v[j])) ok=false;
                // Repeated occurrences of the new reader follow from Booleanity.
            }
            if (!ok) continue;
            if (effort>100 && !compatible(k)) continue;
            for (I32 i=0;i<n;i++) occupied[vs[n+i]=vs[i]^z]=true;
            if (extend(k+1)) return true;
            for (I32 i=n;i<2*n;i++) occupied[vs[i]]=false;
        }
        return false;
    }
    // Return readers of b on which its moments agree with standard a.
    bool run(Rows* map=nullptr,std::mt19937* gen=nullptr) {
        if ((a.m[0][0]^b.m[0][0])&1) return false;
        I32 size[2048]{};
        Word order;
        if (gen) {
            order.resize(bit(d)-2);
            std::iota(order.begin(),order.end(),2);
            permute(order,*gen);
        }
        for (I32 j=bit(d)-1;j>=2;j--) {
            I32 i=gen ? order[j-2] : j;
            I32 h=cb.c[i]&2047; ++size[h]; link[i]=head[h]; head[h]=i;
        }
        u[0]=v[0]=1; us[0]=vs[0]=0; us[1]=vs[1]=1;
        occupied[0]=occupied[1]=true;
        Rows piv{}; insertRow(piv,1);
        I32 k=1;
        for (I32 bnd=1;k<d;bnd*=2) for (I32 i=2;i<bit(d)&&k<d;i++) {
            I32 count=size[ca.c[i]&2047];
            if (count==0) return false;
            if (count<=bnd && insertRow(piv,i)) {
                u[k]=i;
                for (I32 j=0;j<bit(k);j++) us[bit(k)+j]=us[j]^i;
                ++k;
            }
        }
        if (!extend(1)) return false;
        if (map) {
            auto w=inverse(u,d);
            for (I32 i=0;i<d;i++) (*map)[i]=sumRows(v,w[i]);
        }
        return true;
    }
};
// Exhaustion in dimension eight by point additions.
namespace Eight {
struct Entry {
    Tensor t;
    Colors<9> colors;
    Word word;
    Entry *next;
    U64 key;
};
constexpr I32 shards=4096;
struct Shard {
    std::mutex lock;
    std::unordered_map<U64,Entry*> bucket;
    std::vector<Entry*> fresh;
} table[shards];
std::vector<Entry*> catalogue;

void insert(const Word& w,const Tensor& t,const Colors<9>& c,U64 key) {
    auto& h=table[key%shards];
    std::lock_guard guard(h.lock);
    auto& first=h.bucket[key];
    Entry* p=first;
    while (p && !Match{t,p->t,c,p->colors}.run()) p=p->next;
    if (!p) {
        first=new Entry{t,c,w,first,key};
        h.fresh.push_back(first);
    } else if (p->word.size()==w.size() && w<p->word) {
        // Only children of the current level can be replaced.
        p->word=w; p->t=t; p->colors=c;
    }
}
void children(const Entry& parent) {
    Word w=parent.word;
    w.push_back(0);
    // A least shortest path has strictly increasing point numbers.
    I32 first=parent.word.empty() ? 0 : parent.word.back()+1;
    for (I32 x=first;x<256;x++) {
        Tensor t=parent.t;
        t.toggle(x); w.back()=x;
        Colors<9> c;
        U64 key=c.build(t);
        insert(w,t,c,key);
    }
}
void generate() {
    Colors<9> c;
    Tensor z;
    U64 key=c.build(z);
    insert({},z,c,key);
    for (;;) {
        std::size_t start=catalogue.size();
        for (auto& h:table) {
            catalogue.insert(catalogue.end(),h.fresh.begin(),h.fresh.end());
            h.fresh.clear();
        }
        if (start==catalogue.size()) break;
        std::sort(catalogue.begin()+start,catalogue.end(),[](auto p,auto r) {
            if (p->key!=r->key) return p->key<r->key;
            return p->word<r->word;
        });
        parallelFor(catalogue.size()-start,[&](U64 i) { children(*catalogue[start+i]); });
    }
}
// Return an actual minimum word. The map acts on the reader arguments.
bool solve(const Tensor& t,I32 budget,Word& w) {
    Colors<9> c;
    U64 key=c.build(t);
    const auto& h=table[key%shards].bucket;
    auto it=h.find(key); check(it!=h.end());
    for (auto p=it->second;p;p=p->next) {
        Rows map{};
        if (I32(p->word.size())>budget) continue;
        if (!Match{t,p->t,c,p->colors}.run(&map)) continue;
        w=p->word;
        for (I32& x:w) x=readPoint(map,9,point(x))>>1;
        check(moments(w)==t);
        return true;
    }
    return false;
}
Word solve(const Tensor& t) {
    Word w;
    check(solve(t,256,w));
    return w;
}
} // namespace Eight

// Quadratic sections and literal word search.
I32 cost(const Rows& g,I32 d) {
    I32 r=rankOf(g,d);
    return r+2*(r && !g[0]);
}
void toggleGram(Rows& g,I32 p) {
    for (I32 i=p;i;i&=i-1) g[low(i)]^=p;
}
struct Cut {
    I32 d,y;
    Rows gram,base{},lift{};
    Tensor projection;
    Cut(const Tensor& t,I32 dim,I32 tag): d(dim),y(tag),gram(t.cut(tag)) {
        I32 k=0;
        for (I32 i=0;i<d;i++) if (i!=low(y&~1)) base[k++]=bit(i);
        base[k]=y;
        lift=inverse(base,d);
        projection=t.restrictTo(base,d-1);
    }
    I32 drop(I32 x) const { return readPoint(base,d-1,point(x))>>1; }
    Tensor residual(const Word& w) const {
        Tensor r=projection;
        for (I32 x:w) r.toggle(drop(x));
        return r;
    }
    Word combine(Word w,const Word& bottom) const {
        for (I32 x:bottom) w.push_back(readPoint(lift,d,point(x))>>1);
        return w;
    }
    Word sample(std::mt19937& gen) const {
        // A bounded search for a suitable column, with deterministic fallback.
        auto choose=[&](I32 size,auto column,auto allowed) {
            for (I32 i=0;i<64;i++) {
                I32 p=column(gen()%size);
                if (allowed(p)) return p;
            }
            for (I32 x=0;x<size;x++) if (allowed(column(x))) return column(x);
            fail();
        };
        Word w;
        Rows g=gram;
        if (!g[0] && rankOf(g,d)) {
            I32 p=choose(bit(d-1),point,[&](I32 x) { return parity(x&y); });
            w.push_back(p>>1); toggleGram(g,p);
        }
        while (g[0]) {
            I32 p=choose(bit(d),[&](I32 x) { return sumRows(g,x); },[&](I32 x) {
                return (x&1) && (x!=g[0] || rankOf(g,d)==1);
            });
            w.push_back(p>>1); toggleGram(g,p);
        }
        return w;
    }
};
Word cheapSides(const Tensor& t,I32 d,I32 excess=0) {
    std::array<U8,2048> costs{};
    I32 best=20;
    for (I32 y=2;y<bit(d);y++) {
        costs[y]=cost(t.cut(y),d);
        best=std::min(best,I32(costs[y]));
    }
    Word sides;
    for (I32 y=2;y<bit(d);y++) if (costs[y]<=best+excess) sides.push_back(y);
    return sides;
}

bool literal(const Tensor& t,const Word& w,I32 b) {
    return I32(w.size())<=b && moments(w)==t;
}
bool sampleWord(const Tensor& t,I32 d,I32 b,I32 trials,std::mt19937& gen,Word& result) {
    if (b<0) return false;
    if (d==9) return Eight::solve(t,b,result);
    auto sides=cheapSides(t,d,trials>32 ? 2 : 0);
    for (I32 i=0;i<trials;i++) {
        Cut c(t,d,sides[gen()%sides.size()]);
        Word w=c.sample(gen),z;
        if (sampleWord(c.residual(w),d-1,b-I32(w.size()),i<32 ? 4 : 32,gen,z)) {
            result=c.combine(w,z);
            check(literal(t,result,b));
            return true;
        }
    }
    return false;
}

// Enumerate sets on the chosen side in increasing point order.
template<class Callback>
bool sections(const Cut& c,I32 size,Callback&& visit) {
    Word prefix;
    auto rec=[&](auto&& self,const Rows& g,I32 k,I32 first)->bool {
        I32 r=cost(g,c.d);
        if (r>k || ((r^k)&1)) return false;
        if (k==0) return visit(prefix);
        for (I32 p=first;p<bit(c.d);p+=2) if (parity(p&c.y)) {
            Rows h=g;
            toggleGram(h,p);
            prefix.push_back(p>>1);
            if (self(self,h,k-1,p+2)) return true;
            prefix.pop_back();
        }
        return false;
    };
    return rec(rec,c.gram,size,1);
}
bool exactWord(const Tensor& t,I32 d,I32 b,Word& result) {
    if (d==9) return Eight::solve(t,b,result);
    for (I32 k=0;k<=b/2;k++) for (I32 y=2;y<bit(d);y++) {
        if (cost(t.cut(y),d)>k) continue;
        Cut c(t,d,y);
        if (sections(c,k,[&](const Word& w) {
            Word z;
            if (!exactWord(c.residual(w),d-1,b-k,z)) return false;
            result=c.combine(w,z);
            check(literal(t,result,b));
            return true;
        })) return true;
    }
    return false;
}
Word cancel(Word w) {
    std::sort(w.begin(),w.end());
    Word out;
    for (I32 x:w) {
        if (!out.empty() && out.back()==x) out.pop_back();
        else out.push_back(x);
    }
    return out;
}
// Neighboring representatives obtained by adding a binary four-flat.
template<I32 D,class F> void changes(const Word& w,I32 need,F emit) {
    // At most 17 disjoint pairs of a fixed difference.
    check(w.size()<=34);
    std::array<std::array<U16,17>,bit(D)> previous;
    I32 count[bit(D)]{};
    for (I32 x:w) for (I32 y:w) if (x<y) {
        I32 a=x^y;
        for (I32 j=0;j<count[a];j++) {
            I32 b=x^previous[a][j];
            if (a>b || a>(a^b)) continue;
            I32 tally[bit(D)]{},cosets[34],n=0;
            for (I32 z:w) {
                I32 t=x^z;
                I32 u=std::min({t,t^a,t^b,t^a^b});
                if (u && !tally[u]++) cosets[n++]=u;
            }
            for (I32 k=0;k<n;k++) {
                I32 c=cosets[k];
                for (I32 l=k+1;l<n;l++) {
                    I32 d=cosets[l];
                    if (4+tally[c]+tally[d]+tally[c^d]<need) continue;
                    Word v=w;
                    for (I32 t:{x,x^a,x^b,x^a^b})
                        for (I32 u:{t,t^c,t^d,t^c^d}) v.push_back(u);
                    if (emit(cancel(std::move(v)))) return;
                }
            }
        }
        previous[a][count[a]++]=x;
    }
}

// At weights 32 and 33, look for a shortening by two.
// At equal weight keep a move only if it reaches a new point.
bool expand(const Tensor& t,const Word& start,std::bitset<1024>& seen) {
    for (I32 x:start) seen.set(x);
    std::vector<Word> pending{start};
    while (!pending.empty() && !seen.all()) {
        auto w=std::move(pending.back());
        pending.pop_back();
        bool shorter=false;
        changes<10>(w,8,[&](Word v) {
            if (v.size()==start.size() && std::all_of(v.begin(),v.end(),[&](I32 x) { return seen[x]; }))
                return false;
            check(literal(t,v,start.size()));
            if (v.size()<start.size()) { shorter=true; return true; }
            for (I32 x:v) seen.set(x);
            pending.push_back(std::move(v));
            return seen.all();
        });
        if (shorter) return true;
    }
    return false;
}
void finishTen(const Tensor& t) {
    std::mt19937 gen(3108);
    Word w;
    if (sampleWord(t,11,31,32,gen,w) || sampleWord(t,11,31,1024,gen,w)) return;
    for (I32 i=0;i<64;i++) {
        if (!sampleWord(t,11,33,32,gen,w)) continue;
        std::bitset<1024> seen;
        if (w.size()<=31 || expand(t,w,seen)) return;
    }
    check(exactWord(t,11,31,w));
}

// A pure center is translation invariant. One weight-32 word suffices.
void neighbors(const Tensor& t) {
    bool pure=t.m[0]==Rows{};
    std::mt19937 gen(3108);
    std::bitset<1024> done;
    for (I32 i=0;i<32 && !done.all();i++) {
        Word w;
        if (sampleWord(t,11,32,32,gen,w) &&
            (w.size()<=30 || pure || expand(t,w,done))) return;
    }
    for (I32 x=0;x<(pure ? 1 : 1024);x++) if (!done[x]) {
        auto a=t; a.toggle(x);
        finishTen(a);
    }
}

// Consecutive residues [first, first+width) modulo period.
struct Slice {
    U64 first,width,period;
    U64 at(U64 i) const { return first+(i/width)*period+i%width; }
    U64 size(U64 n) const {
        return n/period*width+std::min(width,std::max(first,n%period)-first);
    }
};

enum class Task { catalogue, planes, sections, pure, mixed, pencil };
struct Group {
    U32 begin,end;
    Task task;
    I32 rank; // base rank, center rank, or common horizontal pencil rank
    Slice slice(U32 part) const {
        check(begin<=part && part<end);
        // Keep the first part of expensive scans short for trial runs.
        U64 scale=task==Task::pure ? 1 : 16;
        U64 period=1+scale*(end-begin-1);
        if (part==begin) return {0,1,period};
        return {1+scale*(part-begin-1),scale,period};
    }
};
constexpr Group groups[]{
    {0,1,Task::catalogue,0}, {1,2,Task::planes,0},
    {2,6,Task::sections,4}, {6,30,Task::sections,6}, {30,48,Task::sections,8},
    {48,56,Task::pure,0}, {56,176,Task::pure,2},
    {176,240,Task::mixed,4}, {240,304,Task::mixed,6}, {304,384,Task::mixed,8},
    {384,704,Task::pencil,6}, {704,1024,Task::pencil,8}
};
const Group& groupFor(U32 part) {
    for (const auto& g:groups) if (g.begin<=part && part<g.end) return g;
    fail();
}

// Binary quotients. The highest available bit is the pivot. Labels
// are packed in order of increasing free coordinate.
U64 unit(I32 i) { return U64(1)<<i; }
I32 top(U64 a) { return 63-std::countl_zero(a); }
struct Quotient {
    U64 piv[64]{};
    I32 width;
    std::vector<I32> freeBits;
    explicit Quotient(I32 w):width(w) { check(w<64); }
    bool add(U64 a) {
        while (a) {
            U64& p=piv[top(a)];
            if (!p) { p=a; return true; }
            a^=p;
        }
        return false;
    }
    void close() {
        for (I32 i=0;i<width;i++) if (!piv[i]) freeBits.push_back(i);
    }
    I32 dim() const { return freeBits.size(); }
    U64 pack(U64 a) const {
        U64 out=0;
        for (I32 i=width-1,j=dim();i>=0;i--)
            if (piv[i]) { if (a&unit(i)) a^=piv[i]; }
            else { --j; if (a&unit(i)) out|=unit(j); }
        return out;
    }
    U64 unpack(U64 key) const {
        U64 a=0;
        for (;key;key&=key-1) a|=unit(freeBits[std::countr_zero(key)]);
        return a;
    }
};
template<class T> struct Linear {
    std::vector<std::array<T,256>> tab;
    T offset;
    template<class F> Linear(I32 n,F f) {
        tab.resize((n+7)/8);
        offset=f(0);
        for (I32 i=0;i<n;i++) {
            T v=f(unit(i))^offset;
            auto& row=tab[i/8];
            I32 b=bit(i%8);
            for (I32 j=0;j<b;j++) row[j+b]=row[j]^v;
        }
    }
    T operator()(U64 x) const {
        T a=offset;
        for (auto& row:tab) { a^=row[x&255]; x>>=8; }
        return a;
    }
};
Rows identityRows(I32 d) {
    Rows a{};
    for (I32 i=0;i<d;i++) a[i]=bit(i);
    return a;
}
Rows transform(const Rows& g,const Rows& a,I32 d) {
    Rows h{};
    for (I32 i=0;i<d;i++) h[i]=readPoint(a,d,sumRows(g,a[i]));
    return h;
}
// Extract the entries above the diagonal, starting at index start.
U64 pairs(const Rows& g,I32 d,I32 start=0) {
    U64 v=0;
    for (I32 i=d-2;i>=start;i--)
        v=(v<<(d-1-i))|((g[i]>>(i+1))&(bit(d-1-i)-1));
    return v;
}
Rows alternating(U64 v,I32 d,I32 start=0) {
    Rows g{};
    for (I32 i=start;i<d;i++) for (I32 j=i+1;j<d;j++,v>>=1)
        if (v&1) { g[i]|=bit(j); g[j]|=bit(i); }
    return g;
}
Tensor restore(Tensor t,I32 d,U64 v) {
    for (I32 i=1;i<d;i++) for (I32 j=i+1;j<d;j++,v>>=1)
        if (v&1) t.flip(i,j,d);
    return t;
}
// Exclude a minimum section of either of the two kinds in the lower example.
void lower() {
    Tensor t;
    // Trace of 1,a,...,a^6 in F_2[a]/(a^3+a+1).
    constexpr I32 trace[7]={1,0,0,1,0,1,1};
    for (I32 i=0;i<3;i++) for (I32 j=0;j<3;j++) for (I32 k=0;k<3;k++)
        if (trace[i+j+k]) t.flip(1+i,4+j,7+k);
    t.flip(7,8,9);
    for (I32 i:{1,7}) {
        I32 size=i==1 ? 8 : 10;
        Cut c(t,10,bit(i));
        check(cost(c.gram,10)==size);
        I32 p=bit(i-1); // chosen point on the section
        toggleGram(c.gram,point(p));
        I32 count=0;
        sections(c,size-1,[&](Word w) {
            ++count;
            w.push_back(p);
            auto u=c.residual(w);
            check(Eight::solve(u).size()+w.size()>30);
            return false;
        });
        check(count==(i==1 ? 288 : 130560));
    }
}

struct Bits {
    std::vector<U64> w;
    explicit Bits(U64 size):w((size+63)/64) {}
    bool has(U64 i) const { return (w[i/64]>>(i%64))&1; }
    void setBit(U64 i) { w[i/64]|=unit(i%64); }
    void intersectTranslate(const Bits& src,U32 y) {
        auto rotate=[](U64 x,I32 k,U64 mask) {
            return ((x&mask)<<k)|((x>>k)&mask);
        };
        for (std::size_t j=0;j<w.size();j++) {
            U64 x=src.w[j];
            if (y&1) x=rotate(x,1,0x5555555555555555ULL);
            if (y&2) x=rotate(x,2,0x3333333333333333ULL);
            if (y&4) x=rotate(x,4,0x0f0f0f0f0f0f0f0fULL);
            if (y&8) x=rotate(x,8,0x00ff00ff00ff00ffULL);
            if (y&16) x=rotate(x,16,0x0000ffff0000ffffULL);
            if (y&32) x=rotate(x,32,0xffffffffULL);
            w[j^(y>>6)]&=x;
        }
    }
    template<class F> void each(F f) const {
        for (std::size_t i=0;i<w.size();i++)
            for (U64 z=w[i];z;z&=z-1) f(64*i+std::countr_zero(z));
    }
};
// Orbit traversal with a generating set. A subgroup always suffices.
template<class Callback> void orbits(I32 n,const std::vector<Linear<U32>>& maps,Callback visit) {
    check(n<=30);
    Bits seen(bit(n));
    std::vector<U32> todo;
    for (I32 i=0;i<bit(n);i++) if (!seen.has(i)) {
        todo.clear();
        todo.push_back(i); seen.setBit(i);
        for (std::size_t j=0;j<todo.size();j++) for (auto& g:maps) {
            U32 x=g(todo[j]);
            if (!seen.has(x)) { seen.setBit(x); todo.push_back(x); }
        }
        visit(i,todo);
    }
}

// Lists of nine-variable tensors up to affine equivalence.
struct List {
    std::vector<Tensor> items;
    std::unordered_map<U64,Word> bins;
    void append(const Tensor& t) {
        Colors<10> c;
        auto& bin=bins[c.build(t)];
        for (I32 i:bin) {
            Colors<10> old;
            old.build(items[i]);
            if (Match{t,items[i],c,old}.run()) return;
        }
        bin.push_back(items.size());
        items.push_back(t);
    }
    void share(const Tensor& t) {
        static std::mutex lock;
        std::lock_guard guard(lock);
        append(t);
    }
};

Tensor volume(Tensor t,const Word& a) {
    for (I32 i=0;i<8;i++) t.toggle(sumRows(a,i));
    return t;
}

namespace Pure {
std::vector<Tensor> nine;
void generate() {
    std::vector<Eight::Entry*> bases;
    for (auto p:Eight::catalogue) if (!p->word.empty() && p->t.m[0]==Rows{})
        bases.push_back(p);
    check(bases.size()==31);
    std::vector<List> lists(bases.size());
    parallelFor(bases.size(),[&](U64 i) {
        auto p=bases[i];
        Quotient q(28);
        for (I32 j=1;j<=8;j++) q.add(pairs(p->t.m[j],9,1));
        q.close();
        // Any verified subgroup suffices. Shuffled image trials give
        // symmetries of the restriction acting on the missing form.
        std::mt19937 gen(3108);
        std::vector<Linear<U32>> maps;
        for (I32 j=0;j<10;j++) {
            Rows g{};
            check(Match{p->t,p->t,p->colors,p->colors}.run(&g,&gen));
            check(g[0]==1 && rankOf(g,9)==9 && p->t.restrictTo(g,9)==p->t);
            maps.emplace_back(q.dim(),[&](U64 key) {
                Rows m=alternating(q.unpack(key),9,1);
                return q.pack(pairs(transform(m,g,9),9,1));
            });
        }
        orbits(q.dim(),maps,[&](U32 key,const auto&) {
            lists[i].append(restore(p->t,9,q.unpack(key)));
        });
    });
    List all;
    all.append({});
    for (auto& list:lists) for (auto& t:list.items) all.append(t);
    nine=std::move(all.items);
    check(nine.size()==349);
}

void planes(const Tensor& t) {
    std::mt19937 gen(3108);
    Word word;
    if (sampleWord(t,10,26,128,gen,word)) return;
    for (I32 a=1;a<512;a++) for (I32 b=a+1;b<512;b++) if (b<(a^b)) {
        Tensor u=t;
        for (I32 x:{0,a,b,a^b}) u.toggle(x);
        if (!sampleWord(u,10,28,4096,gen,word)) check(exactWord(u,10,28,word));
    }
}

} // namespace Pure

namespace Nine {
U64 heightBits(const Rows& g) { return g[0]|(pairs(g,9,1)<<9); }
struct Height {
    const Eight::Entry& root;
    Quotient shear{37};
    std::array<U32,256> col;
    explicit Height(const Eight::Entry& p):root(p) {
        for (I32 j=0;j<9;j++) shear.add(heightBits(root.t.m[j]));
        shear.close();
        check(shear.dim()<=32);
        for (I32 x=0;x<256;x++) {
            Rows g{};
            toggleGram(g,point(x));
            col[x]=shear.pack(heightBits(g));
        }
    }
    Tensor lift(U32 label) const {
        U64 a=shear.unpack(label);
        Tensor t=restore(root.t,9,a>>9);
        if (a&1) t.flip(9);
        for (I32 i=1;i<=8;i++) if (a&bit(i)) t.flip(9,i);
        return t;
    }
};
U64 weight(const Bits& b) {
    U64 k=0;
    for (U64 x:b.w) k+=std::popcount(x);
    return k;
}
// Section 5, formula (3). A set bit still needs a certificate at budget 24.
struct Bank {
    Height h;
    Bits missing;
    std::set<Word> seen;
    std::vector<Word> words[25];
    explicit Bank(const Eight::Entry& root):h(root),missing(unit(h.shear.dim())) {
        std::fill(missing.w.begin(),missing.w.end(),~U64(0));
        check(add(root.word));
    }
    bool add(Word w) {
        w=cancel(std::move(w));
        if (w.size()>24 || !seen.insert(w).second) return false;
        check(moments(w)==h.root.t);
        words[w.size()].push_back(std::move(w));
        return true;
    }
    void cover(const Word& w) {
        Quotient q(h.shear.dim());
        std::vector<U32> span{0};
        for (I32 x:w) q.add(h.col[x]);
        for (auto v:q.piv) if (v) {
            std::size_t n=span.size();
            span.resize(2*n);
            for (std::size_t j=0;j<n;j++) span[n+j]=span[j]^v;
        }
        for (U32 z:span) missing.w[z>>6]&=~unit(z&63);
    }
    void prepare() {
        std::mt19937 gen(3108);
        for (I32 i=0;i<2400;i++) {
            Tensor t=h.root.t;
            Word u(1+gen()%6);
            for (I32& x:u) {
                x=gen()%256;
                t.toggle(x);
            }
            Word w=Eight::solve(t);
            w.insert(w.end(),u.begin(),u.end());
            add(std::move(w));
        }
        // Seek words with room for at least one paid pair.
        for (I32 i=10;i<=22;i+=2)
            for (std::size_t j=0;j<words[i].size() && words[22].size()<13000;j++) {
                Word w=words[i][j];
                changes<8>(w,(i-6)/2,[&](Word v) {
                    if (v.size()<=22) add(std::move(v));
                    return words[22].size()>=13000;
                });
            }

        // At each new budget extend earlier certificates by one pair.
        for (I32 i=I32(h.root.word.size());i<=24;i+=2) {
            if (i>I32(h.root.word.size())) {
                Bits prev=missing;
                for (auto v:h.col) missing.intersectTranslate(prev,v);
                if (!weight(missing)) return;
            }
            for (auto& w:words[i]) cover(w);
        }
        if (weight(missing)<2500000) return;

        // Clear further spans at the final budget while enough labels remain.
        std::size_t last=words[24].size();
        for (I32 i:{22,24}) for (std::size_t j=0;j<words[i].size();j++) {
            Word w=words[i][j];
            I32 quota=i==22 ? 256 : 16;
            changes<8>(w,i/2-4,[&](Word v) {
                if (v.size()!=24 || !add(std::move(v))) return false;
                cover(words[24].back());
                return --quota==0;
            });
            if (words[24].size()>last+30000) {
                last=words[24].size();
                if (last>=600000 || weight(missing)<2500000) return;
            }
        }
    }
};

using Base=Eight::Entry;
std::vector<Base*> roots;
std::unordered_map<U64,I32> priority;
Rows annihilator(I32 b,I32 d) {
    Rows a{};
    I32 m=low(b),k=0;
    for (I32 i=0;i<d;i++) if (i!=m)
        a[k++]=bit(i)^(parity(b&bit(i))<<m);
    return a;
}
void setup() {
    for (auto p:Eight::catalogue) if (!p->t.m[0][0] && rankOf(p->t.m[0],9)>=4) {
        priority.try_emplace(p->key,roots.size());
        roots.push_back(p);
    }
}
// Keep a projection of least priority, allowing ties.
bool selected(const Tensor& t,I32 r,U64 key,const std::vector<Rows>& directions) {
    Colors<9> c;
    for (auto& a:directions) {
        if (rankOf(transform(t.m[0],a,9),9)!=r) continue;
        U64 other=c.build(t.restrictTo(a,9));
        if (priority.at(other)<priority.at(key)) return false;
    }
    return true;
}
} // namespace Nine

// RREF bases of all k-spaces in n dimensions.
template<class F> void spaces(I32 n,I32 k,F f) {
    for (I32 p=1;p<bit(n);p++) if (std::popcount(U32(p))==k) {
        Word a;
        for (I32 x=p;x;x&=x-1) a.push_back(x&-x);
        auto rec=[&](auto&& self,I32 j)->void {
            if (j==k) { f(a); return; }
            I32 base=a[j],mask=(bit(n)-1)&~p&-base;
            for (I32 s=mask;;s=(s-1)&mask) {
                a[j]=base|s; self(self,j+1);
                if (!s) break;
            }
        };
        rec(rec,0);
    }
}
U32 spaceKey(I32 x,I32 y,I32 z) {
    I32 a[3]={x,y,z};
    for (I32 i=0;i<3;i++) {
        for (I32 j=i+1;j<3;j++) if (low(a[j])<low(a[i])) std::swap(a[i],a[j]);
        if (!a[i]) return 0;
        for (I32 j=0;j<3;j++) if (i!=j && (a[j]&(a[i]&-a[i]))) a[j]^=a[i];
    }
    return a[0]+512*a[1]+262144*a[2];
}
bool small(const Tensor& t,I32 limit=6) {
    for (I32 y=2;y<2048;y++) if (cost(t.cut(y),11)<=limit) return true;
    return false;
}
namespace Nine {
// Build a sorted set through zero. Every four points must span a
// retained direction. Keep only the least translate.
void placements(const Bits& live,I32 dimension,I32 size,auto emit) {
    Word w{0};
    auto extend=[&](auto&& self)->void {
        if (I32(w.size())==size) {
            for (I32 x:w) {
                Word v=w;
                for (I32& z:v) z^=x;
                std::sort(v.begin(),v.end());
                if (v<w) return;
            }
            emit(w);
            return;
        }
        auto allowed=[&](I32 x) {
            for (I32 i=2;i<I32(w.size());i++)
                for (I32 j=1;j<i;j++) for (I32 k=0;k<j;k++)
                    if (!live.has(spaceKey(x^w[i],x^w[j],x^w[k]))) return false;
            return true;
        };
        for (I32 x=w.back()+1;x<bit(dimension);x++) if (allowed(x)) {
            w.push_back(x);
            self(self);
            w.pop_back();
        }
    };
    extend(extend);
}

// Only this root goes to the five-point switch test in dimension eight.
constexpr I32 deferred=20507;

// Relocate the upper pair using all even subsets of the five other points.
struct Pair {
    const Bank& bank;
    std::array<I32,5> v{};
    U32 shift(I32 mask) const {
        auto& c=bank.h.col;
        U32 s=c[0];
        I32 sum=0;
        for (;mask;mask&=mask-1) {
            I32 x=v[low(mask)];
            sum^=x;
            s^=c[x];
        }
        return s^c[sum];
    }
    void test(U32 key) {
        auto t=bank.h.lift(key);
        t.toggle(512); t.toggle(768);
        for (I32 i=0;i<16;i++) {
            auto u=t;
            for (I32 j=0;j<5;j++) u.toggle(512+v[j]+256*((i>>j)&1));
            if (!small(u)) finishTen(u);
        }
    }
    void extend(U32 key,const Word& choices,I32 n) {
        if (n==5) { test(key); return; }
        for (I32 x:choices) if (x>v[n-1]) {
            v[n]=x;
            bool ok=true;
            for (I32 mask=1;mask<bit(n);mask++) {
                if (sumRows(v,mask)==x) { ok=false; break; }
                if (!parity(mask)) continue;
                U32 h=key^shift(mask|bit(n));
                if (h<key || !bank.missing.has(h)) { ok=false; break; }
            }
            if (ok) extend(key,choices,n+1);
        }
    }
    void run() {
        for (I32 y=2;y<512;y++)
            if (rankOf(bank.h.root.t.cut(y),9)<=2) return;
        std::vector<U32> holes;
        bank.missing.each([&](U32 k) { if (k&1) holes.push_back(k); });
        Word choices;
        for (I32 a=1;a<256;a++) {
            v[0]=a;
            for (U32 key:holes) {
                choices.clear();
                for (I32 x=a+1;x<256;x++) {
                    v[1]=x;
                    U32 h=key^shift(3);
                    if (h>=key && bank.missing.has(h)) choices.push_back(x);
                }
                if (choices.size()>=4) extend(key,choices,1);
            }
        }
    }
};

// These are filters, not certificates. Every list entry must pass
// its filter, and every switch passing the filter stays in the search.
const std::set<U32> evenKeys{
    0x47208977, 0x49e9e7db, 0x53b8737a, 0x55e9dbf5, 0x688b60a8, 0x6c90f937, 0x741eb343, 0x75788e54,
    0x7d619b88, 0x919f834f, 0xac6077c2, 0xb0a15c1f, 0xb40cf111, 0xbcb66039, 0xc8752d74, 0xd55abb43,
    0xd9d8c8ee, 0xf061032d,
};
const std::set<U32> oddKeys{
    0x007725f0, 0x01fdec02, 0x02e35884, 0x0360bf9f, 0x042cb3f4, 0x04749011, 0x049e65bf, 0x0578257f,
    0x06b1bda7, 0x0790343e, 0x084c6b04, 0x084d9e0e, 0x08b3f08d, 0x0c6b8096, 0x0ccd8f43, 0x0d6829eb,
    0x0e3a1334, 0x10110d03, 0x1245e3bf, 0x13325c40, 0x13511c34, 0x147af83e, 0x14b304ac, 0x1569b260,
    0x17051057, 0x1793db3c, 0x179dba12, 0x17e7192d, 0x196cb7d8, 0x199c0c7c, 0x19aadd13, 0x1c276859,
    0x1cbb4894, 0x1ccd1371, 0x1cd6cddd, 0x1d24a83e, 0x1f973b82, 0x202527dd, 0x209b05a0, 0x211c0adc,
    0x21496392, 0x229ef84e, 0x22ce7a90, 0x24af8eb4, 0x25a5a13b, 0x2665c451, 0x28a84489, 0x2911e317,
    0x2a718517, 0x2a963156, 0x2b000e36, 0x2c508b12, 0x2c7052a8, 0x2c998550, 0x2e64b6ef, 0x2eb3ec80,
    0x2fc4a279, 0x302ac925, 0x31383a6e, 0x329ee833, 0x32b8a19c, 0x32ff08b8, 0x357ee9e3, 0x3658e672,
    0x377432b7, 0x38580618, 0x3b382e38, 0x3c18a9a4, 0x4134d026, 0x417a9961, 0x42957cc1, 0x4395384a,
    0x43b78379, 0x4719a4e8, 0x482fdef8, 0x4921c064, 0x4b06c9c6, 0x4b81e2ff, 0x4e27acae, 0x51a487bc,
    0x529aa56d, 0x532413d6, 0x5352a7da, 0x538fbd09, 0x53b2e565, 0x55c580c8, 0x56ee50cb, 0x573eb9e6,
    0x596fb156, 0x5a397852, 0x5b7acaee, 0x5bfed587, 0x5ca0a63f, 0x5dd4ef5f, 0x5e361903, 0x5f8677f2,
    0x6182df3a, 0x61aca3db, 0x61ec2a90, 0x62acb20d, 0x63377409, 0x65bcc7a2, 0x65bdd352, 0x66532d92,
    0x69651c3e, 0x6ab606ca, 0x6b5d3bde, 0x6b869c8b, 0x6b99fe69, 0x6beebb74, 0x6dd5fd36, 0x701d6ede,
    0x7191c7f1, 0x72cb5b1b, 0x72fa1482, 0x7367a351, 0x7431ccf6, 0x7459ecb6, 0x76ac670a, 0x76bae8a5,
    0x785cb1fa, 0x7a0617ec, 0x7a180bed, 0x7b04638f, 0x7b560d6e, 0x7bf1aeb5, 0x7cc52f6c, 0x7e1fa654,
    0x7e20f0b1, 0x7e3d8cac, 0x7e607480, 0x7f55da19, 0x8052b3f6, 0x80f0e1b5, 0x81f92499, 0x8410a30c,
    0x847bb664, 0x84f2010d, 0x86794c2f, 0x86b5f93e, 0x86e29a77, 0x8705b74b, 0x874a7ba9, 0x8b07a593,
    0x8b303bf6, 0x8b437b40, 0x8bca6103, 0x8c2a6acb, 0x8c7d1af9, 0x8dc2753f, 0x8ed8b5ad, 0x90b8fa65,
    0x923f93d0, 0x934936d4, 0x935a3b0f, 0x95dba291, 0x9617a69a, 0x96d2f283, 0x96d3c35f, 0x98b0d1e4,
    0x9a096974, 0x9a4c414f, 0x9a5e4a3e, 0x9b0e74e6, 0x9b570cd1, 0x9c50c2b2, 0x9c91a76d, 0x9cfad495,
    0x9d528cf5, 0x9d54463c, 0x9d603761, 0x9ebc9ae1, 0x9ff87e0c, 0xa0438e8d, 0xa047aa67, 0xa1f3352f,
    0xa2a35e26, 0xa2e0f246, 0xa3ac2755, 0xa4bf709b, 0xa6647f70, 0xa780fe49, 0xa7d93fd7, 0xa87256d8,
    0xa8bba6b4, 0xa9f07241, 0xaaa56d77, 0xabc53eef, 0xabe92320, 0xac2dd03f, 0xadd673ad, 0xae845d6f,
    0xaead594f, 0xaf933e7b, 0xb0a89df9, 0xb32e0419, 0xb35d49ec, 0xb38d3649, 0xb3a748ca, 0xb3ec6bed,
    0xb4745afa, 0xb4d3f27e, 0xb532e51f, 0xb5e8b8c0, 0xb639def9, 0xb6493519, 0xb7360756, 0xba2fa183,
    0xbcd40913, 0xbd53a080, 0xbe1136d4, 0xbff98999, 0xc15e945d, 0xc30adc37, 0xc319a147, 0xc32ffc92,
    0xc4528664, 0xc4eb523e, 0xc5802ad4, 0xc5a8c54c, 0xc803a728, 0xc8939ed2, 0xca470464, 0xcafdd691,
    0xccadb291, 0xcddc328d, 0xce29f48b, 0xd0301b40, 0xd1dab104, 0xd221c4bb, 0xd3b131ca, 0xd3ef0826,
    0xd4d69d66, 0xd4fa1775, 0xd55e0e85, 0xd651d118, 0xd652f3ac, 0xd69ca5b1, 0xd6c34615, 0xd6fa42ed,
    0xd72f88c6, 0xd8674f97, 0xd895a3d4, 0xd8f9f183, 0xd9c0ada1, 0xd9c60ea7, 0xda092755, 0xda221b6d,
    0xdb7b777d, 0xdc9d460a, 0xdcdaa10c, 0xdd99c749, 0xdf4037b6, 0xe054a62c, 0xe1c54bbd, 0xe2a8c1a6,
    0xe36ef6d0, 0xe529b8b1, 0xe53da092, 0xe63409f8, 0xe68401db, 0xe86166f4, 0xe9ec4c97, 0xea2148c4,
    0xeaca7f66, 0xed0c50f3, 0xee41f919, 0xef0b3075, 0xef7fe302, 0xef9c421e, 0xf0b0e524, 0xf0b63bca,
    0xf20bf1b8, 0xf20d678a, 0xf2e63c58, 0xf2e7780a, 0xf3a2f484, 0xf3ef77f5, 0xf3f1f9a7, 0xf598a7a8,
    0xf5a2f35f, 0xf753fb17, 0xf848724d, 0xf8803f6b, 0xf953a6b5, 0xfa4d512d, 0xfb3359ae, 0xfdc559e2,
    0xfeb02eb5, 0xffbf0050,
};

List even,odd;
void record(const Tensor& t,bool marked) {
    Colors<10> c;
    if ((marked ? oddKeys : evenKeys).contains(U32(c.build(t)))) {
        (marked ? odd : even).share(t);
        return;
    }
    // Outside the common filter the stronger bound is mandatory.
    std::mt19937 gen(3108);
    Word w;
    I32 budget=marked ? 25 : 26;
    if (!sampleWord(t,10,budget,1048576,gen,w)) check(exactWord(t,10,budget,w));
}
// A hit one column away proves both the even bound of 26 and
// the odd bound of 25 over the corresponding base point.
void inspect(const Bank& bank,U32 key,I32 r,std::mt19937& gen) {
    auto t=bank.h.lift(key);
    auto hit=[&](U32 c) { return !bank.missing.has(key^c); };
    Word w;
    bool shortEven=std::any_of(bank.h.col.begin(),bank.h.col.end(),hit)
        || sampleWord(t,10,26,16384,gen,w);
    if (!shortEven) {
        if (!sampleWord(t,10,28,4096,gen,w)) check(exactWord(t,10,28,w));
        record(t,false);
    }
    if ((key&1) || (r==4 && shortEven)) return;
    for (I32 x=0;x<512;x++) {
        if (hit(bank.h.col[x&255])) continue;
        auto u=t;
        u.toggle(x);
        if (r>4) {
            if (sampleWord(u,10,25,32,gen,w) || sampleWord(u,10,25,16384,gen,w)) continue;
            record(u,true);
        }
        if (!shortEven && !sampleWord(u,10,27,2048,gen,w)) check(exactWord(u,10,27,w));
    }
}

void layers(I32 id) {
    Base& p=*roots[id];
    I32 r=rankOf(p.t.m[0],9);
    Bank bank(p);
    bank.prepare();
    if (!weight(bank.missing)) return;
    if (r>4 && id!=deferred) Pair{bank}.run();
    std::mt19937 gen(3108);
    std::vector<Rows> directions;
    for (I32 i=2;i<1024;i+=2) directions.push_back(annihilator(i,10));
    permute(directions,gen);
    I32 lowCount=std::count_if(bank.h.shear.freeBits.begin(),bank.h.shear.freeBits.end(),
                          [](I32 i) { return i<9; });
    U32 lowMask=bit(lowCount)-1;
    std::array<bool,512> sameRank{};
    for (U32 key=0;key<=lowMask;key+=2) sameRank[key]=rankOf(bank.h.lift(key).m[0],10)==r;
    bank.missing.each([&](U32 key) {
        if ((key&1) || (sameRank[key&lowMask] && selected(bank.h.lift(key),r,p.key,directions)))
            inspect(bank,key,r,gen);
    });
}

// All four-point switches of a counterexample must pass the common filter.
template<I32 dimension>
void joint(const std::vector<Tensor>& list,I32 size,const std::set<U32>& profiles) {
    parallelFor(list.size(),[&](U64 idx) {
        const Tensor& t=list[idx];
        Bits live(bit(27));
        Colors<dimension+1> color;
        spaces(dimension,3,[&](const Word& a) {
            if (profiles.contains(U32(color.build(volume(t,a)))))
                live.setBit(spaceKey(a[0],a[1],a[2]));
        });
        placements(live,dimension,size,[&](const Word& w) {
            check(dimension==9); // Section 6 must leave no placement in dimension eight.
            Tensor target=t;
            for (I32 x:w) target.toggle(512+x);
            if (!small(target,size-1)) finishTen(target);
        });
    });
}

Word owned(I32 rank,Slice slice) {
    Word bases;
    for (I32 i=0;i<I32(roots.size());i++)
        if (rankOf(roots[i]->t.m[0],9)==rank) bases.push_back(i);
    Word jobs;
    for (U64 j=0;j<slice.size(bases.size());j++) jobs.push_back(bases[slice.at(j)]);
    return jobs;
}

void run(I32 rank,Slice slice) {
    setup(); // Includes every priority, even for bases in other parts.
    check(roots.size()==20509 && rankOf(roots[deferred]->t.m[0],9)>4);
    Word jobs=owned(rank,slice);
    parallelFor(jobs.size(),[&](U64 j) { layers(jobs[j]); });
    if (std::find(jobs.begin(),jobs.end(),deferred)!=jobs.end())
        joint<8>({roots[deferred]->t},5,{U32(roots[deferred]->key)});
    joint<9>(even.items,5,evenKeys);
    joint<9>(odd.items,6,oddKeys);
}
} // namespace Nine

// Alternating matrices on the horizontal readers (numbered from zero).
Rows standard(I32 r) {
    Rows q{};
    for (I32 i=0;i<r;i++) q[i]=bit(i^1);
    return q;
}
Rows sum(Rows x,const Rows& y) {
    for (I32 i=0;i<11;i++) x[i]^=y[i];
    return x;
}
struct Net {
    I32 n,r;
    Rows q,a,b;
};
// Simultaneous isometries of the horizontal forms fixing the tags.
// The cross functional matters only on the radical of q.
std::vector<Rows> isometries(const Net& model,std::mt19937* sample=nullptr) {
    auto [n,r,q,a,b]=model;
    I32 cross=n==7 ? bit(6) : 0;
    std::vector<Rows> out;
    Word candidates(bit(n)-1);
    std::iota(candidates.begin(),candidates.end(),1);
    if (sample) permute(candidates,*sample);
    Rows g{};
    auto visit=[&](auto&& self,I32 k,Rows span)->void {
        if (k==n) {
            check(rankOf(g,n)==n);
            for (auto& f:{q,a,b}) check(transform(f,g,n)==f);
            for (I32 i=0;i<n;i++) if (i>=r) check(!parity((g[i]^bit(i))&cross));
            out.push_back(g);
            return;
        }
        for (I32 x:candidates) {
            if (k>=r && parity((x^bit(k))&cross)) continue;
            Rows next=span;
            if (!insertRow(next,x)) continue;
            bool ok=true;
            for (auto f:{&q,&a,&b})
                if (readPoint(g,k,sumRows(*f,x))!=((*f)[k]&(bit(k)-1))) {
                    ok=false;
                    break;
                }
            if (!ok) continue;
            g[k]=x;
            self(self,k+1,next);
            if (out.size()>=(sample ? 1u : 8192u)) break;
        }
    };
    visit(visit,0,{});
    std::mt19937 gen(3108);
    permute(out,gen);
    return out;
}

namespace Nets {
Linear<U32> action(const Rows& g,const Quotient& space,I32 n) {
    return Linear<U32>(space.dim(),[&](U64 v) {
        return space.pack(pairs(transform(alternating(space.unpack(v),n),g,n),n));
    });
}
std::vector<Net> enumerate(I32 n,I32 r) {
    std::vector<Net> out;
    auto q=standard(r);
    I32 m=n*(n-1)/2;
    Quotient one(m);
    one.add(pairs(q,n)); one.close();
    std::mt19937 gen(3108);
    auto generate=[&](Rows a,const Quotient& space) {
        std::vector<Linear<U32>> maps;
        for (I32 i=0;i<10;i++) {
            auto g=isometries({n,r,q,a,{}},&gen);
            maps.push_back(action(g.at(0),space,n));
        }
        return maps;
    };
    auto good=[&](const Rows& a) {
        return rankOf(a,n)>=2*n-10 && rankOf(sum(a,q),n)>=2*n-10;
    };
    std::vector<U32> root(bit(one.dim()),~U32(0));
    orbits(one.dim(),generate({},one),[&](U32 start,const auto& orbit) {
        for (U32 x:orbit) root[x]=start;
        auto a=alternating(one.unpack(start),n);
        if (!good(a)) return;
        if (n==8) {
            I32 trace=0;
            for (I32 i=0;i<8;i+=2) trace^=(a[i]>>(i+1))&1;
            if (trace && rankOf(a,8)==rankOf(sum(q,a),8)) out.push_back({n,r,q,a,{}});
            return;
        }
        Quotient two(m);
        two.add(pairs(q,n)); two.add(pairs(a,n)); two.close();
        orbits(two.dim(),generate(a,two),[&](U32 z,const auto&) {
            U64 raw=two.unpack(z);
            U32 u=one.pack(raw);
            // Earlier first forms have already been visited.
            if (root[u]<start) return;
            if (root[u^start]<start) return;
            Rows b=alternating(raw,n);
            if (good(b) && good(sum(a,b))) out.push_back({n,r,q,a,b});
        });
    });
    return out;
}
} // namespace Nets

// Enumerate binary strings on which every prescribed vector of
// affine forms has nonzero value.
namespace Filter {
constexpr U64 one=U64(1)<<63;
struct Clause {
    std::array<U64,6> row{};
    I32 n=0,start=0;
    I32 at(U64 x) const {
        I32 a=0;
        for (I32 j=0;j<n;j++) a|=(std::popcount(row[j]&x)&1)<<j;
        return a;
    }
};
constexpr I32 N=9, M=bit(N);
struct alignas(64) Block {
    U64 w[M/64]{};
    void remove(const Block& bad) {
        for (I32 i=0;i<M/64;i++) w[i]&=~bad.w[i];
    }
    bool any() const {
        U64 a=0;
        for (auto v:w) a|=v;
        return a!=0;
    }
    template<class F> void each(F visit) const {
        for (I32 i=0;i<M/64;i++) for (U64 v=w[i];v;v&=v-1)
            visit(64*i+std::countr_zero(v));
    }
};
struct Sieve {
    I32 width;
    std::vector<Clause> list;
    // Reduce a single vector of affine equations. If its span contains
    // one, it is nonzero everywhere and needs no clause.
    bool impose(const Word& ker,auto eq) {
        Clause c;
        for (I32 k:ker) {
            U64 x=eq(k);
            for (I32 j=0;j<c.n;j++) if (x&(c.row[j]&-c.row[j])) x^=c.row[j];
            if (x==one) return true;
            if (x) { check(c.n<6); c.row[c.n++]=x; }
        }
        if (!c.n) return false;
        list.push_back(c);
        return true;
    }
    // Make frequent linear combinations of clause rows into early
    // coordinates. Apply the same operations to the original coordinates.
    void reorder(I32 mid,U64* back) {
        U64 direct[64]{};
        for (I32 j=0;j<width;j++) direct[j]=unit(j);
        for (I32 i=0;i<mid;i++) {
            std::unordered_map<U64,I32> hits;
            hits.reserve(8*list.size());
            U64 choice=unit(i);
            I32 best=0;
            for (auto& c:list) for (I32 j=1;j<bit(c.n);j++) {
                U64 x=0;
                for (I32 k=j;k;k&=k-1) x^=c.row[low(k)];
                x&=-unit(i)&~one;
                if (x && ++hits[x]>best) { best=hits[x]; choice=x; }
            }
            U64 a=choice&-choice,b=unit(i);
            auto change=[&](U64& x) {
                if (x&a) x^=choice^a;
                if (bool(x&a)!=bool(x&b)) x^=a^b;
            };
            for (auto& c:list) for (I32 j=0;j<c.n;j++) change(c.row[j]);
            for (I32 j=0;j<width;j++) change(direct[j]);
        }
        for (I32 j=0;j<width;j++)
            for (U64 x=direct[j];x;x&=x-1) back[std::countr_zero(x)]|=unit(j);
    }
    template<class F> void visit(F emit,Slice slice) {
        I32 front=width-2*N,mid=front+N;
        check(front>=0);
        U64 back[64]{};
        reorder(mid,back);
        std::vector<Clause> early,middle,last;
        std::vector<Block> masks(1); // Index zero removes nothing in a padded batch.
        for (auto c:list) {
            U64 all=0;
            for (I32 j=0;j<c.n;j++) all|=c.row[j];
            I32 len=std::bit_width(all&~one);
            if (len<=front) { early.push_back(c); continue; }
            // Align each table so its row index can be updated by XOR.
            c.start=(I32(masks.size())+bit(c.n)-1)&-bit(c.n);
            masks.resize(c.start+bit(c.n));
            for (U64 i=0;i<M;i++) {
                I32 z=c.at(i<<(len<=mid ? front : mid));
                masks[c.start+z].w[i/64]|=unit(i%64);
            }
            (len<=mid ? middle : last).push_back(c);
        }
        // Contributions of the middle block to the last clauses.
        I32 n=(I32(last.size())+7)&-8;
        std::vector<U8> code(M*n);
        std::vector<I32> fixed(n);
        for (U64 i=0;i<M;i++) for (I32 j=0;j<I32(last.size());j++)
            code[i*n+j]=last[j].at(i<<front);
        Block full;
        for (auto& x:full.w) x=~U64(0);
        for (U64 i=0;i<slice.size(unit(front));i++) {
            U64 a=slice.at(i);
            if (std::any_of(early.begin(),early.end(),[&](auto& c) { return !c.at(a|one); })) continue;
            Block left=full;
            for (auto& c:middle) left.remove(masks[c.start+c.at(a|one)]);
            for (I32 j=0;j<I32(last.size());j++) fixed[j]=last[j].start+last[j].at(a|one);
            left.each([&](U64 b) {
                Block right=full;
                for (I32 j=0;j<n;j+=8) {
                    for (I32 k=j;k<j+8;k++) right.remove(masks[fixed[k]^code[b*n+k]]);
                    if (!right.any()) return;
                }
                right.each([&](U64 c) {
                    U64 h=0;
                    for (U64 x=a|(b<<front)|(c<<mid);x;x&=x-1) h^=back[std::countr_zero(x)];
                    emit(h);
                });
            });
        }
    }
};
} // namespace Filter

namespace High {
struct Cube {
    I32 n;
    Tensor base;
    std::vector<std::array<I32,3>> triples;
    Quotient q;
    Cube(I32 size,Tensor t,I32 tags):n(size),base(t),q(n*(n-1)*(n-2)/6) {
        for (I32 i=1;i<=n;i++) for (I32 j=i+1;j<=n;j++)
            for (I32 k=j+1;k<=n;k++) triples.push_back({i,j,k});
        for (I32 i=1;i<=n;i++) for (I32 j=0;j<=tags;j++) {
            Rows a=identityRows(11);
            a[i]^=bit(j ? n+j : 0);
            q.add(read(base.restrictTo(a,11))^read(base));
        }
        q.close();
    }
    U64 read(const Tensor& t) const {
        U64 value=0;
        for (I32 p=I32(triples.size())-1;p>=0;p--) {
            auto [i,j,k]=triples[p];
            value=2*value+((t.m[i][j]>>k)&1);
        }
        return value;
    }
    Tensor write(U64 key) const {
        Tensor t=base;
        for (U64 x=q.unpack(key);x;x&=x-1) {
            auto [i,j,k]=triples[std::countr_zero(x)];
            t.flip(i,j,k);
        }
        return t;
    }
};
Tensor netTensor(const Net& model) {
    auto [n,r,q,a,b]=model;
    Tensor t;
    for (I32 i=0;i<n;i++) for (I32 j=i+1;j<n;j++) {
        if (q[i]&bit(j)) t.flip(i+1,j+1);
        if (a[i]&bit(j)) t.flip(i+1,j+1,n+1);
        if (b[i]&bit(j)) t.flip(i+1,j+1,n+2);
    }
    // The omitted reader pairs with H_7 or with the single tag.
    t.flip(10,n==7 ? 7 : 9);
    return t;
}
// Keep a minimum of the sum of ranks on the retained hyperplane.
// Directions are point numbers. Reader masks include the constant bit.
bool preferred(const Tensor& t) {
    I32 r=rankOf(t.m[0],11);
    Word radical;
    std::bitset<1024> image,axes;
    I32 score[1024]{};
    for (I32 x=1;x<1024;x++) {
        Rows g=t.cut(2*x);
        I32 a=rankOf(g,11),b=rankOf(t.cut(2*x+1),11);
        check(std::min(a,b)>=(g[0]?8:6));
        score[x]=a+b;
        if (r<10) {
            if (g[0]) image.set(g[0]>>1);
            else if (r>2) radical.push_back(2*x);
            continue;
        }
        if (a!=b) continue;
        // The coefficient of t^4 in the Pfaffian for the paired covariance.
        I32 trace=0,u=g[0];
        for (I32 i=1;i<=9;i+=2)
            trace^=(g[i]>>(i+1))^((u>>i)&(u>>(i+1)));
        if (!(trace&1)) axes.set(u>>1);
    }
    if (!r) axes.set(); // Every projection is pure.
    else if (r<10) {
        for (I32 a:radical) for (I32 b:radical) if (a<b)
            axes.set(t.pairAt(a,b)>>1);
        // A zero two-tag contraction allows every nonzero image direction.
        if (r==2 || axes[0]) axes=image;
        else axes&=image;
    }
    check(axes[512]);
    walsh(score,1024);
    for (I32 p=1;p<1024;p++) if (axes[p] && score[p]<score[512]) return false;
    return true;
}

// Fix all the retained moments and express the border at v in
// free coordinates. All 36 pairs are available in every chart.
struct Border {
    const Tensor& t;
    Quotient q;
    Filter::Sieve sieve;
    U64 var[10][10]{};
    Border(Tensor&&,I32)=delete;
    // The projected covariance has its nonsingular block first.
    explicit Border(const Tensor& a,I32 rank):t(a),q(36) {
        q.add(pairs(t.m[0],10,1));
        for (I32 i=rank+1;i<=9;i++) q.add(pairs(t.m[i],10,1));
        q.close();
        sieve.width=q.dim();
        I32 pos=0;
        for (I32 i=1;i<10;i++) for (I32 j=i+1;j<10;j++,pos++)
            for (I32 k=0;k<q.dim();k++) if (q.freeBits[k]==pos)
                var[i][j]=var[j][i]=unit(k);
    }
    U64 eval(I32 x,I32 y) const {
        U64 z=parity(sumRows(t.m[10],x)&y)?Filter::one:0;
        for (;x;x&=x-1) for (I32 b=y;b;b&=b-1) z^=var[low(x)][low(b)];
        return z;
    }
    // At deficiency two the border has to be nonzero on the kernel.
    bool build() {
        for (I32 y=2;y<1024;y++) {
            Rows g=t.cut(y);
            I32 need=g[0] ? 8 : 6;
            for (I32 i=0;i<10;i++) g[i]&=1023;
            I32 rank=rankOf(g,10);
            if (rank<need-2) return false;
            if (rank<need && !sieve.impose(kernel(g,10),[&](I32 k) { return eval(y,k); }))
                return false;
        }
        return true;
    }
    Tensor lift(U64 key) const { return restore(t,10,q.unpack(key)); }
};

// Two halves of a ten-row matrix. Each row has twelve bits, ten used.
struct Packed {
    U64 a=0,b=0;
    explicit Packed(const Rows& g={}) {
        for(I32 i=4;i>=0;i--) {
            a=(a<<12)|(g[i]&1023);
            b=(b<<12)|(g[i+5]&1023);
        }
    }
    Packed& operator^=(const Packed& y) { a^=y.a; b^=y.b; return *this; }
    Packed operator^(const Packed& y) const {Packed z=*this; return z^=y;}
    bool enough(I32 threshold) const {
        constexpr U64 units=0x1001001001001;
        U64 x=a,y=b;
        for(I32 i=0;i<threshold-2;i++) {
            U64 z=x?x:y;
            if(!z) return false;
            I32 pos=std::countr_zero(z),col=pos%12;
            U64 row=(z>>(pos-col))&1023;
            x^=((x>>col)&units)*row;
            y^=((y>>col)&units)*row;
        }
        // Every contraction has even rank.
        return (x|y)!=0;
    }
};
struct Vertical {
    std::array<Packed,1024> cuts;
    I32 need[1024];
    Linear<Packed> increment;
    explicit Vertical(const Border& b):increment(b.q.dim(),[&](U64 key) {
        return Packed(alternating(b.q.unpack(key),10,1));
    }) {
        for(I32 y=0;y<1024;y++) {
            Rows g=b.t.cut(y|1024);
            cuts[y]=Packed(g);
            need[y]=g[0]?8:6;
        }
    }
    bool passes(U64 key) const {
        auto z=increment(key);
        for(I32 y=0;y<1024;y++) if(!(cuts[y]^z).enough(need[y])) return false;
        return true;
    }
};

void heights(Border& b,Slice slice={0,1,1}) {
    Vertical v(b);
    b.sieve.visit([&](U64 key) {
        if (!v.passes(key)) return;
        Tensor t=b.lift(key);
        if (preferred(t)) neighbors(t);
    },slice);
}

// Project off reader v. The two kinds of projection have one or
// two tags and eight or seven horizontal readers respectively.
struct Projection {
    I32 rank;
    Cube cube;
    std::vector<Linear<U64>> maps;
    explicit Projection(const Net& model):rank(model.r),
        cube(model.n,netTensor(model),9-model.n) {
        I32 n=model.n;
        for (auto& g:isometries(model)) {
            Rows a=identityRows(11);
            for (I32 i=0;i<n;i++) a[i+1]=2*g[i];
            maps.emplace_back(cube.q.dim(),[&](U64 key) {
                return cube.q.pack(cube.read(cube.write(key).restrictTo(a,10)));
            });
        }
    }

    void visit(U64 x) const {
        for (auto& g:maps) if (g(x)<x) return;
        Tensor t=cube.write(x);
        Border b(t,rank);
        if (b.build()) heights(b);
    }
};

// For pure projections distribute the sieve prefix, including for
// the zero column where there are relatively few projections.
template<class F> void pureJobs(I32 rank,Slice slice,F job) {
    U64 tiles=rank==0 ? 16 : 1;
    U64 forms=Pure::nine.size();
    check(slice.width==1);
    parallelFor(forms*(rank==0 ? 1 : 511)*tiles,[&](U64 i) {
        I32 column=(i/forms)/tiles+(rank==0 ? 0 : 1);
        Slice tile{slice.at((i/forms)%tiles),1,slice.period*tiles};
        job(i%forms,column,tile);
    });
}

void pure(I32 rank,Slice slice) {
    Pure::generate();
    pureJobs(rank,slice,[&](U64 i,I32 column,Slice tile) {
        Tensor t=Pure::nine[i];
        for (I32 p=column;p;p&=p-1) t.flip(10,low(p)+1);
        Border b(t,0);
        if (b.build()) heights(b,tile);
    });
}

void mixed(I32 rank,Slice slice) {
    auto nets=Nets::enumerate(7,rank-2);
    parallelFor(nets.size(),[&](U64 i) {
        Projection chart(nets[i]);
        U64 n=slice.size(unit(chart.cube.q.dim()));
        for (U64 j=0;j<n;j++) chart.visit(slice.at(j));
    });
}

void pencil(I32 rank,Slice slice) {
    auto nets=Nets::enumerate(8,8);
    check(nets.size()==2);
    check(rankOf(nets[0].a,8)==6 && rankOf(nets[1].a,8)==8);
    Projection chart(nets[rank==6 ? 0 : 1]);
    check(chart.cube.q.dim()==40);
    parallelFor(slice.size(unit(40)),[&](U64 j) { chart.visit(slice.at(j)); },32768);
}
} // namespace High

void catalogueCheck() {
    std::array<I32,5> counts{};
    parallelFor(Eight::catalogue.size(),[&](U64 i) {
        auto p=Eight::catalogue[i];
        check(moments(p->word)==p->t);
    },256);
    for (auto p:Eight::catalogue) {
        const I32 first=p->t.m[0][0];
        if (!first) {
            I32 rank=rankOf(p->t.m[0],9);
            ++counts[rank/2];
            if (rank>=4) check(p->word.size()<=24);
        }
    }
    check(counts==std::array<I32,5>{32,207,1596,11780,7133});
    lower();
}

void verify(U32 part) {
    const Group& g=groupFor(part);
    Slice slice=g.slice(part);
    // Every task needs the eight-variable decoder for word certificates.
    Eight::generate();
    check(Eight::catalogue.size()==7611801);
    switch (g.task) {
    case Task::catalogue: catalogueCheck(); break;
    case Task::planes:
        Pure::generate();
        parallelFor(Pure::nine.size(),[&](U64 i) { Pure::planes(Pure::nine[i]); });
        break;
    case Task::sections: Nine::run(g.rank,slice); break;
    case Task::pure: High::pure(g.rank,slice); break;
    case Task::mixed: High::mixed(g.rank,slice); break;
    case Task::pencil: High::pencil(g.rank,slice); break;
    }
}

U32 number(std::string_view input) {
    U32 value;
    auto end=input.data()+input.size();
    auto result=std::from_chars(input.data(),end,value);
    check(result.ec==std::errc{} && result.ptr==end);
    return value;
}

int main(int argc,char** argv) {
    std::set_terminate(fail);
    check(argc==3);
    U32 part=number(argv[1]);
    workerCount=number(argv[2]);
    check(workerCount>0);
    verify(part);
    std::puts("OK");
    return 0;
}
