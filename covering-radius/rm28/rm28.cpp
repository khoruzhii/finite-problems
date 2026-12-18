// Finite checks for the proof that the covering radius of RM(2,8) is 88.
// C++20 program by Kirill Khoruzhii, Dec 18 2026, v1.
//
// Build: g++ -std=c++20 -O3 -march=native -pthread rm28.cpp -o rm28
// Usage: ./rm28 PART THREADS
// Run all parts from 0 to 999. See rm28.md for the proof.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <numeric>
#include <random>
#include <span>
#include <stdexcept>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

static_assert(sizeof(std::size_t)>=8 && sizeof(int)>=4);
using I8 = std::int8_t;
using I16 = std::int16_t;
using I32 = std::int32_t;
using I64 = std::int64_t;
using U8 = std::uint8_t;
using U16 = std::uint16_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using List = std::vector<U32>;

void check(bool b) {
    if (!b) throw std::runtime_error("verification failed");
}

U32 workers;
template<class F> void parallel(std::size_t n, F work, U32 limit=~0u) {
    std::atomic<std::size_t> next{0};
    std::exception_ptr failure;
    std::mutex guard;
    {
        std::vector<std::jthread> threads;
        for (std::size_t t=0; t<std::min<std::size_t>(n,std::min(workers,limit)); ++t)
            threads.emplace_back([&]{
                try {
                    for (;;) {
                        std::size_t i=next++;
                        if (i>=n) break;
                        work(i);
                    }
                } catch (...) {
                    std::lock_guard hold(guard);
                    failure=std::current_exception();
                    next=n;
                }
            });
    }
    if (failure) std::rethrow_exception(failure);
}

template<class T> void distinct(std::vector<T>& a) {
    std::sort(a.begin(),a.end());
    a.erase(std::unique(a.begin(),a.end()),a.end());
}
constexpr U32 bit(int i) { return U32(1)<<i; }
constexpr U64 unit(int i) { return U64(1)<<i; }
int dot(U32 a,U32 b) { return std::popcount(a&b)&1; }
template<class T> T take(T& x) {
    T i=std::countr_zero(x);
    x&=x-1;
    return i;
}
U64 mix(U64 x) {
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}

template<int N=9> struct Basis {
    U32 row[N]{};
    int dim=0;
    bool add(U32 x) {
        while (x) {
            U32 &a=row[std::countr_zero(x)];
            if (!a) { a=x; ++dim; return true; }
            x^=a;
        }
        return false;
    }
};

// Truth tables. Bit x is the value at the binary expansion of x.
struct Word {
    U64 a=0,b=0;
    auto operator<=>(const Word&) const = default;
    Word operator~() const { return {~a,~b}; }
    Word operator^(Word x) const { return {a^x.a,b^x.b}; }
    Word operator&(Word x) const { return {a&x.a,b&x.b}; }
    Word operator|(Word x) const { return {a|x.a,b|x.b}; }
    Word& operator^=(Word x) { return *this=*this^x; }
    Word& operator|=(Word x) { return *this=*this|x; }
    Word& operator&=(Word x) { return *this=*this&x; }
    explicit operator bool() const { return a|b; }
    int weight() const { return std::popcount(a)+std::popcount(b); }
    U32 at(U32 i) const { return ((i<64?a:b)>>(i%64))&1; }
    U32 pop() { return a ? take(a) : 64+take(b); }
};
constexpr Word point(U32 i) {
    return i<64 ? Word{unit(i),0} : Word{0,unit(i-64)};
}
using Words=std::vector<Word>;
constexpr auto mono=[]{
    std::array<Word,128> m{};
    for (U32 i=0;i<128;++i)
        for (U32 x=0;x<128;++x)
            if ((x&i)==i) m[i]=Word{m[i].a|point(x).a,m[i].b|point(x).b};
    return m;
}();
U64 mobius(U64 x) {
    for (int i=1;i<64;i*=2) x^=(x<<i)&mono[i].a;
    return x;
}
Word mobius(Word w) { return {mobius(w.a),mobius(w.a^w.b)}; }
Word degree(int d) {
    Word m;
    for (int i=0;i<128;++i) if (std::popcount(U32(i))==d) m|=point(i);
    return m;
}
const Word low2=degree(0)|degree(1)|degree(2);
Word strip2(Word w) { return mobius(mobius(w)&~low2); }

template<class T> void walsh(T* p,int n) {
    for (int s=1;s<n;s*=2) for (int i=0;i<n;i+=2*s) for (int j=i;j<i+s;++j) {
        T a=p[j],b=p[j+s];
        p[j]=a+b; p[j+s]=a-b;
    }
}
U64 linear6[64], quad6[32768];
constexpr int Q=1<<21;
void init_labels() {
    for (int i=1;i<64;++i) linear6[i]=linear6[i&(i-1)]^mono[i&-i].a;
    U32 k=1;
    for (int j=2;j<64;j*=2) for (int i=1;i<j;i*=2) {
        for (U32 p=0;p<k;++p) quad6[k+p]=quad6[p]^mono[i+j].a;
        k*=2;
    }
}
Word quadratic(U32 q) { U64 a=quad6[q%32768]; return {a,a^linear6[q>>15]}; }
U32 label(Word w) {
    U32 q=0;
    for (int j=64;j>1;j/=2) for (int i=j/2;i;i/=2)
        q=2*q+(w.at(0)^w.at(i)^w.at(j)^w.at(i+j));
    return q;
}
int cost7(Word w) {
    int a[128];
    for (int i=0;i<128;++i) a[i]=1-2*int(w.at(i));
    walsh(a,128);
    int h=0;
    for (int x:a) h=std::max(h,std::abs(x));
    return 64-h/2;
}
void lower() {
    Word w=mono[7]^mono[73]^mono[82]^mono[56];
    Word v=w^mono[33]^mono[65]^mono[10]^mono[20];
    std::array<std::array<U32,129>,64> counts{};
    parallel(64,[&](U32 i){
        for (U32 q=i;q<Q;q+=64) {
            auto a=quadratic(q);
            ++counts[i][cost7(w^a)+cost7(v^a)];
        }
    });
    std::array<U32,129> want{};
    want[88]=13824; want[92]=373760; want[96]=1164288; want[100]=471040; want[104]=74240;
    for (auto& row:counts) for (int i=0;i<=128;++i) want[i]-=row[i];
    for (auto n:want) check(n==0);
}

// 3. Trilinear forms and their isometries

// A trilinear form is stored as the contractions by pairs of basis vectors.
// In affine covector spaces the constant covector is 1.
using Map = std::array<U32,9>;
Map identity_map(int n) {
    Map a{};
    for (int i=0;i<n;++i) a[i]=bit(i);
    return a;
}
U32 apply_map(const Map& f,U32 x) {
    U32 s=0;
    while (x) s^=f[take(x)];
    return s;
}
Map compose(Map f,Map g) {
    for (auto& x:g) x=apply_map(f,x);
    return g;
}
Map inverse(Map g,int n) {
    Map inv=identity_map(n);
    for (int i=0;i<n;++i) {
        int j=i;
        while (j<n && !(g[j]&bit(i))) ++j;
        check(j<n);
        std::swap(g[j],g[i]); std::swap(inv[i],inv[j]);
        for (j=0;j<n;++j) if (j!=i && (g[j]&bit(i))) {
            g[j]^=g[i]; inv[j]^=inv[i];
        }
    }
    return inv;
}

struct Tensor {
    int n;
    bool affine;
    Map m[9]{};

    void set(int i,int j,int k) {
        m[i][j]|=bit(k); m[i][k]|=bit(j);
        m[j][i]|=bit(k); m[j][k]|=bit(i);
        m[k][i]|=bit(j); m[k][j]|=bit(i);
    }
    Map contract(U32 u) const {
        Map a{};
        while (u) {
            U32 i=take(u);
            for (int j=0;j<n;++j) a[j]^=m[i][j];
        }
        return a;
    }
    U32 pair_at(U32 u,U32 v) const { return apply_map(contract(u),v); }
    int value(U32 u,U32 v,U32 w) const { return dot(pair_at(u,v),w); }
    void toggle(U32 p) {
        for (U32 x=p;x;) {
            U32 i=take(x);
            for (U32 y=p;y;) m[i][take(y)]^=p;
        }
    }
};

struct Colored {
    Tensor t;
    std::array<U64,512> c{},key{};
    explicit Colored(Tensor s): t(s) {
        int n=t.n;
        U32 size=bit(n);
        for (U32 u=0;u<size;++u) {
            Map r=t.contract(u);
            Basis b;
            for (int i=0;i<n;++i) b.add(r[i]);
            c[u]=1+b.dim+16*(apply_map(r,u)!=0)+32*t.value(u,u,u);
            if (t.affine && u==1) c[u]+=64;
        }
        // Refine by the colors in the radical of each contraction.
        for (int round=0;round<2;++round) {
            for (U32 u=0;u<size;++u) {
                Map r=t.contract(u);
                U64 h=0;
                U32 w=0;
                for (U32 j=1;j<size;++j) {
                    int i=std::countr_zero(j);
                    w^=r[i];
                    if (!w) h+=mix(c[j^(j>>1)]);
                }
                key[u]=mix(c[u])+h;
            }
            c=key;
        }
        std::sort(key.begin(),key.begin()+size);
    }
};

// Exact relative isometry, with optional prescribed images along a flag.
struct Match {
    const Colored &a,&b;
    int n;
    std::array<U32,512> x{},y{};
    std::array<bool,512> used{};
    Map answer{};
    bool fit(int d,U32 u,U32 v) const {
        for (U32 i=0;i<bit(d);++i)
            if (a.c[u^x[i]]!=b.c[v^y[i]]) return false;
        return true;
    }
    bool relations(int d) const {
        // The corresponding lists of contractions must have the same relations.
        Map src{},dst{};
        Basis dual;
        for (int i=0;i<=d;++i) for (int j=0;j<=i;++j) {
            U32 u=a.t.pair_at(x[bit(i)],x[bit(j)]);
            U32 v=b.t.pair_at(y[bit(i)],y[bit(j)]);
            for (int k=0;k<=d;++k)
                if (dot(u,x[bit(k)])!=dot(v,y[bit(k)])) return false;
            while (u && src[std::countr_zero(u)]) {
                int k=std::countr_zero(u);
                u^=src[k]; v^=dst[k];
            }
            if (!u) {
                if (v) return false;
            } else {
                if (!dual.add(v)) return false;
                int k=std::countr_zero(u);
                src[k]=u; dst[k]=v;
            }
        }
        return true;
    }
    Match(const Colored& A,const Colored& B): a(A),b(B),n(A.t.n) {
        used[0]=true;
        for (int d=0;d<n;++d) {
            U32 best=513,pick=0;
            for (U32 u=1;u<bit(n);++u) if (!used[u]) {
                U32 count=0;
                for (U32 v=1;v<bit(n) && count<best;++v)
                    if (!used[v] && fit(d,u,v)) ++count;
                if (count<best) { best=count; pick=u; }
                if (best<=1 || (d==0 && a.t.affine)) break;
            }
            for (U32 i=0;i<bit(d);++i) {
                x[bit(d)+i]=pick^x[i];
                used[x[bit(d)+i]]=true;
            }
        }
        used.fill(false);
        used[0]=true;
    }
    bool find(int d=0,int fix=-1,U32 image=0) {
        if (d==n) {
            for (U32 i=1;i<bit(n);++i)
                if (std::has_single_bit(x[i])) answer[std::countr_zero(x[i])]=y[i];
            return true;
        }
        U32 k=bit(d),u=x[k];
        for (U32 v=1;v<bit(n);++v) {
            if (d==0 && a.t.affine && v!=1) continue;
            if ((d<fix && v!=u) || (d==fix && v!=image)) continue;
            if (used[v] || !fit(d,u,v)) continue;
            for (U32 i=0;i<k;++i) y[k+i]=v^y[i];
            if (!relations(d)) continue;
            for (U32 i=k;i<2*k;++i) used[y[i]]=true;
            bool ok=find(d+1,fix,image);
            for (U32 i=k;i<2*k;++i) used[y[i]]=false;
            if (ok) return true;
        }
        return false;
    }
};
using Group = std::vector<Map>;
struct Flag {
    std::vector<Group> levels;
    explicit Flag(const Colored& c) {
        Match m(c,c);
        for (int d=c.t.affine;d<m.n;++d) {
            Group g;
            for (U32 v=1;v<bit(m.n);++v)
                if (c.c[m.x[bit(d)]]==c.c[v] && m.find(0,d,v)) g.push_back(m.answer);
            check(!g.empty());
            if (g.size()>1) levels.push_back(std::move(g));
        }
    }
    Group generators() const {
        Group g;
        for (auto& level:levels) for (auto& a:level) g.push_back(a);
        return g;
    }
    Map sample(std::mt19937& rng,int n) const {
        Map g=identity_map(n);
        for (auto& level:levels) g=compose(g,level[rng()%level.size()]);
        return g;
    }
};

// Quotient of a binary vector space by a list of relations. The pivot
// coefficients record an actual lift of each reduction.
struct Quotient {
    int n,k=0;
    U64 row[64]{},lift[64]{};
    int freeBit[64]{};
    Quotient(int dim,const std::vector<U64>& relations):n(dim) {
        int i=0;
        for (U64 x:relations) {
            U64 m=unit(i++);
            while (x) {
                int j=std::countr_zero(x);
                if (!row[j]) { row[j]=x; lift[j]=m; break; }
                x^=row[j]; m^=lift[j];
            }
        }
        for (int j=0;j<n;++j) if (!row[j]) freeBit[k++]=j;
        check(k<32);
    }
    U32 reduce(U64 x,U64* history=nullptr) const {
        U64 m=0;
        for (int j=0;j<n;++j) if (x&unit(j)) { x^=row[j]; m^=lift[j]; }
        if (history) *history=m;
        U32 s=0;
        for (int j=0;j<k;++j) if (x&unit(freeBit[j])) s|=bit(j);
        return s;
    }
    U64 expand(U32 x) const {
        U64 r=0;
        while (x) r|=unit(freeBit[take(x)]);
        return r;
    }
};

// Four small lookups implement an affine permutation.
struct Action {
    U32 tab[4][256]{};
    template<class F> Action(int k,F f) {
        U32 z=f(0);
        for (int j=0;j<k;++j) {
            U32 h=bit(j%8),r=f(bit(j))^z;
            for (U32 i=0;i<h;++i) tab[j/8][h+i]=tab[j/8][i]^r;
        }
        for (auto& x:tab[0]) x^=z;
    }
    U32 operator()(U32 i) const {
        return tab[0][i%256]^tab[1][i>>8&255]^tab[2][i>>16&255]^tab[3][i>>24];
    }
};

struct Catalogue {
    std::vector<Tensor> forms;
    std::map<std::array<U64,512>,List> index;
    std::vector<std::unique_ptr<Colored>> colors;
    void insert(Tensor t) {
        auto z=std::make_unique<Colored>(t);
        auto& bucket=index[z->key];
        for (U32 i:bucket) if (Match(*colors[i],*z).find()) return;
        bucket.push_back(forms.size());
        forms.push_back(t);
        colors.push_back(std::move(z));
    }
};

// Extension by one covector. For centered forms prescribe zero
// parity and zero first moments. With unrestricted moments allow also
// the diagonal bit giving the first moment of the new covector. Translating
// the extra covector by any old covector adds a contraction of the old tensor.
Tensor extend(Tensor t,U32 e) {
    int n=t.n++;
    for (int j=1;j<n;++j) for (int i=0;i<j;++i) {
        if (e&1) {
            t.set(i,j,n);
            if (t.affine && !i) { t.set(j,j,n); t.set(j,n,n); }
        }
        e>>=1;
    }
    if (e) {
        t.set(0,0,n); t.set(0,n,n); t.set(n,n,n);
    }
    return t;
}
template<class F> U32 above_diagonal(int n,F f,bool full=false) {
    U32 e=0;
    for (int j=1;j<n;++j) for (int i=0;i<j;++i)
        if (f(i,j)) e|=bit(j*(j-1)/2+i);
    if (full && f(0,0)) e|=bit(n*(n-1)/2);
    return e;
}

template<class F> void extensions(const Colored& c,F emit,bool full=false) {
    Tensor t=c.t;
    int n=t.n;
    std::vector<U64> shifts;
    for (int k=0;k<n;++k)
        shifts.push_back(above_diagonal(n,[&](int i,int j){return t.m[i][j]&bit(k);},full));
    Quotient q(n*(n-1)/2+full,shifts);
    std::vector<Action> gen;
    Flag flag(c);
    Group maps=flag.generators();
    if (maps.size()>12) {
        std::mt19937 rng(3108);
        maps.clear();
        for (int i=0;i<6;++i) maps.push_back(flag.sample(rng,n));
    }
    for (auto g:maps) gen.emplace_back(q.k,[&](U32 e) {
        auto r=extend(t,q.expand(e)).m[n];
        return q.reduce(above_diagonal(n,[&](int i,int j){
            return dot(apply_map(r,g[i]),g[j]);
        },full));
    });
    std::vector<bool> seen(bit(q.k));
    List orbit;
    for (U32 i=0;i<seen.size();++i) if (!seen[i]) {
        emit(extend(t,q.expand(i)));
        orbit.clear(); orbit.push_back(i); seen[i]=true;
        for (std::size_t j=0;j<orbit.size();++j) for (auto& g:gen) {
            U32 z=g(orbit[j]);
            if (!seen[z]) { seen[z]=true; orbit.push_back(z); }
        }
    }
}
Catalogue trilinears(bool affine,int n,bool full=false) {
    Catalogue a;
    a.insert(Tensor{int(affine),affine});
    if (full) { Tensor t{1,true}; t.toggle(1); a.insert(t); }
    while (a.forms[0].n<n) {
        Catalogue b;
        for (auto& c:a.colors)
            extensions(*c,[&](Tensor t){b.insert(t);},full);
        a=std::move(b);
    }
    return a;
}

// 3. Centered moments

// Among the possible last-coordinate directions of a tensor keep those
// maximizing a Walsh coefficient of its contraction-rank histogram.
bool preferred(const Tensor& t) {
    I64 a[512];
    for (U32 u=0;u<512;++u) {
        Basis b;
        for (auto r:t.contract(u)) b.add(r);
        a[u]=mix(b.dim)&0xffffffff;
    }
    walsh(a,512);
    for (int i=2;i<256;i+=2) if (a[i]>a[256]) return false;
    return true;
}
Catalogue centered() {
    auto parent=trilinears(true,8);
    Catalogue all;
    std::mutex guard;
    parallel(parent.colors.size(),[&](std::size_t i){
        extensions(*parent.colors[i],[&](Tensor t){
            if (preferred(t)) {
                std::lock_guard hold(guard);
                all.insert(t);
            }
        });
    });
    check(all.forms.size()==20748);
    return all;
}

// 4. Marked cases and incidence inequalities

// Number of shared sections allowed at deletion.
constexpr int evenLimit=9,oddLimit=9;
bool selected(U32 v,U32 o) {
    return o>=3 && (v+1==o || v==o+1);
}
int upper_edges(int size,int limit) {
    int k=std::min(size,limit);
    return k*size-k*(k+1)/2;
}
int binary_rank(const Map& m) {
    Basis b;
    for (U32 v:m) b.add(v);
    return b.dim;
}

// A partition into exceptional even and exceptional odd cuts would
// force too many orthogonal even pairs and nonorthogonal odd pairs.
void incidence(const Map& M,const int* normal,int n) {
    int a[256]{},d[256],e=0;
    for (int i=0;i<n;++i) a[normal[i]]=1;
    walsh(a,256);
    for (int i=0;i<n;++i) {
        d[i]=(n-a[apply_map(M,2*normal[i])>>1])/2;
        e+=d[i];
    }
    std::sort(d,d+n,std::greater<int>());
    e/=2;
    for (int v=0;v<=n;++v) {
        check(e>upper_edges(v,evenLimit)+upper_edges(n-v,2*oddLimit));
        if (v<n) e+=v-d[v];
    }
}
void exceptional(Tensor t,U32 mark) {
    U32 a=0,b=0;
    for (U32 x:t.m[0]) if (x) {
        if (!a) a=x;
        else if (x!=a) b=x;
    }
    check(a && b);
    for (U32 x:{mark,mark^a,mark^b,mark^a^b}) t.toggle(x);
    for (auto& m:t.m) for (U32 x:m) check(!x);
}
void zero_moment(const Tensor& t) {
    bool four[256]{};
    for (U32 a=1;a<256;++a) {
        int r=binary_rank(t.contract(2*a));
        if (!r) return;
        four[a]=r==4;
    }
    for (U32 a=1;a<256;++a) for (U32 b=1;b<a;++b)
        if (four[a] && four[b] && four[a^b]) return;
    check(false);
}
void marked_classes() {
    auto c=centered();
    std::atomic<U32> cases{0},others{0};
    parallel(c.forms.size(),[&](std::size_t i){
        const Tensor& t=c.forms[i];
        const Map& M=t.m[0];
        if (!binary_rank(M)) {
            zero_moment(t);
            ++cases;
            return;
        }
        Map cuts[512];
        for (U32 u=2;u<512;++u) cuts[u]=t.contract(u);
        int ev[512]{};
        for (U32 u=2;u<512;++u) if (cuts[u][0]) ev[u]=binary_rank(cuts[u]);
        for (U32 p=1;p<512;p+=2) {
            int normals[256],n=0;
            for (U32 a=1;a<256;++a) {
                U32 u=2*a+dot(2*a,p);
                if (!ev[u]) continue;
                auto o=cuts[u^1];
                for (U32 z=p;z;) o[take(z)]^=p;
                if (selected(ev[u],binary_rank(o))) normals[n++]=a;
            }
            if (n) incidence(M,normals,n);
            else { exceptional(t,p); ++others; }
        }
    });
    check(cases==32 && others==4);
}

// 3. Quartic parents

// AGL(7,2) acts on truth tables by substitution.
template<std::size_t N> using Permutation=std::array<U8,N>;
template<std::size_t N> Permutation<N> product(const Permutation<N>& f,const Permutation<N>& g) {
    Permutation<N> p;
    for (std::size_t i=0;i<N;++i) p[i]=f[g[i]];
    return p;
}
template<std::size_t N> Permutation<N> reversed(const Permutation<N>& p) {
    Permutation<N> r;
    for (std::size_t i=0;i<N;++i) r[p[i]]=i;
    return r;
}

// The same orbit procedure serves for frame points and affine slopes.
// Closing a walk yields an actual element fixing x. Any number of
// these elements can be used to reduce the next search.
template<std::size_t N>
Word orbit(U32 x,const std::vector<Permutation<N>>& group,std::vector<Permutation<N>>& sub,std::size_t limit) {
    static_assert(N==64 || N==128);
    Permutation<N> path[N],back[N],id;
    std::iota(id.begin(),id.end(),0);
    path[x]=id;
    Word hit=point(x);
    U32 queue[N]={x},n=1;
    for (U32 i=0;i<n;++i) for (auto& s:group) {
        U32 y=queue[i],z=s[y];
        if (!hit.at(z)) {
            hit|=point(z); queue[n++]=z;
            path[z]=product(s,path[y]);
        }
    }
    if (!limit) return hit;
    for (U32 i=0;i<n;++i) back[queue[i]]=reversed(path[queue[i]]);
    for (U32 i=0;i<n;++i) for (auto& s:group) {
        U32 y=queue[i],z=s[y];
        auto h=product(back[z],product(s,path[y]));
        if (h!=id && std::find(sub.begin(),sub.end(),h)==sub.end()) sub.push_back(h);
        if (sub.size()==limit) return hit;
    }
    return hit;
}

using Perm = Permutation<128>;
Perm permutation(const Map& g,U32 t=0) {
    Perm p{};
    p[0]=t;
    for (U32 x=1;x<128;++x) p[x]=p[x&(x-1)]^g[std::countr_zero(x)];
    return p;
}
Word pull(Word w,const Perm& p) {
    Word r;
    for (int i=0;i<64;++i) {
        r.a|=U64(w.at(p[i]))<<i;
        r.b|=U64(w.at(p[i+64]))<<i;
    }
    return r;
}
Map transpose7(const Map& g) {
    Map p{};
    for (int i=0;i<7;++i) for (int j=0;j<7;++j) p[i]|=((g[j]>>i)&1)<<j;
    return p;
}
const auto triples=[]{
    List l;
    for (U32 i=0;i<128;++i) if (std::popcount(i)==3) l.push_back(i);
    return l;
}();
U64 cubic_part(Word w) {
    Word a=mobius(w);
    U64 h=0;
    for (int i=0;i<35;++i) h|=U64(a.at(triples[i]))<<i;
    return h;
}
Word from_cubic(U64 h) {
    Word x;
    while (h) x^=mono[triples[take(h)]];
    return x;
}
Word polynomial(const Tensor& t,bool complement) {
    Word w;
    for (int i=0;i<7;++i) for (int j=0;j<i;++j) for (int k=0;k<j;++k)
        if (t.m[i][j]&bit(k)) w^=mono[(complement?127:0)^bit(i)^bit(j)^bit(k)];
    return w;
}

struct Parent {
    Word f;
    std::vector<Perm> aut;
    void add(Perm p) {
        check(!strip2(f^pull(f,p)));
        if (p!=permutation(identity_map(7)) && std::find(aut.begin(),aut.end(),p)==aut.end())
            aut.push_back(p);
    }
};
Words translations(Word f) {
    Words r;
    for (int i=0;i<7;++i) r.push_back(f^pull(f,permutation(identity_map(7),bit(i))));
    return r;
}

// One nonzero leading form. Only the subgroup actually used matters.
// For the support search, closed walks give convenient symmetries.
std::vector<Parent> over_top(const Colored& c) {
    Word top=polynomial(c.t,true);
    std::vector<U64> rel;
    for (Word w:translations(top)) rel.push_back(cubic_part(w));
    Quotient q(35,rel);
    auto lift=[&](U32 v){ return top^from_cubic(q.expand(v)); };
    Flag flag(c);
    std::mt19937 rng(3108);
    Group maps;
    std::vector<Action> forward,back;
    auto action=[&](Map g) {
        Perm p=permutation(g);
        check(!(mobius(top^pull(top,p))&degree(4)));
        return Action(q.k,[&](U32 v){return q.reduce(cubic_part(pull(lift(v),p)));});
    };
    for (int i=0;i<(q.k==28?8:4);++i) {
        Map g=transpose7(flag.sample(rng,7));
        maps.push_back(g);
        forward.push_back(action(g));
        back.push_back(action(inverse(g,7)));
    }
    std::vector<U8> pred(bit(q.k));
    List orbit;
    std::vector<Parent> out;
    for (U32 root=0;root<pred.size();++root) if (!pred[root]) {
        orbit.clear(); orbit.push_back(root);
        pred[root]=255;
        for (std::size_t j=0;j<orbit.size();++j) {
            U32 x=orbit[j];
            for (U32 i=0;i<maps.size();++i) {
                U32 y=forward[i](x);
                if (!pred[y]) { pred[y]=i+1; orbit.push_back(y); }
            }
        }
        auto path=[&](U32 x) {
            Map r=identity_map(7);
            while (x!=root) {
                U32 i=pred[x]-1;
                r=compose(maps[i],r);
                x=back[i](x);
            }
            return r;
        };
        Parent p{lift(root),{}};
        for (int i=0;i<7;++i) {
            U64 m;
            if (!q.reduce(rel[i],&m)) p.add(permutation(identity_map(7),m^bit(i)));
        }
        for (int j=0;j<24 && p.aut.size()<12;++j) {
            U32 x=orbit[rng()%orbit.size()],i=rng()%maps.size(),y=forward[i](x);
            Map g=compose(path(x),compose(maps[i],inverse(path(y),7)));
            U64 t;
            check(!q.reduce(cubic_part(p.f^pull(p.f,permutation(g))),&t));
            p.add(permutation(g,apply_map(g,t)));
        }
        out.push_back(std::move(p));
    }
    return out;
}

std::vector<Parent> quartics() {
    auto a=trilinears(false,7);
    check(a.forms.size()==12);
    std::vector<std::vector<Parent>> parts(a.forms.size());
    parallel(parts.size(),[&](std::size_t i){
        if (polynomial(a.forms[i],true)) parts[i]=over_top(*a.colors[i]);
        else for (auto& c:a.colors) {
            Parent p{polynomial(c->t,false),{}};
            for (Map g:Flag(*c).generators()) p.add(permutation(g));
            for (int j=0;j<7;++j) p.add(permutation(identity_map(7),bit(j)));
            parts[i].push_back(std::move(p));
        }
    });
    std::vector<Parent> all;
    for (auto& v:parts) for (auto& p:v) all.push_back(std::move(p));
    check(all.size()==68443);
    return all;
}

// 2. Seven-variable residuals

// A quadratic on seven variables has arbitrary affine corrections on
// two six-dimensional sections. Its mixed slope is their slope XOR.
int amplitudes(U64 w,int* a) {
    int peak=0;
    for (int i=0;i<64;++i) {
        a[i]=32-std::popcount(w^linear6[i]);
        peak=std::max(peak,std::abs(a[i]));
    }
    return peak;
}
struct Residual {
    Word r;
    U32 q;
};
using Rows=std::vector<Residual>;
struct Spectrum {
    std::array<Rows,45> level;
    int d=64;
    Spectrum(Word f,int last) {
        for (U32 q=0;q<32768;++q) {
            U64 x=f.a^quad6[q],y=f.b^quad6[q];
            int a[64],b[64];
            int h=amplitudes(x,a),k=amplitudes(y,b);
            d=std::min(d,64-h-k);
            if (64-h-k>last) continue;
            for (U32 i=0;i<64;++i) if (64-std::abs(a[i])-k<=last)
                for (U32 j=0;j<64;++j) if (64-std::abs(a[i])-std::abs(b[j])<=last)
                    for (int s:{1,-1}) for (int t:{1,-1}) {
                        int w=64-s*a[i]-t*b[j];
                        if (w<=last) level[w].push_back({{
                            x^linear6[i]^U64(-(s<0)),y^linear6[j]^U64(-(t<0))},q+((i^j)<<15)});
                    }
        }
    }
};

// Equivariant point colors from the incidence of minimum residuals.
struct Colors {
    U32 a[128]{};
    void add(Word w) { while (w) ++a[w.pop()]; }
    void refine() {
        walsh(a,128);
        for (auto& x:a) {
            if (x==bit(31)) x=0;
            else x=x>>31 ? -U32(mix(-x)) : x ? U32(mix(x)) : 0;
        }
        walsh(a,128);
    }
    Perm basis(bool linear=false) const {
        Perm p{};
        Word span;
        for (int n=0;n<128;n=n?2*n:1) {
            Word w=~span;
            U32 x=w.pop();
            while (w) {
                U32 y=w.pop();
                if (linear && !n) break;
                if (a[y]!=a[x] || !linear) {
                    if (a[y]>a[x]) x=y;
                } else for (int j=1;j<n;++j) if (a[y^p[j]]!=a[x^p[j]]) {
                    if (a[y^p[j]]>a[x^p[j]]) x=y;
                    break;
                }
            }
            if (!n) { p[0]=x; span=point(x); }
            for (int i=0;i<n;++i) {
                p[n+i]=p[i]^p[0]^x;
                span|=point(p[n+i]);
            }
        }
        return p;
    }
};

using Costs6=std::array<U8,32768>;
Costs6 costs6(U64 a) {
    Costs6 d;
    for (int i=0;i<32768;++i) {
        int f[64];
        d[i]=32-amplitudes(a^quad6[i],f);
    }
    return d;
}

// 5. Frames

// Points, frames and three-flat switches.
U64 shift6(U64 w,U32 x) {
    for (U32 d=1;d<64;d*=2) if (x&d) {
        U64 m=mono[d].a;
        w=((w&m)>>d)|((w&~m)<<d);
    }
    return w;
}
Word shift7(Word w,U32 x) {
    Word t{shift6(w.a,x),shift6(w.b,x)};
    if (x&64) std::swap(t.a,t.b);
    return t;
}
Word enlarge(Word span,U32 x,U32 base) {
    return span ? span|shift7(span,x^base) : point(x);
}
U32 sum_points(Word w) {
    U32 s=0;
    while (w) s^=w.pop();
    return s;
}
template<class F> void flats(int n,int d,F emit) {
    // All d-flats in n coordinates, by reduced echelon bases.
    for (U32 piv=0;piv<bit(n);++piv) if (std::popcount(piv)==d) {
        U32 avail=bit(n)-1-piv;
        auto visit=[&](auto&& self,U32 p,Word space)->void {
            if (!p) {
                for (U32 x=avail;;x=(x-1)&avail) {
                    emit(shift7(space,x));
                    if (!x) break;
                }
                return;
            }
            U32 h=p&-p,a=avail&-h;
            for (U32 x=a;;x=(x-1)&a) {
                self(self,p-h,space|shift7(space,h+x));
                if (!x) break;
            }
        };
        visit(visit,piv,point(0));
    }
}
struct Flat {
    Word mask;
    std::array<U8,8> x;
    std::array<U32,14> planes;
};
std::vector<Flat> switches;
U32 plane[128][128][128];
constexpr int planes=85344;
void init_switches() {
    U32 id=0;
    flats(7,2,[&](Word w){
        std::array<U32,4> v{};
        for (auto& i:v) i=w.pop();
        do { plane[v[0]][v[1]][v[2]]=id; } while (std::next_permutation(v.begin(),v.end()));
        ++id;
    });
    check(id==planes);
    flats(7,3,[&](Word w){
        Flat f;
        f.mask=w;
        for (auto& x:f.x) x=w.pop();
        int j=0;
        for (auto a:f.x) for (auto b:f.x) if (a<b) for (auto c:f.x)
            if (b<c && c<(a^b^c)) f.planes[j++]=plane[a][b][c];
        check(j==14);
        switches.push_back(f);
    });
    check(switches.size()==188976);
}

struct Layer {
    const Rows* rows=nullptr;
    std::vector<U64> m[128];
    std::size_t blocks=0;
    void init(const Rows& r) {
        rows=&r;
        blocks=(r.size()+63)/64;
        for (auto& a:m) a.resize(blocks);
        for (std::size_t i=0;i<r.size();++i)
            for (Word w=r[i].r;w;) m[w.pop()][i/64]|=unit(i%64);
    }
    U32 full(const Flat& f) const {
        const U64* p[8];
        for (int i=0;i<8;++i) p[i]=m[f.x[i]].data();
        U32 count=0;
        for (std::size_t j=0;j<blocks;++j)
            count+=std::popcount(p[0][j]&p[1][j]&p[2][j]&p[3][j]&p[4][j]&p[5][j]&p[6][j]&p[7][j]);
        return count;
    }
};

// For an independent support of size k and goal d, row w needs
// overlap at most (w+k-d)/2. A tight row is a minimizing residual.
struct Frames {
    const Parent& parent;
    const Spectrum& spectrum;
    int k,base;
    U32 p[8]{};
    Layer layer[9];
    Word allowed=~Word{};
    Word single[128]{},pairs[128][128]{};
    Words forbid;
    std::vector<const Residual*> tight;

    Frames(const Parent& a,const Spectrum& s,int count,int offset)
        : parent(a),spectrum(s),k(count),base(offset) {
        // Also include the rows used to score a switch and, for
        // five changes at base 28, to read the next weight.
        int last=k<4?k:std::max(k,base==28?8:5);
        for (int j=0;j<=last;++j) {
            const Rows& v=s.level[base+2*j];
            layer[j].init(v);
            for (const auto& r:v) {
                if (j==0) allowed&=~r.r;
                if (j==1) for (Word w=r.r;w;) single[w.pop()]|=r.r;
                if (j==2) for (Word w=r.r;w;) {
                    U32 x=w.pop();
                    for (Word z=w;z;) pairs[x][z.pop()]|=r.r;
                }
            }
        }
    }

    void order_parents() {
        forbid.resize(planes);
        auto& a=spectrum.level;
        int n=base==28?3:1;
        int score[]={32,28,36};
        auto better=[&](const Flat& f){
            bool changes=(f.mask&parent.f).weight()%2;
            if (changes || spectrum.d%4) return changes && spectrum.d%4;
            for (int j=0;j<n;++j) {
                int w=score[j];
                std::size_t m=0;
                for (int i=w-8;i<=w+4;i+=4) {
                    for (auto& r:a[i]) m+=((r.r&f.mask).weight()==(i+8-w)/2);
                    if (m>a[w].size()) return true;
                }
                m+=layer[(w+8-base)/2].full(f);
                if (m!=a[w].size()) return m>a[w].size();
            }
            return false;
        };
        for (auto& f:switches) if (better(f)) for (auto j:f.planes) forbid[j]|=f.mask;
    }

    // Bit-sliced count tests, 64 residuals at a time.
    template<int D,int C> U64 threshold(const Layer& a,std::size_t i) const {
        if constexpr (C==D) {
            U64 m=~U64(0);
            for (int j=0;j<D;++j) m&=a.m[p[j]][i];
            return m;
        }
        // The required output is the mask of counts at least C.
        U64 one=0,two=0,four=0;
        for (int j=0;j<D;++j) {
            U64 x=a.m[p[j]][i],carry=x&one;
            one^=x;
            four|=two&carry;
            two^=carry;
        }
        if constexpr (C==1) return one|two|four;
        if constexpr (C==2) return two|four;
        if constexpr (C==3) return (one&two)|four;
        if constexpr (C==4) return four;
        if constexpr (C==5) return four&(one|two);
        if constexpr (C==6) return four&two;
        return four&two&one;
    }
    template<int D,int C=3> void narrow(Word& next) const {
        if constexpr (C<=D) {
            auto& a=layer[C];
            for (std::size_t i=0;i<a.blocks && next;++i)
                for (U64 t=threshold<D,C>(a,i);t;) next&=~(*a.rows)[64*i+take(t)].r;
            narrow<D,C+1>(next);
        }
    }
    template<int K,int C=1> void collect() {
        if constexpr (C<=K) {
            auto& a=layer[C];
            for (std::size_t i=0;i<a.blocks;++i)
                for (U64 t=threshold<K,C>(a,i);t;) tight.push_back(&(*a.rows)[64*i+take(t)]);
            collect<K,C+1>();
        }
    }

    // The branch at x covers supports meeting its orbit. Later branches
    // can omit that orbit. Any subgroup fixing the prefix suffices.
    using Sym=std::vector<Perm>;
    template<U32 levels,int D=0,class F>
    void visit(Word avail,Word span,Word support,const Sym& group,F& emit) {
        constexpr int first=std::countr_zero(levels),last=std::bit_width(levels)-1;
        while (avail && avail.weight()>=first-D) {
            U32 x=avail.pop();
            Word next=avail;
            Sym sub;
            if (!group.empty()) avail&=~orbit(x,group,sub,D+1<last?16:0);
            p[D]=x;
            if constexpr (levels&bit(D+1)) {
                tight.clear();
                for (auto& r:*layer[0].rows) tight.push_back(&r);
                collect<D+1>();
                emit.template operator()<D+1>(*this,support|point(x));
            }
            if constexpr (D+1<last) {
                if constexpr (levels&bit(D+1)) {
                    // A point extends this frame exactly when it avoids
                    // the tight rows, the span and forbidden switches.
                    for (auto r:tight) next&=~r->r;
                } else {
                    next&=~single[x];
                    for (int i=0;i<D;++i) next&=~pairs[p[i]][x];
                    narrow<D+1>(next);
                }
                if (!forbid.empty()) for (int i=1;i<D;++i) for (int j=0;j<i;++j)
                    next&=~forbid[plane[p[j]][p[i]][x]];
                if (!next) continue;
                Word hull=enlarge(span,x,p[0]);
                next&=~hull;
                if (next) visit<levels,D+1>(next,hull,support|point(x),sub,emit);
            }
        }
    }
    template<U32 levels,class F> void search(F emit) {
        check(k==int(std::bit_width(levels))-1);
        if (allowed.weight()<std::countr_zero(levels)) return;
        if constexpr (levels>=bit(4)) order_parents();
        visit<levels>(allowed,{}, {},parent.aut,emit);
    }
};

// 3. Six-variable words

// Six-variable tables modulo quadratics. Their trilinear moments,
// including repetitions, are complete coordinates on the quotient.
using SixPerm=std::array<U8,64>;
SixPerm dual6(Map g) {
    SixPerm p{};
    for (U32 x=0;x<64;++x)
        for (int j=0;j<6;++j) p[x]|=dot(g[j+1],2*x+1)<<j;
    return p;
}
U64 pull6(U64 w,const SixPerm& p) {
    U64 y=0;
    for (int i=0;i<64;++i) y|=(w>>p[i]&1)<<i;
    return y;
}
U64 strip1(U64 w) { return mobius(mobius(w)&~(degree(0).a|degree(1).a)); }
Tensor moment6(U64 w) {
    Tensor t{7,true};
    while (w) t.toggle(2*take(w)+1);
    return t;
}
U64 table6(const Tensor& t) {
    // A submask set contributes to just the moment of its maximal mask.
    U64 w=0;
    for (int i=0;i<7;++i) for (int j=0;j<=i;++j) for (int k=0;k<=j;++k)
        if (t.m[i][j]&bit(k)) w|=unit((bit(i)|bit(j)|bit(k))>>1);
    U64 r=0;
    for (U32 s=0;s<64;++s) if (w&unit(s)) {
        for (U32 x=s;;x=(x-1)&s) {
            r^=unit(x);
            if (!x) break;
        }
    }
    for (int i=0;i<7;++i) check(moment6(r).m[i]==t.m[i]);
    return r;
}
struct Six {
    U64 a,order=1;
    std::vector<SixPerm> gens;
    explicit Six(const Colored& c):a(table6(c.t)) {
        Flag f(c);
        for (auto& level:f.levels) order*=level.size();
        for (auto& g:f.generators()) {
            auto p=dual6(g);
            check(!strip2({a^pull6(a,p),0}).a);
            gens.push_back(p);
        }
    }
};
Catalogue six_catalogue;
std::vector<Six> six;
void init_six() {
    six_catalogue=trilinears(true,7,true);
    check(six_catalogue.forms.size()==205);
    for (auto& c:six_catalogue.colors) six.emplace_back(*c);
}
U32 classify6(U64 a,SixPerm& p) {
    Colored c(moment6(a));
    for (auto i:six_catalogue.index.at(c.key)) {
        Match m(*six_catalogue.colors[i],c);
        if (m.find()) {
            p=dual6(inverse(m.answer,7));
            check(!strip2({six[i].a^pull6(a,p),0}).a);
            return i;
        }
    }
    throw std::runtime_error("unclassified section");
}

// 6, 7. Covector wedges, rank and radical of a label

// Quadratic labels are alternating forms on points. Rank-two
// differences specify planes of covectors. Rank-six differences
// have one nonzero radical point.
U8 ranks[Q];
U8 radical[Q];
U8 directions[Q][3];
U32 wedge[128][128];
Map matrix(U32 q) {
    Map r{};
    for (U32 j=1;j<7;++j) for (U32 i=0;i<j;++i) {
        if (q&1) { r[i]|=bit(j); r[j]|=bit(i); }
        q>>=1;
    }
    return r;
}
void init_geometry() {
    for (U32 x=0;x<128;++x) for (U32 y=0;y<128;++y) {
        Word a{linear6[x%64],linear6[x%64]^U64(-(x>=64))};
        Word b{linear6[y%64],linear6[y%64]^U64(-(y>=64))};
        U32 q=wedge[x][y]=label(a&b);
        if (q) {
            directions[q][0]=x;
            directions[q][1]=y;
            directions[q][2]=x^y;
        }
    }
    parallel(128,[&](U32 j){
        for (int q=j;q<Q;q+=128) {
            auto m=matrix(q);
            Basis<7> b;
            for (int i=0;i<7;++i) b.add(m[i]);
            ranks[q]=b.dim;
            check((b.dim==2)==bool(directions[q][0]));
            if (b.dim==6) {
                U32 v=0;
                for (int i=6;i>=0;--i) if (!b.row[i] || dot(b.row[i],v)) v|=bit(i);
                check(!apply_map(m,v));
                radical[q]=v;
            }
        }
    });
}
int dimension(const List& q) {
    Basis<21> b;
    for (auto v:q) b.add(q.front()^v);
    return b.dim;
}

constexpr U32 degree_limit=3;
bool spread(const List& q) {
    for (U32 x:q) {
        U32 n=0;
        for (U32 y:q) if (ranks[x^y]==2 && ++n>degree_limit) return false;
    }
    return true;
}
bool spread(const std::vector<const Residual*>& rows) {
    U8 deg[32]{};
    for (U32 i=0;i<rows.size();++i) for (U32 j=0;j<i;++j)
        if (ranks[rows[i]->q^rows[j]->q]==2)
            if (++deg[i]>degree_limit || ++deg[j]>degree_limit) return false;
    return true;
}

// 6. The affine anchor and its slope symmetries

// Representatives modulo addition of an affine word in six variables.
// Also keep some verified symmetries acting on affine slopes.
struct SixProfile {
    Costs6 m;
    U8 low;
    explicit SixProfile(U64 w):m(costs6(w)),low(*std::min_element(m.begin(),m.end())) {}
};
using Sym6=std::vector<SixPerm>;
struct Anchor {
    U64 w;
    U32 peak;
    U8 amp[64];
    Sym6 sym;
    std::unique_ptr<SixProfile> profile;
    explicit Anchor(U64 f):w(f) {
        int a[64];
        peak=amplitudes(w,a);
        for (U32 i=0;i<64;++i) amp[i]=std::abs(a[i]);
    }
    void add(const SixPerm& p) {
        U64 z=w^pull6(w,p);
        check(!strip1(z));
        SixPerm g;
        for (int i=0;i<64;++i) {
            U64 f=z^pull6(linear6[i],p);
            U32 x=0;
            for (int j=0;j<6;++j) if (((f>>bit(j))^f)&1) x|=bit(j);
            check(amp[i]==amp[x]);
            g[i]=x;
        }
        if (!std::is_sorted(g.begin(),g.end()) && std::find(sym.begin(),sym.end(),g)==sym.end()) sym.push_back(g);
    }
};
using Anchors=std::vector<Anchor>;
std::pair<Anchors,Anchors> anchors() {
    Anchors even,odd;
    std::mt19937 rng(3108);
    for (auto& c:six) {
        bool parity=std::popcount(c.a)%2;
        if (!parity && sum_points({c.a,0})) continue;
        std::vector<Action> gen;
        for (auto& g:c.gens) gen.emplace_back(15,[&](U32 q){
            return label({pull6(c.a^quad6[q],g)^c.a,0})&32767;
        });
        std::vector<SixPerm> path(32768);
        std::vector<bool> seen(32768);
        for (U32 q=0;q<32768;++q) if (!seen[q]) {
            List orbit{q};
            std::iota(path[q].begin(),path[q].end(),0);
            seen[q]=true;
            for (U32 j=0;j<orbit.size();++j) for (U32 i=0;i<gen.size();++i) {
                U32 y=gen[i](orbit[j]);
                if (!seen[y]) {
                    seen[y]=true;
                    orbit.push_back(y);
                    path[y]=product(path[orbit[j]],c.gens[i]);
                }
            }
            Anchor a(c.a^quad6[q]);
            if (a.peak>(parity?9:8)) continue;
            for (int j=0;j<24 && !gen.empty() && a.sym.size()<12;++j) {
                U32 x=orbit[rng()%orbit.size()],i=rng()%gen.size(),y=gen[i](x);
                a.add(product(path[x],product(c.gens[i],reversed(path[y]))));
            }
            (parity?odd:even).push_back(std::move(a));
        }
    }
    return {std::move(even),std::move(odd)};
}

// 6. Joining two sections at a high label

// The cap is eight for two sections of equal parity, nine otherwise.
struct Join {
    U32 i,j;
};
std::vector<Join> tasks(const Anchors& a,const Anchors& b,int cap) {
    auto ordered=[](const Anchors& v){
        std::vector<SixPerm> f;
        for (auto& c:v) {
            SixPerm p;
            std::copy_n(c.amp,64,p.begin());
            std::sort(p.begin(),p.end());
            f.push_back(p);
        }
        return f;
    };
    auto x=ordered(a),y=ordered(b);
    std::vector<Join> jobs;
    for (U32 i=0;i<x.size();++i) if (x[i][63]<=cap)
        for (U32 j=cap==8?i:0;j<y.size();++j) {
            int k=0;
            while (k<64 && x[i][k]+y[j][63-k]<=cap) ++k;
            if (k==64) jobs.push_back({i,j});
        }
    return jobs;
}

// For cap eight require distance 34 and for cap nine require 35.
struct Lifter {
    const Anchor& a;
    const Anchor& b;
    int cap,threshold;
    U64 allow[11][64]{};
    SixPerm x{},y{};
    U32 basis[15]{};
    struct Test { U16 mask,q; };
    std::vector<Test> tests[7];
    U16 blocks[3][32]{};
    Lifter(const Anchor& source,const Anchor& target,int bound):a(source),b(target),cap(bound),threshold(bound==8?34:35) {
        U32 score[11]{};
        for (int i=0;i<=10;++i) {
            U64 m=0;
            for (int j=0;j<64;++j) if (i+b.amp[j]<=cap) m|=unit(j);
            for (int j=0;j<64;++j) allow[i][j]=shift6(m,j);
            // Score smaller image sets higher, just to order the basis.
            U32 size=1+std::popcount(m),k=std::bit_width(size);
            score[i]=128*(8-k)-((128*size)>>k)+i;
        }
        // Choose a flag in affine frequency space. Its differences
        // supply a basis for the quadratic labels.
        U64 space=0;
        for (int n=0;n<64;n=n?2*n:1) {
            U32 best=0,p=0;
            for (U64 w=~space;w;) {
                U32 t=take(w),s=1+score[a.amp[t]];
                for (int j=1;j<n;++j) s+=score[a.amp[t^x[0]^x[j]]];
                if (s>best) { best=s; p=t; }
            }
            if (!n) { x[0]=p; space=unit(p); }
            for (int j=0;j<n;++j) {
                x[n+j]=p^x[0]^x[j];
                space|=unit(x[n+j]);
            }
        }
        U16 value[32768]{};
        int k=0;
        for (int d=1;d<=6;++d) for (int i=1;i<d;++i) {
            U16 r=wedge[x[0]^x[bit(i-1)]][x[0]^x[bit(d-1)]];
            for (U32 j=0;j<bit(k);++j) {
                U32 q=value[j]^r,mask=bit(k)+j;
                value[mask]=q;
                if (a.profile->m[q]+b.profile->low<threshold)
                    tests[d].push_back({U16(mask),U16(q)});
            }
            ++k;
        }
        for (auto& t:tests) std::sort(t.begin(),t.end(),[&](Test x,Test y){
            return a.profile->m[x.q]<a.profile->m[y.q];
        });
    }

    bool compatible(int d) {
        int k=(d-1)*(d-2)/2;
        for (int j=1;j<d;++j)
            basis[k++]=wedge[y[0]^y[bit(j-1)]][y[0]^y[bit(d-1)]];
        for (int j=0;j<k;++j) {
            U16* t=blocks[j/5];
            for (U32 i=0;i<bit(j%5);++i) t[bit(j%5)+i]=t[i]^basis[j];
        }
        for (auto [s,q]:tests[d]) {
            U32 r=blocks[0][s&31]^blocks[1][s>>5&31]^blocks[2][s>>10];
            if (a.profile->m[q]+b.profile->m[r]<threshold) return false;
        }
        return true;
    }

    template<class F> void visit(int d,U64 space,const Sym6& group,F& emit) {
        U32 n=d?bit(d-1):0;
        U64 positions=~space;
        for (U32 i=0;i<std::max(1u,n) && positions;++i)
            positions&=allow[a.amp[x[n+i]]][y[0]^y[i]];
        while (positions) {
            U32 t=take(positions);
            Sym6 sub;
            if (!group.empty()) positions&=~orbit(t,group,sub,12).a;
            U64 next=space;
            if (!n) y[0]=t;
            for (U32 i=0;i<std::max(1u,n);++i) {
                U32 z=t^y[0]^y[i];
                y[n+i]=z;
                next|=unit(z);
            }
            if (d>=2 && !compatible(d)) continue;
            if (d<6) visit(d+1,next,sub,emit);
            else {
                // L sends source slopes to target slopes. Its transpose
                // sends target points to source points.
                Map L{};
                for (int j=1;j<64;++j) if (std::has_single_bit(U32(x[j]^x[0])))
                    L[std::countr_zero(U32(x[j]^x[0]))]=y[j]^y[0];
                SixPerm p{};
                for (int j=0;j<64;++j) for (int i=0;i<6;++i) p[j]|=dot(j,L[i])<<i;
                auto g=reversed(p);
                emit(Word{a.w,pull6(b.w^linear6[y[0]],g)^linear6[x[0]]});
            }
        }
    }
    template<class F> void run(F emit) { visit(0,0,b.sym,emit); }
};

// Choose coordinates using colors on directions, then minimize over
// translations. Only literal equality after substitution removes a word.
Words compress(Words v) {
    distinct(v);
    parallel(v.size(),[&](std::size_t k){
        Word f=v[k];
        Colors c;
        for (int i=1;i<128;++i) {
            Word r=f^shift7(f,i);
            for (int j=1;j<i;++j) if (i<(i^j)) {
                U32 t=mix(1+std::abs(64-(r^shift7(r,j)).weight()));
                c.a[i]+=t; c.a[j]+=t; c.a[i^j]+=t;
            }
        }
        c.refine();
        Word w=pull(f,c.basis(true));
        for (int j=0;j<128;++j) {
            Word t=strip2(shift7(w,j));
            if (!j || t<v[k]) v[k]=t;
        }
    });
    distinct(v);
    return v;
}

// 2. Upper ends of cost profiles

// A boundary in the 21-dimensional space of quadratic labels.
struct Boundary {
    List high,peak;
};
int rank7(Word w) {
    U32 cols[8]{};
    while (w) {
        U32 x=128+w.pop();
        for (U32 z=x;z;) cols[take(z)]^=x;
    }
    Basis<8> b;
    for (U32 x:cols) b.add(x);
    return b.dim;
}

Word split(Word w,U32 u) {
    U32 h=u&-u;
    Word r;
    for (U32 i=0;i<64;++i) {
        U32 j=(i&(h-1))+2*(i&-h);
        j+=h*dot(j,u);
        r.a|=U64(w.at(j))<<i;
        r.b|=U64(w.at(j^h))<<i; // the other value of the pivot
    }
    return r;
}

// For each i, the j-th bit of good[i] says that position j on the
// first half is compatible with magnitude 2i + parity on the second.
struct Cutoffs {
    U64 good[6]{};
    U32 q;
    Cutoffs(U32 label,const int* a,int cap):q(label) {
        for (int j=0;j<64;++j) good[(cap-std::abs(a[j]))/2]|=unit(j);
        for (int i=5;i>0;--i) good[i-1]|=good[i];
    }
    void apply(Word w,const int* b,int limit,Boundary& r) const {
        U64 m=~U64(0);
        for (int i=0;i<64 && m;++i) m&=shift6(good[std::abs(b[i])/2],i);
        if (!m) return;
        int a[64];
        amplitudes(w.a^quad6[q],a);
        while (m) {
            U32 s=take(m);
            int peak=0;
            for (int i=0;i<64;++i) peak=std::max(peak,std::abs(a[i])+std::abs(b[i^s]));
            check(peak<=limit);
            r.high.push_back(q+(s<<15));
            if (peak<=limit-2) r.peak.push_back(q+(s<<15));
        }
    }
};
void upper(Word w,int floor,Boundary& r) {
    int limit=64-floor;
    int xlimit=limit-std::popcount(w.b)%2,ylimit=limit-std::popcount(w.a)%2;
    check(0<=limit && limit<=11);
    for (U32 q=0;q<32768;++q) {
        int a[64],b[64];
        if (amplitudes(w.a^quad6[q],a)>xlimit) continue;
        if (amplitudes(w.b^quad6[q],b)>ylimit) continue;
        Cutoffs(q,a,xlimit).apply(w,b,limit,r);
    }
    std::sort(r.high.begin(),r.high.end()); std::sort(r.peak.begin(),r.peak.end());
}

// If only invariant tests on the tail matter, use an odd half
// normalized to its representative. Both cases have xlimit = 9.
std::vector<std::vector<Cutoffs>> cutoffs;
void init_cutoffs() {
    cutoffs.resize(six.size());
    parallel(six.size(),[&](U32 j){
        U64 a=six[j].a;
        if (!(std::popcount(a)%2)) return;
        for (U32 q=0;q<32768;++q) {
            int x[64];
            if (amplitudes(a^quad6[q],x)<=9) cutoffs[j].emplace_back(q,x,9);
        }
    });
}
Boundary screen_tail(Word w) {
    if (!(w.weight()%2)) {
        U32 p=sum_points(w);
        check(p!=0);
        if (!(p&64)) w=split(w,p&-p);
    } else if (!(std::popcount(w.a)%2)) std::swap(w.a,w.b);
    SixPerm g;
    U32 j=classify6(w.a,g);
    U64 a=six[j].a,b=a^pull6(w.a^w.b,g);
    check(std::popcount(a)%2);
    int cap=9+std::popcount(b)%2;
    Boundary h;
    for (auto& r:cutoffs[j]) {
        int y[64];
        if (amplitudes(b^quad6[r.q],y)<=cap-1) r.apply({a,b},y,cap,h);
    }
    return h;
}

// 5, 9. Collecting lists and changing one point

// Append in job-local batches. Hash partitioning is only to keep the
// subsequent equality sorts independent.
struct Pool {
    static constexpr int parts=256;
    std::array<Words,parts> bin;
    std::mutex guard;
    void append(Words& words) {
        std::lock_guard lock(guard);
        for (auto v:words) bin[mix(v.a^mix(v.b))%parts].push_back(v);
        words.clear();
    }
    void pack() {
        parallel(parts,[&](std::size_t i){
            distinct(bin[i]);
            bin[i].shrink_to_fit();
        });
    }
    std::size_t size() const {
        std::size_t n=0;
        for (auto& v:bin) n+=v.size();
        return n;
    }
    Words collect() {
        Words all;
        all.reserve(size());
        for (auto& v:bin) {
            all.insert(all.end(),v.begin(),v.end());
            Words().swap(v);
        }
        return all;
    }
};
struct Lists {
    Pool v34[9],v36[9],ordinary[8],rareV,rareO;
    Pool quartic,one,centered36,marked;
    Pool positive[8];
};
struct Batch {
    explicit Batch(Pool& p):pool(p) {}
    Pool& pool;
    Words items;
    void add(Word w) {
        items.push_back(w);
        if (items.size()==16384) pool.append(items);
    }
    void flush() {
        if (!items.empty()) pool.append(items);
    }
};

Word canonical(Word f,Colors c) {
    c.refine();
    return strip2(pull(f,c.basis()));
}
Word canonical(Word f,const std::vector<const Residual*>& rows,Word support) {
    Colors c;
    for (auto r:rows) c.add(r->r^support);
    return canonical(f,c);
}

// For a rank-six word prefer a missed point in the moment image.
// In its absence use a rank-seven source. In rank eight every
// coordinate is already in the image.
Word image7(Word w) {
    U32 row[8]{};
    while (w) {
        U32 x=w.pop()+128;
        for (U32 z=x;z;) row[take(z)]^=x;
    }
    Word r;
    for (auto x:row) if (x&128) { r=point(x-128); break; }
    if (r) {
        U32 t=r.pop(); r=point(t);
        for (auto x:row) r|=shift7(r,(x&128)?(x^128^t):x);
    }
    return r;
}
template<int K> void toggles(Word f,Word support,const std::vector<const Residual*>& rows,
                            Batch& sixes,Batch& eights) {
    Word one,two,three;
    for (auto row:rows) {
        Word w=row->r^support;
        three|=two&w;
        two|=one&w;
        one|=w;
        if (!(~three)) return;
    }
    Word cand=one&~three;
    if (!cand) return;
    U32 centroid=sum_points(support);
    Word flat=image7(support);
    cand&=~point(centroid);
    if constexpr (K==5) cand&=~flat;
    if constexpr (K==7) cand&=~(flat^two);
    while (cand) {
        U32 p=cand.pop();
        Word pp=point(p),covered;
        Colors c;
        for (auto row:rows) {
            Word r=row->r^support;
            if (r.at(p)) {
                r^=pp;
                covered|=r;
                c.add(r);
            }
        }
        Word image=image7(support^pp);
        Word choices=image&~covered;
        if (!choices) choices=~covered;
        if (!choices.at(p)) continue;
        c.refine();
        bool maximal=true;
        while (choices) if (c.a[choices.pop()]>c.a[p]) { maximal=false; break; }
        if (!maximal) continue;
        auto& dst=K==7 && !flat.at(p) ? eights:sixes;
        dst.add(strip2(pull(f^pp,c.basis())));
    }
}

// 5, 8, 9. Generation from the frames

// For rank five we start two units earlier. With no tight residual,
// append the new tight rows at the next level. Otherwise only rows
// missing the centroid can contribute at that level.
template<int C=2,class F> bool next_rows(const Frames& t,F& emit,U32 p) {
    if constexpr (C<=6) {
        auto& a=t.layer[C];
        for (std::size_t j=0;j<a.blocks;++j) {
            U64 m=t.threshold<5,C-1>(a,j);
            if (p<128) m&=~a.m[p][j];
            while (m) if (!emit((*a.rows)[j*64+take(m)])) return false;
        }
        return next_rows<C+1>(t,emit,p);
    }
    return true;
}
void rank_five(Frames& t,Word support,Batch& center,Batch& marked) {
    Word f=t.parent.f^support;
    U32 p=sum_points(support);
    auto& r=t.tight;
    Basis<22> basis;
    U32 count=0;
    auto accept=[&](const Residual& row){
        basis.add(row.q|bit(21));
        return ++count<=32 && basis.dim<=12;
    };
    if (!r.empty()) {
        for (auto v:r) if (!v->r.at(p) || !accept(*v)) return;
        for (auto& v:t.spectrum.level[30]) if (!v.r.at(p) && !accept(v)) return;
        if (next_rows(t,accept,p)) marked.add(strip2(f));
        return;
    }
    auto append=[&](const Residual& v){ r.push_back(&v); return true; };
    for (auto& v:t.spectrum.level[30]) append(v);
    next_rows(t,append,128);
    bool hit=false,possible=true;
    for (auto v:r) {
        if (v->r.at(p)) hit=true;
        else if (possible) possible=accept(*v);
        if (!possible && hit) break;
    }
    if (!hit) center.add(strip2(f^point(p)));
    if (possible) marked.add(strip2(f));
}

// All sizes K with the same base = target - K have the same
// admissible prefixes. Emit each requested level before extending.
template<int base,int... sizes>
void frames(const Parent& parent,const Spectrum& s,Lists& out,U32 maxLow=4) {
    if (s.d<base) return;
    constexpr U32 levels=(bit(sizes)|...);
    constexpr int last=std::bit_width(levels)-1;
    Batch low{out.v34[34-base]},higher{out.v36[34-base]},high{out.v36[36-base]};
    Batch mid{out.ordinary[35-base]},sixes{out.v34[6]},eights{out.v34[8]};
    Batch rareV{out.rareV},rareO{out.rareO},center{out.centered36},marked{out.marked},one{out.one};
    auto job=std::make_unique<Frames>(parent,s,last,base);
    job->search<levels>([&]<int K>(Frames& t,Word support){
        auto& r=t.tight;
        Word f=parent.f^support;
        if constexpr (K==1) one.add(strip2(f));
        else if constexpr (base+K==33) rank_five(t,support,center,marked);
        else if constexpr (base+K==35) {
            if (r.size()<=4) rareO.add(strip2(f));
            else if (r.size()<=32 && spread(r)) mid.add(canonical(f,r,support));
            if constexpr (K>=5) toggles<K>(f,support,r,sixes,eights);
        } else if constexpr (base+K==34) {
            if (r.empty()) higher.add(strip2(f));
            else if (r.size()<=maxLow) low.add(canonical(f,r,support));
        } else {
            if (r.empty()) rareV.add(strip2(f));
            else high.add(canonical(f,r,support));
        }
    });
    low.flush(); higher.flush(); high.flush(); mid.flush();
    rareV.flush(); rareO.flush(); sixes.flush(); eights.flush();
    center.flush(); marked.flush(); one.flush();
}

// Assign each parent or join to a point of the affine plane.
// A negative line number selects the entire domain.
bool on_line(int line,U64 key) {
    if (line<0) return true;
    U32 p=mix(key)%(31*31),x=p%31,y=p/31;
    U32 m=line/31,b=line%31;
    return m==31 ? x==b : y==(m*x+b)%31;
}

// 6. Generation from the joins

// On a centered correction, maximize the score of the cut normal.
bool preferred(Word w) {
    // At the anchor, translations and addition of affine terms
    // preserve absolute autocorrelations on displaced pairs.
    Word h=w;
    if (w.weight()%2) h^=point(sum_points(w));
    U32 cols[7]{};
    while (h) {
        U32 x=h.pop();
        for (U32 z=x;z;) cols[take(z)]^=x;
    }
    check(!cols[6]);
    U32 a[128];
    for (U32 x=0;x<128;++x) a[x]=mix(std::abs(64-(w^shift7(w,x)).weight()));
    walsh(a,128);
    U32 m=0;
    for (U32 j=1;j<128;++j) {
        m^=cols[std::countr_zero(j)];
        if (!m && a[j^(j>>1)]>a[64]) return false;
    }
    return true;
}
void joins(Anchors& a,Anchors& b,Pool& output,int line=-1) {
    int cap=(&a==&b) ? 8:9;
    auto jobs=tasks(a,b,cap);
    std::erase_if(jobs,[&](Join p){return !on_line(line,p.i*unit(32)+p.j);});
    for (Anchors* p:{&a,&b}) parallel(p->size(),[&](std::size_t i){
        auto& f=(*p)[i];
        if (!f.profile && f.peak<=U32(cap)) f.profile=std::make_unique<SixProfile>(f.w);
        if (f.peak<=5) {
            Word w{f.w,0};
            if (w.weight()%2) w^=point(sum_points(w));
            check(!rank7(w));
        }
    });
    parallel(jobs.size(),[&](std::size_t index) {
        auto [i,j]=jobs[index];
        auto& u=a[i];
        auto& v=b[j];
        // A bent even section and a partner of peak at most five
        // give corrected rank zero. Two odd sections are still tested.
        if (u.peak==4 && v.peak<=5) return;
        bool reverse=u.peak<v.peak;
        Batch batch{output};
        Lifter l(reverse?v:u,reverse?u:v,cap);
        l.run([&](Word w){
            if (cap==9 || !(std::popcount(u.w)%2)) {
                if (cap==9 ? rank7(w)==1 : rank7(w)!=4) return;
                if (!preferred(w)) return;
            }
            batch.add(strip2(w));
        });
        batch.flush();
    });
    output.pack();
}

// 9. Fourth-quarter certificates

// A shared even section. A fourth, odd quarter would have to meet
// every equation |sum_x (-1)^(D(x)+v(x))| = 2 at total cost 58.
struct Bound {
    U64 v;
    U32 label;
};
struct Signs {
    static constexpr I64 prime=65521;
    using Row=std::array<I64,128>;
    Row pivot[64]{};
    List labels;
    U32 rank=0;
    void reduce(Row& a) const {
        for (int i=0;i<64;++i) if (pivot[i][i] && a[i]) {
            I64 c=a[i];
            for (int j=i;j<128;++j) a[j]=(a[j]-pivot[i][j]*c)%prime;
        }
    }
    void insert(Bound r) {
        if (rank==64) return;
        Row a{};
        for (int i=0;i<64;++i) a[i]=1-2*I64(r.v>>i&1);
        a[64+rank]=1;
        reduce(a);
        for (int i=0;i<64;++i) if (a[i]) {
            I64 t=a[i],f=1;
            for (I64 e=prime-2;e;e/=2) {
                if (e%2) f=f*t%prime;
                t=t*t%prime;
            }
            for (auto& x:a) x=x*f%prime;
            check(a[i]==1);
            pivot[i]=a; ++rank;
            labels.push_back(r.label);
            break;
        }
    }
    bool possible(U32 moments,U32 mask,const std::vector<Bound>& bounds) const {
        Row x{};
        for (U32 j=0;j<rank;++j) x[64+j]=dot(moments,labels[j])?2:-2;
        U64 d=0;
        for (int i=63;i>=0;--i) {
            auto& p=pivot[i];
            if (p[i]) {
                I64 z=0;
                for (U32 j=64;j<64+rank;++j) z+=p[j]*x[j];
                for (int j=i+1;j<64;++j) z-=p[j]*x[j];
                z=(z%prime+prime)%prime;
                if (z!=1 && z!=prime-1) return false;
                x[i]=z==1?1:-1;
            } else {
                x[i]=mask&1?-1:1;
                mask>>=1;
            }
            if (x[i]<0) d|=unit(i);
        }
        for (auto b:bounds) if (std::abs(32-std::popcount(d^b.v))!=1) return false;
        return true;
    }
    bool exclude(const std::vector<Bound>& bounds) {
        // Eliminate the left side of a linear combination. The resulting
        // right side must vanish at the true vector of moments.
        std::mt19937 rng(3108);
        Row a{};
        for (auto r:bounds) insert(r);
        if (rank<52) return false;
        std::vector<I64> coeff(Q);
        for (auto r:bounds) {
            I64 t=rng()%prime;
            for (int j=0;j<64;++j) a[j]+=r.v&unit(j)?-t:t;
            coeff[r.label]+=t;
        }
        for (auto& x:a) x%=prime;
        reduce(a);
        for (int j=0;j<64;++j) check(!a[j]);
        for (U32 j=0;j<rank;++j) coeff[labels[j]]+=a[64+j];
        walsh(coeff.data(),Q);
        U32 effort=0;
        for (U32 u=0;u<Q;++u) if (coeff[u]%prime==0)
            for (U32 j=0;j<bit(64-rank);++j) {
                if (++effort>262144 || possible(u,j,bounds)) return false;
            }
        return true;
    }
};
U64 best_slopes(U64 w,int& d) {
    int a[64],v=amplitudes(w,a);
    U64 x=0;
    d=32-v;
    for (int i=0;i<64;++i) if (std::abs(a[i])==v) x|=unit(i);
    return x;
}
bool fourth(U64 a,U64 b,U64 c) {
    std::vector<Bound> bounds;
    for (U32 q=0;q<32768;++q) {
        int i,j,k;
        U64 x=best_slopes(a^quad6[q],i),y=best_slopes(b^quad6[q],j),z=best_slopes(c^quad6[q],k);
        if (i+j+k!=58) continue;
        U64 w=0;
        while (x) {
            auto l=take(x);
            for (U64 t=y;t;) w|=shift6(z,l^take(t));
        }
        while (w) {
            U32 s=take(w);
            U64 v=quad6[q]^linear6[s];
            bounds.push_back({v,q+(s<<15)});
        }
    }
    return Signs().exclude(bounds);
}

// 9. Shared sections

// Pull the first section back to its six-variable representative.
// The same quadratic shift is applied to both sections.
U64 without_translation(U64 x) {
    U64 best=~U64(0);
    static const U64 linear=degree(0).a|degree(1).a;
    for (U32 t=0;t<64;++t) {
        best=std::min(best,mobius(x)&~linear);
        U32 s=(t+1)&-(t+1);
        if (s<64) {
            U64 m=mono[s].a;
            x=((x&m)>>s)|((x&~m)<<s);
        }
    }
    return mobius(best);
}
struct Section {
    U64 other;
    U32 owner,group;
};
using Sections=std::vector<Section>;
Sections sections(const Words& v) {
    check(v.size()<=UINT32_MAX);
    std::vector<Sections> output(v.size());
    parallel(v.size(),[&](U32 i){
        for (U32 u=1;u<128;++u) {
            auto [x,y]=split(v[i],u);
            for (U64 a:{x,y}) if (std::popcount(a)%2==0) {
                SixPerm p;
                U32 j=classify6(a,p);
                U64 b=pull6(x^y,p)^six[j].a;
                output[i].push_back({without_translation(b),i,j});
            }
        }
    });
    Sections all;
    for (auto& s:output) all.insert(all.end(),s.begin(),s.end());
    return all;
}

struct Action6 {
    U16 a[4][16]{};
    Action6(U64 w,const SixPerm& g) {
        for (int j=0;j<15;++j) {
            U32 x=label({pull6(quad6[bit(j)],g),0})&32767;
            U16* t=a[j/4];
            for (U32 i=0;i<bit(j%4);++i) t[bit(j%4)+i]=t[i]^x;
        }
        U32 z=label({pull6(w,g)^w,0})&32767;
        for (auto& x:a[0]) x^=z;
    }
    U32 operator()(U32 q) const {
        return a[0][q&15]^a[1][q>>4&15]^a[2][q>>8&15]^a[3][q>>12];
    }
};
struct Symmetries {
    Sym6 group;
    std::vector<Action6> actions;
    explicit Symmetries(U32 j) {
        const auto& c=six[j];
        SixPerm id;
        std::iota(id.begin(),id.end(),0);
        group.push_back(id);
        Flag f(*six_catalogue.colors[j]);
        for (auto& level:f.levels) {
            Sym6 next;
            next.reserve(level.size()*group.size());
            for (auto& u:level) {
                auto p=dual6(u);
                for (auto& g:group) next.push_back(product(p,g));
            }
            group.swap(next);
        }
        check(group.size()==c.order);
        actions.reserve(group.size());
        for (auto& p:group) actions.emplace_back(c.a,p);
    }
};
struct Orbit6 {
    U64 w;
    List owners;
    List images;
};
using Orbits=std::vector<Orbit6>;
Orbits group_sections(U64 a,const Sym6& group,Sections& v) {
    check(v.size()<=UINT32_MAX && group.size()<=UINT32_MAX);
    // All inputs for one opposite orbit are interchangeable. Keep a
    // group element for each distinct image modulo translations.
    std::sort(v.begin(),v.end(),[](auto& l,auto& r){return l.other<r.other;});
    std::unordered_map<U64,U32> number;
    for (auto& s:v) number[s.other]=~U32(0);
    Orbits r;
    std::unordered_set<U64> seen;
    for (auto& s:v) {
        auto i=number.at(s.other);
        if (i==~U32(0)) {
            i=r.size();
            Orbit6 o{s.other,{},{}};
            seen.clear();
            for (U32 k=0;k<group.size();++k) {
                U64 w=without_translation(a^pull6(a^o.w,group[k]));
                if (!seen.insert(w).second) continue;
                o.images.push_back(k);
                auto it=number.find(w);
                if (it!=number.end()) it->second=i;
            }
            r.push_back(std::move(o));
        }
        r[i].owners.push_back(s.owner);
    }
    return r;
}
// Each column is a possible opposite B. For each q and six cutoffs
// the row mask tests whether m_B(q) is large enough.
struct Masks {
    static constexpr int levels=6;
    std::size_t stride;
    int lower;
    std::unique_ptr<U64[]> masks;
    U64* row(U32 q,int level) const {
        return masks.get()+(std::size_t(q)*levels+level)*stride;
    }
    explicit Masks(const Orbits& os):stride((os.size()+63)/64),
        lower(18+std::popcount(os[0].w)%2),masks(new U64[32768*levels*stride]) {
        parallel(stride,[&](std::size_t k){
            std::size_t n=std::min<std::size_t>(64,os.size()-64*k);
            std::vector<Costs6> p(n);
            for (std::size_t j=0;j<n;++j) p[j]=costs6(os[64*k+j].w);
            for (U32 q=0;q<32768;++q) {
                U64 m[levels]{};
                for (std::size_t i=0;i<n;++i) {
                    int d=p[i][q];
                    if (d>=lower) m[std::min(levels-1,(d-lower)/2)]|=unit(i);
                }
                U64 h=0;
                for (int j=levels-1;j>=0;--j) row(q,j)[k]=(h|=m[j]);
            }
        });
    }
    bool meets(U64 w,U32 q,int d) const {
        U64 f=w^quad6[q];
        for (auto x:linear6) if (std::abs(32-std::popcount(f^x))>32-d) return false;
        return true;
    }
};

template<class Reject>
List compare_sections(U32 j,Sections& v,Reject reject) {
    const auto a=six[j].a;
    auto ma=costs6(a);
    Symmetries sym(j);
    auto os=group_sections(a,sym.group,v);
    Masks masks(os);
    auto hit=std::make_unique<std::atomic<bool>[]>(os.size());
    parallel(os.size(),[&](std::size_t i){
        auto& o=os[i];
        auto mc=costs6(o.w);
        List by_need[29];
        for (int q=0;q<32768;++q) {
            int need=std::max(34,58-ma[q])-mc[q];
            check(need>=0 && need<=28 && !((need^masks.lower)&1));
            by_need[need].push_back(q);
        }
        List tests;
        for (int d=28;d>=0;--d) for (U32 q:by_need[d]) tests.push_back(q);
        for (U32 k:o.images) {
            const auto& g=sym.actions[k];
            // The first tests are exact bit-set comparisons. Intersect
            // them in decreasing order of the requested cost.
            const U64* rows[256];
            int count=0;
            for (U32 q:tests) {
                int need=std::max(34,58-ma[q])-mc[q];
                if (need<masks.lower || count==256) break;
                rows[count++]=masks.row(g(q),(need-masks.lower)/2);
            }
            for (std::size_t z=0;z<=i/64;++z) {
                U64 pass=z<i/64?~U64(0):~U64(0)>>(63-i%64);
                for (int t=0;pass && t<count;++t) pass&=rows[t][z];
                while (pass) {
                    std::size_t l=z*64+take(pass);
                    if (hit[i] && hit[l]) continue;
                    bool ok=true;
                    for (std::size_t t=count;t<tests.size();++t) {
                        U32 q=tests[t];
                        int d=std::max(34,58-ma[q])-mc[q];
                        if (!masks.meets(os[l].w,g(q),d)) { ok=false; break; }
                    }
                    if (ok && !reject(a,os[l].w,a^pull6(a^o.w,sym.group[k])))
                        hit[i]=hit[l]=true;
                }
            }
        }
    });
    List retained;
    for (std::size_t i=0;i<os.size();++i) if (hit[i])
        retained.insert(retained.end(),os[i].owners.begin(),os[i].owners.end());
    return retained;
}

// 9. Deletion order

// A skipped class always counts as possible. Delete every type with
// at most the allowed number of remaining sections, then repeat.
void peel(Words v,bool odd) {
    v=compress(std::move(v));
    std::vector<Sections> groups(six.size());
    for (auto s:sections(v)) groups[s.group].push_back(s);
    List order(six.size());
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[](U32 i,U32 j){return std::pair{six[i].order,i}<std::pair{six[j].order,j};});
    std::vector<bool> active(v.size(),true);
    int limit=odd?oddLimit:evenLimit;
    std::size_t left=v.size();
    while (left) {
        std::size_t start=left;
        std::vector<int> degree(v.size());
        for (auto& g:groups) for (auto& s:g) ++degree[s.owner];
        for (auto j:order) {
            if (six[j].order>10000000) break;
            auto& g=groups[j];
            std::erase_if(g,[&](auto& s){return !active[s.owner];});
            if (g.empty()) continue;
            for (auto& s:g) --degree[s.owner];
            auto hits=compare_sections(j,g,fourth);
            // An odd section must be excluded on every line where
            // both owners are still active. Thus activity is local.
            if (odd) check(hits.empty());
            for (auto id:hits) ++degree[id];
            for (auto& s:g) if (active[s.owner] && degree[s.owner]<=limit) {
                active[s.owner]=false;
                --left;
            }
        }
        check(left<start && (!odd || !left));
    }
}

// 7. Sets at both ends of a profile
int direct(Word w,U32 q);

// Put every comparison on the scale with threshold 90. For a marked
// cost we use the centroid of w and the residue-zero hypothesis.
enum Kind { Even, Odd, Marked };
struct Side {
    Word w;
    Kind kind;
    U32 p;
    Side(Word v,Kind k):w(v),kind(k),p(k==Marked?sum_points(v):0) {}
    int cost(U32 q) const {
        Word r=w;
        int a=direct(r,q);
        if (kind!=Marked) return a+(kind==Odd);
        return 2*a-direct(r^point(p),q);
    }
};
struct Ends {
    List lo,hi,bottom,top;
    int d;
    void lower_end(Side s) {
        Spectrum c(s.w,s.kind==Marked?37:36);
        d=64;
        for (int i=c.d;i<=37;++i) for (auto& r:c.level[i]) {
            int v=i+(s.kind==Odd);
            if (s.kind==Marked) v+=r.r.at(s.p)?1:-1;
            d=std::min(d,v);
            if (v<=36) lo.push_back(r.q);
            if (v<=34) bottom.push_back(r.q);
        }
        distinct(lo); distinct(bottom);
    }
    void upper_end(Side s) {
        Boundary b;
        upper(s.w,s.kind==Even?54:53,b);
        if (s.kind==Marked) {
            for (auto q:b.high) {
                int v=s.cost(q);
                if (v>=54) hi.push_back(q);
                if (v>=56) top.push_back(q);
            }
        } else {
            hi=std::move(b.high); top=std::move(b.peak);
        }
    }
    Ends()=default;
    explicit Ends(Side s) { lower_end(s); upper_end(s); }
};

// Statistics monotone under a label embedding. Narrow fields are
// saturated after compressing large counts monotonically.
U8 small(U64 n) {
    if (n<16) return n;
    U32 k=std::bit_width(n)-4;
    return std::min<U64>(127,8*k+(n>>k));
}
struct Features {
    static constexpr int N=168;
    std::array<U8,N> x{};
    void reverse_order() {
        for (auto& t:x) t=127-t;
    }
    bool fits(const Features& b) const {
        static_assert(N%8==0);
        // No borrow across the byte boundaries.
        constexpr U64 guard=0x8080808080808080ULL;
        for (std::size_t i=0;i<N;i+=8) {
            U64 u,v;
            std::memcpy(&u,x.data()+i,8); std::memcpy(&v,b.x.data()+i,8);
            if ((((v|guard)-u) & guard)!=guard) return false;
        }
        return true;
    }
};
struct Graph7 {
    const List& q;
    std::vector<List> adj;
    std::vector<std::array<U8,128>> val;
    Graph7(const List& v):q(v),adj(v.size()),val(v.size()) {
        for (U32 i=0;i<v.size();++i) for (U32 j=0;j<i;++j) {
            U32 d=v[i]^v[j];
            if (ranks[d]!=2) continue;
            adj[i].push_back(j);
            adj[j].push_back(i);
            for (auto u:directions[d]) { ++val[i][u]; ++val[j][u]; }
        }
    }
    using Stats=std::array<U64,17>;
    std::vector<Stats> vertices() const {
        std::vector<Stats> f(q.size());
        for (U32 i=0;i<q.size();++i) if (!adj[i].empty()) {
            auto& a=f[i];
            a[0]=adj[i].size();
            for (U64 x:val[i]) if (x) {
                ++a[4];
                a[5]+=x>=2;
                a[6]+=x>=3;
                a[7]+=x>=4;
                a[8]+=x*(x-1)/2;
                for (int j=1;j<=3;++j) if (x>a[j]) std::swap(x,a[j]);
            }
            for (auto j:adj[i]) {
                auto& d=directions[q[i]^q[j]];
                U64 x=val[i][d[0]],y=val[i][d[1]],z=val[i][d[2]];
                if (x<y) std::swap(x,y);
                if (x<z) std::swap(x,z);
                if (y<z) std::swap(y,z);
                a[9]=std::max(a[9],x+y+z);
                a[10]=std::max(a[10],y);
                a[11]=std::max(a[11],z);
                a[12]+=y>=2; a[13]+=z>=2;
                --x; --y; --z;
                a[14]+=x*y+y*z+z*x;
                a[15]+=x*y*z;
                a[16]=std::max(a[16],x*y*z);
            }
        }
        return f;
    }
    Features features() const {
        Features b;
        if (q.empty()) return b;
        auto& a=b.x;
        a[0]=small(q.size());
        a[1]=dimension(q)+1;
        auto f=vertices();
        Stats total{},peak{};
        for (auto& row:f) for (std::size_t j=0;j<row.size();++j) {
            total[j]+=row[j];
            peak[j]=std::max(peak[j],row[j]);
        }
        // Connected components and the rank distribution within them.
        std::vector<bool> seen(q.size());
        U64 pairs[7]{};
        U32 active=0,len=0,dim=0;
        for (U32 i=0;i<q.size();++i) if (!seen[i] && !adj[i].empty()) {
            List v{i}; seen[i]=true;
            Basis<22> r;
            for (std::size_t k=0;k<v.size();++k) {
                r.add(q[v[k]]|bit(21));
                for (auto j:adj[v[k]]) if (!seen[j]) {
                    v.push_back(j); seen[j]=true;
                }
                for (std::size_t j=0;j<k;++j) ++pairs[ranks[q[v[k]]^q[v[j]]]];
            }
            len=std::max<U32>(len,v.size()); dim=std::max<int>(dim,r.dim);
            active+=v.size();
        }
        a[2]=small(pairs[2]); a[3]=small(peak[0]);
        a[4]=small(len); a[5]=dim;
        a[6]=small(pairs[4]); a[7]=small(pairs[6]); a[8]=small(active);
        for (std::size_t j=0;j<17;++j) {
            a[9+j]=small(peak[j]);
            a[26+j]=small(total[j]);
        }
        // Highest scores on an affinely independent sequence.
        List order;
        for (U32 i=0;i<q.size();++i) if (!adj[i].empty()) order.push_back(i);
        int pos=43;
        for (int j:{0,1,8,14}) {
            std::sort(order.begin(),order.end(),[&](U32 u,U32 v){return f[u][j]>f[v][j];});
            Basis<22> m;
            for (auto i:order) if (m.add(q[i]|bit(21))) a[pos+m.dim-1]=small(f[i][j]);
            pos+=22;
        }
        // Directions carrying large stars.
        U32 sizes[128][64]{};
        for (U32 i=0;i<q.size();++i) if (!adj[i].empty())
            for (U32 j=1;j<128;++j) ++sizes[j][val[i][j]];
        U32 count[128]{};
        for (int k=63;k>0;--k) {
            Basis<7> r;
            U32 n=0,h=0,m=0;
            for (U32 j=1;j<128;++j) {
                count[j]+=sizes[j][k]/(k+1);
                if (count[j]) {
                    ++n; r.add(j); h+=count[j]; m=std::max(m,count[j]);
                }
            }
            int u=pos+4*(k-1);
            if (u+4<=Features::N) {
                a[u]=n; a[u+1]=r.dim; a[u+2]=small(h); a[u+3]=small(m);
            }
        }
        return b;
    }
};

// 7. Positions and a first search by radicals

// A covector map L acts on label differences by its exterior square.
struct Chart {
    U32 tab[3][128]{};
    Chart(const Map& L,U32 source,U32 target) {
        int k=0;
        for (int j=1;j<7;++j) for (int i=0;i<j;++i) {
            U32 v=wedge[L[i]][L[j]],h=bit(k%7);
            auto t=tab[k/7];
            for (U32 u=0;u<h;++u) t[h+u]=t[u]^v;
            ++k;
        }
        U32 s=target^(*this)(source);
        for (auto& v:tab[0]) v^=s;
    }
    U32 operator()(U32 q) const {
        return tab[0][q&127]^tab[1][q>>7&127]^tab[2][q>>14];
    }
};

int direct(Word w,U32 q) {
    U64 a=w.a^quad6[q&32767],b=w.b^quad6[q&32767];
    int h=0;
    for (U32 i=0;i<64;++i) {
        int x=std::abs(32-std::popcount(a^linear6[i])),y=std::abs(32-std::popcount(b^linear6[(q>>15)^i]));
        h=std::max(h,x+y);
    }
    return 64-h;
}

// The inverse transpose of the covector map acts on points and
// carries the radical of every label difference to its image.
struct Partial {
    U32 x[7]{},y[7]{};
    Basis<7> range;
    bool add(U32 a,U32 b) {
        while (a) {
            int k=std::countr_zero(a);
            if (!x[k]) {
                x[k]=a; y[k]=b;
                return range.add(b);
            }
            a^=x[k]; b^=y[k];
        }
        return !b;
    }
    bool respects(U32 a,U32 b) const {
        for (int i=0;i<7;++i) if (x[i]) for (int j=0;j<i;++j) if (x[j])
            if (dot(wedge[x[i]][x[j]],a)!=dot(wedge[y[i]][y[j]],b)) return false;
        return true;
    }
};

// Necessary conditions on at most seven matched labels. A partial
// match or an interruption leaves the pair for the full flag search.
struct Small {
    const List& low;
    const List& high;
    U32 x[7]{},y[7]{};
    U32 chosen=0;
    U64 domain[7]{};
    int left=30000;
    bool visit(int d,U64 used,const Partial& s) {
        if (d==int(chosen)) return true;
        for (U64 z=domain[d]&~used;z;) {
            if (--left<=0) return true;
            U32 i=take(z);
            y[d]=high[i];
            Partial t=s;
            auto fits=[&]{
                auto add=[&](U32 p,U32 q){
                    if (ranks[p]!=ranks[q]) return false;
                    return !radical[p] || t.add(radical[p],radical[q]);
                };
                for (int j=0;j<d;++j)
                    if (!add(x[d]^x[j],y[d]^y[j])) return false;
                for (int j=2;j<d;++j) for (int k=1;k<j;++k)
                    if (!add(x[0]^x[k]^x[j]^x[d],y[0]^y[k]^y[j]^y[d])) return false;
                if (d && !t.respects(x[d]^x[0],y[d]^y[0])) return false;
                if (s.range.dim!=t.range.dim)
                    for (int k=1;k<d;++k) if (!t.respects(x[k]^x[0],y[k]^y[0])) return false;
                return true;
            };
            if (fits() && visit(d+1,used|unit(i),t)) return true;
        }
        return false;
    }
    bool possible() {
        if (low.size()>high.size()) return false;
        if (low.size()<2 || high.size()>64) return true;
        // Count rank 2, 4 and 6 neighbors at each vertex.
        auto counts=[](const List& v,U32 q){
            U32 c=0;
            for (auto x:v) if (x!=q) c+=bit(4*ranks[x^q]-8);
            return c;
        };
        U32 host[64];
        for (std::size_t j=0;j<high.size();++j) host[j]=counts(high,high[j]);
        U64 options[64]{};
        for (std::size_t i=0;i<low.size();++i) {
            U32 need=counts(low,low[i]);
            for (std::size_t j=0;j<high.size();++j)
                if ((((host[j]|0x808080u)-need) & 0x808080u)==0x808080u) options[i]|=unit(j);
            if (!options[i]) return false;
        }
        chosen=std::min<std::size_t>(low.size(),7);
        for (U32 i=0;i<chosen;++i) {
            int top=-1,pick=-1;
            for (U32 j=0;j<low.size();++j) if (options[j]) {
                int score=64-std::popcount(options[j]);
                for (U32 k=0;k<i;++k)
                    score+=ranks[low[j]^x[k]]==2?80:ranks[low[j]^x[k]]==4?16:0;
                if (score>top) { top=score; pick=j; }
            }
            x[i]=low[pick];
            domain[i]=options[pick]; options[pick]=0;
        }
        return visit(0,0,{});
    }
};

// 7. Verified symmetries for the position search

// When a quartic is used as the target, exploit any known
// symmetries of this word modulo quadratics.
std::map<Word,std::vector<Perm>> symmetries;
struct Aut {
    Map linear;
    Chart label_map;
};
std::vector<Aut> symmetries_of(Word w) {
    auto it=symmetries.find(w);
    U32 point_id=128;
    if (it==symmetries.end() && !symmetries.empty() && w.weight()%2) {
        point_id=sum_points(w);
        it=symmetries.find(strip2(w^point(point_id)));
    }
    std::vector<Aut> v;
    if (it==symmetries.end()) return v;
    for (auto& p:it->second) {
        if (point_id<128 && p[point_id]!=point_id) continue;
        Word q=pull(w,p)^w;
        check(!strip2(q));
        Map m{};
        for (int i=0;i<7;++i) m[i]=p[0]^p[bit(i)];
        m=transpose7(m);
        v.push_back({m,Chart(m,0,label(q))});
    }
    return v;
}

// Closed walks based at the fixed point give subgroup generators.
void label_orbit(U32 r,const std::vector<Aut>& group,std::unordered_set<U32>& seen,std::vector<Perm>& sub) {
    std::unordered_map<U32,Map> path;
    path[r]=identity_map(7);
    seen.insert(r);
    List orbit{r};
    for (std::size_t j=0;j<orbit.size();++j) for (auto& g:group) {
        U32 u=orbit[j],v=g.label_map(u);
        if (seen.insert(v).second) {
            path[v]=compose(g.linear,path.at(u));
            orbit.push_back(v);
        } else if (sub.size()<12) {
            Map h=compose(inverse(path.at(v),7),compose(g.linear,path.at(u)));
            auto p=permutation(h);
            if (h!=identity_map(7) && std::find(sub.begin(),sub.end(),p)==sub.end()) sub.push_back(p);
        }
    }
}

// 7. Coset counts and matching

// For covector v, quotient by the six-space of multiples v wedge x.
// Quotient labels index the 32768 parallel cosets of this space.
const std::vector<Chart>& quotients() {
    static const std::vector<Chart> maps=[]{
        std::vector<Chart> all;
        for (U32 v=1;v<128;++v) {
            U32 h=v&-v;
            Map m{};
            int j=0;
            for (U32 x=1;x<128;x*=2) if (x!=h)
                m[std::countr_zero(x)]=bit(j++);
            m[std::countr_zero(h)]=apply_map(m,v);
            all.emplace_back(m,0,0);
        }
        return all;
    }();
    return maps;
}
struct Tail {
    U16 n[65]{};
    int peak=0;
    bool fits(const Tail& t) const {
        if (peak>t.peak) return false;
        for (int j=peak;j>0;--j) if (n[j]>t.n[j]) return false;
        return true;
    }
};
struct Tails {
    Tail d[128];
    explicit Tails(const List& q) {
        auto& table=quotients();
        U8 count[32768]{};
        for (int k=1;k<128;++k) {
            auto& g=table[k-1];
            auto& r=d[k];
            for (auto i:q) {
                int n=++count[g(i)];
                ++r.n[n];
                r.peak=std::max(r.peak,n);
            }
            if (q.size()<256) for (auto i:q) count[g(i)]=0;
            else std::memset(count,0,sizeof count);
        }
    }
};

struct Links {
    Word image[128]{};
    Links() { std::fill_n(image+1,127,~point(0)); }
    bool require(const Tails& u,const Tails& v,bool reverse) {
        for (int i=1;i<128;++i) {
            for (Word z=image[i];z;) {
                int j=z.pop();
                if (reverse ? !v.d[j].fits(u.d[i]) : !u.d[i].fits(v.d[j]))
                    image[i]^=point(j);
            }
            if (!image[i]) return false;
        }
        return true;
    }
    bool covers() const {
        int match[128]{};
        Word available;
        auto augment=[&](auto&& self,int u)->bool {
            for (Word w=image[u]&available;w;w&=available) {
                int v=w.pop();
                available^=point(v);
                if (!match[v] || self(self,match[v])) {
                    match[v]=u;
                    return true;
                }
            }
            return false;
        };
        for (int i=1;i<128;++i) {
            available=~point(0);
            if (!augment(augment,i)) return false;
        }
        return true;
    }
};

// 7. Unrestricted position search

// Full distance arrays are built only after the smaller tests.
// Cache the two most recent arguments in each worker.
using Full=std::vector<U8>;
Full costs7(Word w) {
    Full m(Q);
    for (U32 q=0;q<32768;++q) {
        int a[64],b[64];
        amplitudes(w.a^quad6[q],a); amplitudes(w.b^quad6[q],b);
        for (auto& v:a) v=std::abs(v);
        for (auto& v:b) v=std::abs(v);
        for (U32 s=0;s<64;++s) {
            int k=0;
            for (U32 j=0;j<64;++j) k=std::max(k,a[j]+b[s^j]);
            m[q+(s<<15)]=64-k;
        }
    }
    return m;
}
struct Atlas {
    Side side{{},Even};
    Full cost;
    List low,high;
    int least=64;
    void set(Side s) {
        if (!cost.empty() && side.w==s.w && side.kind==s.kind) return;
        side=s; cost=costs7(s.w);
        if (s.kind==Odd) for (auto& v:cost) ++v;
        if (s.kind==Marked) {
            auto c=costs7(s.w^point(s.p));
            for (int q=0;q<Q;++q) cost[q]=2*cost[q]-c[q];
        }
        least=*std::min_element(cost.begin(),cost.end());
        low.clear(); high.clear();
        for (int q=0;q<Q;++q) {
            if (cost[q]<=36) low.push_back(q);
            if (cost[q]>=54) high.push_back(q);
        }
    }
};

// Optional additional structure on the common covector space.
enum Common { Free, Moment, Leading };
Tensor invariant(Side s,Common which) {
    Tensor t{7,false};
    if (which==Free) return t;
    Word w=s.w;
    if (s.kind==Marked) w^=point(s.p);
    if (which==Leading) {
        if (w.weight()%2) w^=point(sum_points(w));
        else w^=image7(w);
    }
    while (w) {
        U32 x=w.pop();
        if (which==Moment) {
            for (U32 y=x;y;) t.m[0][take(y)]^=x;
        } else t.toggle(x);
    }
    return t;
}
struct Extra {
    Common which;
    Tensor a,b;
    Extra(Side u,Side v,Common k):which(k),a(invariant(u,k)),b(invariant(v,k)) {}
    int color(const Tensor& t,U32 x) const {
        if (which==Moment) return apply_map(t.m[0],x)!=0;
        return binary_rank(t.contract(x));
    }
    bool fits(const U32* s,const U32* t,U32 n,U32 x,U32 y) const {
        if (which==Free) return true;
        for (U32 i=1;i<n;i*=2) {
            if (which==Moment) {
                if (dot(apply_map(a.m[0],x),s[i])!=dot(apply_map(b.m[0],y),t[i])) return false;
            } else {
                U32 u=a.pair_at(x,s[i]),v=b.pair_at(y,t[i]);
                if (bool(u)!=bool(v)) return false;
                for (U32 j=1;j<i;j*=2) if (dot(u,s[j])!=dot(v,t[j])) return false;
            }
        }
        return true;
    }
};

struct FlagSearch {
    const Atlas &a,&b;
    Extra extra;
    List demand,offer;
    U32 x[128]{},y[128]{},source=0,target=0;
    Links links;
    Word allowed[128];
    struct Trial { U32 mask,need; };
    std::vector<Trial> tests[7];
    U32 gen[21]{};
    FlagSearch(const Atlas& u,const Atlas& v,Common k):
        a(u),b(v),extra(a.side,b.side,k),demand(u.low),offer(v.high) {
        if (demand.empty()) {
            offer.clear();
            for (U32 q=0;q<Q;++q) {
                if (a.cost[q]==a.least) demand.push_back(q);
                if (b.cost[q]+a.least>=90) offer.push_back(q);
            }
        }
    }

    // Favor a basis in whose first few spaces small costs occur.
    void prepare(const std::array<U8,128>& star) {
        Word span=point(0);
        Map basis{};
        for (int d=0;d<7;++d) {
            U32 n=bit(d),pick=0;
            U64 best=0;
            for (Word z=~span;z;) {
                U32 v=z.pop();
                U64 score=1;
                for (U32 i=0;i<n;++i) {
                    z&=~point(v^x[i]);
                    score+=U64(star[v^x[i]])<<25;
                    score+=U64(127-links.image[v^x[i]].weight())<<20;
                    if (i) {
                        U32 m=a.cost[source^wedge[x[i]][v]];
                        if (m<=44) score+=unit((44-m)*2);
                    }
                }
                if (score>best) { best=score; pick=v; }
            }
            basis[d]=pick;
            for (U32 i=0;i<n;++i) {
                x[n+i]=pick^x[i]; span|=point(x[n+i]);
            }
        }
        Chart local(inverse(basis,7),source,0);
        for (U32 q=0;q<Q;++q) if (q!=source && a.cost[q]<=44) {
            U32 mask=local(q);
            int d=1;
            while (mask>=bit(d*(d+1)/2)) ++d;
            tests[d].push_back({mask,90u-a.cost[q]});
        }
        for (auto& v:tests) std::sort(v.begin(),v.end(),[](auto p,auto q){return p.need>q.need;});
    }
    bool complete() const {
        Map L{};
        for (U32 i=1;i<128;++i) if (std::has_single_bit(x[i])) L[std::countr_zero(x[i])]=y[i];
        Chart g(L,source,target);
        for (U32 q=0;q<Q;++q) if (a.cost[q]+b.cost[g(q)]<90) return false;
        return true;
    }
    bool visit(int d,Word span,const std::vector<Perm>& group) {
        U32 n=bit(d);
        Word options=allowed[x[n]]&~span;
        for (U32 i=1;i<n && options;++i) {
            auto m=allowed[x[n+i]];
            if (~m) options&=shift7(m,y[i]);
        }
        int k=d*(d-1)/2;
        for (auto test:tests[d]) {
            if (!options) return false;
            U32 mask=test.mask,offset=target;
            for (U32 p=mask&(bit(k)-1);p;) offset^=gen[take(p)];
            const auto& row=wedge[y[mask>>k]];
            for (Word z=options;z;) {
                U32 v=z.pop();
                if (b.cost[offset^row[v]]<test.need) options^=point(v);
            }
        }
        while (options) {
            U32 v=options.pop();
            std::vector<Perm> sub;
            if (!group.empty()) options&=~orbit(v,group,sub,12);
            if (!extra.fits(x,y,n,x[n],v)) continue;
            for (U32 i=0;i<n;++i) y[n+i]=v^y[i];
            if (d==6) {
                if (complete()) return true;
            } else {
                for (int i=0;i<d;++i) gen[k+i]=wedge[y[bit(i)]][v];
                if (visit(d+1,span|shift7(span,v),sub)) return true;
            }
        }
        return false;
    }

    bool possible() {
        if (offer.size()<demand.size()) return false;
        if (!links.require(Tails(demand),Tails(offer),false)) return false;
        List other=b.low,against=a.high;
        if (other.empty()) {
            against.clear();
            for (U32 q=0;q<Q;++q) {
                if (b.cost[q]==b.least) other.push_back(q);
                if (a.cost[q]+b.least>=90) against.push_back(q);
            }
        }
        if (other.size()>against.size() || !links.require(Tails(against),Tails(other),true)) return false;
        source=*std::min_element(demand.begin(),demand.end(),[&](U32 i,U32 j){return a.cost[i]<a.cost[j];});
        if (demand.size()<=2048) {
            auto f=Graph7(demand).vertices();
            for (std::size_t i=0,best=0;i<demand.size();++i) {
                if (a.cost[demand[i]]<a.cost[demand[best]] ||
                    (a.cost[demand[i]]==a.cost[demand[best]] && f[i]>f[best])) best=i;
                source=demand[best];
            }
        }
        std::array<U8,128> need{};
        U32 degree0=0;
        for (auto q:demand) if (ranks[q^source]==2) {
            ++degree0;
            for (auto j:directions[q^source]) ++need[j];
        }
        if (extra.which!=Free) {
            int col[128];
            for (int j=1;j<128;++j) col[j]=extra.color(extra.b,j);
            for (int i=1;i<128;++i) {
                int c=extra.color(extra.a,i);
                for (int j=1;j<128;++j) if (c!=col[j]) links.image[i]&=~point(j);
            }
        }
        if (!links.covers()) return false;
        prepare(need);
        auto group=symmetries_of(b.side.w);
        std::unordered_set<U32> seen;
        for (auto r:offer) {
            if (seen.contains(r)) continue;
            std::vector<Perm> sub;
            if (!group.empty()) label_orbit(r,group,seen,sub);
            int sum=b.cost[r]+a.cost[source];
            if (sum<90 || (extra.which==Moment && sum%4!=2)) continue;
            target=r;
            U32 h[128]{},degree=0;
            for (auto q:offer) if (ranks[q^r]==2) {
                ++degree;
                for (auto i:directions[q^r]) ++h[i];
            }
            if (degree<degree0) continue;
            Word masks[64]{};
            for (int i=1;i<128;++i) masks[h[i]]|=point(i);
            for (int i=62;i>0;--i) masks[i]|=masks[i+1];
            masks[0]=~Word{};
            bool ok=true;
            for (int i=1;i<128;++i) {
                allowed[i]=links.image[i]&masks[need[i]];
                if (!allowed[i]) ok=false;
            }
            if (ok && visit(0,point(0),sub)) return true;
        }
        return false;
    }
};

// 7. Indexing the comparisons

// The indexed host offers its high and top sets. The guest must
// cover the host's low and bottom sets, so reverse those two orders.
Features describe(const List& q) {
    if (q.size()>4096) {
        Features all; all.x.fill(127);
        return all;
    }
    return Graph7(q).features();
}
struct Key {
    std::array<U32,4> n{};
    Features f[4];
    void include(const Key& k) {
        for (int i=0;i<4;++i) {
            n[i]=std::max(n[i],k.n[i]);
            for (int j=0;j<Features::N;++j)
                f[i].x[j]=std::max(f[i].x[j],k.f[i].x[j]);
        }
    }
    bool fits(const Key& b) const {
        for (int i=0;i<4;++i) if (n[i]>b.n[i]) return false;
        for (int i=0;i<4;++i) if (!f[i].fits(b.f[i])) return false;
        return true;
    }
    Key()=default;
    Key(const Ends& e,bool host) {
        const List* v[]={&e.hi,&e.bottom,&e.lo,&e.top};
        for (int i=0;i<4;++i) {
            auto& w=*v[host?i:(i^2)];
            n[i]=w.size();
            f[i]=describe(w);
            if (i==1 || i==2) {
                n[i]=~n[i];
                f[i].reverse_order();
            }
        }
    }
    U8 coordinate(int i,bool first) const {
        constexpr int test[][2]={{0,0},{0,2},{1,0},{0,3},{0,4},{0,7},
                                 {0,10},{3,0},{2,0},{2,3},{2,10},{2,25}};
        return f[test[i][0]^(first?0:2)].x[test[i][1]];
    }
};
struct Entry {
    Key key;
    Side side;
    List labels,other;
    Entry(Side s,Ends e,bool isA,Common mode,bool host=true)
        :key(e,host),side(s),labels(isA?std::move(e.hi):std::move(e.lo)) {
        if (mode!=Free) other=isA?std::move(e.lo):std::move(e.hi);
    }
};
using Entries=std::vector<Entry>;

struct Index {
    struct Node {
        Key high;
        U32 lo=0,hi=0,left=0,right=0;
    };
    bool first;
    std::span<const Entry> data;
    List ix;
    std::vector<Node> nodes;
    U32 build(U32 p,U32 e,int depth) {
        U32 i=nodes.size();
        nodes.emplace_back();
        if (e-p<=12) {
            auto& t=nodes[i];
            t.lo=p; t.hi=e;
            for (U32 j=p;j<e;++j) t.high.include(data[ix[j]].key);
            return i;
        }
        U32 count[12][128]{};
        for (U32 j=p;j<e;++j) for (int k=0;k<12;++k)
            ++count[k][data[ix[j]].key.coordinate(k,first)];
        int u=0,v=0;
        U64 best=0;
        for (int k=0;k<12;++k) {
            U64 n=0;
            for (int h=0;h<128;++h) {
                n+=count[k][h];
                U64 gain=n*(e-p-n)*(k==2?7:k<3?4:k<8?2:1);
                if (gain>best) { best=gain; u=k; v=h; }
            }
        }
        U32 mid=std::partition(ix.begin()+p,ix.begin()+e,[&](U32 j){
            return data[j].key.coordinate(u,first)<=v;
        })-ix.begin();
        if (std::min(mid-p,e-mid)<1+(e-p)/32 || depth>=50) mid=p+(e-p)/2;
        U32 l=build(p,mid,depth+1),r=build(mid,e,depth+1);
        auto& t=nodes[i];
        t.left=l; t.right=r;
        t.high=nodes[l].high; t.high.include(nodes[r].high);
        return i;
    }
    void finish() {
        check(data.size()<bit(30));
        ix.resize(data.size());
        std::iota(ix.begin(),ix.end(),0);
        build(0,ix.size(),0);
    }
    template<class F> bool visit(const Key& k,F emit,U32 i=0) const {
        auto& t=nodes[i];
        if (!k.fits(t.high)) return false;
        if (t.left) return visit(k,emit,t.left) || visit(k,emit,t.right);
        for (U32 j=t.lo;j<t.hi;++j) {
            auto& r=data[ix[j]];
            if (k.fits(r.key) && emit(r)) return true;
        }
        return false;
    }
};

void decide(const Entry& a,const Entry& b,Common extra) {
    if (!Small{b.labels,a.labels}.possible()) return;
    if (extra!=Free) {
        Links links;
        if (!a.other.empty() && !links.require(Tails(a.other),Tails(b.other),false)) return;
        if (!b.labels.empty() && !links.require(Tails(a.labels),Tails(b.labels),true)) return;
        if (!links.covers()) return;
    }
    thread_local Atlas u,v;
    u.set(a.side); v.set(b.side);
    bool reverse=symmetries.contains(a.side.w) ||
                 (extra!=Leading && u.low.empty() && !v.low.empty());
    check(!FlagSearch(reverse?v:u,reverse?u:v,extra).possible());
}

// 7. Comparing entire lists

// Host rows are partitioned solely to parallelize construction.
// isA says whether the host is the first argument of decide.
struct Bank {
    bool isA,paired=false;
    Common extra;
    Entries storage;
    std::vector<Index> trees;
    Key bound;
    Bank(bool a,Common e):isA(a),extra(e) {}
    void build(Entries v) {
        std::size_t n=v.size();
        if (!n) return;
        std::size_t blocks=std::min<std::size_t>(64,1+n/65536);
        storage=std::move(v);
        trees.resize(blocks);
        parallel(blocks,[&](std::size_t i){
            auto& t=trees[i];
            std::size_t b=i*n/blocks,e=(i+1)*n/blocks;
            t.first=isA;
            t.data=std::span<const Entry>(storage).subspan(b,e-b);
            t.finish();
        });
        for (auto& t:trees) bound.include(t.nodes[0].high);
    }

    void compare(Side s,Ends e) const {
        Entry row(s,std::move(e),!isA,extra,false);
        auto test=[&](const Entry& r){
            if (paired && row.side.w<r.side.w) return false;
            if (isA) decide(r,row,extra);
            else decide(row,r,extra);
            return false;
        };
        for (auto& t:trees) t.visit(row.key,test);
    }
    void query(Side s) const {
        if (trees.empty()) return;
        Ends e;
        e.lower_end(s);
        if (e.d<34) return;
        // Test a lower bound for the full request, using only
        // the two known low sets in the guest.
        Key k;
        k.n[0]=e.lo.size(); k.n[3]=e.bottom.size();
        if (!k.fits(bound)) return;
        k.f[0]=describe(e.lo);
        k.f[3]=describe(e.bottom);
        if (std::none_of(trees.begin(),trees.end(),[&](auto& t){return t.visit(k,[](const Entry&){return true;});})) return;
        e.upper_end(s);
        compare(s,std::move(e));
    }
};

template<class F> void blocks(std::span<const Word> w,F fn,std::size_t step=128) {
    parallel((w.size()+step-1)/step,[&](std::size_t k){
        fn(k*step,std::min((k+1)*step,w.size()));
    });
}

void cross(const Words& first,Kind a,const Words& second,Kind b,Common extra) {
    if (first.empty() || second.empty()) return;
    bool left=first.size()<=second.size() || b==Marked;
    std::span<const Word> pool(left?first:second);
    auto& guest=left?second:first;
    // Limit the resident index. Each guest sees every host block.
    while (!pool.empty()) {
        auto host=pool.first(std::min<std::size_t>(pool.size(),bit(25)));
        pool=pool.subspan(host.size());
        Bank bank(left,extra);
        bank.paired=(&first==&second && a==b);
        Entries v;
        v.reserve(host.size());
        std::mutex guard;
        blocks(host,[&](std::size_t i,std::size_t end){
            Entries rows;
            for (;i<end;++i) {
                Side s(host[i],left?a:b);
                rows.emplace_back(s,Ends(s),left,extra);
            }
            std::lock_guard lock(guard);
            for (auto& e:rows) v.emplace_back(std::move(e));
        });
        bank.build(std::move(v));
        parallel(guest.size(),[&](std::size_t i){ bank.query({guest[i],left?b:a}); });
    }
}

// 8. Triangle of rank-four contractions

// In the residue-two triangle take the two sides of distance at
// least 36. The remaining cut has one side B|C.
void triangle(const Words& v) {
    Entries rows;
    Bank high(true,Moment);
    for (auto w:v) {
        Side s(w,Even);
        rows.emplace_back(s,Ends(s),true,Moment);
    }
    high.build(std::move(rows));
    auto reject=[&](U64,U64 b,U64 c){
        Word w{b,c};
        if (sum_points(w) || rank7(w)!=4) return true;
        int d=Spectrum(w,0).d;
        if (d>=36) {
            Boundary e;
            upper(w,56,e);
            return e.high.empty();
        }
        if (d==34) high.query(Side(w,Even));
        return true;
    };
    std::vector<Sections> groups(six.size());
    for (auto s:sections(v)) groups[s.group].push_back(s);
    for (U32 j=0;j<groups.size();++j) if (!groups[j].empty())
        check(compare_sections(j,groups[j],reject).empty());
}

// 8. A quartic cut

// Both sides of the corrected quintic are quartics here. Costs
// on each of them have a fixed residue modulo four.
void quartic_case(const Words& v,const Words& o) {
    Words q[2],m[2];
    for (auto w:v) q[w.weight()%4/2].push_back(w);
    for (auto w:o) {
        Word u=w^point(sum_points(w));
        m[u.weight()%4/2].push_back(w);
    }
    cross(q[0],Even,q[1],Even,Moment);
    for (int i=0;i<2;++i) cross(q[i],Even,m[i],Marked,Moment);
}

// 8. A quartic changed at three points

// For the three changes of a quartic, the corrected leading
// tensors must agree. Group by an invariant before comparisons.
U32 signature(Word w) {
    auto t=invariant({w,Even},Leading);
    U32 s=0;
    for (U32 i=1;i<128;++i) s+=bit(4*binary_rank(t.contract(i)));
    return s;
}
using Families=std::map<U32,Words>;
Families separate(const Words& v) {
    Families out;
    std::mutex guard;
    blocks(v,[&](std::size_t i,std::size_t end){
        Families parts;
        for (;i<end;++i) parts[signature(v[i])].push_back(v[i]);
        std::lock_guard lock(guard);
        for (auto& [k,w]:parts) {
            Words& p=out[k];
            p.insert(p.end(),w.begin(),w.end());
        }
    },2048);
    return out;
}
void three_changes(const Words& one,const Words& two) {
    auto b=separate(one),a=separate(two);
    for (auto& [k,v]:a) cross(v,Even,b[k],Odd,Leading);
}

// 8. The comparisons at rank four
struct Pointed {
    Pool unrestricted,to_high;
    void divide(Pool& src) {
        src.pack();
        parallel(Pool::parts,[&](std::size_t i){
            Batch a{unrestricted},b{to_high};
            for (Word w:src.bin[i]) {
                Side s(w,Marked);
                Spectrum f(w,35);
                List k;
                for (auto r:f.level[33]) {
                    check(r.r.at(s.p));
                    k.push_back(r.q);
                }
                for (auto r:f.level[35]) if (!r.r.at(s.p)) k.push_back(r.q);
                if (k.empty()) a.add(w);
                else if (k.size()<=12 && dimension(k)<=5) b.add(w);
                Boundary h;
                upper(w,55,h);
                std::size_t n=0;
                for (auto q:h.high) n+=s.cost(q)>=56;
                // A marked side has at least three bottom labels
                // per top label. This excludes a partner at 34.
                check(3*n<=k.size());
            }
            Words().swap(src.bin[i]);
            a.flush(); b.flush();
        });
    }
};

// Rank-four words attaining 56 from a pair of centered sections.
Words centered34(Pool& src) {
    Pool keep;
    parallel(Pool::parts,[&](std::size_t i){
        Batch a{keep};
        for (Word w:src.bin[i]) {
            Spectrum s(w,34);
            check(s.d>=34 && rank7(w)==4);
            Boundary h;
            upper(w,56,h);
            std::size_t n=h.high.size();
            check(n && n<=32 && dimension(h.high)<=11);
            auto& low=s.level[34];
            if (s.d>34) continue;
            check(n<=2*low.size());
            if (low.size()<=32 && low.size()<=2*n) {
                Colors color;
                for (auto& r:low) color.add(r.r);
                a.add(canonical(w,color));
            }
        }
        Words().swap(src.bin[i]);
        a.flush();
    });
    return compress(keep.collect());
}

void rank_four(Pool& large,Pointed& p) {
    large.pack();
    Words v=compress(large.collect()),high;
    for (auto w:v) {
        Boundary e;
        upper(w,56,e);
        if (!e.high.empty()) {
            check(e.high.size()<=12 && dimension(e.high)<=5);
            high.push_back(w);
        }
    }

    // Corrected residue two.
    cross(v,Even,v,Even,Moment);
    triangle(high);

    // Corrected residue zero.
    cross(v,Even,compress(p.unrestricted.collect()),Marked,Moment);
    cross(high,Even,compress(p.to_high.collect()),Marked,Moment);
}

// 6, 9. Odd words with a cost of 55

// Keep the positive odd words at distance 35, grouping by rank.
int required(int k) { return k==3?19:k==5?14:18; }
int capacity(int k) { return k==3?4:k==5?2:1; }

void positives(Pool& src,Lists& out) {
    parallel(Pool::parts,[&](std::size_t i){
        Batch b3{out.positive[3]},b5{out.positive[5]},b7{out.positive[7]},rare{out.rareO};
        for (Word w:src.bin[i]) {
            int k=rank7(w);
            check(k==3 || k==5 || k==7);
            Spectrum s(w,35);
            check(s.d>=35);
            if (s.d>35) continue;
            auto& rows=s.level[35];
            auto h=screen_tail(w);
            check(!h.high.empty());
            Colors c;
            for (auto& row:rows) c.add(row.r);
            auto& b=k==3 ? b3 : k==5 ? b5 : b7;
            bool special=rows.size()<std::size_t(required(k)) || h.high.size()>std::size_t(capacity(k));
            (special?rare:b).add(canonical(w,c));
        }
        Words().swap(src.bin[i]);
        b3.flush(); b5.flush(); b7.flush(); rare.flush();
    });
}

// Classify the even words. All those attaining 56 have a separate
// generator. The global even test needs only exceptional words.
void screen(Pool& src,Pool& rare,int k,bool d34) {
    src.pack();
    parallel(Pool::parts,[&](std::size_t i){
        Batch exceptional{rare};
        Words keep;
        int n=d34?std::min(k>2?required(k-1):128,k<8?required(k+1):128):5;
        for (auto w:src.bin[i]) {
            if (!d34 && k<=4 && Spectrum(w,0).d>36) {
                exceptional.add(w);
                continue;
            }
            Boundary h=screen_tail(w);
            if (!h.peak.empty() || h.high.size()<std::size_t(n)) continue;
            if (!d34 && (h.high.size()>32 || !spread(h.high)))
                exceptional.add(w);
            else keep.push_back(w);
        }
        exceptional.flush();
        src.bin[i].swap(keep);
    });
}

void adjacent(Lists& out) {
    for (bool d34:{true,false}) {
        auto v=d34?out.v34:out.v36;
        for (int k:{2,4,6,8}) screen(v[k],out.rareV,k,d34);
        Words prev=v[2].collect();
        for (int k:{3,5,7}) {
            Words next=v[k+1].collect();
            prev.insert(prev.end(),next.begin(),next.end());
            Pool& src=d34?out.positive[k]:out.ordinary[k];
            src.pack();
            cross(prev,Even,src.collect(),Odd,Free);
            prev=std::move(next);
        }
    }
    out.rareO.pack();
    peel(out.rareO.collect(),true);
}

// Each invocation constructs all its inputs.
void verify(int part) {
    init_labels();
    if (part==0) { lower(); return; }
    if (part==1) { marked_classes(); return; }
    init_geometry();
    init_six();
    if (part==6) {
        auto [even,odd]=anchors();
        Pool corrected;
        joins(even,even,corrected);
        auto small=centered34(corrected);
        cross(small,Even,small,Even,Moment);
        return;
    }
    auto parents=quartics();
    auto lists=std::make_unique<Lists>();
    auto& out=*lists;
    if (part<=4) {
        for (auto& p:parents) symmetries.emplace(p.f,p.aut);
        parallel(parents.size(),[&](std::size_t i){
            auto& p=parents[i];
            Spectrum s(p.f,36);
            if (part==2 && s.d>=34) {
                Words w{p.f};
                out.quartic.append(w);
            }
            if (part==2) frames<32,1>(p,s,out);
            else {
                frames<34,1>(p,s,out);
                frames<32,2>(p,s,out,part==3?UINT32_MAX:0);
            }
        });
        auto one=out.one.collect();
        if (part==2) quartic_case(out.quartic.collect(),one);
        else {
            auto& p=part==3?out.v34[2]:out.v36[2];
            p.pack();
            three_changes(one,p.collect());
        }
        return;
    }
    init_switches();
    int line=part-8;
    parallel(parents.size(),[&](std::size_t i){
        if (!on_line(line,i)) return;
        auto& p=parents[i];
        Spectrum s(p.f,44);
        if (part==5) frames<28,5>(p,s,out);
        else if (part==7) {
            frames<32,2>(p,s,out,0);
            frames<30,4,6>(p,s,out,0);
            frames<28,8>(p,s,out);
        } else {
            frames<32,2,3>(p,s,out);
            frames<30,4,5,6>(p,s,out);
            frames<28,7,8>(p,s,out);
        }
    });
    if (part==5) {
        Pointed p;
        p.divide(out.marked);
        rank_four(out.centered36,p);
        return;
    }
    init_cutoffs();
    auto [even,odd]=anchors();
    if (part==7) {
        Pool v;
        joins(odd,odd,v);
        auto high=v.collect();
        for (auto w:high) check(rank7(w)!=2);
        out.rareV.append(high);
        for (int k:{2,4,6,8}) screen(out.v36[k],out.rareV,k,false);
        out.rareV.pack();
        peel(out.rareV.collect(),false);
    } else {
        Pool o;
        joins(even,odd,o,line);
        positives(o,out);
        adjacent(out);
    }
}

U32 number(const char* s) {
    U32 n=0;
    check(*s);
    for (;*s;++s) {
        check(*s>='0' && *s<='9');
        U32 d=*s-'0';
        check(n<=(UINT32_MAX-d)/10);
        n=10*n+d;
    }
    return n;
}
int main(int argc,char** argv) {
    try {
        check(argc==3);
        U32 part=number(argv[1]);
        workers=number(argv[2]);
        check(part<1000 && workers>0);
        verify(part);
        std::cout<<"OK\n";
        return 0;
    } catch (...) {
        std::cout<<"FAIL\n";
        return 1;
    }
}
