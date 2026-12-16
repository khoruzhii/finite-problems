// Finite checks for the proof that the covering radius of RM(6,10) is 32.
// C++20 program by Kirill Khoruzhii, Dec 16 2026, v1.
//
// Build: g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 -fopenmp rm610.cpp -o rm610
// Usage: OMP_NUM_THREADS=96 OMP_STACKSIZE=32M ./rm610
// Prints OK or FAIL. See rm610.md for the proof.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>
#include <omp.h>
using namespace std;
using U8 = uint8_t;
using U16 = uint16_t;
using U32 = uint32_t;
using U64 = uint64_t;
using Word = vector<int>;             // ordinary point numbers
using Rows = array<int,11>;           // bit 0 denotes the constant reader
constexpr int bit(int i) { return 1 << i; }
int low(int x) { return countr_zero(unsigned(x)); }
int parity(int x) { return popcount(unsigned(x)) & 1; }
int point(int x) { return 2*x+1; }
[[noreturn]] void fail() {
    static atomic_flag first;
    if (!first.test_and_set()) {
        cout << "FAIL" << endl;
        _Exit(1);
    }
    while (first.test()) {}
    _Exit(1);
}
void check(bool b) { if (!b) fail(); }

template<class A> int sumRows(const A& a,int x) {
    int b=0;
    for (;x;x&=x-1) b^=a[low(x)];
    return b;
}
bool insertRow(Rows& piv,int x) {
    while (x) {
        int& y=piv[low(x)];
        if (!y) { y=x; return true; }
        x^=y;
    }
    return false;
}
int rankOf(const Rows& a,int d) {
    int r=0;
    Rows piv{};
    for (int i=0;i<d;i++) r+=insertRow(piv,a[i]);
    return r;
}
Word kernel(const Rows& a,int d) {
    Word out;
    Rows piv{},lift{};
    for (int i=0;i<d;i++) {
        int x=a[i],y=bit(i);
        while (x) {
            int k=low(x);
            if (!piv[k]) { piv[k]=x; lift[k]=y; break; }
            x^=piv[k]; y^=lift[k];
        }
        if (!x) out.push_back(y);
    }
    return out;
}
Rows inverse(const Rows& a,int d) {
    Rows b=a,c{};
    for (int i=0;i<d;i++) c[i]=bit(i);
    for (int i=0;i<d;i++) {
        int k=i;
        while (k<d && !(b[k]&bit(i))) ++k;
        check(k<d);
        swap(b[k],b[i]); swap(c[k],c[i]);
        for (int j=0;j<d;j++) if (i!=j && (b[j]&bit(i))) {
            b[j]^=b[i]; c[j]^=c[i];
        }
    }
    return c;
}
int readPoint(const Rows& a,int d,int p) {
    int v=0;
    for (int i=0;i<d;i++) v|=parity(a[i]&p)<<i;
    return v;
}
struct Tensor {
    Rows m[11]{};
    void toggle(int x) {
        int p=point(x);
        for (int i=p;i;i&=i-1)
            for (int j=p;j;j&=j-1) m[low(i)][low(j)]^=p;
    }
    // Set an independent moment by its square-free monomial mask.
    void flip(int mask) {
        int s=2*mask+1;
        for (int i=s;i;i&=i-1) for (int j=s;j;j&=j-1)
            for (int k=s;k;k&=k-1)
                if (((i&-i)|(j&-j)|(k&-k)|1)==s) m[low(i)][low(j)]^=k&-k;
    }
    Rows cut(int y) const {
        Rows g{};
        for (;y;y&=y-1) {
            auto& row=m[low(y)];
            for (int i=0;i<11;i++) g[i]^=row[i];
        }
        return g;
    }
    int pairAt(int x,int y) const {
        int p=0;
        for (;x;x&=x-1) p^=sumRows(m[low(x)],y);
        return p;
    }
    Tensor restrictTo(const Rows& a,int d) const {
        Tensor b;
        for (int i=0;i<d;i++) for (int j=0;j<=i;j++)
            b.m[i][j]=b.m[j][i]=readPoint(a,d,pairAt(a[i],a[j]));
        return b;
    }
    bool operator==(const Tensor&) const = default;
};
Tensor moments(const Word& w) {
    Tensor t;
    for (int x:w) t.toggle(x);
    return t;
}
template<class T> void walsh(T* a,int n) {
    for (int h=1;h<n;h*=2) for (int k=0;k<n;k+=2*h)
        for (int i=k;i<k+h;i++) {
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
// For a proper cut y, e+y belongs to the kernel. Delete one index
// on which it is nonzero and pack the remaining eight rows.
U64 deleteIndex(const Rows& g,int k) {
    U64 a=0;
    for (int i=8;i>=0;i--) if (i!=k)
        a=(a<<8)|((g[i]&(bit(k)-1))|((g[i]>>(k+1))<<k));
    return a;
}
int byteRank(U64 x) {
    int r=0;
    for (int i=0;i<8;i++) {
        r+=x!=0;
        int pos=countr_zero(x|(U64(1)<<63));
        U64 rows=(x>>(pos&7))&0x0101010101010101ULL;
        x^=rows*((x>>(pos&56))&255);
    }
    return r;
}
void ranksEight(const Tensor& t,U8* r) {
    U64 mats[512]{};
    for (int j=1;j<=8;j++) {
        U64 g=deleteIndex(t.m[j],0);
        for (int i=0;i<bit(j);i+=2) mats[i+bit(j)]=mats[i]^g;
    }
    for (int k=1;k<=8;k++) {
        int base=bit(k)+1;
        mats[base]=deleteIndex(t.m[k],k)^deleteIndex(t.m[0],k);
        for (int j=1;j<k;j++) {
            U64 g=deleteIndex(t.m[j],k);
            for (int i=0;i<bit(j);i+=2) mats[base+i+bit(j)]=mats[base+i]^g;
        }
    }
    for (int i=0;i<512;i++) r[i]=byteRank(mats[i]);
    r[1]=rankOf(t.m[0],9);
}

struct Colors {
    U32 c[1024]{};
    U64 paint(const U8* ranks,int n) {
        static const auto weight=[] {
            array<U32,16> a{};
            mt19937 gen(3108);
            for (auto& x:a) x=gen();
            return a;
        }();
        for (int i=0;i<n;i++) c[i]=weight[ranks[i]];
        walsh(c,n);
        U64 key=0;
        for (int i=0;i<n;i++) {
            U32 x=c[i] ^ U32(i&1)*0xad231b09u;
            x=(x^(x>>16))*0x7feb352du;
            x=(x^(x>>15))*0x846ca68bu;
            c[i]=x^(x>>16);
            key+=U64(c[i])*c[i];
        }
        walsh(c,n);
        U64 extra=0;
        for (int i=0;i<n;i++) {
            c[i]^=weight[ranks[i]];
            extra+=U64(c[i])*c[i];
        }
        return key^mix(extra);
    }
    U64 build(const Tensor& t,int d) {
        U8 r[1024]{};
        if (d==9) ranksEight(t,r);
        else for (int i=0;i<bit(d);i++) r[i]=rankOf(t.cut(i),d);
        return paint(r,bit(d));
    }
};

struct Match {
    const Tensor &a,&b;
    const Colors &ca,&cb;
    int d;
    Rows u{},v{};
    int us[1024]{},vs[1024]{},head[2048]{},link[1024]{};
    bool occupied[1024]{};
    int effort=0;
    bool strong=false;
    // At symmetric inputs also compare all linear relations between
    // products of the chosen readers. The products live in the dual.
    bool compatible(int k) {
        Rows piv{},mate{},dual{};
        for (int i=0;i<=k;i++) for (int j=0;j<=i;j++) {
            int x=a.pairAt(u[i],u[j]),y=b.pairAt(v[i],v[j]);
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
    bool extend(int k) {
        if (!strong && ++effort>100) return false;
        if (k==d) return true;
        int n=bit(k);
        for (int z=head[ca.c[u[k]]&2047];z;z=link[z]) {
            if (!strong && effort>100) return false;
            if (occupied[z]) continue;
            if ((z&1) && b.m[0]==Rows{}) continue;
            bool ok=true;
            for (int i=0;i<n;i++)
                if (ca.c[u[k]^us[i]]!=cb.c[z^vs[i]]) { ok=false; break; }
            if (!ok) continue;
            v[k]=z;
            for (int i=0;i<=k && ok;i++) {
                int x=a.pairAt(u[k],u[i]),y=b.pairAt(z,v[i]);
                if ((!x)!=(!y)) ok=false;
                for (int j=0;j<=i;j++) if (parity(x&u[j])!=parity(y&v[j])) ok=false;
                // Repeated occurrences of the new reader follow from Booleanity.
            }
            if (!ok) continue;
            if (strong && !compatible(k)) continue;
            for (int i=0;i<n;i++) occupied[vs[n+i]=vs[i]^z]=true;
            if (extend(k+1)) return true;
            for (int i=n;i<2*n;i++) occupied[vs[i]]=false;
        }
        return false;
    }
    // Return readers of b on which its moments agree with standard a.
    bool run(Rows* map=nullptr) {
        if ((a.m[0][0]^b.m[0][0])&1) return false;
        int size[2048]{};
        for (int i=bit(d)-1;i>=2;i--) {
            int h=cb.c[i]&2047; ++size[h]; link[i]=head[h]; head[h]=i;
        }
        u[0]=v[0]=1; us[0]=vs[0]=0; us[1]=vs[1]=1;
        occupied[0]=occupied[1]=true;
        Rows piv{}; insertRow(piv,1);
        int k=1;
        for (int bnd=1;k<d;bnd*=2) for (int i=2;i<bit(d)&&k<d;i++) {
            int count=size[ca.c[i]&2047];
            if (count==0) return false;
            if (count<=bnd && insertRow(piv,i)) {
                u[k]=i;
                for (int j=0;j<bit(k);j++) us[bit(k)+j]=us[j]^i;
                ++k;
            }
        }
        if (!extend(1)) {
            if (strong || effort<=100) return false;
            auto refine=[&](const Tensor& t,Colors c) {
                int n=bit(d);
                Colors dual=c;
                walsh(dual.c,n);
                for (int j=0;j<n;j++)
                    dual.c[j]=mix(dual.c[j]+U64(j==0)*bit(20));
                Colors out{};
                for (int i=0;i<n;i++) {
                    Rows g=t.cut(i);
                    int p=0;
                    U64 s=0;
                    for (int j=0;j<n;j++) {
                        if (j) p^=g[low(j)];
                        int y=j^(j>>1);
                        s+=mix(U64(c.c[y])<<32 | (dual.c[p]^c.c[i^y]));
                    }
                    out.c[i]=c.c[i]^mix(s);
                }
                return out;
            };
            auto x=refine(a,ca),y=refine(b,cb);
            Match hard{a,b,x,y,d};
            hard.strong=true;
            return hard.run(map);
        }
        if (map) {
            auto w=inverse(u,d);
            for (int i=0;i<d;i++) (*map)[i]=sumRows(v,w[i]);
        }
        return true;
    }
};
bool equivalent(const Tensor& a,const Tensor& b,int d,Rows* map=nullptr) {
    Colors ca,cb;
    if (ca.build(a,d)!=cb.build(b,d)) return false;
    return Match{a,b,ca,cb,d}.run(map);
}

// Exhaustion in dimension eight by point additions.
namespace Eight {
struct Entry {
    Tensor t;
    Colors colors;
    Word word;
    Entry *next;
    U64 key;
};
constexpr int shards=4096;
struct Shard {
    omp_lock_t lock;
    unordered_map<U64,Entry*> bucket;
    vector<Entry*> fresh;
    Shard() { omp_init_lock(&lock); }
} table[shards];
vector<Entry*> catalogue;

void insert(const Word& w,const Tensor& t,const Colors& c,U64 key) {
    auto& h=table[key%shards];
    omp_set_lock(&h.lock);
    auto& first=h.bucket[key];
    Entry* p=first;
    while (p && !Match{t,p->t,c,p->colors,9}.run()) p=p->next;
    if (!p) {
        first=new Entry{t,c,w,first,key};
        h.fresh.push_back(first);
    } else if (p->word.size()==w.size() && w<p->word) {
        // Only children of the current level can be replaced.
        p->word=w; p->t=t; p->colors=c;
    }
    omp_unset_lock(&h.lock);
}
void children(const Entry& parent) {
    // All contractions for all point additions, by the rank-one rule.
    alignas(64) U8 ranks[256][512];
    for (int y=0;y<512;y++) {
        Rows a=parent.t.cut(y),piv{};
        int r=0,span[512]={};
        for (int i=0;i<9;i++) if (insertRow(piv,a[i])) {
            for (int k=0;k<bit(r);k++) span[bit(r)+k]=span[k]^a[i];
            ++r;
        }
        for (int x=0;x<256;x++) ranks[x][y]=r+parity(point(x)&y);
        for (int k=0;k<bit(r);k++) if (span[k]&1)
            ranks[span[k]>>1][y]=r-1;
    }
    Word w=parent.word;
    w.push_back(0);
    for (int x=0;x<256;x++) {
        Tensor t=parent.t;
        t.toggle(x); w.back()=x;
        Colors c;
        U64 key=c.paint(ranks[x],512);
        insert(w,t,c,key);
    }
}
void generate() {
    Colors c;
    Tensor z;
    U64 key=c.build(z,9);
    insert({},z,c,key);
    for (;;) {
        size_t start=catalogue.size();
        for (auto& h:table) {
            catalogue.insert(catalogue.end(),h.fresh.begin(),h.fresh.end());
            h.fresh.clear();
        }
        if (start==catalogue.size()) break;
        sort(catalogue.begin()+start,catalogue.end(),[](auto p,auto r) {
            if (p->key!=r->key) return p->key<r->key;
            return p->word<r->word;
        });
        #pragma omp parallel for schedule(dynamic)
        for (size_t i=start;i<catalogue.size();i++) children(*catalogue[i]);
    }
}
// Return an actual minimum word. The map acts on the reader arguments.
bool solve(const Tensor& t,int budget,Word& w) {
    Colors c;
    U64 key=c.build(t,9);
    const auto& h=table[key%shards].bucket;
    auto it=h.find(key); check(it!=h.end());
    for (auto p=it->second;p;p=p->next) {
        Rows map{};
        if (int(p->word.size())>budget) continue;
        if (!Match{t,p->t,c,p->colors,9}.run(&map)) continue;
        w=p->word;
        for (int& x:w) x=readPoint(map,9,point(x))>>1;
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
int cost(const Rows& g,int d) {
    int r=rankOf(g,d);
    return r+2*(r && !g[0]);
}
void toggleGram(Rows& g,int p) {
    for (int i=p;i;i&=i-1) g[low(i)]^=p;
}
struct Cut {
    int d,y;
    Rows gram,base{},lift{};
    Tensor projection;
    Cut(const Tensor& t,int dim,int tag): d(dim),y(tag),gram(t.cut(tag)) {
        int k=0;
        for (int i=0;i<d;i++) if (i!=low(y&~1)) base[k++]=bit(i);
        base[k]=y;
        lift=inverse(base,d);
        projection=t.restrictTo(base,d-1);
    }
    int drop(int x) const { return readPoint(base,d-1,point(x))>>1; }
    Tensor residual(const Word& w) const {
        Tensor r=projection;
        for (int x:w) r.toggle(drop(x));
        return r;
    }
    Word combine(Word w,const Word& bottom) const {
        for (int x:bottom) w.push_back(readPoint(lift,d,point(x))>>1);
        return w;
    }
    Word sample(mt19937& gen) const {
        // A bounded search for a suitable column, with deterministic fallback.
        auto choose=[&](int size,auto column,auto allowed) {
            for (int i=0;i<64;i++) {
                int p=column(gen()%size);
                if (allowed(p)) return p;
            }
            for (int x=0;x<size;x++) if (allowed(column(x))) return column(x);
            fail();
        };
        Word w;
        Rows g=gram;
        if (!g[0] && rankOf(g,d)) {
            int p=choose(bit(d-1),point,[&](int x) { return parity(x&y); });
            w.push_back(p>>1); toggleGram(g,p);
        }
        while (g[0]) {
            int p=choose(bit(d),[&](int x) { return sumRows(g,x); },[&](int x) {
                return (x&1) && (x!=g[0] || rankOf(g,d)==1);
            });
            w.push_back(p>>1); toggleGram(g,p);
        }
        return w;
    }
};
Word cheapSides(const Tensor& t,int d,int excess=0) {
    Word sides;
    int best=20;
    for (int y=2;y<bit(d);y++) best=min(best,cost(t.cut(y),d));
    for (int y=2;y<bit(d);y++) if (cost(t.cut(y),d)<=best+excess) sides.push_back(y);
    return sides;
}
bool literal(const Tensor& t,const Word& w,int b) {
    return int(w.size())<=b && moments(w)==t;
}
bool sampleNine(const Tensor& t,int b,int trials,mt19937& gen,Word& result) {
    auto sides=cheapSides(t,10,trials>32 ? 2 : 0);
    for (int i=0;i<trials;i++) {
        Cut c(t,10,sides[gen()%sides.size()]);
        Word w=c.sample(gen);
        Word z;
        if (int(w.size())<=b && Eight::solve(c.residual(w),b-int(w.size()),z)) {
            result=c.combine(w,z); check(literal(t,result,b)); return true;
        }
    }
    return false;
}
bool sampleTen(const Tensor& t,int b,int trials,mt19937& gen) {
    auto sides=cheapSides(t,11,trials>64 ? 2 : 0);
    for (int i=0;i<trials;i++) {
        Cut c(t,11,sides[gen()%sides.size()]);
        Word w=c.sample(gen),z;
        if (sampleNine(c.residual(w),b-int(w.size()),i<32 ? 4 : 32,gen,z)) {
            auto word=c.combine(w,z);
            check(literal(t,word,b));
            return true;
        }
    }
    return false;
}

// Enumerate distinct sets on one side. At equality the next point
// of a nonalternating Gram must come from its image.
template<class Callback>
bool sections(const Cut& c,int size,Callback&& visit) {
    Word prefix;
    auto rec=[&](auto&& self,const Rows& g,int k,int first)->bool {
        int r=cost(g,c.d);
        if (r>k || ((r^k)&1)) return false;
        if (k==0) return visit(prefix);
        if (r==0 && k<8) return false;
        auto take=[&](int p) {
            if (p<first || !(p&1) || !parity(p&c.y)) return false;
            Rows h=g;
            toggleGram(h,p);
            prefix.push_back(p>>1);
            bool ok=self(self,h,k-1,p+2);
            prefix.pop_back();
            return ok;
        };
        if (r==k && g[0]) {
            int a[2048],n=1;
            a[0]=0;
            Rows piv{};
            for (int i=0;i<c.d;i++) if (insertRow(piv,g[i])) {
                for (int j=0;j<n;j++) a[n+j]=a[j]^g[i];
                n*=2;
            }
            for (int j=0;j<n;j++) if (take(a[j])) return true;
        } else {
            for (int p=first;p<bit(c.d);p+=2) if (take(p)) return true;
        }
        return false;
    };
    return rec(rec,c.gram,size,1);
}
bool exactWord(const Tensor& t,int d,int b,Word& result) {
    if (d==9) return Eight::solve(t,b,result);
    for (int k=0;k<=b/2;k++) for (int y=2;y<bit(d);y++) {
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
void finishTen(const Tensor& t) {
    mt19937 gen(3108);
    Word w;
    if (!sampleTen(t,31,32,gen) && !sampleTen(t,31,1024,gen))
        check(exactWord(t,11,31,w));
}

Word cancel(Word w) {
    sort(w.begin(),w.end());
    Word out;
    for (int x:w) {
        if (!out.empty() && out.back()==x) out.pop_back();
        else out.push_back(x);
    }
    return out;
}
// Neighboring representatives obtained by adding a binary four-flat.
template<int D,class F> void changes(const Word& w,int need,F emit) {
    array<array<U16,16>,bit(D)> previous;
    int count[bit(D)]{};
    for (int x:w) for (int y:w) if (x<y) {
        int a=x^y;
        for (int j=0;j<count[a];j++) {
            int b=x^previous[a][j];
            if (a>b || a>(a^b)) continue;
            int tally[bit(D)]{},cosets[32],n=0;
            for (int z:w) {
                int t=x^z;
                int u=min({t,t^a,t^b,t^a^b});
                if (u && !tally[u]++) cosets[n++]=u;
            }
            for (int k=0;k<n;k++) {
                int c=cosets[k];
                if (D==10 && tally[c]<2) continue;
                for (int l=(D==10 ? 0 : k+1);l<n;l++) if (k!=l) {
                    int d=cosets[l],hits=4+tally[c]+tally[d]+tally[c^d];
                    if (hits<need) continue;
                    array<int,16> flat;
                    int i=0;
                    for (int t:{x,x^a,x^b,x^a^b})
                        for (int u:{t,t^c,t^d,t^c^d}) flat[i++]=u;
                    if (emit(flat,hits)) return;
                }
            }
        }
        previous[a][count[a]++]=x;
    }
}
template<class F> void alternatives(const Word& w,int need,F emit) {
    changes<8>(w,need,[&](const array<int,16>& flat,int) {
        Word v=w;
        v.insert(v.end(),flat.begin(),flat.end());
        return emit(cancel(move(v)));
    });
}

// On a 32-point word, adding a four-flat containing eight points
// preserves weight. Keep a move at equal weight if it adds a mark.
void expand(const Tensor& t,const Word& start,bitset<1024>& done) {
    vector<Word> pending{start};
    while (!pending.empty() && !done.all()) {
        auto w=move(pending.back());
        pending.pop_back();
        changes<10>(w,8,[&](const array<int,16>& flat,int count) {
            if (count==8 && all_of(flat.begin(),flat.end(),[&](int x) { return done[x]; }))
                return false;
            Word v=w;
            v.insert(v.end(),flat.begin(),flat.end());
            v=cancel(move(v));
            check(literal(t,v,32));
            if (v.size()<=30) { done.set(); return true; }
            for (int x:v) done.set(x);
            pending.push_back(move(v));
            return done.all();
        });
    }
}

// Cover all marks of a high center. On a pure form, use translations
// as well, to cover every triangle.
void neighbors(const Tensor& t,bool pure=false) {
    mt19937 gen(3108);
    auto sides=cheapSides(t,11);
    bitset<1024> done;
    for (int i=0;i<1024 && !done.all();i++) {
        Cut c(t,11,sides[gen()%sides.size()]);
        Word w=c.sample(gen);
        auto r=c.residual(w);
        int best=7,y=0;
        for (int j=0;j<512 && best>5;j++) {
            int a=2+gen()%1022;
            int k=cost(r.cut(a),10);
            if (k<best) { best=k; y=a; }
        }
        if (!y) continue;
        Cut d(r,10,y);
        for (int j=0;j<2;j++) {
            Word u=d.sample(gen),v;
            if (!Eight::solve(d.residual(u),32-int(w.size()+u.size()),v)) continue;
            auto word=c.combine(w,d.combine(u,v));
            check(literal(t,word,32));
            if (word.size()<=30) return;
            for (int x:word) {
                if (pure) for (int z:word) done.set(x^z);
                else done.set(x);
            }
            if (!pure && !done.all()) expand(t,word,done);
            break;
        }
    }
    if (pure) {
        if (done.none()) { auto a=t; a.toggle(0); finishTen(a); }
        for (int x=1;x<1024;x++) if (!done[x])
            for (int y=x+1;y<1024;y++) if (y<(x^y) && !done[y] && !done[x^y]) {
                auto a=t;
                for (int z:{0,x,y}) a.toggle(z);
                finishTen(a);
            }
    } else for (int x=0;x<1024;x++) if (!done[x]) {
        auto a=t; a.toggle(x);
        finishTen(a);
    }
}

// Binary quotients. The highest available bit is the pivot. Labels
// are packed in order of increasing free coordinate.
U64 unit(int i) { return U64(1)<<i; }
int top(U64 a) { return 63-countl_zero(a); }
struct Quotient {
    U64 piv[64]{};
    int width;
    vector<int> freeBits;
    explicit Quotient(int w):width(w) { check(w<64); }
    bool add(U64 a) {
        while (a) {
            U64& p=piv[top(a)];
            if (!p) { p=a; return true; }
            a^=p;
        }
        return false;
    }
    void close() {
        for (int i=0;i<width;i++) if (!piv[i]) freeBits.push_back(i);
    }
    int dim() const { return freeBits.size(); }
    U64 pack(U64 a) const {
        U64 out=0;
        for (int i=width-1,j=dim();i>=0;i--)
            if (piv[i]) { if (a&unit(i)) a^=piv[i]; }
            else { --j; if (a&unit(i)) out|=unit(j); }
        return out;
    }
    U64 unpack(U64 key) const {
        U64 a=0;
        for (;key;key&=key-1) a|=unit(freeBits[countr_zero(key)]);
        return a;
    }
};
template<class T> struct Linear {
    vector<array<T,256>> tab;
    T offset;
    Linear()=default;
    template<class F> Linear(int n,F f) {
        tab.resize((n+7)/8);
        offset=f(0);
        for (int i=0;i<n;i++) {
            T v=f(unit(i))^offset;
            auto& row=tab[i/8];
            int b=bit(i%8);
            for (int j=0;j<b;j++) row[j+b]=row[j]^v;
        }
    }
    T operator()(U64 x) const {
        T a=offset;
        for (auto& row:tab) { a^=row[x&255]; x>>=8; }
        return a;
    }
};
Rows identityRows(int d) {
    Rows a{};
    for (int i=0;i<d;i++) a[i]=bit(i);
    return a;
}
Rows product(const Rows& a,const Rows& b,int d) {
    Rows c{};
    for (int i=0;i<d;i++) c[i]=sumRows(b,a[i]);
    return c;
}
Rows transform(const Rows& g,const Rows& a,int d) {
    Rows h{};
    for (int i=0;i<d;i++) h[i]=readPoint(a,d,sumRows(g,a[i]));
    return h;
}
// Extract the entries above the diagonal, starting at index start.
U64 pairs(const Rows& g,int d,int start=0) {
    U64 v=0;
    for (int i=d-2;i>=start;i--)
        v=(v<<(d-1-i))|((g[i]>>(i+1))&(bit(d-1-i)-1));
    return v;
}
Rows alternating(U64 v,int d,int start=0) {
    Rows g{};
    for (int i=start;i<d;i++) for (int j=i+1;j<d;j++,v>>=1)
        if (v&1) { g[i]|=bit(j); g[j]|=bit(i); }
    return g;
}
void setTriple(Tensor& t,int i,int j,int k) {
    t.m[i][j]^=bit(k); t.m[j][i]^=bit(k);
    t.m[i][k]^=bit(j); t.m[k][i]^=bit(j);
    t.m[j][k]^=bit(i); t.m[k][j]^=bit(i);
}
Tensor restore(Tensor t,int d,U64 v) {
    for (int i=1;i<d;i++) for (int j=i+1;j<d;j++,v>>=1)
        if (v&1) setTriple(t,i,j,d);
    return t;
}
// Exclude a minimum section of either of the two kinds in the lower example.
void lower() {
    Tensor t;
    // Trace of 1,a,...,a^6 in F_2[a]/(a^3+a+1).
    constexpr int trace[7]={1,0,0,1,0,1,1};
    for (int i=0;i<3;i++) for (int j=0;j<3;j++) for (int k=0;k<3;k++)
        if (trace[i+j+k]) setTriple(t,1+i,4+j,7+k);
    setTriple(t,7,8,9);
    for (int i:{1,7}) {
        int size=i==1 ? 8 : 10;
        Cut c(t,10,bit(i));
        check(cost(c.gram,10)==size);
        int p=bit(i-1); // chosen point on the section
        toggleGram(c.gram,point(p));
        int count=0;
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
    vector<U64> w;
    explicit Bits(U64 size):w((size+63)/64) {}
    bool has(U64 i) const { return (w[i/64]>>(i%64))&1; }
    void setBit(U64 i) { w[i/64]|=unit(i%64); }
    void translate(const Bits& src,U32 y,bool intersect=false) {
        auto rotate=[](U64 x,int k,U64 mask) {
            return ((x&mask)<<k)|((x>>k)&mask);
        };
        for (size_t j=0;j<w.size();j++) {
            U64 x=src.w[j];
            if (y&1) x=rotate(x,1,0x5555555555555555ULL);
            if (y&2) x=rotate(x,2,0x3333333333333333ULL);
            if (y&4) x=rotate(x,4,0x0f0f0f0f0f0f0f0fULL);
            if (y&8) x=rotate(x,8,0x00ff00ff00ff00ffULL);
            if (y&16) x=rotate(x,16,0x0000ffff0000ffffULL);
            if (y&32) x=rotate(x,32,0xffffffffULL);
            if (intersect) w[j^(y>>6)]&=x;
            else w[j^(y>>6)]|=x;
        }
    }
    template<class F> void each(F f) const {
        for (size_t i=0;i<w.size();i++)
            for (U64 z=w[i];z;z&=z-1) f(64*i+countr_zero(z));
    }
};
// Orbit traversal with a generating set. A subgroup always suffices.
template<class Callback> void orbits(int n,const vector<Linear<U32>>& maps,Callback visit) {
    check(n<=30);
    Bits seen(bit(n));
    vector<U32> todo;
    for (int i=0;i<bit(n);i++) if (!seen.has(i)) {
        todo.clear();
        todo.push_back(i); seen.setBit(i);
        for (size_t j=0;j<todo.size();j++) for (auto& g:maps) {
            U32 x=g(todo[j]);
            if (!seen.has(x)) { seen.setBit(x); todo.push_back(x); }
        }
        visit(i,todo);
    }
}

// Find symmetries fixing initial coordinate readers. Stop long searches
// without using the putative symmetry.
vector<Rows> symmetries(const Tensor& t,int d) {
    Colors c;
    c.build(t,d);
    vector<Rows> generators;
    for (int k=d-1;k>=1;k--) {
        vector<bool> done(bit(d));
        Word orbit{bit(k)};
        done[bit(k)]=true;
        for (int x=bit(k);x<bit(d);x++) if (!done[x] && c.c[x]==c.c[bit(k)]) {
            Match s{t,t,c,c,d};
            s.u=s.v=identityRows(d);
            s.v[k]=x;
            iota(s.us,s.us+bit(d),0);
            for (int i=0;i<bit(k+1);i++) {
                s.occupied[s.vs[i]=sumRows(s.v,i)]=true;
            }
            if (!s.compatible(k) || t.restrictTo(s.v,k+1)!=t.restrictTo(s.u,k+1)) continue;
            for (int i=bit(d)-1;i>=2;i--) {
                int h=c.c[i]&2047; s.link[i]=s.head[h]; s.head[h]=i;
            }
            if (!s.extend(k+1) || !(t.restrictTo(s.v,d)==t)) continue;
            check(rankOf(s.v,d)==d);
            generators.push_back(s.v);
            for (size_t j=0;j<orbit.size();j++) for (auto& g:generators) {
                int y=sumRows(g,orbit[j]);
                if (!done[y]) { done[y]=true; orbit.push_back(y); }
            }
        }
    }
    return generators;
}

namespace Pure {
struct Form {
    Tensor t;
    Colors c;
    Word word;
};
vector<Form> nine;
struct Chart {
    Eight::Entry* base;
    Quotient q;
    vector<U16> orbit;
};
vector<Chart> full;
unordered_map<U64,Word> buckets;
int classify(const Tensor& t,Rows* map=nullptr,bool adding=false) {
    Colors c;
    U64 key=c.build(t,10);
    auto it=buckets.find(key);
    if (it!=buckets.end())
        for (int i:it->second)
            if (Match{t,nine[i].t,c,nine[i].c,10}.run(map)) return i;
    check(adding);
    int id=nine.size();
    nine.push_back({t,c,{}});
    buckets[key].push_back(id);
    return id;
}
void generate() {
    for (auto p:Eight::catalogue) if (p->t.m[0]==Rows{}) {
        if (p->word.empty()) {
            U64 v=0;
            for (int i=1;i<=9;i+=2) {
                classify(restore(p->t,9,v),nullptr,true);
                if (i<9) { Rows g{}; g[i]=bit(i+1); v|=pairs(g,9,1); }
            }
            continue;
        }
        Quotient q(28);
        for (int i=1;i<=8;i++) q.add(pairs(p->t.m[i],9,1));
        q.close();
        vector<Linear<U32>> maps;
        for (auto& g:symmetries(p->t,9))
            maps.emplace_back(q.dim(),[&](U64 key) {
                Rows m=alternating(q.unpack(key),9,1);
                return q.pack(pairs(transform(m,g,9),9,1));
            });
        if (q.dim()==20) full.push_back({p,q,vector<U16>(bit(20))});
        orbits(q.dim(),maps,[&](U32 key,const auto& orbit) {
            int id=classify(restore(p->t,9,q.unpack(key)),nullptr,true);
            check(id<65536);
            if (q.dim()==20) for (U32 x:orbit) full.back().orbit[x]=id;
        });
    }
}

// A translate may put the marked plane through zero. Add short
// solutions back to the bank as new representatives of the pure form.
int plane(int a,int b) {
    int c=a^b;
    return min({a,b,c})*512+max({a,b,c});
}
void planes(Form& f) {
    mt19937 gen(3108);
    Word word;
    if (sampleNine(f.t,26,64,gen,word)) { f.word=word; return; }
    auto group=symmetries(f.t,10);
    vector<array<int,512>> perm;
    for (auto& g:group) {
        auto& p=perm.emplace_back();
        for (int x=0;x<512;x++) p[x]=readPoint(g,10,x<<1)>>1;
    }
    Bits covered(bit(18));
    Word queue;
    auto mark=[&](int a,int b) {
        int key=plane(a,b);
        if (!covered.has(key)) { covered.setBit(key); queue.push_back(key); }
    };
    auto record=[&](const Word& w) {
        check(literal(f.t,w,32));
        if (f.word.empty() || w.size()<f.word.size()) f.word=w;
        if (w.size()<=26) return;
        bitset<512> used;
        for (int x:w) used.set(x);
        for (int x:w) for (int y:w) if (x<y) {
            if (w.size()==28) {
                for (int b=1;b<512;b++) if ((x^y)!=b) mark(x^y,b);
            } else {
                for (int z:w) if (y<z && (w.size()==30 || used[x^y^z])) mark(x^y,x^z);
            }
        }
        for (size_t j=0;j<queue.size();j++) {
            int k=queue[j];
            for (auto& p:perm) mark(p[k/512],p[k%512]);
        }
        queue.clear();
    };
    if (sampleNine(f.t,28,512,gen,word)) record(cancel(word));
    for (int a=1;a<512;a++) for (int b=a+1;b<512;b++) if (b<(a^b)) {
        if (!f.word.empty() && f.word.size()<=26) return;
        if (covered.has(plane(a,b))) continue;
        Word w{0,a,b,a^b};
        Tensor t=f.t;
        for (int x:w) t.toggle(x);
        if (!sampleNine(t,28,4096,gen,word)) check(exactWord(t,10,28,word));
        w.insert(w.end(),word.begin(),word.end());
        record(cancel(w));
    }
}

struct Projection {
    Linear<U32> key;
    U32 change;
    const U16* orbit;
    bool earlier(U32 x,int id) const {
        U32 z=key(x);
        return orbit[z]<id || orbit[z^change]<id;
    }
};
// The two lines (b,0) and (b,1) above b.
Projection projection(const Tensor& t,const Quotient& q,int b) {
    Rows basis{};
    int z=low(2*b),k=0;
    for (int i=0;i<10;i++) if (i!=z)
        basis[k++]=bit(i)^(parity(bit(i)&(2*b))<<z);
    Tensor r=t.restrictTo(basis,9);
    Colors c;
    U64 key=c.build(r,9);
    for (auto& f:full) if (f.base->key==key) {
        Rows m{};
        if (!Match{f.base->t,r,f.base->colors,c,9}.run(&m)) continue;
        Rows g=product(m,basis,9);
        auto pack=[&](const Rows& l) { return U32(f.q.pack(pairs(transform(l,g,9),9,1))); };
        return {Linear<U32>(q.dim(),[&](U64 v) {
            return pack(alternating(q.unpack(v),10,1));
        }),pack(t.m[z]),f.orbit.data()};
    }
    fail();
}
bool eligible(const Tensor& t,int d) {
    for (int h=2;h<bit(d);h+=2) if (rankOf(t.cut(h),d)<2*d-16) return false;
    return true;
}
void lifts(int id,vector<U64>& selected) {
    auto& t=nine[id].t;
    if (!eligible(t,10)) return;
    Quotient q(36);
    for (int i=1;i<10;i++) q.add(pairs(t.m[i],10,1));
    q.close(); check(q.dim()==27);
    vector<Linear<U32>> maps;
    for (auto& g:symmetries(t,10)) {
        Linear<U32> action(27,[&](U64 x) {
            auto a=transform(alternating(q.unpack(x),10,1),g,10);
            return q.pack(pairs(a,10,1));
        });
        bool moves=false;
        for (int i=0;i<27;i++) moves|=action(bit(i))!=U32(bit(i));
        if (moves) maps.push_back(move(action));
    }
    vector<Projection> proj;
    for (int b=1;b<512;b++) proj.push_back(projection(t,q,b));
    mt19937 gen(3108);
    shuffle(proj.begin(),proj.end(),gen);
    Bits seen(bit(27));
    vector<U32> orbit;
    for (int i=0;i<bit(27);i++) {
        if (seen.has(i)) continue;
        bool skip=false;
        for (auto& p:proj) if (p.earlier(i,id)) { skip=true; break; }
        if (skip) continue;
        orbit.clear(); orbit.push_back(i); seen.setBit(i);
        for (size_t j=0;j<orbit.size();j++) for (auto& m:maps) {
            U32 x=m(orbit[j]);
            if (!seen.has(x)) { seen.setBit(x); orbit.push_back(x); }
        }
        Tensor f=restore(t,10,q.unpack(i));
        if (!eligible(f,11)) continue;
        selected.push_back(q.unpack(i));
    }
}
} // namespace Pure

namespace Nine {
U64 heightBits(const Rows& g) { return g[0]|(pairs(g,9,1)<<9); }
struct Height {
    const Eight::Entry& root;
    Quotient shear{37};
    array<U32,256> col;
    explicit Height(const Eight::Entry& p):root(p) {
        for (int j=0;j<9;j++) shear.add(heightBits(root.t.m[j]));
        shear.close();
        check(shear.dim()<=32);
        for (int x=0;x<256;x++) {
            Rows g{};
            toggleGram(g,point(x));
            col[x]=shear.pack(heightBits(g));
        }
    }
    Tensor lift(U32 label) const {
        U64 a=shear.unpack(label);
        Tensor t=restore(root.t,9,a>>9);
        if (a&1) t.flip(256);
        for (int i=1;i<=8;i++) if (a&bit(i)) t.flip(256+bit(i-1));
        return t;
    }
};
U64 weight(const Bits& b) {
    U64 k=0;
    for (U64 x:b.w) k+=popcount(x);
    return k;
}
struct Bank {
    Height h;
    Bits missing;
    mt19937 gen{3108};
    set<Word> seen;
    vector<Word> bySize[27];
    explicit Bank(const Eight::Entry& root):h(root),missing(unit(h.shear.dim())) {
        fill(missing.w.begin(),missing.w.end(),~U64(0));
        add(root.word);
    }
    void add(Word w) {
        w=cancel(move(w));
        if (w.size()>26 || !seen.insert(w).second) return;
        check(moments(w)==h.root.t);
        bySize[w.size()].push_back(move(w));
    }
    void discover(int n,int maxSize) {
        for (int i=0;i<n;i++) {
            Tensor t=h.root.t;
            Word u;
            int k=1+gen()%(maxSize-18);
            for (int j=0;j<k;j++) {
                u.push_back(gen()%256);
                t.toggle(u.back());
            }
            Word w=Eight::solve(t);
            w.insert(w.end(),u.begin(),u.end());
            add(move(w));
        }
    }
    void cover(const Word& w) {
        Quotient q(h.shear.dim());
        vector<U32> span{0};
        for (int x:w) q.add(h.col[x]);
        for (auto v:q.piv) if (v) {
            size_t n=span.size();
            span.resize(2*n);
            for (size_t j=0;j<n;j++) span[n+j]=span[j]^v;
        }
        for (U32 z:span) missing.w[z>>6]&=~unit(z&63);
    }
    // Increase the budget by two, then add all fresh supports.
    void cover(int b) {
        for (int i=int(h.root.word.size());i<=b;i+=2) {
            if (i>int(h.root.word.size())) {
                Bits prev=missing;
                for (auto v:h.col) missing.translate(prev,v,true);
                if (!weight(missing)) return;
            }
            for (auto& w:bySize[i]) cover(w);
        }
    }
};
void prepare(Bank& bank,int b) {
    auto& words=bank.bySize;
    bank.discover(2400,b);
    if (b==24) {
        // Seek a large supply of words with room for one paid pair.
        for (int i=10;i<=22;i+=2)
            for (size_t j=0;j<words[i].size() && words[22].size()<13000;j++) {
                Word w=words[i][j];
                alternatives(w,(i-6)/2,[&](Word v) {
                    if (v.size()<=22) bank.add(move(v));
                    return words[22].size()>=13000;
                });
            }
    }
    bank.cover(b);
    if (b!=24 || weight(bank.missing)<2500000) return;
    size_t done=words[24].size();
    auto process=[&]() {
        for (;done<words[24].size();done++) bank.cover(words[24][done]);
        return weight(bank.missing)<2500000;
    };
    for (int i:{22,24}) for (size_t j=0;j<words[i].size();j++) {
        Word w=words[i][j];
        int quota=i==22 ? 256 : 16;
        alternatives(w,i/2-4,[&](Word v) {
            if (v.size()!=24) return false;
            size_t s=words[24].size();
            bank.add(move(v));
            return s!=words[24].size() && --quota==0;
        });
        if (words[24].size()>done+30000 && process()) return;
        if (done>=600000) return;
    }
    process();
}

using Base=Eight::Entry;
vector<Base*> roots;
unordered_map<Base*,int> order;
int rootIndex(const Tensor& t) {
    Colors c;
    U64 key=c.build(t,9);
    const auto& h=Eight::table[key%Eight::shards].bucket;
    auto it=h.find(key); check(it!=h.end());
    auto p=it->second;
    if (p->next) {
        while (p && !Match{t,p->t,c,p->colors,9}.run()) p=p->next;
        check(p!=nullptr);
    }
    return order.at(p);
}
Rows annihilator(int b,int d) {
    Rows a{};
    int m=low(b),k=0;
    for (int i=0;i<d;i++) if (i!=m)
        a[k++]=bit(i)^(parity(b&bit(i))<<m);
    return a;
}
void setup() {
    for (auto p:Eight::catalogue)
        if (!p->t.m[0][0] && rankOf(p->t.m[0],9)>=4) roots.push_back(p);
    sort(roots.begin(),roots.end(),[](auto p,auto r) {
        if (p->word.size()!=r->word.size()) return p->word.size()<r->word.size();
        if (p->key!=r->key) return p->key<r->key;
        return p->word<r->word;
    });
    for (int i=0;i<int(roots.size());i++) order[roots[i]]=i;
}
// Least index among rank-preserving line projections.
bool selected(const Tensor& t,int r,int id,const vector<Rows>& directions) {
    for (auto& a:directions) {
        if (rankOf(transform(t.m[0],a,9),9)!=r) continue;
        if (rootIndex(t.restrictTo(a,9))<id) return false;
    }
    return true;
}
} // namespace Nine

// RREF bases of all k-spaces in n dimensions.
template<class F> void spaces(int n,int k,F f) {
    for (int p=1;p<bit(n);p++) if (popcount(unsigned(p))==k) {
        Word a;
        for (int x=p;x;x&=x-1) a.push_back(x&-x);
        auto rec=[&](auto&& self,int j)->void {
            if (j==k) { f(a); return; }
            int base=a[j],mask=(bit(n)-1)&~p&-base;
            for (int s=mask;;s=(s-1)&mask) {
                a[j]=base|s; self(self,j+1);
                if (!s) break;
            }
        };
        rec(rec,0);
    }
}
U32 spaceKey(int x,int y,int z) {
    int a[3]={x,y,z};
    for (int i=0;i<3;i++) {
        for (int j=i+1;j<3;j++) if (low(a[j])<low(a[i])) swap(a[i],a[j]);
        if (!a[i]) return 0;
        for (int j=0;j<3;j++) if (i!=j && (a[j]&(a[i]&-a[i]))) a[j]^=a[i];
    }
    return a[0]+512*a[1]+262144*a[2];
}
Tensor volume(Tensor t,const Word& a) {
    for (int i=0;i<8;i++) t.toggle(sumRows(a,i));
    return t;
}
bool small(const Tensor& t,int limit=6) {
    for (int y=2;y<2048;y++) if (cost(t.cut(y),11)<=limit) return true;
    return false;
}
namespace Nine {
// Odd seven-side with an assigned vertical pair.
struct Pair {
    const Bank& bank;
    vector<U32> holes;
    U32 edge[256][256];
    array<int,5> v{};
    Word simple;
    explicit Pair(const Bank& b):bank(b) {
        for (int i=0;i<256;i++) for (int j=0;j<256;j++) {
            auto& c=b.h.col;
            edge[i][j]=c[0]^c[i]^c[j]^c[i^j];
        }
    }
    U32 shift(int mask) const {
        U32 s=0;
        int a=0;
        for (;mask;mask&=mask-1) {
            int b=v[low(mask)];
            s^=edge[a][b]; a^=b;
        }
        return s;
    }
    void test(U32 key) {
        for (int y:simple) {
            bool constant=true;
            for (int z:v) if (parity(y&z)) constant=false;
            if (constant) return;
        }
        auto t=bank.h.lift(key);
        t.toggle(512); t.toggle(768);
        for (int i=0;i<16;i++) {
            auto u=t;
            for (int j=0;j<5;j++) u.toggle(512+v[j]+256*((i>>j)&1));
            if (!small(u)) finishTen(u);
        }
    }
    // With v[0] fixed, every other chosen label determines v[j]
    // up to adding v[0].
    void extend(U32 key,const Word& choices,size_t first,int n) {
        if (n==5) { test(key); return; }
        for (size_t j=first;j<choices.size();j++) for (int x:{choices[j],choices[j]^v[0]}) {
            if (x<v[0]) continue;
            v[n]=x;
            bool ok=true;
            for (int i=1;i<n;i++)
                if (!bank.missing.has(key^edge[x][v[i]])) { ok=false; break; }
            if (!ok) continue;
            for (int mask=0;mask<bit(n);mask++) {
                int w=x^sumRows(v,mask);
                int k=1+popcount(unsigned(mask));
                if (!w || (k%2 && w<v[0]) ||
                    (k==4 && !bank.missing.has(key^shift(mask|bit(n))))) { ok=false; break; }
            }
            if (ok) extend(key,choices,j+1,n+1);
        }
    }
    void stars() {
        check(bank.h.shear.dim()==28);
        vector<int> first(bit(20)),next(holes.size());
        for (int a=1;a<256;a++) {
            Quotient q(28);
            for (int b=1;b<256;b*=2) q.add(edge[a][b]);
            q.add(1); // all holes are odd
            q.close();
            check(q.dim()==20);
            U32 pivots=0;
            for (int j=1;j<28;j++) if (q.piv[j]) pivots|=bit(j);
            auto compact=[&](U32 x) {
                U32 result=0;
                for (int i=pivots,j=0;i;i&=i-1,j++)
                    if (x&(i&-i)) result|=bit(j);
                return result;
            };
            Linear<U32> coord(28,[&](U64 x) { return (q.pack(x)<<7)|compact(x); });
            int preimage[128]{};
            for (int b=0;b<256;b++) preimage[compact(edge[a][b])]=b;
            fill(first.begin(),first.end(),-1);
            for (int j=int(holes.size())-1;j>=0;j--) {
                int& f=first[coord(holes[j])>>7];
                next[j]=f; f=j;
            }
            v[0]=a;
            Word choices;
            for (int f:first) for (int i=f;i>=0;i=next[i]) {
                choices.clear();
                for (int j=next[i];j>=0;j=next[j]) {
                    int b=preimage[compact(holes[j]^holes[i])];
                    if (b>a || (b^a)>a) choices.push_back(b);
                }
                if (choices.size()>=4) extend(holes[i],choices,0,1);
            }
        }
    }
    static int sixes(const Tensor& t) {
        U8 r[512]; ranksEight(t,r);
        return count(r,r+512,6);
    }
    // Try all centered independent pentads and the pair positions
    // modulo their difference space, after tetrahedron replacements.
    void pentads() {
        auto& root=bank.h.root;
        Bits live(bit(27));
        int score=sixes(root.t);
        spaces(8,3,[&](const Word& a) {
            Tensor t=volume(root.t,a);
            auto p=roots[rootIndex(t)];
            if (p->word.size()>=24 && sixes(t)<=score) live.setBit(spaceKey(a[0],a[1],a[2]));
        });
        vector<Word> patterns;
        for (int i=1;i<bit(16);i+=2) if (popcount(unsigned(i))==6) {
            Word w; int s=0;
            for (int j=1;j<16;j++) if (i&bit(j)) { w.push_back(j); s^=j; }
            if (!s) patterns.push_back(w);
        }
        spaces(8,4,[&](const Word& a) {
            int l[16];
            for (int i=0;i<16;i++) l[i]=sumRows(a,i);
            for (auto& pat:patterns) {
                bool ok=true;
                for (int j=0;j<5;j++) {
                    int p=l[pat[j]];
                    if (!live.has(spaceKey(p^l[pat[(j+1)%5]],p^l[pat[(j+2)%5]],
                                           p^l[pat[(j+3)%5]]))) { ok=false; break; }
                }
                if (!ok) continue;
                for (int x=1;x<256;x++) {
                    bool least=true;
                    for (int y:l) if ((x^y)<x) least=false;
                    if (!least) continue;
                    for (int j=0;j<5;j++) v[j]=x^l[pat[j]];
                    U32 diff[15]; int n=0;
                    for (int i=1;i<32;i++) if (!parity(i)) diff[n++]=shift(i);
                    for (U32 key:holes) {
                        int j=0;
                        while (j<n && bank.missing.has(key^diff[j])) ++j;
                        if (j==n) test(key);
                    }
                }
            }
        });
    }
    void run() {
        auto& t=bank.h.root.t;
        for (int y=2;y<512;y++) {
            auto g=t.cut(y);
            int r=rankOf(g,9);
            if (!g[0] && r<=2) return;
            if (g[0] && r<=4) simple.push_back(y>>1);
        }
        bank.missing.each([&](U32 k) { if (k&1) holes.push_back(k); });
        if (holes.empty()) return;
        if (bank.h.root.word.size()>=24) pentads();
        else stars();
    }
};

struct List {
    vector<Tensor> items;
    unordered_map<U64,Word> bins;
    void append(const Tensor& t) {
        Colors c;
        U64 key=c.build(t,10);
        #pragma omp critical(exceptional)
        {
            auto& bin=bins[key];
            bool known=false;
            for (int i:bin) if (equivalent(t,items[i],10)) { known=true; break; }
            if (!known) {
                bin.push_back(items.size());
                items.push_back(t);
            }
        }
    }
    bool possible(const Tensor& t) const {
        Colors c;
        return bins.contains(c.build(t,10));
    }
};
List even,odd;

// A sampled word of length 26 covers every mark it contains.
// In undecided cases retain the tensor itself for the joint test.
void inspect(const Bank& bank,U32 key,int r,bool center,mt19937& gen) {
    auto t=bank.h.lift(key);
    Word w;
    if (!center) {
        if (sampleNine(t,26,128,gen,w) || sampleNine(t,26,2048,gen,w)) return;
        if (!sampleNine(t,28,4096,gen,w)) check(exactWord(t,10,28,w));
        even.append(t);
        return;
    }
    bitset<512> need;
    need.set();
    if (r>4) for (int i=0;i<256;i++)
        if (!bank.missing.has(key^bank.h.col[i])) {
            need.reset(i); need.reset(i+256);
        }
    // A hit on a neighboring label also gives cost <=26 for t.
    bool has26=need.count()<512;
    if (need.none()) return;
    auto sides=cheapSides(t,10);
    for (int i=0;i<512;i++) {
        if (i==32) sides=cheapSides(t,10,2);
        Cut c(t,10,sides[gen()%sides.size()]);
        Word u=c.sample(gen);
        Word z;
        if (!Eight::solve(c.residual(u),26-int(u.size()),z)) continue;
        auto a=c.combine(u,z);
        check(literal(t,a,26));
        if (r==4 || a.size()<=24) return;
        has26=true;
        for (int x:a) need.reset(x);
        if (need.none()) return;
    }
    if (!has26) {
        has26=sampleNine(t,26,2048,gen,w);
        if (!has26) {
            if (!sampleNine(t,28,4096,gen,w)) check(exactWord(t,10,28,w));
            even.append(t);
        }
    }
    if (r==4 && has26) return;
    for (int x=0;x<512;x++) if (need[x]) {
        Tensor u=t; u.toggle(x);
        if (r>4) {
            if (sampleNine(u,25,32,gen,w) || sampleNine(u,25,1024,gen,w)) continue;
            odd.append(u);
        }
        if (!has26 && !sampleNine(u,27,2048,gen,w)) check(exactWord(u,10,27,w));
    }
}
void layers(int id) {
    Base& p=*roots[id];
    int r=rankOf(p.t.m[0],9);
    Bank bank(p);
    prepare(bank,r==4 ? 26 : 24);
    if (!weight(bank.missing)) return;
    if (r>4) Pair(bank).run();
    mt19937 gen(3108);
    vector<Rows> directions;
    for (int i=2;i<1024;i+=2) directions.push_back(annihilator(i,10));
    shuffle(directions.begin(),directions.end(),gen);
    bank.missing.each([&](U32 key) {
        if (key&1) {
            if (r>4) for (auto x:bank.h.col) if (!bank.missing.has(key^x)) return;
            inspect(bank,key,r,false,gen);
        } else {
            auto t=bank.h.lift(key);
            if (rankOf(t.m[0],10)==r && selected(t,r,id,directions))
                inspect(bank,key,r,true,gen);
        }
    });
}

// Joint residual test. Any four upper points must survive complementing
// their tetrahedron. Store the allowable directions in a direct bitmap.
void joint(const List& list,int size) {
    #pragma omp parallel for schedule(dynamic)
    for (size_t idx=0;idx<list.items.size();idx++) {
        const Tensor& t=list.items[idx];
        Bits live(bit(27)),seen(bit(27));
        vector<array<int,512>> maps;
        for (auto& g:symmetries(t,10)) {
            auto& m=maps.emplace_back();
            for (int x=0;x<512;x++) m[x]=readPoint(g,10,x<<1)>>1;
        }
        Word w{0};
        auto rec=[&](auto&& self,int first)->void {
            int n=w.size();
            if (n==size) {
                auto u=t;
                for (int x:w) u.toggle(x+512);
                if (!small(u,size-1)) finishTen(u);
                return;
            }
            for (int x=first;x<512;x++) {
                bool ok=true;
                for (int i=0;i<n-2 && ok;i++)
                    for (int j=i+1;j<n-1 && ok;j++)
                        for (int k=j+1;k<n;k++)
                            if (!live.has(spaceKey(x^w[i],x^w[j],x^w[k]))) { ok=false; break; }
                if (!ok) continue;
                w.push_back(x); self(self,x+1); w.pop_back();
            }
        };
        // Start at the last orbit among a matching's four-point subsets.
        vector<U32> todo;
        spaces(9,3,[&](const Word& a) {
            U32 key=spaceKey(a[0],a[1],a[2]);
            if (seen.has(key)) return;
            bool keep=list.possible(volume(t,a));
            todo.clear();
            todo.push_back(key);
            seen.setBit(key);
            for (size_t j=0;j<todo.size();j++) {
                U32 h=todo[j];
                if (keep) live.setBit(h);
                for (auto& m:maps) {
                    U32 k=spaceKey(m[h&511],m[(h>>9)&511],m[h>>18]);
                    if (!seen.has(k)) { seen.setBit(k); todo.push_back(k); }
                }
            }
            if (!keep) return;
            bool tried[512]{};
            Word u;
            for (int j=1;j<8;j++) u.push_back(sumRows(a,j));
            for (int x:u) for (int y:u) if (x<y)
                for (int z:u) if (y<z && z!=(x^y) && !tried[x^y^z]) {
                    tried[x^y^z]=true;
                    w={0,x,y,z};
                    rec(rec,1);
                }
        });
    }
}
} // namespace Nine

// Alternating matrices on the horizontal readers (numbered from zero).
Rows standard(int r) {
    Rows q{};
    for (int i=0;i<r;i++) q[i]=bit(i^1);
    return q;
}
Rows sum(Rows x,const Rows& y) {
    for (int i=0;i<11;i++) x[i]^=y[i];
    return x;
}
struct Net {
    int n,r;
    Rows q,a,b;
};
namespace Nets {
Linear<U32> action(const Rows& g,const Quotient& space,int n) {
    return Linear<U32>(space.dim(),[&](U64 v) {
        return space.pack(pairs(transform(alternating(space.unpack(v),n),g,n),n));
    });
}
// We need only some isometries, and only some loops in each orbit.
Rows randomIsometry(int n,int r,mt19937& gen) {
    auto q=standard(r),g=identityRows(n);
    for (int j=0;j<128;j++) {
        if (r<n && (gen()&1)) {
            int a=gen()%n,b=r+gen()%(n-r);
            if (a!=b) g[a]^=g[b];
        } else {
            int v=gen()%bit(r);
            int x=sumRows(g,v);
            for (int i=0;i<r;i++) if (v&bit(i^1)) g[i]^=x;
        }
    }
    check(rankOf(g,n)==n && transform(q,g,n)==q);
    return g;
}
// First forms in eight variables also parameterize the pencils
// in the nonsingular case. Save the root with both ranks six
// and coefficient c1 zero.
struct Pencil {
    Rows b;
    vector<Rows> group;
};
vector<Pencil> pencils;
void save(const Rows& a,const vector<Rows>& loops) {
    auto q=standard(8);
    int c1=1;
    for (int i=0;i<8;i+=2) c1^=(a[i]>>(i+1))&1;
    if (c1 || rankOf(a,8)!=6 || rankOf(sum(a,q),8)!=6) return;
    vector<Rows> group{identityRows(8)};
    set<Rows> seen{group[0]};
    for (size_t j=0;j<group.size();j++) for (auto& g:loops) {
        auto z=product(g,group[j],8);
        if (!seen.insert(z).second) continue;
        check(transform(q,z,8)==q && transform(a,z,8)==a);
        group.push_back(z);
    }
    check(group.size()==2304);
    pencils.push_back({a,move(group)});
}

vector<Net> enumerate(int n,int r) {
    vector<Net> out;
    auto q=standard(r);
    int m=n*(n-1)/2;
    Quotient one(m);
    one.add(pairs(q,n)); one.close();
    mt19937 gen(3108);
    vector<Rows> generators;
    vector<Linear<U32>> maps;
    for (int i=0;i<6;i++) {
        auto g=randomIsometry(n,r,gen);
        generators.push_back(g);
        maps.push_back(action(g,one,n));
    }
    // The parent generator determines the predecessor by inversion.
    vector<Linear<U32>> back;
    for (auto& g:generators) back.push_back(action(inverse(g,n),one,n));
    vector<U8> path(bit(one.dim()),255);
    vector<U32> root(path.size());
    auto transport=[&](U32 x) {
        Rows t=identityRows(n);
        while (path[x]<generators.size()) {
            int j=path[x];
            t=product(t,generators[j],n);
            x=back[j](x);
        }
        return t;
    };
    auto good=[&](const Rows& a) {
        return rankOf(a,n)>=2*n-10 && rankOf(sum(a,q),n)>=2*n-10;
    };
    vector<U32> todo;
    for (U32 start=0;start<path.size();start++) if (path[start]==255) {
        todo.clear(); todo.push_back(start);
        path[start]=254; root[start]=start;
        for (size_t j=0;j<todo.size();j++) for (U8 k=0;k<maps.size();k++) {
            U32 x=maps[k](todo[j]);
            if (path[x]==255) {
                path[x]=k; root[x]=start; todo.push_back(x);
            }
        }
        auto a=alternating(one.unpack(start),n);
        if (!good(a)) continue;
        Quotient two(m);
        two.add(pairs(q,n)); two.add(pairs(a,n)); two.close();
        vector<Rows> loops;
        vector<Linear<U32>> stabilizer;
        for (int i=0;i<64 && stabilizer.size()<10;i++) {
            U32 x=todo[gen()%todo.size()];
            int k=gen()%maps.size();
            U32 y=maps[k](x);
            auto g=product(inverse(transport(y),n),product(generators[k],transport(x),n),n);
            check(transform(q,g,n)==q && action(g,one,n)(start)==start);
            if (g!=identityRows(n)) {
                loops.push_back(g);
                stabilizer.push_back(action(g,two,n));
            }
        }
        if (n==8) save(a,loops);
        orbits(two.dim(),stabilizer,[&](U32 z,const auto&) {
            U64 raw=two.unpack(z);
            U32 u=one.pack(raw);
            // Earlier first forms have already been visited.
            if (path[u]!=255 && root[u]<start) return;
            if (path[u^start]!=255 && root[u^start]<start) return;
            Rows b=alternating(raw,n);
            if (good(b) && good(sum(a,b))) out.push_back({n,r,q,a,b});
        });
    }
    return out;
}
} // namespace Nets

// Enumerate binary strings on which every prescribed vector of
// affine forms has nonzero value.
namespace Filter {
constexpr U64 one=U64(1)<<63;
struct Clause {
    array<U64,6> row{};
    int n=0;
    int at(U64 x) const {
        int a=0;
        for (int j=0;j<n;j++) a|=(popcount(row[j]&x)&1)<<j;
        return a;
    }
};
constexpr int N=9, M=bit(N);
struct alignas(64) Block {
    U64 w[M/64]{};
    void remove(const Block& bad) {
        for (int i=0;i<M/64;i++) w[i]&=~bad.w[i];
    }
    bool any() const {
        U64 a=0;
        for (auto v:w) a|=v;
        return a!=0;
    }
    template<class F> void each(F visit) const {
        for (int i=0;i<M/64;i++) for (U64 v=w[i];v;v&=v-1)
            visit(64*i+countr_zero(v));
    }
};
struct Sieve {
    int width;
    vector<Clause> list;
    explicit Sieve(int n):width(n) {}
    bool impose(const Word& ker,auto eq) {
        Clause c;
        for (int k:ker) {
            U64 x=eq(k);
            for (int j=0;j<c.n;j++) if (x&(c.row[j]&-c.row[j])) x^=c.row[j];
            if (x==one) return true;
            if (x) { check(c.n<6); c.row[c.n++]=x; }
        }
        if (!c.n) return false;
        list.push_back(c);
        return true;
    }
    // Greedy coordinate choice. Favor forms common to several
    // clauses, modulo the coordinates already chosen.
    void reorder(int mid,U64* back) {
        int record=-1;
        mt19937 gen(3108);
        auto original=list;
        for (int trial=0;trial<6;trial++) {
            auto rows=original;
            if (trial) shuffle(rows.begin(),rows.end(),gen);
            U64 direct[64]{};
            for (int j=0;j<width;j++) direct[j]=unit(j);
            for (int i=0;i<mid;i++) {
                unordered_map<U64,int> hits;
                hits.reserve(8*list.size());
                U64 choice=unit(i),tail=-unit(i)&~one;
                int best=0;
                for (auto& c:rows) {
                    U64 x=0;
                    for (int j=1;j<bit(c.n);j++) {
                        x^=c.row[low(j)]&tail; // binary reflected Gray order
                        if (!x) continue;
                        int k=++hits[x];
                        if (k>best) { best=k; choice=x; }
                    }
                }
                U64 a=choice&-choice,b=unit(i);
                auto change=[&](U64& x) {
                    if (x&a) x^=choice^a;
                    if (bool(x&a)!=bool(x&b)) x^=a^b;
                };
                for (auto& c:rows) for (int j=0;j<c.n;j++) change(c.row[j]);
                for (int j=0;j<width;j++) change(direct[j]);
            }
            int score=0;
            for (auto& c:rows) {
                U64 x=0;
                for (int j=0;j<c.n;j++) x|=c.row[j];
                score+=(x&~one)<unit(mid);
            }
            if (score<=record) continue;
            record=score;
            list=move(rows);
            fill(back,back+width,0);
            for (int j=0;j<width;j++)
                for (U64 x=direct[j];x;x&=x-1) back[countr_zero(x)]|=unit(j);
        }
    }
    template<class F> void visit(F emit) {
        if (width<2*N) {
            for (U64 x=0;x<unit(width);x++)
                if (all_of(list.begin(),list.end(),[&](auto& c) { return c.at(x|one); }))
                    emit(x);
            return;
        }
        // Split off two blocks. Every forbidden suffix is the
        // fiber with the same code as the fixed prefix.
        int front=width-2*N,mid=front+N;
        U64 back[64]{};
        reorder(mid,back);
        vector<Clause> early,other;
        vector<Block> masks;
        vector<int> offset;
        int split=0;
        for (int level=0;level<2;level++) {
            for (auto c:list) {
                U64 all=0;
                for (int j=0;j<c.n;j++) all|=c.row[j];
                int len=bit_width(all&~one);
                if (len<=front) { if (!level) early.push_back(c); continue; }
                if ((len>mid)!=level) continue;
                other.push_back(c);
                int start=(int(masks.size())+bit(c.n)-1)&-bit(c.n);
                offset.push_back(start);
                masks.resize(start+bit(c.n));
                for (U64 i=0;i<M;i++) {
                    int z=c.at(i<<(level ? mid : front));
                    masks[start+z].w[i/64]|=unit(i%64);
                }
            }
            if (!level) split=other.size();
        }
        int end=other.size();
        vector<int> fixed(end);
        vector<U8> code(M*end);
        for (U64 i=0;i<M;i++) for (int j=split;j<end;j++)
            code[i*end+j]=other[j].at(i<<front);
        Block full;
        for (auto& x:full.w) x=~U64(0);
        for (U64 a=0;a<unit(front);a++) {
            if (any_of(early.begin(),early.end(),[&](auto& c) { return !c.at(a|one); })) continue;
            for (int j=0;j<end;j++) fixed[j]=offset[j]+other[j].at(a|one);
            Block middle=full;
            for (int j=0;j<split;j++) middle.remove(masks[fixed[j]]);
            middle.each([&](U64 b) {
                Block last=full;
                int j=split;
                const auto* line=code.data()+(end ? b*end : 0);
                for (;j+8<=end;j+=8) {
                    #pragma GCC unroll 8
                    for (int k=0;k<8;k++) last.remove(masks[fixed[j+k]^line[j+k]]);
                    if (!last.any()) return;
                }
                for (;j<end;j++) last.remove(masks[fixed[j]^line[j]]);
                last.each([&](U64 c) {
                    U64 h=0;
                    for (U64 x=a|(b<<front)|(c<<mid);x;x&=x-1) h^=back[countr_zero(x)];
                    emit(h);
                });
            });
        }
    }
};
} // namespace Filter

namespace High {
struct Cube {
    int n;
    Tensor base;
    vector<array<int,3>> triples;
    Quotient q;
    Cube(int size,Tensor t,int tags):n(size),base(t),q(n*(n-1)*(n-2)/6) {
        for (int i=1;i<=n;i++) for (int j=i+1;j<=n;j++)
            for (int k=j+1;k<=n;k++) triples.push_back({i,j,k});
        for (int i=1;i<=n;i++) for (int j=0;j<=tags;j++) {
            Rows a=identityRows(11);
            a[i]^=bit(j ? n+j : 0);
            q.add(read(base.restrictTo(a,11))^read(base));
        }
        q.close();
    }
    U64 read(const Tensor& t) const {
        U64 value=0;
        for (int p=int(triples.size())-1;p>=0;p--) {
            auto [i,j,k]=triples[p];
            value=2*value+((t.m[i][j]>>k)&1);
        }
        return value;
    }
    Tensor write(U64 key) const {
        Tensor t=base;
        for (U64 x=q.unpack(key);x;x&=x-1) {
            auto [i,j,k]=triples[countr_zero(x)];
            setTriple(t,i,j,k);
        }
        return t;
    }
};
Tensor netTensor(const Net& model,int cross) {
    auto [n,r,q,a,b]=model;
    Tensor t;
    for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) {
        if (q[i]&bit(j)) t.flip(bit(i)+bit(j));
        if (a[i]&bit(j)) setTriple(t,i+1,j+1,n+1);
        if (b[i]&bit(j)) setTriple(t,i+1,j+1,n+2);
    }
    if (n==7) {
        setTriple(t,8,9,10);
        for (int i=r;i<7;i++) if (cross&bit(i)) t.flip(512+bit(i));
    }
    return t;
}
Tensor pencil(const Nets::Pencil& m) {
    Tensor t;
    for (int i=0;i<10;i+=2) t.flip(3<<i);
    for (int i=0;i<8;i++) for (int j=i+1;j<8;j++)
        if (m.b[i]&bit(j)) setTriple(t,i+1,j+1,9);
    return t;
}
bool high(const Tensor& t) {
    for (int y=2;y<2048;y++) {
        auto g=t.cut(y);
        if (rankOf(g,11)<(g[0]?8:6)) return false;
    }
    return true;
}

// With two radical tags, eliminate their coefficients and that
// of the constant on a horizontal four-space.
template<class F> void unmixed(const Net& net,F emit) {
    Cube c(8,netTensor(net,0),2);
    Filter::Sieve s(c.q.dim());
    vector<Tensor> step;
    for (int p:c.q.freeBits) {
        auto [i,j,k]=c.triples[p];
        setTriple(step.emplace_back(),i,j,k);
    }
    for (int x=1;x<256;x++) {
        Rows cols{sumRows(net.q,x),sumRows(net.a,x),sumRows(net.b,x)};
        Rows g{};
        for (int i=0;i<8;i++) g[i]=readPoint(cols,3,bit(i));
        Rows piv{};
        insertRow(piv,x);
        Word a;
        for (int z:kernel(g,8)) if (insertRow(piv,z)) a.push_back(2*z);
        check(a.size()>=4);
        Rows tags{};
        U64 eq[6]{};
        int l=0;
        for (int i=0;i<4;i++) for (int j=0;j<i;j++,l++) {
            auto pair=[&](const Tensor& t) { return t.pairAt(a[i],a[j]); };
            tags[l]=pair(c.base)&1537; // e and readers 9,10
            if (parity(pair(c.base)&(2*x))) eq[l]=Filter::one;
            for (int k=0;k<c.q.dim();k++)
                if (parity(pair(step[k])&(2*x))) eq[l]|=unit(k);
        }
        if (!s.impose(kernel(tags,6),[&](int mask) {
            U64 value=0;
            for (;mask;mask&=mask-1) value^=eq[low(mask)];
            return value;
        })) return;
    }
    s.visit([&](U64 key) {
        Tensor t=c.write(key);
        if (high(t)) emit(t);
    });
}

// Fix all the retained moments and express the border at v in
// free coordinates. In a two-tag chart the last pair (8,9) is fixed.
struct Border {
    const Tensor& t;
    Quotient q;
    Filter::Sieve sieve{0};
    U64 var[10][10]{};
    explicit Border(const Tensor& a,int rank):t(a),q(rank==10 ? 36 : 35) {
        q.add(pairs(t.m[0],10,1));
        for (int i=(rank==10 ? 9 : rank+1);i<=9;i++) q.add(pairs(t.m[i],10,1));
        q.close();
        sieve.width=q.dim();
        int pos=0;
        for (int i=1;i<10;i++) for (int j=i+1;j<10;j++,pos++)
            for (int k=0;k<q.dim();k++) if (q.freeBits[k]==pos)
                var[i][j]=var[j][i]=unit(k);
    }
    U64 eval(int x,int y) const {
        U64 z=parity(sumRows(t.m[10],x)&y)?Filter::one:0;
        for (;x;x&=x-1) for (int b=y;b;b&=b-1) z^=var[low(x)][low(b)];
        return z;
    }
    bool build() {
        for (int y=2;y<1024;y++) {
            Rows a=t.cut(y);
            int need=a[0] ? 8 : 6;
            for (int i=0;i<10;i++) a[i]&=1023;
            auto ker=kernel(a,10);
            int r=10-int(ker.size());
            if (r>=need) continue;
            if (r<need-2) return false;
            if (!sieve.impose(ker,[&](int k) { return eval(y,k); })) return false;
        }
        return true;
    }
    Tensor lift(U64 key) const { return restore(t,10,q.unpack(key)); }
};

// Rank tables on alternating eight-spaces. In the full-rank chart
// the eight coordinates are H. In a mixed chart they are e,H.
Bits below6(bit(28)),below4(bit(28));
U32 wedge[256][256];
void tables() {
    for (int a=0;a<256;a++) for (int b=0;b<256;b++) {
        Rows g{};
        for (int j=0;j<8;j++)
            g[j]=((a&bit(j))?b:0)^((b&bit(j))?a:0);
        wedge[a][b]=pairs(g,8);
    }
    #pragma omp parallel for schedule(static)
    for (int i=0;i<bit(22);i++) {
        for (int j=0;j<64;j++) {
            int x=i*64+j;
            int r=rankOf(alternating(x,8),8);
            if (r<6) below6.setBit(x);
            if (r<4) below4.setBit(x);
        }
    }
}
// Group the vertical cuts by their horizontal part. Adding the
// constant or a tag translates the alternating block by a known form.
struct Grouped {
    Bits six=below6,four=below4;
    Grouped(const Tensor& t,bool full) {
        for (int j:{0,9,8}) {
            if (full && j==8) break;
            int k=full ? 1 : 0;
            U32 shift=pairs(t.m[j],8+k,k);
            six.translate(Bits(six),shift);
            if (!full) four.translate(Bits(four),shift);
        }
    }
};
struct Vertical {
    struct Line { U32 g; int u,v; const Bits* bad; };
    Line cut[256];
    int n=0;
    Linear<U64> encode;
    Vertical(const Border& b,bool full,const Grouped& tests) {
        const Tensor& t=b.t;
        int start=full?1:0;
        for (int y=0;y<(full ? 512 : 256);y+=2) {
            Rows g=t.cut(y|1024);
            int a=full ? 0 : 8;
            check((g[a]&512) && !(g[a]&bit(a)) && bool(g[9]&512)==full);
            int u=(g[a]>>start)&255,v=(g[9]>>start)&255;
            // Make the remaining block alternating. For a full
            // chart this square is part of the Schur complement.
            int z=(g[0]>>start)&255;
            Rows h{};
            for (int i=0;i<8;i++)
                h[i]=((g[i+start]>>start)&255)^((z&bit(i))?z:0);
            cut[n++]={U32(pairs(h,8)),u,v,g[0]?&tests.six:&tests.four};
        }
        encode=Linear<U64>(b.q.dim(),[&](U64 x) {
            Rows g=alternating(b.q.unpack(x),10,1),h{};
            for (int i=0;i<8;i++) h[i]=(g[i+start]>>start)&255;
            U64 da=full ? 0 : g[8]&255;
            U64 db=(g[9]>>start)&255;
            return pairs(h,8)|(da<<28)|(db<<36);
        });
    }
    bool passes(U64 x) const {
        U64 z=encode(x);
        U32 g=z&(bit(28)-1);
        int a=(z>>28)&255,b=z>>36;
        for (int i=0;i<n;i++) {
            auto& f=cut[i];
            if (f.bad->has(f.g^g^wedge[f.u^a][f.v^b])) return false;
        }
        return true;
    }
};

// Rank four with zero restriction on the radical. Take four
// horizontal readers followed by a basis of the six-space R.
template<class F> void four(const Net& model,F emit) {
    Quotient q(15);
    for (auto g:{model.q,model.a,model.b}) q.add(pairs(g,6));
    q.close();
    array<Rows,4> form{model.q,model.a,model.b};
    for (int k=1;k<bit(q.dim());k++) {
        form[3]=alternating(q.unpack(k),6);
        bool ok=true;
        for (int u=1;u<16 && ok;u++) {
            Rows g{};
            for (int j=u;j;j&=j-1) g=sum(g,form[low(j)]);
            ok=rankOf(g,6)>=model.r;
        }
        for (int a=1;a<64 && ok;a++) {
            Rows g{};
            for (int i=0;i<4;i++) g[i]=sumRows(form[i],a);
            ok=rankOf(g,4)>=2;
        }
        if (!ok) continue;
        Tensor t;
        Quotient moves(36);
        for (int i=0;i<4;i++) for (int a=0;a<6;a++) {
            for (int b=a+1;b<6;b++)
                if (form[i][a]&bit(b)) setTriple(t,i+1,a+5,b+5);
            // Change horizontal reader i by radical reader a.
            U64 shift=0;
            for (int b=0;b<6;b++) {
                Rows g{};
                for (int j=0;j<4;j++) if (i!=j && (form[j][a]&bit(b)))
                    g[min(i,j)]|=bit(max(i,j));
                shift|=pairs(g,4)<<(6*b);
            }
            moves.add(shift);
        }
        for (int m=1;m<64;m++) {
            auto g=alternating(m,4);
            if (rankOf(g,4)!=4) continue;
            Quotient labels=moves;
            for (int a=0;a<6;a++) labels.add(U64(m)<<(6*a));
            labels.close();
            Tensor base=t;
            for (int i=0;i<4;i++) for (int j=i+1;j<4;j++)
                if (g[i]&bit(j)) base.flip(bit(i)+bit(j));
            for (U64 x=0;x<unit(labels.dim());x++) {
                auto s=base;
                U64 l=labels.unpack(x);
                for (int a=5;a<=10;a++)
                    for (int i=1;i<=4;i++) for (int j=i+1;j<=4;j++,l>>=1)
                        if (l&1) setTriple(s,i,j,a);
                if (high(s)) emit(s);
            }
        }
    }
}

// An optional choice among the axes of a nonsingular center.
bool preferred(const Tensor& t) {
    int scores[1024]{};
    Word axes;
    for (int h=1;h<1024;h++) {
        Rows g=t.cut(2*h);
        int c1=0,u=g[0]; // coefficient of degree four in P_h
        for (int i=1;i<=9;i+=2)
            c1^=(g[i]>>(i+1))^((u>>i)&(u>>(i+1)));
        int a=rankOf(g,11),b=rankOf(sum(g,t.m[0]),11);
        check(a>=8 && b>=8);
        int n=(a==8)+(b==8);
        scores[h]=n; // number of rank-eight orientations
        if (!(c1&1) && n==2) axes.push_back(u>>1);
    }
    check(find(axes.begin(),axes.end(),512)!=axes.end());
    walsh(scores,1024);
    for (int d:axes) if (scores[d]<scores[512]) return false;
    return true;
}

void heights(Border& b,bool full,const Grouped& tests) {
    Vertical v(b,full,tests);
    b.sieve.visit([&](U64 key) {
        if (!v.passes(key)) return;
        auto t=b.lift(key);
        if (full) {
            if (!preferred(t)) return;
        } else check(high(t));
        neighbors(t);
    });
}

// A nonzero mixed column. If Q(v,H) is nonzero, we need only
// the case of zero restriction to the full spatial radical.
void mixed(const Net& model,int cross,const Grouped& tests) {
    int r=model.r;
    Cube c(7,netTensor(model,cross),2);
    Word rad;
    if (cross) {
        Rows piv{};
        for (int i=bit(r);i<128;i+=bit(r)) if (!parity(i&cross) && insertRow(piv,i))
            rad.push_back(2*i);
        for (int x:rad) for (int y:rad)
            if (c.base.pairAt(x,y)&768) return;
    }
    for (U64 key=0;key<unit(c.q.dim());key++) {
        Tensor t=c.write(key);
        Border b(t,r);
        if (b.build()) heights(b,false,tests);
    }
}
void singular() {
    for (int r:{2,4}) {
        auto nets=Nets::enumerate(6,r);
        #pragma omp parallel for schedule(dynamic)
        for (auto& m:nets) four(m,[](const Tensor& t) { neighbors(t); });
    }
    for (int r:{4,6}) {
        auto nets=Nets::enumerate(7,r);
        #pragma omp parallel for schedule(dynamic)
        for (auto& m:nets) {
            Grouped tests(netTensor(m,0),false);
            for (int x=0;x<128;x+=bit(r)) mixed(m,x,tests);
        }
    }
    auto nets=Nets::enumerate(8,8);
    #pragma omp parallel for schedule(dynamic)
    for (auto& m:nets) unmixed(m,[](const Tensor& t) { neighbors(t); });
}

struct Full {
    Cube c;
    vector<Linear<U64>> maps;
    explicit Full(const Nets::Pencil& m):c(8,pencil(m),1) {
        check(c.q.dim()==40);
        for (auto& g:m.group) {
            Rows a=identityRows(11);
            for (int j=1;j<=8;j++) a[j]=2*g[j-1];
            maps.emplace_back(40,[&](U64 x) {
                return c.q.pack(c.read(c.write(x).restrictTo(a,10)));
            });
        }
        mt19937 gen(3108);
        shuffle(maps.begin(),maps.end(),gen);
    }
    bool least(U64 key) const {
        for (auto& f:maps) if (f(key)<key) return false;
        return true;
    }
};
void nonsingular(const Nets::Pencil& m) {
    Full chart(m);
    Grouped tests(chart.c.base,true);
    U64 orbits=0,eligible=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:orbits,eligible)
    for (U64 first=0;first<unit(40);first+=4096)
        for (U64 key=first;key<first+4096;key++) if (chart.least(key)) {
            ++orbits;
            Tensor t=chart.c.write(key);
            Border b(t,10);
            check(b.q.dim()==34);
            if (!b.build()) continue;
            ++eligible;
            heights(b,true,tests);
        }
    check(orbits==477995231 && eligible==171125831);
}
} // namespace High

int main() {
    Eight::generate();
    check(Eight::catalogue.size()==7611801);
    array<int,5> counts{};
    for (auto p:Eight::catalogue) {
        check(moments(p->word)==p->t);
        if (!p->t.m[0][0]) {
            int rank=rankOf(p->t.m[0],9);
            ++counts[rank/2];
            if (rank>=4) check(p->word.size()<=24);
        }
    }
    check(counts==array<int,5>{32,207,1596,11780,7133});
    lower();
    Pure::generate();
    check(Pure::nine.size()==349);
    #pragma omp parallel for schedule(dynamic)
    for (auto& f:Pure::nine) Pure::planes(f);
    vector<vector<U64>> selected(349);
    #pragma omp parallel for schedule(dynamic)
    for (int i=0;i<349;i++) Pure::lifts(i,selected[i]);
    for (int i=0;i<349;i++) if (!selected[i].empty()) {
        #pragma omp parallel for schedule(dynamic)
        for (auto v:selected[i]) neighbors(restore(Pure::nine[i].t,10,v),true);
    }
    Nine::setup();
    check(Nine::roots.size()==20509);
    #pragma omp parallel for schedule(dynamic)
    for (int i=20508;i>=0;i--) Nine::layers(i);
    Nine::joint(Nine::even,5);
    Nine::joint(Nine::odd,6);
    High::tables();
    High::singular();
    check(Nets::pencils.size()==1);
    High::nonsingular(Nets::pencils.front());
    cout << "OK" << endl;
    return 0;
}

