// C11 random walks on exact binary and ternary trace decompositions.
// A signed vector occupies two disjoint bit sets. F2 uses only the first.
#include <stdint.h>
#include <stdlib.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#ifdef __AVX512F__
#include <immintrin.h>
#endif

enum { N = 128, K = N/64 };
typedef uint64_t word;
typedef struct { word pos, neg; } Vec;
typedef struct { Vec a[3][N]; int r; } Scheme;
typedef struct { int f, i, j; } Pair;
static int dim[3], binary;
static Scheme s, best;
static unsigned nr_flip, nr_plus, nr_merge, nr_basis, nr_reset;
static int best_weight;
static uint64_t rng;

static unsigned pick(unsigned n) {
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return (unsigned)(((rng >> 32) * n) >> 32);
}
static inline Vec sign(Vec a, int c) {
    return c > 0 || binary ? a : (Vec){a.neg,a.pos};
}
static inline int add(Vec a, Vec b, int c, Vec *out) {
    if (binary) {
        *out = (Vec){a.pos ^ b.pos,0};
        return 1;
    }
    b = sign(b,c);
    if ((a.pos & b.pos) | (a.neg & b.neg)) return 0;  // would create ±2
    word cancel = (a.pos & b.neg) | (a.neg & b.pos);
    *out = (Vec){(a.pos | b.pos) ^ cancel, (a.neg | b.neg) ^ cancel};
    return 1;
}
static inline word support(Vec a) { return a.pos | a.neg; }
static int cost(const Scheme *q) {
    int value = 0;
    for (int f=0; f<3; f++) for (int i=0; i<q->r; i++)
        value += __builtin_popcountll(support(q->a[f][i]));
    return value;
}
static inline int orient(Vec a) {
    word t = support(a);
    return ((t & -t) & a.neg) ? -1 : 1;
}

// Maintain the unordered projective collisions. Remove edges by swapping in
// the last one. Only the two changed rows need scanning after a flip.
static Pair edges[3*N*N/2];
static int count, location[3][N][N];
static word adjacent[3][N][K], key[3][N], signs[3][N];

static inline void connect(int f, int i, int j) {
    location[f][i][j] = location[f][j][i] = count;
    edges[count++] = (Pair){f,i,j};
    adjacent[f][i][j/64] |= UINT64_C(1) << (j%64);
    adjacent[f][j][i/64] |= UINT64_C(1) << (i%64);
}
static void detach(int f, int i) {
    for (int k=0; k<K; k++) {
        word m = adjacent[f][i][k];
        while (m) {
            int j = k*64 + __builtin_ctzll(m);
            m &= m-1;
            int at = location[f][i][j];
            Pair p = edges[--count];
            edges[at] = p;
            location[p.f][p.i][p.j] = location[p.f][p.j][p.i] = at;
            adjacent[f][j][i/64] &= ~(UINT64_C(1) << (i%64));
        }
        adjacent[f][i][k] = 0;
    }
}

static void attach(int f, int i, int limit) {
    Vec a = s.a[f][i];
    word u = key[f][i] = support(a);
    word v = signs[f][i] = sign(a,orient(a)).neg;
    int j = 0;
#ifdef __AVX512F__
    __m512i uk = _mm512_set1_epi64((long long)u);
    __m512i vk = _mm512_set1_epi64((long long)v);
    for (; j+8 <= limit; j+=8) {
        unsigned mask = _mm512_cmpeq_epi64_mask(uk,_mm512_loadu_si512(key[f]+j));
        if (!binary) mask &= _mm512_cmpeq_epi64_mask(vk,_mm512_loadu_si512(signs[f]+j));
        if (i>=j && i<j+8) mask &= ~(1u << (i-j));
        while (mask) {
            connect(f,i,j+__builtin_ctz(mask));
            mask &= mask-1;
        }
    }
#endif
    for (; j<limit; j++)
        if (i!=j && u==key[f][j] && v==signs[f][j]) connect(f,i,j);
}
static void rebuild(void) {
    count=0;
    memset(adjacent,0,sizeof adjacent);
    for (int f=0; f<3; f++) for (int i=0; i<s.r; i++) attach(f,i,i);
}
static void erase(int i) {
    --s.r;
    for (int f=0; f<3; f++) s.a[f][i] = s.a[f][s.r];
}
static void save(int w) {
    if (s.r < best.r || (s.r==best.r && w < best_weight)) {
        best = s;
        best_weight = w;
    }
}
static void combine(int f, int i) {
    for (int g=0; g<3; g++) if (g != f) {
        int h = 3-f-g;
        for (int k=0; k<K; k++) {
            word m = adjacent[f][i][k] & adjacent[g][i][k];
            while (m) {
                int j = k*64 + __builtin_ctzll(m);
                m &= m-1;
                int c = orient(s.a[f][i])*orient(s.a[f][j])*
                        orient(s.a[g][i])*orient(s.a[g][j]);
                Vec a;
                if (!add(s.a[h][i],s.a[h][j],c,&a)) continue;
                if (j<i) { int t=i; i=j; j=t; a=sign(a,c); }
                s.a[h][i] = a;
                erase(j);
                if (!support(a)) erase(i);
                nr_merge++;
                rebuild();
                save(cost(&s));
                return;
            }
        }
    }
}

static int flip(void) {
    if (!count) return 0;
    Pair p = edges[pick(count)];
    int f=p.f, g=(f+1)%3, h=(f+2)%3;
    int i=p.i, j=p.j;
    if (pick(2)) { i=p.j; j=p.i; }
    int c = orient(s.a[f][i])*orient(s.a[f][j]);
    int d = pick(2) ? 1 : -1;
    Vec a,b;
    if (!add(s.a[g][i],s.a[g][j],d,&a) ||
        !add(s.a[h][j],s.a[h][i],-c*d,&b)) return 0;
    nr_flip++;
    if (!support(a) || !support(b)) {
        s.a[g][i]=a;
        s.a[h][j]=b;
        if (!support(a) && !support(b)) {
            erase(i>j ? i : j);
            erase(i<j ? i : j);
        } else erase(support(a) ? j : i);
        nr_merge++;
        rebuild();
        save(cost(&s));
        return 1;
    }
    detach(g,i);
    detach(h,j);
    s.a[g][i]=a;
    s.a[h][j]=b;
    attach(g,i,s.r);
    attach(h,j,s.r);
    int initial=s.r;
    combine(g,i);
    if (initial==s.r) combine(h,j);
    return 1;
}

// The plus move temporarily spends one product. Its third term compensates
// the two cross terms, creating two new collisions without a pre-existing one.
static int plus(void) {
    if (s.r == N) return 0;
    int i=pick(s.r),j=pick(s.r),f=pick(3),g=(f+1)%3,h=(f+2)%3;
    if (i==j) return 0;
    int c=pick(2) ? 1 : -1, d=pick(2) ? 1 : -1;
    Vec a,b,v;
    if (!add(s.a[g][i],s.a[g][j],d,&a) ||
        !add(s.a[f][j],s.a[f][i],-c*d,&b) ||
        !add(s.a[h][j],s.a[h][i],-c,&v) ||
        !support(a) || !support(b) || !support(v)) return 0;
    s.a[g][i]=a;
    s.a[f][j]=b;
    s.a[f][s.r]=s.a[f][i];
    s.a[g][s.r]=s.a[g][j];
    s.a[h][s.r]=sign(v,c*d);
    ++s.r;
    ++nr_plus;
    rebuild();
    return 1;
}

// At vertex f, left multiply outgoing matrices by I + d E_ij and
// right multiply incoming matrices by I - d E_ij (trace convention).
static Vec shift(Vec v, word mask, int by) {
    word a=v.pos & mask, b=v.neg & mask;
    return by>0 ? (Vec){a << by,b << by} : (Vec){a >> -by,b >> -by};
}
static int shear(int f, int i, int j, int d) {
    int g=(f+2)%3, w=dim[(f+1)%3];
    word row=((UINT64_C(1)<<w)-1) << (w*j), col=0;
    for (int k=0;k<dim[g];k++) col |= UINT64_C(1) << (k*dim[f]+i);
    Scheme tmp=s;
    for (int r=0;r<s.r;r++) {
        Vec a=s.a[f][r], b=s.a[g][r];
        if (!add(a,shift(a,row,w*(i-j)),d,&tmp.a[f][r]) ||
            !add(b,shift(b,col,j-i),-d,&tmp.a[g][r])) return 0;
    }
    s=tmp;
    ++nr_basis;
    return 1;
}

static void print_result(void) {
    printf("%d %d %u %u %u %u %u\n",best.r,best_weight,nr_flip,nr_plus,nr_merge,nr_basis,nr_reset);
    for (int i=0;i<best.r;i++) {
        for (int f=0;f<3;f++)
            printf("%" PRIu64 " %" PRIu64 " ",best.a[f][i].pos,best.a[f][i].neg);
        putchar('\n');
    }
}
// A distinct search with no flips or changes of rank. Keep a compact
// certificate as one left basis per vertex, tracked by exact row additions.
typedef struct { int a[3][8][8]; } Basis;
static void optimise_gauge(int budget, int period) {
    Basis saved={0}, current;
    int value=best_weight, length=0, bestlen=0;
    for (int f=0; f<3; f++)
        for (int i=0; i<dim[f]; i++) saved.a[f][i][i]=1;
    current=saved;
    for (int t=0;t<budget;t++) {
        if (t%period==0) {
            current=saved;
            s=best;
            length=bestlen;
            value=best_weight;
            nr_reset++;
        }
        int f=pick(3), i=pick(dim[f]), j=pick(dim[f]), d=pick(2) ? 1 : -1;
        if (i==j) continue;
        Scheme backup=s;
        if (!shear(f,i,j,d)) continue;
        int w=cost(&s);
        int temperature=1+(period-1-t%period)*18/period;
        int delta=w-value;
        if (delta>0 && (delta>=12*temperature ||
                        pick(1u << ((delta+temperature-1)/temperature)))) {
            s=backup;
            continue;
        }
        for (int k=0; k<dim[f]; k++) {
            current.a[f][i][k] += d*current.a[f][j][k];
            if (current.a[f][i][k]>1000000 || current.a[f][i][k]<-1000000)
                exit(3);
        }
        length++;
        value=w;
        if (value<best_weight) {
            save(value);
            saved=current;
            bestlen=length;
        }
    }
    printf("%d %d %u %u\n",best_weight,bestlen,nr_basis,nr_reset);
    for (int f=0;f<3;f++)
        for (int i=0;i<dim[f];i++) {
            for (int j=0;j<dim[f];j++) printf("%d ",saved.a[f][i][j]);
            putchar('\n');
        }
}

int main(int argc, char **argv) {
    int budget,round;
    if (scanf("%d%d%d%d%d%d%d%" SCNu64,dim,dim+1,dim+2,&binary,&s.r,&budget,&round,&rng)!=8 ||
        s.r<2 || s.r>N-2 || !rng || budget<1 || round<8 || (binary!=0 && binary!=1)) return 2;
    for (int f=0;f<3;f++) if (dim[f]<2 || dim[f]>8) return 2;
    for (int i=0;i<s.r;i++) for (int f=0;f<3;f++) {
        Vec a;
        int width=dim[f]*dim[(f+1)%3];
        if (scanf("%" SCNu64 "%" SCNu64,&a.pos,&a.neg)!=2 || !support(a) || (a.pos & a.neg) ||
            (width<64 && (support(a)>>width))) return 2;
        s.a[f][i]=binary ? (Vec){support(a),0} : a;
    }
    best=s;
    best_weight=cost(&s);
    if (argc==2 && !strcmp(argv[1],"gauge") && !binary) {
        optimise_gauge(budget,round);
        return 0;
    }
    if (argc!=1) return 2;
    for (int t=0;t<budget;t++) {
        if (!(t%round)) {
            s=best;
            nr_reset++;
            // Walk from an oblique representative when ternarity permits.
            for (int trial=0;trial<40;trial++) {
                int f=pick(3),i=pick(dim[f]),j=pick(dim[f]);
                if (i!=j && shear(f,i,j,pick(2) ? 1 : -1)) break;
            }
            save(cost(&s));
            rebuild();
        }
        if (s.r<best.r+2 && (!count || !(t%89))) {
            for (int trial=0;trial<12;trial++) if (plus()) break;
        } else if (flip() && !(t%64) && s.r<=best.r) save(cost(&s));
    }
    print_result();
    return 0;
}
