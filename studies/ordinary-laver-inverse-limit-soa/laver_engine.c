/* Ordinary Laver tables, C11 + optional AVX-512F. Little-endian wire format. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#if defined(__AVX512F__) && !defined(SCALAR)
#include <immintrin.h>
#define VECTOR 1
#else
#define VECTOR 0
#endif
typedef uint32_t U;
typedef uint64_t W;
enum { BASE=16, B=1u<<BASE, LIMIT=28, DENSE=12 };
static void die(const char *msg, unsigned line) {
    fprintf(stderr,"FAIL line %u (%s)\n",line,msg); exit(EXIT_FAILURE);
}
#define CHECK(e) do { if (!(e)) die(#e,__LINE__); } while (0)
static void *allocate(size_t n,size_t size) {
    void *p=calloc(n,size); CHECK(p!=NULL); return p;
}
static FILE *output(const char *name) {
    FILE *f=fopen(name,"wb"); CHECK(f!=NULL); return f;
}
static U ilog(U x) { return 31u-(U)__builtin_clz(x); }
static U wt(U x) { return (U)__builtin_popcount(x); }
static U power(U x) { return x && !(x&(x-1)); }

/* Row z is ordinary a = -1-z. Its values are -(a*b), indexed
   by ORDINARY b mod per. They strictly decrease from b=1 through per. */
static U off[B],per[B];
static uint16_t *cells;
static size_t used,capacity;
static void put(U v) {
    CHECK(v<B);
    if (used==capacity) {
        capacity=capacity?2*capacity:4096;
        CHECK(capacity<=((size_t)1<<26));
        cells=realloc(cells,capacity*sizeof(*cells)); CHECK(cells);
    }
    cells[used++]=(uint16_t)v;
}
static inline U get(U z,U b) { return cells[off[z]+(b&(per[z]-1))]; }
static inline U op(U mask,U a,U b) { return (-get(mask-a,b)) & mask; }
static void build(U z) {
    off[z]=(U)used; put(0);
    for (U v=z;v;) {
        put(v);
        U next=get(v-1,-z);
        CHECK(next<v && !(next&~z));
        v=next;
    }
    U d=per[z]=(U)used-off[z];
    CHECK(power(d) && ilog(d)<=wt(z) && get(z,1)==z);
    if (z) {
        U h=1u<<ilog(z), l=z-h;
        CHECK(d==per[l] || d==2*per[l]);
        for (U b=0;b<d;b++) CHECK((get(z,b)&(h-1))==get(l,b));
    }
}
static void dump_table(const U *t,U m,U n) {
    char name[64]; snprintf(name,sizeof(name),"cert/A%02u.bin",m);
    FILE *f=output(name);
    uint16_t row[1<<DENSE];
    for (U i=0;i<n;i++) {
        for (U j=0;j<n;j++) row[j]=(uint16_t)t[i*n+j];
        CHECK(fwrite(row,sizeof(*row),n,f)==n);
    }
    CHECK(!fclose(f));
}
static U *dense_table(U m) {
    U n=1u<<m,M=n-1;
    U *t=allocate((size_t)n*n,sizeof(*t));
    for (U a=0;a<n;a++) {
        U *r=t+a*n, d=per[M-a];
        for (U b=0;b<n;b++) r[b]=op(M,a,b);
        CHECK(r[0]==0 && r[1]==((a+1)&M));
        for (U b=0;b<n;b++) {
            CHECK((a || r[b]==b) && r[b]==r[b%d]);
            CHECK((r[b]==0)==(b%d==0));
            CHECK(r[(b+1)&M]==op(M,r[b],r[1]));
            U l=M>>1; CHECK((r[b]&l)==op(l,a&l,b&l));
        }
    }
    dump_table(t,m,n);
    return t;
}
static void laws(const U *t,U n) {
    U M=n-1;
    for (U a=0;a<n;a++) {
        const U *A=t+a*n;
        for (U base=0;base<n;base+=16) for (U b=base;b<base+16 && b<n;b++) {
            const U *R=t+b*n,*C=t+A[b]*n;
            U c=0;
#if VECTOR
            /* For short A, A[bc] is a shuffle and the right hand
               side repeats every 16 entries. Still test every bc. */
            if (n>=16 && per[M-a]<=16) {
                __m512i ar=_mm512_loadu_si512(A);
                __m512i rhs=_mm512_i32gather_epi32(ar,C,4);
                for (;c<n;c+=16) {
                    __m512i bc=_mm512_loadu_si512(R+c);
                    CHECK(!_mm512_cmpneq_epi32_mask(_mm512_permutexvar_epi32(bc,ar),rhs));
                }
            }
            for (;c+16<=n;c+=16) {
                __m512i bc=_mm512_loadu_si512(R+c),ac=_mm512_loadu_si512(A+c);
                __m512i lhs=_mm512_i32gather_epi32(bc,A,4);
                __m512i rhs=_mm512_i32gather_epi32(ac,C,4);
                CHECK(!_mm512_cmpneq_epi32_mask(lhs,rhs));
            }
#endif
            for (;c<n;c++) CHECK(A[R[c]]==C[A[c]]);
            /* Composition for every argument by the exact common period. */
            U x=(A[(b+1)&M]-1)&M;
            const U *X=t+x*n;
            U d=per[M-x],e=per[M-b],q=d>e?d:e;
            for (U u=0;u<q;u++) CHECK(X[u]==A[R[u]]);
        }
    }
}

/* Parse Biane 9.3 from right to left, independently of the row. */
static int grammar(U z) {
    if (!z) return 1;
    U rem=wt(z)-1;
    while (rem) {
        U d=1u<<ilog(rem), low=(1u<<d)-1;
        if (!z || __builtin_ctz(z)%d) return 0;
        z>>=__builtin_ctz(z);
        if ((z&low)!=low) return 0;
        z>>=d; rem-=d;
    }
    return power(z)!=0;
}
static U witness(U i,U j) {
    if (!i) return 0;
    if (!j) return (1u<<i)-1;
    U z=2;
    for (U d=1;d<=i-1 || d<=j-1;d*=2) {
        if ((i-1)&d) z=(z<<d)|((1u<<d)-1);
        if ((j-1)&d) z<<=d;
    }
    return z;
}
static void small(U m,FILE *parts,FILE *yb,FILE *audit) {
    U n=1u<<m,M=n-1;
    U *t=NULL;
    if (m<=DENSE) { t=dense_table(m); laws(t,n); }
    /* Transient depths for each positive x=-a and positive second
       coordinate, indexed only by the second residue mod period. */
    uint16_t *depth=allocate(used,sizeof(*depth));
    uint8_t *full=allocate(n,sizeof(*full));
    uint8_t *image=allocate(n,sizeof(*image));
    U maxd=0,part[BASE+1]={0},codes=0,ones=0;
    W dist[256]={0},rank=0;
    char name[64]; snprintf(name,sizeof(name),"cert/rows%02u.bin",m);
    FILE *f=output(name);
    for (U z=0;z<n;z++) {
        U d=per[z],a=M-z,crit=a?(U)__builtin_ctz(a):m;
        rank+=d; ones+=d==1;
        CHECK((op(M,a,a)==0)==(a==0 || power(z+1)));
        CHECK((op(M,a,(a+1)&M)==((a+1)&M))==(op(M,a,a)==0));
        codes+=(a!=0 && op(M,a,a)==0);
        CHECK((d==1)==(z==0));
        if (m<=DENSE) memset(image,0,n);
        for (U b=0;b<d;b++) {
            U v=get(z,b);
            CHECK((v&~z)==0);
            if (m<=DENSE) { CHECK(!image[v]); image[v]=1; }
            CHECK(((v+b)&((1u<<crit)-1))==0);
            if (a) {
                U h=1;
                if (v) h+=depth[off[v-1]+(a&(per[v-1]-1))];
                CHECK(h<256);
                depth[off[z]+b]=(uint16_t)h;
                U mult=n/d-(b==0);
                dist[h]+=mult;
                if (mult && h>maxd) maxd=h;
            }
        }
        full[z]=(d==(1u<<wt(z)));
        CHECK(full[z]==grammar(z));
        if (m<=DENSE) {
            int ok=1;
            for (U w=0;w<n;w++) {
                if (!(w&~z)) ok&=image[w];
                else CHECK(!image[w]);
            }
            CHECK(ok==full[z]);
        }
        uint8_t record[4]={(uint8_t)ilog(d),(uint8_t)crit,full[z],(uint8_t)(op(M,a,a)==0)};
        CHECK(fwrite(record,1,4,f)==4);
    }
    CHECK(!fclose(f) && ones==1 && codes==m);
    W total=2*n-1;
    fprintf(yb,"%u,%u,%" PRIu64 ",%u,%u,%" PRIu64 ",%u,",m,n,rank,n,n-1,(W)M*M,maxd);
    for (U h=1;h<=maxd;h++) {
        total+=dist[h]; fprintf(yb,"%s%" PRIu64,h==1?"":" ",dist[h]);
    }
    CHECK(total==(W)n*n);
    /* Each off-cycle image (v,a) corresponds to one predecessor
       class (z,b). Propagate maximum backward heights from leaves. */
    memset(depth,0,used*sizeof(*depth));
    W ranks[258]={0}; ranks[0]=(W)n*n;
    for (U i=1;i<=maxd+1;i++) ranks[i]=2*n-1;
    for (U z=M;z-- > 0;) {
        for (U b=1;b<per[z];b++) {
            U v=get(z,b), h=depth[off[z]+b]+1;
            CHECK(h<maxd && v);
            U target=off[v-1]+((M-z)&(per[v-1]-1));
            if (h>depth[target]) depth[target]=(uint16_t)h;
            for (U i=1;i<=h;i++) ranks[i]++;
        }
    }
    CHECK(ranks[1]==rank);
    fputc(',',yb);
    W size=0;
    for (U i=1;i<=maxd;i++) {
        CHECK(ranks[i-1]+ranks[i+1]>=2*ranks[i]);
        W blocks=ranks[i-1]+ranks[i+1]-2*ranks[i];
        fprintf(yb,"%s%" PRIu64,i==1?"":" ",blocks); size+=i*blocks;
        if (i==maxd) CHECK(blocks);
    }
    CHECK(size==(W)M*M);
    fputc('\n',yb);
    for (U z=0;z<n;z++) {
        if (m<=DENSE) for (U w=0;w<n;w++) {
            int pair=full[z] && full[w] && !(z&w) && (z|w)==M;
            CHECK(pair==(full[z] && full[w] && (z^w)==M));
            if (pair) CHECK(ilog(per[z])+ilog(per[w])==m);
        }
        if (full[z] && full[M-z]) {
            CHECK(ilog(per[z])+ilog(per[M-z])==m);
            part[ilog(per[z])]++;
        }
    }
    for (U i=0;i<=m;i++) {
        U z=witness(i,m-i);
        CHECK(z<n && full[z] && full[M-z] && ilog(per[z])==i && part[i]);
        fprintf(parts,"%u,%u,%u,%u,%u,%u\n",m,i,m-i,part[i],z,M-z);
    }
    fprintf(audit,"%u,%u,%zu,%" PRIu64 ",%" PRIu64 ",%u,%u\n",m,n,used,
            t?(W)n*n*n:0,t?(W)n*n:0,codes,ones);
    free(depth); free(full); free(image); free(t);
}

/* Each lifted row h+r has a single leading segment b=1..t where
   output bit h is set. A full segment of length per[r] means doubling.
   Pack (t-1, log2(per)) into 27+5 bits, with no pointers. */
static U *pack;
static inline U highbit(U desc,U b) {
    U residue=b&((1u<<(desc&31))-1);
    return residue-1<=(desc>>5);
}
static inline U value(U z,U b) {
    U v=0;
    while (z>=B) {
        U h=1u<<ilog(z);
        if (highbit(pack[z],b)) v|=h;
        z-=h;
    }
    return v|get(z,b);
}
static inline U lift(U h,U r) {
    U e=pack[r]&31,d=1u<<e;
    U z=h+r,t=1,v=z;
    /* While high remains set, lower bits are forced by reduction.
       Only test the next high bit using a previously finished descriptor. */
    while (t<d && highbit(pack[v-1],-z)) {
        ++t; v=h|value(r,t);
    }
    return ((t-1)<<5)|(e+(t==d));
}
static void test_lifts(U n) {
    pack[0]=0;
    for (U h=1;h<n;h*=2) for (U r=0;r<h;r++) {
        U z=h+r;
        pack[z]=lift(h,r);
        CHECK((pack[z]&31)==ilog(per[z]));
        for (U b=0;b<per[z];b++)
            CHECK(highbit(pack[z],b)==!!(get(z,b)&h));
    }
}
static void first(U m,FILE *rows,FILE *stats) {
    U n=1u<<m,M=n-1,z=n-2,d=1u<<(pack[z]&31);
    CHECK(d==(m==1?1u:m==2?2u:m<=4?4u:m<=8?8u:16u));
    fprintf(rows,"%u,%u",m,d);
    U prev=0;
    for (U b=1;b<=d;b++) {
        U v=value(z,b);
        CHECK((b==1?v==z:v==value(prev-1,-z)) && (!v)==(b==d));
        CHECK(b==1 || v<prev);
        fprintf(rows,",%u",(-v)&M);
        prev=v;
    }
    fputc('\n',rows);
    W hist[LIMIT+1]={0},entries=0;
    U maximal=0,comps=0;
    for (U w=0;w<n;w++) {
        U e=pack[w]&31;
        CHECK(e<=wt(w));
        entries+=1u<<e; hist[e]++;
        if (e==wt(w)) {
            CHECK(grammar(w)); maximal++;
            if ((pack[M-w]&31)==m-e) comps++;
        }
    }
    for (U i=0;i<=m;i++) {
        U w=witness(i,m-i);
        CHECK((pack[w]&31)==i && (pack[M-w]&31)==m-i);
    }
    fprintf(stats,"%u,%u,%u,%" PRIu64 ",%u,%u,",m,n,d,entries,maximal,comps);
    for (U i=0;i<=m;i++) fprintf(stats,"%s%" PRIu64,i?" ":"",hist[i]);
    fputc('\n',stats);
    fflush(stats); fflush(rows);
    printf("width=%u p=%u cells=%" PRIu64 " max=%u splits=%u PASS\n",m,d,entries,maximal,comps);
    fflush(stdout);
}
int main(int argc,char **argv) {
    U endian=1; CHECK(*(unsigned char*)&endian==1 && sizeof(unsigned)==4);
    U last=LIMIT;
    if (argc==2) {
        char *end=NULL;
        unsigned long x=strtoul(argv[1],&end,10);
        CHECK(*end==0 && x>=1 && x<=LIMIT); last=(U)x;
    } else CHECK(argc==1);
    printf("literal_LD=%s max_m=%u\n",VECTOR?"AVX512F":"scalar",last);
    FILE *f=output("cert/parts.csv"),*g=output("cert/yb.csv"),*h=output("cert/audit.csv");
    fprintf(f,"m,i,j,count,w,complement\n");
    fprintf(g,"m,N,rank,plus,minus,zero,max_depth,positive_depth_histogram,nilpotent_blocks_by_size\n");
    fprintf(h,"m,N,period_cells,literal_LD_triples,literal_mask_pairs,number_codes,period_one_rows\n");
    U small_m=last<BASE?last:BASE;
    for (U m=1;m<=small_m;m++) {
        for (U z=m==1?0:1u<<(m-1);z<(1u<<m);z++) build(z);
        small(m,f,g,h);
        printf("audit m=%u PASS\n",m); fflush(stdout);
    }
    CHECK(!fclose(f) && !fclose(g) && !fclose(h));
    pack=allocate(1u<<last,sizeof(U));
    test_lifts(1u<<small_m);
    FILE *rows=output("cert/first.csv"),*stats=output("cert/stats.csv");
    fprintf(rows,"m,period,ordinary_values_b_1_through_period\n");
    fprintf(stats,"m,N,period_1,period_cells,maximal,ordered_partitions,histogram_by_exponent\n");
    for (U m=1;m<=last;m++) {
        if (m>BASE) {
            U hbit=1u<<(m-1);
            for (U r=0;r<hbit;r++) pack[hbit+r]=lift(hbit,r);
        }
        first(m,rows,stats);
    }
    CHECK(!fclose(rows) && !fclose(stats));
    FILE *bits=output("cert/prefix.u32");
    U count=1u<<(last>20?20:last);
    CHECK(fwrite(pack,4,count,bits)==count && !fclose(bits));
    free(pack); free(cells); return 0;
}
