/* B: direct odd cofactors m. Lift divisibility constraints on
   two variables separately, then join the two sorted lists by subtraction.
   C17 with GNU unsigned 128-bit and vector extensions. */
#include <stdlib.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long word;
typedef unsigned __int128 big;
enum { STOP=4096, SMALL=69632, T=28, PACK=512 };
typedef struct { unsigned q, spare; unsigned char ban[STOP]; } Mod;
static Mod gates[600];
static unsigned ng;
static unsigned char composite[SMALL+1];
static word patterns[T][256][4];
static void require(int cond) {
    if(!cond) { fputs("verification failure\n",stderr); exit(1); }
}
static void *reserve(word len,word size) {
    require(len && size && len<20000000);
    void *ptr=calloc(len,size);
    require(ptr!=NULL);
    return ptr;
}
static void init(void) {
    composite[0]=composite[1]=1;
    for(int j=2;j*j<=SMALL;j++) if(!composite[j])
        for(int i=j*j;i<=SMALL;i+=j) composite[i]=1;
    for(unsigned n=3;n<=SMALL;n++) {
        int ok=1, hit=0;
        for(unsigned shift=2;shift<n;shift<<=1) {
            unsigned v=n-shift;
            if(!composite[v]) continue;
            ok=0;
            for(unsigned q=2;q<=251 && q<v;q++)
                if(!composite[q] && v%q==0) {hit=1; break;}
            if(hit) break;
        }
        require(ok==(n==4||n==7||n==15||n==21||n==45||n==75||n==105));
        require(n<=105 || hit);
    }
}
static unsigned expmod(unsigned a,unsigned b,unsigned q) {
    unsigned r=1;
    for(;b;b>>=1,a=a*a%q) if(b&1) r=r*a%q;
    return r;
}
static int compare(const void *s,const void *t) {
    const Mod *a=s,*b=t;
    if(a->q<=251 && b->q<=251) {
        int diff=(int)(a->spare*b->q)-(int)(b->spare*a->q);
        if(diff) return diff;
    }
    return (int)a->q-(int)b->q;
}
static big setup(int k) {
    unsigned full[STOP]={0};
    big M=1;
    ng=0;
    for(unsigned q=3;q<STOP;q++) if(!composite[q] && q-1<=(unsigned)k) {
        unsigned ord=q-1;
        for(unsigned d=2;d<=ord;d++)
            while(ord%d==0 && expmod(2,ord/d,q)==1) ord/=d;
        if(ord==q-1) { full[q]=1; require(M<((big)1<<100)); M*=q; }
    }
    for(unsigned q=3;q<STOP;q++) if(!composite[q] && !full[q]) {
        require(ng<600);
        Mod *f=&gates[ng++];
        memset(f,0,sizeof *f);
        f->q=f->spare=q;
        unsigned inv=expmod(M%q,q-2,q);
        require((M%q)*inv%q==1);
        for(int i=k;i>0;i--) {
            unsigned bad=expmod(2,i,q)*inv%q;
            if(!f->ban[bad]) f->spare--;
            f->ban[bad]=1;
        }
        require(f->spare>1);
    }
    qsort(gates,ng,sizeof(Mod),compare);
    require(gates[T-1].q<=251);
    memset(patterns,0,sizeof patterns);
    for(unsigned j=0;j<T;j++) {
        unsigned p=gates[j].q;
        for(unsigned y=0;y<p;y++) for(unsigned z=0;z<p;z++)
            if(!gates[j].ban[(p+y-z)%p]) patterns[j][y][z/64]|=1ULL<<(z%64);
    }
    return M;
}
/* floor((2^i + 4096) / m), via binary long division */
static big divide(int i,big m) {
    big r=0, quot=0;
    for(int j=i;j>=0;j--) {
        r=2*r+(j==12||j==i);
        quot=2*quot+(r>=m);
        if(r>=m) r-=m;
    }
    require(quot<((big)1<<66));
    return quot;
}
static void decimal(big n) {
    if(n>=10) decimal(n/10);
    putchar('0'+(int)(n%10));
}
/* product of two <= 30-digit numbers */
static void product(big a,big b) {
    int digits[70]={0},i=0;
    while(a) {
        big rem=b;
        for(int j=i;rem;j++,rem/=10) digits[j]+=(a%10)*(rem%10);
        a/=10; i++;
    }
    for(i=0;i<69;i++) {digits[i+1]+=digits[i]/10;digits[i]%=10;}
    while(i && !digits[i]) i--;
    while(i>=0) putchar('0'+digits[i--]);
}
typedef struct { word n, *v; } Seq;
/* All values in [0,H) of y=P*v (plus side), z=Q*u (minus side).
   The minus side enforces odd u. At each lift visit increasing bands. */
static Seq expand(unsigned bits,word unit,int minus,word H) {
    Seq a={1,reserve(1,sizeof(word))};
    a.v[0]=minus?unit:0;
    word period=unit*(minus?2:1);
    for(int j=0;bits;j++,bits>>=1) if(bits&1) {
        const Mod *test=&gates[j];
        unsigned q=test->q;
        word expected=a.n*test->spare;
        Seq b={0,reserve(expected,sizeof(word))};
        unsigned char *offsets=reserve(a.n,1);
        for(word u=0;u<a.n;u++) offsets[u]=a.v[u]%q;
        for(word l=0;l<q;l++) {
            word shift=l*period;
            unsigned start=shift%q;
            for(word u=0;u<a.n;u++) {
                unsigned z=start+offsets[u];
                if(z>=q) z-=q;
                if(minus && z) z=q-z;
                if(test->ban[z]) continue;
                require(b.n<expected);
                b.v[b.n++]=shift+a.v[u];
            }
        }
        free(offsets); free(a.v);
        require(expected==b.n);
        period*=q;
        a=b;
    }
    require(period==H && a.v[a.n-1]<H);
    for(word u=1;u<a.n;u++) require(a.v[u-1]<a.v[u]);
    return a;
}
typedef word Line __attribute__((vector_size(64)));
/* Exchange bits r,c with c,r in each 64 by 64 binary matrix. */
static inline void flip(word *a) {
    #define ROUND(d,mask) do { \
        for(int base=0;base<64;base+=2*(d)) for(int j=base;j<base+(d);j++) { \
            word w=((a[j]>>(d))^a[j+(d)])&(mask); \
            a[j]^=w<<(d); a[j+(d)]^=w; \
        } } while(0)
    ROUND(32,0x00000000ffffffffULL);
    ROUND(16,0x0000ffff0000ffffULL);
    ROUND(8,0x00ff00ff00ff00ffULL);
    ROUND(4,0x0f0f0f0f0f0f0f0fULL);
    ROUND(2,0x3333333333333333ULL);
    ROUND(1,0x5555555555555555ULL);
    #undef ROUND
}
static void build(Line *out, unsigned j, big *y, int used) {
    unsigned q=gates[j].q;
    for(int t=0;t<8;t++) {
        unsigned idx[64];
        for(int i=0;i<64;i++) idx[i]=t*64+i<used ? y[t*64+i]%q : 0;
        for(unsigned group=0;group*64<q;group++) {
            word a[64] __attribute__((aligned(64)));
            for(int i=0;i<64;i++) a[i]=patterns[j][idx[i]][group];
            flip(a);
            for(int i=0;i<64;i++) out[group*64+i][t]=a[i];
        }
    }
}
typedef struct { word first, second, hardest; big where; } Stats;
static void test_tail(big m,Stats *s) {
    s->first++;
    unsigned j=T;
    while(gates[j].q<=251) {
        if(gates[j].ban[m%gates[j].q]) return;
        j++;
    }
    s->second++;
    while(j<ng && !gates[j].ban[m%gates[j].q]) j++;
    require(j<ng);
    if(gates[j].q>s->hardest || (gates[j].q==s->hardest && m<s->where)) {
        s->hardest=gates[j].q; s->where=m;
    }
}
static word bound(Seq a,big v) {
    word l=0,r=a.n;
    while(l!=r) {
        word mid=(l+r)/2;
        if(a.v[mid]<=v) l=mid+1;
        else r=mid;
    }
    return r;
}
static void combine(big l,big r,Stats *all) {
    /* Pick a product for the join, independently of the first program. */
    word h=2, cnt=1, P=0,Q=0,H=0;
    unsigned take=0,d=0;
    big best=(big)1<<120;
    for(unsigned j=0;j<8;j++) {
        require(gates[j].q<=251 && h<=~0ULL/gates[j].q && cnt<=~0ULL/gates[j].spare);
        h*=gates[j].q; cnt*=gates[j].spare;
        if(h<(r-l)/30) continue;
        for(unsigned s=1;s<1U<<(j+1);s++) {
            word q=1,ys=1;
            for(unsigned a=0;a<=j;a++) if(s&(1U<<a)) {
                q*=gates[a].q; ys*=gates[a].spare;
            }
            word zs=cnt/ys;
            big total_y=(big)ys*(2+(r-l)/h);
            if(zs>7000000 || total_y>4000000) continue;
            big price=(big)cnt*(r-l)/h+total_y*95000+zs*4500;
            if(price<best) { best=price; P=h/q; Q=q; H=h; take=s; d=j+1; }
        }
    }
    require(P && Q && H==P*Q && d<=8);
    Seq roots=expand(take,P,0,H);
    Seq z=expand(((1U<<d)-1)^take,Q,1,H);
    struct { word n; big *v; } y={0,reserve(roots.n*(2+(r-l)/H),sizeof(big))};
    for(word b=l/H;b<=(r+H-1)/H;b++) for(word i=0;i<roots.n;i++) {
        big value=(big)b*H+roots.v[i];
        if(value>=l && value<r+H) y.v[y.n++]=value;
    }
    free(roots.v);
    unsigned char (*idx)[T]=reserve(z.n,T);
    for(word i=0;i<z.n;i++) for(unsigned j=d;j<T;j++)
        idx[i][j-d]=z.v[i]%gates[j].q;
    #pragma omp parallel
    {
        Stats local={0};
        Line (*table)[256]=aligned_alloc(64,T*256*sizeof(Line));
        require(table!=NULL);
        #pragma omp for schedule(dynamic)
        for(word base=0;base<y.n;base+=PACK) {
            int used=y.n-base<PACK?y.n-base:PACK;
            big last=y.v[base+used-1];
            word low=y.v[base]>r ? bound(z,y.v[base]-r-1) : 0;
            word high=bound(z,last-l);
            if(low==high) continue;
            for(unsigned j=d;j<T;j++) build(table[j-d],j,y.v+base,used);
            for(word i=low;i<high;i++) {
                const unsigned char *code=idx[i];
                #define GET(s) table[s][code[s]]
                Line v=GET(0)&GET(1)&GET(2)&GET(3)&GET(4)&GET(5)
                    &GET(6)&GET(7)&GET(8)&GET(9)&GET(10)&GET(11)&GET(12);
                if(!(v[0]|v[1]|v[2]|v[3]|v[4]|v[5]|v[6]|v[7])) continue;
                for(unsigned j=13;j<T-d;j++) v&=GET(j);
                #undef GET
                for(int j=0;j<8;j++) {
                    word bits=v[j];
                    while(bits) {
                        int bit=__builtin_ctzll(bits);
                        bits^=1ULL<<bit;
                        int pos=j*64+bit;
                        if(pos>=used) continue;
                        big value=y.v[base+pos];
                        if(value<z.v[i]) continue;
                        big m=value-z.v[i];
                        if(m>=l && m<=r) test_tail(m,&local);
                    }
                }
            }
        }
        free(table);
        #pragma omp critical
        {
            all->first+=local.first;
            all->second+=local.second;
            if(local.hardest>all->hardest ||
               (local.hardest==all->hardest && local.where<all->where)) {
                all->hardest=local.hardest; all->where=local.where;
            }
        }
    }
    free(idx); free(y.v); free(z.v);
}
int main(int argc,char **argv) {
    require(argc==3);
    int a=atoi(argv[1]),end=atoi(argv[2]);
    require(a>=16 && a<=end && end<=149);
    init();
    for(int i=a;i<=end;i++) {
        big M=setup(i);
        big l=divide(i,M)+1,r=divide(i+1,M);
        l|=1;
        if(!(r&1)) r--;
        require(l<=r && (r-l)/2<~0ULL);
        Stats tally={0};
        if(r-l<12000000) {
            for(big m=l;m<=r;m+=2) {
                int j=0;
                while(j<T && !gates[j].ban[m%gates[j].q]) j++;
                if(j==T) test_tail(m,&tally);
            }
        } else combine(l,r,&tally);
        printf("%d ",i); decimal(M); putchar(' '); product(M,l);
        printf(" %llu %llu %llu %llu %llu\n",(word)((r-l)/2+1),tally.first,tally.second,
               tally.hardest,tally.hardest?(word)((tally.where-l)/2):0);
        fflush(stdout);
    }
    return 0;
}
