// Single-threaded parity optimizer, supports 96 qubits and 636 terms.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(__x86_64__)
#include <immintrin.h>
#endif
#define M 640
#define D 96
typedef unsigned __int128 label;
typedef struct {uint64_t x[M/64];} bits;
static int vectorized;
static uint64_t seed;
static unsigned rng(void){
    seed^=seed<<13; seed^=seed>>7; seed^=seed<<17;
    return (unsigned)(seed>>16);
}
static int low(label a){
    return (uint64_t)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);
}
static int cmp(const void *a,const void *b){
    label x=*(const label *)a,y=*(const label *)b;
    return (x>y)-(x<y);
}
static int reduce(label *a,int n){
    qsort(a,n,sizeof(label),cmp);
    int out=0;
    for(int j=0,k;j<n;j=k){
        for(k=j+1;k<n && a[j]==a[k];k++){}
        if(a[j] && (k-j)%2) a[out++]=a[j];
    }
    return out;
}
#if defined(__x86_64__)
__attribute__((target("avx512f")))
static void wide_xor(bits *a,const bits *b){
    __m512i x=_mm512_loadu_si512(a->x),y=_mm512_loadu_si512(b->x);
    _mm512_storeu_si512(a->x,_mm512_xor_si512(x,y));
}
#endif
static void add(bits *a,const bits *b,int w){
    int i=0;
#if defined(__x86_64__)
    if(vectorized && w>=4){wide_xor(a,b); i=8;}
#endif
    for(;i<w;i++)a->x[i]^=b->x[i];
}
static int has(const bits *r,int i){return (r->x[i>>6]>>(i&63))&1;}
static void set(bits *r,int i){r->x[i>>6]|=UINT64_C(1)<<(i&63);}
static int parity(const bits *a,const bits *b,int w){
    uint64_t x=0;
    for(int i=0;i<w;i++)x^=a->x[i]&b->x[i];
    return __builtin_parityll(x);
}
static void insert(bits *e,bits a,int w){
    for(int i=0;i<w;i++)while(a.x[i]){
        int p=i*64+__builtin_ctzll(a.x[i]);
        if(!has(&e[p],p)){e[p]=a;return;}
        add(&a,&e[p],w);
    }
}
// Each quotient point represents a pair {x,x+z}. Toggling selected
// pairs preserves degrees 1..3 iff their quotient moments through
// degree 2 vanish (including constant). Zero is an uncharged column.
static int todd(label *a,int n,int d,label z,int lift,label *b){
    label v[M]; unsigned char cnt[M]={0};
    int m=0,p=low(z);
    for(int i=-1;i<n;i++){
        label u=i<0?0:a[i];
        if(u>>p&1)u^=z;
        int j=0;
        while(j<m && v[j]!=u)j++;
        if(j==m)v[m++]=u;
        if(i>=0)cnt[j]++;
    }
    if(lift){
        label t=v[rng()%m]^v[rng()%m]^v[rng()%m];
        int j=0;while(j<m && v[j]!=t)j++;
        if(j==m)v[m++]=t;
    }
    int w=(m+63)/64;
    bits rows[D+1]={0},e[M]={0};
    for(int j=0;j<m;j++){
        set(&rows[d],j);
        for(label t=v[j];t;t&=t-1)set(&rows[low(t)],j);
    }
    insert(e,rows[d],w);
    for(int i=0;i<d;i++)if(i!=p){
        insert(e,rows[i],w);
        for(int k=0;k<i;k++)if(k!=p){
            bits r={0};
            for(int j=0;j<w;j++)r.x[j]=rows[i].x[j]&rows[k].x[j];
            insert(e,r,w);
        }
    }
    int nf=0,free_ix[M];
    for(int j=0;j<m;j++)if(!has(e+j,j))free_ix[nf++]=j;
    if(!nf)return -1;
    int gain=-10000; bits win={0};
    int limit=nf<=5?(1<<nf):24;
    for(int trial=1;trial<limit;trial++){
        bits sol={0};
        for(int j=0;j<nf;j++)if(nf<=5?(trial>>j&1):(int)(rng()&1))set(&sol,free_ix[j]);
        for(int j=m-1;j>=0;j--)if(has(&e[j],j)&&parity(&e[j],&sol,w))set(&sol,j);
        int g=0,moved=0;
        for(int j=0;j<m;j++)if(has(&sol,j)){g+=2*cnt[j]-2+(j==0);moved++;}
        if(moved && (g>gain || (g==gain && (rng()&1)))){gain=g;win=sol;}
    }
    if(gain<0)return -1;
    label temp[3*M]; memcpy(temp,a,n*sizeof(label));
    int k=n;
    for(int j=0;j<m;j++)if(has(&win,j)){temp[k++]=v[j];temp[k++]=v[j]^z;}
    k=reduce(temp,k);
    if(k>n)return -1;
    memcpy(b,temp,k*sizeof(label));return k;
}
// Spider-nest / punctured Reed-Muller moves through five support points.
static int flat(const label *a,int n,label *b){
    label temp[M+16]; int x=rng()%(n+1);
    label t=x==n?0:a[x];temp[n]=t;
    for(int k=1;k<16;k*=2){
        label z=a[rng()%n]^t;
        for(int i=0;i<k;i++){
            if(temp[n+i]==(z^t))return -1;
            temp[n+k+i]=temp[n+i]^z;
        }
    }
    memcpy(temp,a,n*sizeof(label));
    int k=reduce(temp,n+16);
    if(k>n)return -1;
    memcpy(b,temp,k*sizeof(label));return k;
}
int flip(uint64_t *buffer,int n,int d,int steps,uint64_t key,int *stats){
    if(d>D||d<1||n>M-4||n<0)return -1;
    seed=key|1;
#if defined(__x86_64__)
    vectorized=!!__builtin_cpu_supports("avx512f");
#endif
    label a[M],b[M];
    for(int j=0;j<n;j++)a[j]=buffer[2*j]|((label)buffer[2*j+1]<<64);
    n=reduce(a,n);
    int i=0,j=1;
    for(int trial=0;trial<steps && n>=7;trial++){
        int r;
        if(trial%4==3)r=flat(a,n,b);
        else{
            int x=i,y=j;
            if(trial%2){x=rng()%n;y=rng()%(n+1);}
            else if(++j>n){if(++i>=n)i=0;j=i+1;}
            if(x==y)continue;
            label z=a[x]^(y==n?0:a[y]);
            r=todd(a,n,d,z,trial%7==6,b);
        }
        stats[0]++;
        if(r>=0 && (r<n||rng()%6==0) && (r!=n||memcmp(a,b,r*sizeof(label)))){
            stats[trial%4==3?3:r==n?2:1]++;
            if(r<n){i=0;j=1;}
            n=r;memcpy(a,b,n*sizeof(label));
        }
    }
    for(int j=0;j<n;j++){buffer[2*j]=(uint64_t)a[j];buffer[2*j+1]=(uint64_t)(a[j]>>64);}
    return n;
}
// Lempel factor for an alternating Gram matrix. Split off hyperbolic
// planes, embedding a new plane with rows (1..1,1,0),(1..1,0,1).
int lempel(uint64_t *gram,int d,uint64_t *out){
    if(d>63||d<1)return -1;
    int n=1;out[0]=0;
    for(int i=0;i<d;i++){
        if(gram[i]>>i&1)return -1;
        if(!gram[i])continue;
        int j=__builtin_ctzll(gram[i]);
        uint64_t u=gram[i],v=gram[j];
        for(int k=0;k<d;k++){
            if(u>>k&1)gram[k]^=v;
            if(v>>k&1)gram[k]^=u;
        }
        for(int k=0;k<n;k++)out[k]^=u^v;
        out[n++]=u;out[n++]=v;
    }
    return n==1?0:n;
}
