/* Exact M(n) with forward checking.  For each target y maintain a bitset of
 * live options (window-start a, supersequence j) consistent with assigned bits.
 * Assigning a bit kills options; if an uncovered target loses all options we
 * prune immediately (strong forward check throughout the tree).
 *
 * Build: gcc -O3 -march=native -fopenmp -o exact_mn_fc exact_mn_fc.c
 * Usage: ./exact_mn_fc n pmin pmax [threads]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>

typedef unsigned __int128 u128;
static int n,T,N,nsup,p,W;
static u128 FULL;
static u128 *D;
static int *sup;                 /* sup[y*nsup+j] */
static uint64_t *kill;           /* kill[(pos*2+b)*T*W + y*W + w] */
static unsigned char *best;
static volatile int found;

static inline int pc128(u128 v){return __builtin_popcountll((uint64_t)v)+__builtin_popcountll((uint64_t)(v>>64));}
static inline void setbit(uint64_t *bs,int idx){ bs[idx>>6] |= (uint64_t)1<<(idx&63); }

static void precompute(void){
    N=1<<n; T=1<<(n-1); nsup=n+1;
    FULL=(T==128)?~(u128)0:(((u128)1<<T)-1);
    D=calloc(N,sizeof(u128));
    sup=malloc((size_t)T*nsup*sizeof(int));
    for(int x=0;x<N;x++){u128 m=0;for(int d=0;d<n;d++){int y=0;for(int i=0;i<n;i++){if(i==d)continue;y=(y<<1)|((x>>(n-1-i))&1);}m|=((u128)1<<y);}D[x]=m;}
    for(int y=0;y<T;y++){int c=0;for(int x=0;x<N;x++)if(D[x]&((u128)1<<y))sup[y*nsup+c++]=x;for(;c<nsup;c++)sup[y*nsup+c]=-1;}
}

static void build_kill(void){
    W=(p*nsup+63)/64;
    kill=calloc((size_t)p*2*T*W,sizeof(uint64_t));
    for(int pos=0;pos<p;pos++)for(int b=0;b<2;b++){
        uint64_t *K=kill+((size_t)(pos*2+b)*T)*W;
        for(int y=0;y<T;y++)for(int a=0;a<p;a++){
            /* does window a include pos? offset t=(pos-a+p)%p in [0,n) */
            int t=(pos-a+p)%p;
            if(t>=n) continue;
            for(int j=0;j<nsup;j++){
                int x=sup[y*nsup+j]; if(x<0)continue;
                int bit=(x>>(n-1-t))&1;
                if(bit!=b) setbit(K+y*W, a*nsup+j);
            }
        }
    }
}

static inline int any_empty(int depth,u128 C,const uint64_t *live){
    const uint64_t *L=live+(size_t)depth*T*W;
    for(int y=0;y<T;y++){
        if(C&((u128)1<<y)) continue;
        const uint64_t *Ly=L+y*W;
        uint64_t acc=0; for(int w=0;w<W;w++) acc|=Ly[w];
        if(acc==0) return 1;
    }
    return 0;
}

static void dfs(int i,unsigned char *ww,uint64_t *live,u128 *cov){
    if(found)return;
    u128 C=cov[i];
    if(i==p){
        u128 CC=C; int a0=p-n+1; if(a0<0)a0=0;
        for(int a=a0;a<p;a++){int x=0;for(int t=0;t<n;t++)x=(x<<1)|ww[(a+t)%p];CC|=D[x];if(CC==FULL)break;}
        if(CC==FULL){
            #pragma omp critical
            {if(!found){found=1;memcpy(best,ww,p);}}
        }
        return;
    }
    int rem=(p-i)+(n-1);
    if(T-pc128(C) > n*rem) return;
    for(int b=0;b<2;b++){
        ww[i]=b;
        /* coverage: non-wrap window ending at i */
        u128 nC=C;
        if(i>=n-1){
            int x=0;for(int t=0;t<n;t++)x=(x<<1)|ww[i-n+1+t];
            nC|=D[x];
        }
        cov[i+1]=nC;
        if(nC==FULL){
            for(int k=i+1;k<p;k++)ww[k]=0;
            #pragma omp critical
            {if(!found){found=1;memcpy(best,ww,p);}}
            return;
        }
        /* forward check: live[i+1] = live[i] & ~kill[i][b] */
        const uint64_t *Lp=live+(size_t)i*T*W;
        uint64_t *Lc=live+(size_t)(i+1)*T*W;
        const uint64_t *K=kill+((size_t)(i*2+b)*T)*W;
        for(int k=0;k<T*W;k++) Lc[k]=Lp[k]&~K[k];
        if(any_empty(i+1,nC,live)) continue;
        dfs(i+1,ww,live,cov);
        if(found)return;
    }
}

int main(int argc,char**argv){
    if(argc<4){fprintf(stderr,"usage: %s n pmin pmax [threads]\n",argv[0]);return 2;}
    n=atoi(argv[1]);int pmin=atoi(argv[2]),pmax=atoi(argv[3]);
    int threads=argc>4?atoi(argv[4]):omp_get_max_threads();
    omp_set_num_threads(threads);
    if(n<2||n>8){fprintf(stderr,"n 2..8\n");return 2;}
    precompute(); best=malloc(64);
    for(p=pmin;p<=pmax;p++){
        found=0; build_kill();
        int SPLIT=p-1<5?p-1:5; int base=1<<SPLIT;
        #pragma omp parallel for schedule(dynamic)
        for(int seg=0;seg<base;seg++){
            if(found)continue;
            uint64_t *live=calloc((size_t)(p+1)*T*W,sizeof(uint64_t));
            u128 *cov=calloc(p+1,sizeof(u128));
            for(int y=0;y<T;y++)for(int idx=0;idx<p*nsup;idx++){
                int x=sup[y*nsup+(idx%nsup)]; if(x>=0) setbit(live+y*W,idx);
            }
            unsigned char *ww=malloc(p);
            ww[0]=0;
            for(int j=0;j<SPLIT;j++)ww[1+j]=(seg>>(SPLIT-1-j))&1;
            u128 C=0;
            for(int i=0;i<=SPLIT;i++){
                int b=ww[i];
                if(i>=n-1){int x=0;for(int t=0;t<n;t++)x=(x<<1)|ww[i-n+1+t];C|=D[x];}
                cov[i+1]=C;
                const uint64_t *Lp=live+(size_t)i*T*W;
                uint64_t *Lc=live+(size_t)(i+1)*T*W;
                const uint64_t *K=kill+((size_t)(i*2+b)*T)*W;
                for(int k=0;k<T*W;k++)Lc[k]=Lp[k]&~K[k];
            }
            if(!any_empty(SPLIT+1,C,live)) dfs(SPLIT+1,ww,live,cov);
            free(ww);free(live);free(cov);
        }
        if(found){
            printf("n=%d p=%d COVER word=",n,p);
            for(int i=0;i<p;i++)putchar('0'+best[i]);
            printf(" ratio=%d*%d/%d\n",n,p,1<<n);fflush(stdout);
            free(kill);break;
        }else{
            printf("n=%d p=%d none\n",n,p);fflush(stdout);
            free(kill);
        }
    }
    return 0;
}