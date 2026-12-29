// Coefficients of product (x_i^3+x_j^3+x_i x_j)^2, by star removal.
// Only equal-demand opponents are quotiented, never the pivot.
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <time.h>
typedef unsigned __int128 U;
typedef uint64_t L;
typedef struct { U lo; L hi; } Wide;
enum { N=11, S=30, H=1<<22 };
static const int opp[]={0,1,2,3,4,6}, own[]={6,4,2,3,1,0}, mult[]={1,2,1,2,2,1};
static uint32_t bin[S+N+1][N+1];
static L *small[8];
static U *large[11];
static uint32_t *keys[11], mask[11];
static L states[12], edges[12];
static void init(void) {
    for(int i=0;i<=S+N;i++) {
        bin[i][0]=1;
        for(int j=1;j<=i && j<=N;j++) bin[i][j]=bin[i-1][j-1]+bin[i-1][j];
    }
    for(int k=1;k<=10;k++){
        if(k<=7) {
            int cap=(6*(k-1)<S?6*(k-1):S);
            small[k]=calloc(bin[cap+k][k],sizeof(L));
            if(!small[k]) exit(2);
        } else {
            uint32_t z=k==8?H:k==9?H/4:1<<16;
            mask[k]=z-1;
            keys[k]=calloc(z,sizeof(uint32_t));
            large[k]=calloc(z,sizeof(U));
            if(!keys[k] || !large[k]) exit(2);
        }
    }
}
static inline uint32_t rank_tuple(int k,const int *a){
    uint32_t id=0;
    for(int i=0;i<k;++i) id+=bin[a[i]+i][i+1];
    return id;
}
static inline U count(int k,const int *a);
typedef struct {
    int m, x[N], first[N], last[N], l[N], h[N], b[N], run[N];
    Wide sum;
    L visits;
} Row;
static void extend(Row *r, int i, int left, int lower, int repeats, L w) {
    int m=r->m, a=r->x[i];
    int same=r->run[i]>1;
    int z0=same && lower>r->first[i]?lower:r->first[i];
    for(int z=z0;z<=r->last[i];z++){
        int need=left-own[z];
        if(need<r->l[i+1] || need>r->h[i+1]) continue;
        int reps=same && z==lower?repeats+1:1;
        L weight=w*mult[z];
        if(same) weight=weight*r->run[i]/reps;
        int t=a-opp[z], j=i;
        while(j && r->b[j-1]>t) {
            r->b[j]=r->b[j-1];
            j--;
        }
        r->b[j]=t;
        if(i+1<m) extend(r,i+1,need,z,reps,weight);
        else {
            r->visits++;
            U val=count(m,r->b);
            if(m==10){
                U low=(U)(L)val*weight;
                U high=(val>>64)*weight+(low>>64);
                U prod=((U)(L)high<<64)|(L)low;
                r->sum.lo+=prod;
                r->sum.hi+=(high>>64)+(r->sum.lo<prod);
            } else r->sum.lo+=val*weight;
        }
        for(;j<i;j++) r->b[j]=r->b[j+1];
    }
}
static Wide solve(int k,const int *a){
    Row r;
    int m=k-1;
    r.m=m; r.sum=(Wide){0,0}; r.visits=0;
    int tot=0, mind=0, maxd=0;
    for(int i=0;i<k;i++) {
        int t=a[i];
        tot+=t;
        mind+=t%3;
        int excess=t-2*m;
        maxd+=t-(excess>0?3*((excess+1)/2):0);
    }
    int nd=6*k*m-2*tot;
    if(nd<mind || nd>maxd) return r.sum;
    if(k==1) return (Wide){1,0};
    int pivot=k-1;
    int goal=a[pivot];
    r.l[m]=r.h[m]=0;
    for(int i=m-1;i>=0;i--){
        int t=r.x[i]=a[i+(i>=pivot)];
        int lo=0,hi=5;
        while(t-opp[lo]>6*(m-1)) lo++;
        while(t<opp[hi]) hi--;
        if(lo>hi) return r.sum;
        r.first[i]=lo; r.last[i]=hi;
        // own is decreasing apart from entries at indices 2 and 3.
        r.l[i]=r.l[i+1]+own[hi]-(hi==3 && lo<=2);
        r.h[i]=r.h[i+1]+own[lo]+(lo==2 && hi>=3);
    }
    for(int i=0;i<m;i++) r.run[i]=(i && r.x[i]==r.x[i-1])?r.run[i-1]+1:1;
    extend(&r,0,goal,0,0,1);
    edges[k]+=r.visits;
    return r.sum;
}
static inline U count(int k,const int *a) {
    uint32_t id=rank_tuple(k,a);
    if(k<=7){
        L *slot=small[k]+id;
        if(!*slot) {
            states[k]++;
            *slot=1+(L)solve(k,a).lo;
        }
        return *slot-1;
    }
    uint32_t pos=(id*2654435761u)&mask[k];
    while(keys[k][pos] && keys[k][pos]!=id+1) pos=(pos+1)&mask[k];
    if(!keys[k][pos]){
        if(++states[k]>mask[k]*9/10) {
            fprintf(stderr,"hash full k=%d\n",k);exit(3);
        }
        keys[k][pos]=id+1;
        large[k][pos]=solve(k,a).lo;
    }
    return large[k][pos];
}
static void printwide(Wide u) {
    char buf[64];int n=0;
    do {
        U t=((U)(u.hi%10)<<64)|(L)(u.lo>>64);
        U a=((U)(t%10)<<64)|(L)u.lo;
        buf[n++]='0'+a%10;
        u.hi/=10;
        u.lo=(t/10<<64)|(a/10);
    }while(u.hi || u.lo);
    while(n) putchar(buf[--n]);
}
int main(int argc, char **argv) {
    int start=argc>=2?atoi(argv[1]):1, stop=argc>=3?atoi(argv[2]):11;
    if(start<1 || start>stop || stop>11) return 1;
    init();
    for(int k=start;k<=stop;k++) {
        for(int s=2*(k-1);s<=3*(k-1);s++){
            int a[N];
            for(int i=0;i<k;i++) a[i]=s;
            Wide ans=solve(k,a);
            printf("%d %d ",k,s); printwide(ans);puts("");fflush(stdout);
            fprintf(stderr,"n=%d s=%d cpu=%.6f",k,s,(double)clock()/CLOCKS_PER_SEC);
            for(int i=4;i<=k;i++) fprintf(stderr," %d:%lu/%lu",i,states[i],edges[i]);
            fputc('\n',stderr);
        }
    }
}

