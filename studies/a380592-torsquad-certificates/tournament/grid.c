// Independent cubature over four translates of the 31st roots of unity.
// Output: p, scale, n, then sums of F/product(run!) by index sum mod 31.
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <time.h>
typedef uint64_t W;
typedef unsigned __int128 D;
enum { Q=31, N=11 };
static const W primes[]={
    9772811191393976321ULL,14240382021745508353ULL,14379993610193993729ULL,
    14659216787090964481ULL,10261451750963675137ULL,13751741462175809537ULL
};
static W p, pinv, unit, f[Q][Q], recip[N+1], ext[N+1][Q];
static D bins[N+1][N*Q];
static int nmax;
// Montgomery multiplication, R=2^64, positive inverse of p mod R.
// Low words cancel, signed quotient strictly between -p and p.
static inline W mul(W x,W y) {
    D prod=(D)x*y;
    W hi=prod>>64;
    W sub=((D)((W)prod*pinv)*p)>>64;
    return hi-sub+(hi<sub?p:0);
}
static W power(W x,W e) {
    W ans=unit;
    for(;e;e>>=1,x=mul(x,x)) if(e&1) ans=mul(ans,x);
    return ans;
}
static void setup(int scale) {
    W x[Q];
    unit=-p; // 2^63 < p < 2^64
    pinv=2-p; // (p-1)^2 divisible by 2^64
    if(p*pinv!=1 || p<=(1ULL<<63)) exit(2);
    W omega=power((D)unit*2%p,(p-1)/Q);
    if(omega==unit || power(omega,Q)!=unit) exit(2);
    x[0]=(D)unit*scale%p;
    for(int i=1;i<Q;i++) x[i]=mul(omega,x[i-1]);
    for(int i=0;i<Q;i++) {
        ext[0][i]=unit;
        for(int j=0;j<Q;j++) {
            W b=((D)power(x[i],3)+power(x[j],3)+mul(x[i],x[j]))%p;
            f[i][j]=mul(b,b);
        }
    }
    for(int i=1;i<=N;i++) recip[i]=power((D)i*unit%p,p-2);
}
// ext[k][x] is the product of k new pair factors if x is appended.
// w is the prefix weight including the factorial denominator.
static void walk(int k, int last, int run, int sum, W w) {
    int d=k+1;
    for(int x=last;x<Q;x++) {
        int len=x==last?run+1:1;
        W t=mul(w,ext[k][x]);
        if(len>1) t=mul(t,recip[len]);
        int s=sum+x;
        bins[d][s]+=t;
        if(d==nmax-1) {
            D *out=bins[d+1]+s;
            // Fuse the last two levels, generating no child arrays.
            W u=mul(ext[k][x],f[x][x]);
            out[x]+=mul(mul(t,u),recip[len+1]);
            for(int y=x+1;y<Q;y++)
                out[y]+=mul(t,mul(ext[k][y],f[x][y]));
        } else {
            for(int y=x;y<Q;y++) ext[d][y]=mul(ext[k][y],f[x][y]);
            walk(d,x,len,s,t);
        }
    }
}
int main(int argc, char **argv) {
    if(argc!=4) return 1;
    int i=atoi(argv[1]), scale=atoi(argv[2]);
    nmax=atoi(argv[3]);
    if(i<0 || i>=6 || scale<1 || scale>4 || nmax<2 || nmax>N) return 1;
    p=primes[i];
    setup(scale);
    walk(0,0,0,0,unit);
    for(int n=1;n<=nmax;n++){
        printf("%lu %d %d",p,scale,n);
        for(int b=0;b<Q;b++){
            D t=0;
            for(int j=b;j<=n*(Q-1);j+=Q) t+=bins[n][j];
            printf(" %lu",mul(t%p,1));
        }
        puts("");
    }
    fprintf(stderr,"prime=%lu scale=%d N=%d cpu=%.6f\n",p,scale,nmax,(double)clock()/CLOCKS_PER_SEC);
}
