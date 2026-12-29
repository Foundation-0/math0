/* QC Tanner graphs with 3 x 4 exponents. Exhaustive iterative deepening.
   Usage: q and 12 row-major shifts on stdin, then an upper bound on b
   (0 = stopping set, positive = elementary absorbing set 1 <= b <= bound). */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef __uint128_t Bits;
enum { MAXQ=42 };
static Bits adj[4*MAXQ];
static int nbr[3*MAXQ][4], blocked[4*MAXQ], path[4*MAXQ];
static int maxb, limit;
static uint64_t visits;
static int weight(Bits x) {
    return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));
}
static int first(Bits x) {
    return (uint64_t)x? __builtin_ctzll((uint64_t)x) : 64+__builtin_ctzll((uint64_t)(x>>64));
}
/* open = current degree 1 checks still available to be paired.
   closed = degree >= 2. odd = degree 1 checks left unsatisfied permanently. */
static int visit(int n, Bits open, Bits closed, Bits odd, int budget) {
    visits++;
    if(!open) {
        if(maxb){
            if(!odd) return 0;
            for(int i=0;i<n;i++) if(weight(adj[path[i]]&odd)>1) return 0;
        }
        printf("%d %d",n,weight(odd));
        for(int i=0;i<n;i++) printf(" %d",path[i]);
        puts(""); return 1;
    }
    if(weight(open)>3*(limit-n)+budget) return 0;
    int c=first(open);
    if(n<limit){
        int changed[4], used=0;
        for(int k=0;k<4;k++){
            int v=nbr[c][k]; Bits x=adj[v];
            if(blocked[v] || (x&odd) || (maxb && (x&closed))) continue;
            /* Later branches may not use a previously tried first neighbour. */
            blocked[v]=1; changed[used++]=v; path[n]=v;
            if(visit(n+1,(open^x)&~closed,closed|(open&x),odd,budget)) return 1;
        }
        while(used) blocked[changed[--used]]=0;
    }
    Bits y=(Bits)1<<c;
    return budget && visit(n,open^y,closed,odd|y,budget-1);
}
int main(void) {
    int q;
    if(scanf("%d",&q)!=1 || q<1 || q>MAXQ)return 2;
    for(int r=0;r<3;r++)for(int j=0;j<4;j++){
        int w;
        if(scanf("%d",&w)!=1 || w<0 || w>=q)return 2;
        for(int z=0;z<q;z++){
            int v=j*q+z,c=r*q+(z+w)%q;
            adj[v]|=(Bits)1<<c;
            nbr[c][j]=v;
        }
    }
    if(scanf("%d",&maxb)!=1 || maxb<0 || maxb>4*q)return 2;
    for(limit=1;limit<=4*q;limit++){
        visits=0;
        for(int j=0;j<4;j++){
            /* Cyclic translation sends a variable in the least occupied
               column to shift 0. Exclude all earlier columns. */
            path[0]=q*j;
            for(int i=0;i<4*q;i++) blocked[i]=i<=q*j;
            if(visit(1,adj[q*j],0,0,maxb)) return 0;
        }
        printf("excluded %d %llu\n",limit,(unsigned long long)visits);
    }
    return 1;
}
