/* Enumerate symmetric Cayley generator sets on split cyclic extensions.
   A collision inside the radius-two tree is exactly a girth <5 violation.
   Directed generator pairs are atomic, involutions are singletons. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define N 340
#define K 16
#define LIMIT 800000
static int mul[N][N], iv[N], seen[N], gens[K], order, m, r, target, hits;
static long long nodes, total;
static int bounds[17]={0,0,0,0,0,0,0,0,80,96,124,154,203,226,280,308,336};
static void search(int start, int size) {
    if (++nodes>LIMIT) return;
    if (size==target) {
        printf("solution k=%d n=%d m=%d r=%d S=",target,order,m,r);
        for(int i=0;i<size;i++) printf(" %d",gens[i]);
        printf("\n"); fflush(stdout); hits++; return;
    }
    for(int x=start;x<order && nodes<=LIMIT && !hits;x++){
        int y=iv[x];
        if(y<x || seen[x] || seen[y]) continue;
        int s=size+1+(x!=y);
        if(s>target) continue;
        gens[size]=x;
        gens[s-1]=y;
        int changed[4*K+3], count=0;
        seen[x]=1; changed[count++]=x;
        if(x!=y){seen[y]=1; changed[count++]=y;}
        for(int a=0;a<s;a++){
            int u=gens[a];
            for(int b=(a<size?size:0);b<s;b++){
                int v=mul[u][gens[b]];
                if(!v) continue;
                if(seen[v]) goto restore;
                seen[v]=1; changed[count++]=v;
            }
        }
        search(x+1,s);
        restore: while(count) seen[changed[--count]]=0;
    }
}
int main(int argc, char **argv) {
    if(argc!=3) return 2;
    for(target=atoi(argv[1]);target<=atoi(argv[2]);target++){
        if(target<8 || target>16) return 2;
        total=0; int groups=0,capped=0; hits=0;
        for(order=bounds[target]-1; order>=target*target+1 && !hits; order--){
            if(order*target%2) continue;
            for(m=2;m<order && !hits;m++) if(order%m==0){
                int q=order/m, power[N];power[0]=1;
                for(r=2;r<m && !hits;r++){
                    for(int i=1;i<=q;i++) power[i]=(power[i-1]*r)%m;
                    if(power[q]!=1) continue;
                    int duplicate=0;
                    for(int i=1;i<q;i++) if(power[i]<r) {
                        int a=i,b=q;
                        while(b){int t=a%b;a=b;b=t;}
                        if(a==1) duplicate=1;
                    }
                    if(duplicate) continue;
                    for(int i=0;i<order;i++)for(int j=0;j<order;j++){
                        int a=(i+power[i/m]*(j%m))%m;
                        int b=(i/m+j/m)%q;
                        mul[i][j]=a+m*b;
                        if(!mul[i][j]) iv[i]=j;
                    }
                    nodes=0; search(1,0);
                    total+=nodes; groups++; capped+=nodes>LIMIT;
                }
            }
        }
        printf("k=%d sessions=%d truncated=%d nodes=%lld found=%d\n",target,groups,capped,total,hits);
        fflush(stdout);
    }
    return 0;
}
