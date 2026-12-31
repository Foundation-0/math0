/* Deterministic trial-limited Cayley search at higher out-degree. */
#include "action.h"
static unsigned seen[LIMIT],epoch;
static uint64_t trials,cap;
static int D,best,k,g[10],bg[10],rep[LIMIT];
static inline void score(void){
    unsigned mark=++epoch;
    if(!mark){memset(seen,0,sizeof(seen));mark=++epoch;}
    trials++;
    int reached=1,q[LIMIT],i=0;q[0]=0;seen[0]=mark;
    for(int d=1;d<=D;d++){
        int end=reached;
        for(;i<end;i++)for(int j=0;j<k;j++){
            int v=T[q[i]][g[j]];
            if(seen[v]!=mark){seen[v]=mark;q[reached++]=v;}
        }
        if(d==D-1&&reached+k*(reached-end)<=n-best)return;
    }
    if(n-reached<best){best=n-reached;memcpy(bg,g,sizeof(bg));}
}
static void extend(int start,int l){
    if(l==k){score();return;}
    for(int x=start;x<n&&best&&trials<cap;x++){
        if(!l&&rep[x]!=x)continue;
        if(l&&(rep[x]<g[0]||rep[inv[x]]<g[0]))continue;
        if(!l&&rep[inv[x]]<x)continue;
        g[l]=x;extend(x+1,l+1);
    }
}
static void search(void){
    best=n;trials=0;
    for(int x=0;x<n;x++){
        int v=x;
        for(int y=0;y<n;y++){
            int z=T[T[inv[y]][x]][y];
            if(z<v)v=z;
        }
        rep[x]=v;
    }
    extend(1,0);
    printf("k %d D %d n %d id %d miss %d gens", k,D,n,id,best);
    for(int i=0;i<k;i++)printf(" %d",bg[i]);
    printf(" trials %llu\n",(unsigned long long)trials);
    fflush(stdout);
}
int main(int argc,char **argv){
    if(argc!=6)return 2;
    k=atoi(argv[1]);D=atoi(argv[2]);cap=strtoull(argv[3],0,10);
    int lo=atoi(argv[4]),hi=atoi(argv[5]);
    if(D<1||D>8||k<1||k>10||!cap)return 2;
    while(read_group())if(n>=lo&&n<=hi)search();
}
