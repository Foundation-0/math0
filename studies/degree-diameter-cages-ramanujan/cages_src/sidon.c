/* Difference packing for degree k, girth >=6 in Haar graphs. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
enum { MAXN=250, CAP=50000 };
static int n,m,r,target,inv[MAXN],prod[MAXN][MAXN],used[MAXN],s[16],order[MAXN];
static long long nodes;
static uint64_t seed=6706;
static unsigned rnd(unsigned limit){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed%limit;}
static int search(int start,int d) {
    if(++nodes>CAP)return 0;
    if(d==target){
        printf("candidate n=%d m=%d r=%d S=",n,m,r);
        for(int j=0;j<d;j++)printf(" %d",s[j]);
        puts("");return 1;
    }
    int next[32];
    for(int i=start;i<=n-target+d && nodes<=CAP;i++){
        int v=order[i],t=0;s[d]=v;
        for(int j=0;j<d;j++){
            int x=prod[v][inv[s[j]]],y=inv[x];
            if(x==y || used[x] || used[y])goto undo;
            used[x]=used[y]=1;
            next[t++]=x;next[t++]=y;
        }
        if(search(i+1,d+1))return 1;
        undo: while(t)used[next[--t]]=0;
    }
    return 0;
}
static void run(int k,int best) {
    target=k;
    int groups=0,truncated=0;
    long long count=0;
    for(n=best/2-1;n>=k*(k-1)+1;n--){
        for(m=2;m<=n;m++)if(n%m==0)for(r=1;r<m;r++){
            int p[MAXN],e=n/m;p[0]=1;
            for(int i=1;i<=e;i++)p[i]=p[i-1]*r%m;
            if(p[e]!=1)continue;
            for(int i=0;i<n;i++){
                for(int j=0;j<n;j++){
                    prod[i][j]=(i+p[i/m]*(j%m))%m+((i/m+j/m)%e)*m;
                    if(!prod[i][j])inv[i]=j;
                }
                order[i]=i;
            }
            for(int i=n-1;i>1;i--){
                int j=1+rnd(i);
                order[i]=order[j];order[j]=i;
            }
            groups++;nodes=0;
            if(search(1,1))return;
            count+=nodes;truncated+=nodes>CAP;
        }
    }
    printf("k=%d g=6 presentations=%d truncated=%d nodes=%lld no hit\n",k,groups,truncated,count);
    fflush(stdout);
}
int main(void){
    run(7,90);run(11,240);run(13,336);run(15,456);run(16,496);
}
