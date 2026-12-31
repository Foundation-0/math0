/* Two-vertex nonabelian voltage lifts with one loop per side,
   or a four-edge bipartite bundle. Filter by Moore-tree collisions. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { M=530, SAMPLES=7000 };
static int n,m,r,k,g,prod[M][M],inv[M],link[2*M][5],mark[2*M],stamp;
static uint64_t seed=673;
static unsigned rnd(unsigned limit){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed%limit;}
static int step(int u,int a) {
    int h=u>=n,i=h?n:0;
    int b=link[i][a];
    return (b>=n? n+prod[u-i][b-n] : prod[u-i][b]);
}
static int tree(int root) {
    int v[2*M],par[2*M],level[2*M],end=1;
    ++stamp;
    v[0]=root;par[0]=-1;level[0]=0;mark[root]=stamp;
    if(g%2==0) {
        v[1]=n;par[1]=0;par[0]=n;level[1]=0;mark[n]=stamp;end=2;
    }
    for(int i=0;i<end && level[i]<(g-1)/2;i++){
        for(int j=0;j<k;j++){
            int y=step(v[i],j);
            if(y==par[i])continue;
            if(mark[y]==stamp)return 0;
            mark[y]=stamp;
            level[end]=level[i]+1;par[end]=v[i];v[end++]=y;
        }
    }
    return 1;
}
static long long count;
static int test(void) {
    int x,y,z;
    if(g==10){
        x=1+rnd(n-1);y=1+rnd(n-1);z=1+rnd(n-1);
        if(x==y||x==z||y==z)return 0;
        link[0][1]=n+x;link[0][2]=n+y;link[0][3]=n+z;
        link[n][1]=inv[x];link[n][2]=inv[y];link[n][3]=inv[z];
    }else{
        x=1+rnd(n-1);y=1+rnd(n-1);
        if(x==inv[x] || y==inv[y])return 0;
        link[0][1]=x;link[0][2]=inv[x];link[n][1]=n+y;link[n][2]=n+inv[y];
        for(int i=3;i<k;i++){
            z=1+rnd(n-1);
            if(i>3 && link[0][3]==n+z)return 0;
            link[0][i]=n+z;link[n][i]=inv[z];
        }
    }
    ++count;
    if(!tree(0)||(g%2 && !tree(n)))return 0;
    printf("candidate k=%d g=%d n=%d m=%d r=%d\n",k,g,n,m,r);
    for(int i=0;i<k;i++)printf(" %d %d\n",link[0][i],link[n][i]);
    return 1;
}
static void run(int degree,int girth,int lower,int upper){
    k=degree;g=girth;count=0;int groups=0;
    for(n=(upper-1)/2;n>=(lower+1)/2;n--){
        link[0][0]=n;link[n][0]=0;
        for(m=2;m<n;m++)if(n%m==0)for(r=2;r<m;r++){
            int p[M],e=n/m;p[0]=1;
            for(int i=1;i<=e;i++)p[i]=p[i-1]*r%m;
            if(p[e]!=1)continue;
            for(int i=0;i<n;i++)for(int j=0;j<n;j++){
                prod[i][j]=(i+p[i/m]*(j%m))%m+((i/m+j/m)%e)*m;
                if(!prod[i][j])inv[i]=j;
            }
            groups++;
            for(int i=0;i<SAMPLES;i++)if(test())return;
        }
    }
    printf("k=%d g=%d presentations=%d trials=%lld no hit\n",k,g,groups,count);
    fflush(stdout);
}
int main(void){
    run(3,13,190,272);run(4,9,161,270);run(4,10,242,320);
    run(4,11,485,712);run(5,9,426,1056);
}
