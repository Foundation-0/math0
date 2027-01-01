/* Exhaustive check of sparsest halves on circulants and generalized Petersen graphs. */
/* uniform-weight sparsest half on circulants and generalized Petersen graphs with odd girth>=7; ratio = best * 2*(odd girth)^2 */
#include <stdio.h>
#include <string.h>
static int n;static unsigned adj[32];
static int og(){int b=99;for(int s=0;s<n;s++){unsigned f=1u<<s;for(int l=1;l<b;l++){unsigned t=0;for(unsigned z=f;z;z&=z-1)t|=adj[__builtin_ctz(z)];f=t;if((l&1)&&(f>>s&1)){b=l;break;}}}return b;}
/* value of the sparsest half times 2: for n even 2*e(S), |S|=n/2; n odd 2e(S)+d_S(v) */
static int best;static void rec(int v,unsigned S,int left,int e){if(2*e>=best)return;if(!left){int val=2*e;if(n&1){int m=99;for(int u=0;u<n;u++)if(!(S>>u&1)){int d=__builtin_popcount(adj[u]&S);if(d<m)m=d;}val+=m;}if(val<best)best=val;return;}
 if(n-v<left)return;rec(v+1,S|1u<<v,left-1,e+__builtin_popcount(adj[v]&S));rec(v+1,S,left,e);}
static int tested,tight;
static void go(const char*nm,int a,int b,int c){
 int g=og();if(g<7||g>n)return;
 best=1<<20;rec(0,0,n/2,0);tested++;
 if(best*g*g>n*n){puts("FAIL");return;}
 if(best*g*g==n*n){
    tight++;
    int q=0;
    for(int i=0;i<n;i++){
        int same=0;
        for(int j=0;j<n;j++)same+=adj[i]==adj[j];
        if(same*g!=n || __builtin_popcount(adj[i])*g!=2*n){puts("FAIL");return;}
        int old=0;
        for(int j=0;j<i;j++)old|=adj[i]==adj[j];
        if(!old)q++;
    }
    if(q!=g)puts("FAIL");
 }
}
int main(){for(n=7;n<=24;n++)for(int a=1;a<=n/2;a++)for(int b=a;b<=n/2;b++)for(int c=b;c<=n/2;c++){if(n>21&&c>b)continue;memset(adj,0,sizeof adj);int S[3]={a,b,c};for(int i=0;i<n;i++)for(int k=0;k<3;k++){int j=(i+S[k])%n;if(j!=i){adj[i]|=1u<<j;adj[j]|=1u<<i;}}go("circ",a,b,c);}
 for(int m=5;m<=13;m++)for(int k=1;2*k<m;k++){n=2*m;memset(adj,0,sizeof adj);for(int i=0;i<m;i++){int e[3][2]={{i,(i+1)%m},{i,m+i},{m+i,m+(i+k)%m}};for(int t=0;t<3;t++){adj[e[t][0]]|=1u<<e[t][1];adj[e[t][1]]|=1u<<e[t][0];}}go("GP",m,k,0);}
 printf("symmetric %d tight %d\n",tested,tight);}
