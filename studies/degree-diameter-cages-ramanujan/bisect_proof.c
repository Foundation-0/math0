// Exact bisection by lower-rounded LDL terms, with x[0] fixed by complement.
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
static int n,p,imbalance,locks;
static int64_t r[128][128],x[128];
static uint64_t count;
static void visit(int i,int sum,int64_t left){
    count++;
    if(abs(abs(sum)-imbalance)>n-i)return;
    if(i>=p && left<0)return;
    if(i==n){
        printf("%" PRIu64,count);
        for(int j=0;j<n;j++)if(x[j]>0)printf(" %d",j);
        puts(""); exit(0);
    }
    int64_t dot=0;
    for(int j=0;j<i;j++)dot+=r[i][j]*x[j];
    for(int s=1;s>=(i>=locks?-1:1);s-=2){
        int64_t q;
        x[i]=s;
        if(i<p)q=r[i][i]+s*dot;
        else{
            int64_t a=llabs(dot+s*r[i][i])-(i+1);
            q=(a>0?a*a:0);
        }
        visit(i+1,sum+s,left-q);
    }
}
int main(int argc, char **argv){
    int64_t bound;
    if(scanf("%d%d%" SCNd64 "%d",&n,&p,&bound,&imbalance)!=4 || n<2 || n>128 || p>n)return 2;
    locks=argc>1?atoi(argv[1]):1;
    if(locks<1 || locks>n)return 2;
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)
        if(scanf("%" SCNd64,&r[i][j])!=1)return 2;
    visit(0,0,bound);
    printf("%" PRIu64 "\n",count);
    return 0;
}
