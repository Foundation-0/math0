/* Minimise uncovered undirected differences by exchanging one voltage.
   Group C_m x C_h. Score is the number of {x,-x} orbits not covered. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define N 320
#define K 20
static int n,k,miss,delta[N][N],mult[N],set[K],in[N],ban[N];
static uint64_t seed;
static uint32_t rand32(void){
    seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;
    return seed>>18;
}
static inline void add(int i,int x){
    const int *row=delta[x];
    in[x]=1;set[i]=x;
    for(int j=0;j<k;j++) if(j!=i)miss-= (mult[row[set[j]]]++==0);
}
static inline void del(int i){
    const int *row=delta[set[i]];
    in[set[i]]=0;
    for(int j=0;j<k;j++) if(j!=i)miss+=(--mult[row[set[j]]]==0);
}
int main(int argc,char **argv){
    if(argc!=6)return 2;
    int m=atoi(argv[1]),h=atoi(argv[2]);k=atoi(argv[3]);n=m*h;
    if(m<1||h<1||n>N||k<3||k>K||k*2>n)return 2;
    seed=strtoull(argv[4],0,10);
    int iters=atoi(argv[5]),best=n;
    int total=0;
    for(int x=0;x<n;x++)for(int y=0;y<n;y++){
        int a=(x%m-y%m+m)%m, b=(x/m-y/m+h)%h;
        int u=a+m*b,v=(m-a)%m+m*((h-b)%h);
        delta[x][y]=u<v?u:v;
        if(y==0 && x && u<=v)total++;
    }
    for(int t=0;t<iters;t++){
        if(t%2500==0){
            memset(in,0,sizeof(in));memset(mult,0,sizeof(mult));memset(ban,0,sizeof(ban));miss=total;
            for(int i=0;i<k;i++){
                int x=0;while(in[x])x=rand32()%n;
                set[i]=x;in[x]=1;
                for(int j=0;j<i;j++)miss-=(mult[delta[x][set[j]]]++==0);
            }
        }
        int i=1+rand32()%(k-1);
        int old=set[i];del(i);
        int low=n,nlow=0,choice=0;
        for(int x=1;x<n;x++)if(!in[x] && x!=old){
            int score=miss;
            const int *row=delta[x];
            for(int j=0;j<k;j++) if(j!=i)score-=(mult[row[set[j]]]++==0);
            for(int j=0;j<k;j++) if(j!=i)mult[row[set[j]]]--;
            if(ban[x]>t&&score>=best)continue;
            if(score<low){choice=x;low=score;nlow=1;}
            else if(score==low && rand32()%(++nlow)==0)choice=x;
        }
        ban[old]=t+5+rand32()%13;
        add(i,choice);
        if(miss<best){
            best=miss;
            printf("%d x %d k %d iter %d miss %d S",m,h,k,t,miss);
            for(int j=0;j<k;j++)printf(" %d",set[j]);
            puts("");fflush(stdout);
            if(!miss)break;
        }
    }
}
