/* Tabu search in a two-vertex nonabelian voltage lift.  S is the set
   of voltages from the left vertex to the right vertex.  For diameter
   5 test whether both (SS^-1)^2 and (S^-1S)^2 cover the group.
   At diameter 4 it suffices to test SS^-1S. */
#include "action.h"
static int k,D,gen[16],tabu[LIMIT];
static unsigned marks[LIMIT],stamp;
static uint64_t seed;
static unsigned rnd(void){
    seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;
    return seed>>20;
}
static inline int deficit(int rev){
    uint16_t pos[16],neg[16],pair[242];
    for(int i=0;i<k;i++){
        int x=gen[i];
        pos[i]=rev?inv[x]:x;neg[i]=inv[pos[i]];
    }
    if(D==3){unsigned epoch=++stamp; if(!epoch){memset(marks,0,sizeof(marks));epoch=++stamp;} int z=n; for(int i=0;i<k;i++)for(int j=0;j<k;j++){int u=T[pos[i]][neg[j]];z-=marks[u]!=epoch;marks[u]=epoch;} return z;}
    int m=0;
    pair[m++]=0;
    for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j)pair[m++]=T[pos[i]][neg[j]];
    unsigned epoch=++stamp;
    if(!epoch){memset(marks,0,sizeof(marks));epoch=++stamp;}
    int z=n;
    const uint16_t *right=D==5?pair:pos;
    int w=D==5?m:k;
    for(int i=0;i<m;i++){
        const uint16_t *row=T[pair[i]];
        for(int j=0;j<w;j++){
            int u=row[right[j]];
            z-=marks[u]!=epoch;marks[u]=epoch;
        }
    }
    return z;
}
static void run(int iters){
    int best=2*n+1;
    for(int t=0;t<iters;t++){
        if(t%128==0){
            memset(tabu,0,sizeof(tabu));
            for(int i=1;i<k;i++)gen[i]=1+rnd()%(n-1);
        }
        int j=1+rnd()%(k-1),old=gen[j],low=3*n,count=0,choice=old;
        int a=0,b=0;
        for(int u=0;u<32;u++){
            int x=1+rnd()%(n-1),dup=0;
            for(int i=0;i<k;i++)if(gen[i]==x)dup++;
            if(dup||x==old)continue;
            gen[j]=x;
            int l=deficit(0);
            if(l>low)continue;
            int r=D!=4?deficit(1):0;
            int s=l+r;
            if(tabu[x]>t&&s>=best)continue;
            if(s>low)continue;
            if(s<low)count=0;
            if(rnd()%(++count)==0){low=s;choice=x;a=l;b=r;}
        }
        gen[j]=choice;tabu[old]=t+8+rnd()%16;
        if(low<best){
            best=low;
            printf("k %d D %d n %d id %d iter %d miss %d (%d %d) gens",k,D,n,id,t,best,a,b);
            for(int i=0;i<k;i++)printf(" %d",gen[i]);
            puts("");fflush(stdout);
            if(!best)break;
        }
    }
}
int main(int argc,char **argv){
    if(argc!=7)return 2;
    k=atoi(argv[1]);D=atoi(argv[2]);int order=atoi(argv[3]),idx=atoi(argv[4]),iters=atoi(argv[5]);
    seed=strtoull(argv[6],0,10);
    if((D!=3&&D!=4&&D!=5)||k<3||k>15||iters<1||iters>100000000||!seed)return 2;
    while(read_group())if(n==order&&id==idx)run(iters);
}
