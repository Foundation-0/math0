/* Try to smooth many pairwise opposite lines of a Desarguesian spread
   in the symplectic generalized quadrangle W(q). See CAGES.md. */
#include <stdlib.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define N 50
#define M 106
static int q,n,d,goal,size,step,glob,table[N][N],logq[N],dif[N][N];
static uint8_t mate[M][8], clash[8][M][M];
static int a[N],cost[N][M],tab[N][M],energy;
static uint64_t seed=67;
static unsigned rnd(unsigned limit){ seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed%limit; }
static int minus(int x,int y) {
    return (x%q+q-y%q)%q+q*((x/q+q-y/q)%q);
}
static void generate(int used){
    if(used+1==(1<<d)){
        ++size;
        memcpy(mate[size],mate[0],sizeof(mate[0]));
        return;
    }
    int i=__builtin_ctz((unsigned)~used);
    for(int j=i+1;j<d;j++) if(!(used>>j&1)){
        mate[0][i]=j;mate[0][j]=i;
        generate(used|(1<<i)|(1<<j));
    }
}
static void setup(void) {
    n=q*q+1;d=q+1;
    int beta=(q==5?2:3);
    for(int x=0;x<n-1;x++)for(int y=0;y<n-1;y++){
        int a=x%q,b=x/q,c=y%q,e=y/q;
        table[x][y]=(a*c+beta*b*e)%q+q*((a*e+b*c)%q);
    }
    int g;
    for(g=q;g<n-1;g++){
        int y=g,i=1;
        while(y!=1&&i<n) y=table[y][g],i++;
        if(i==n-2)break;
    }
    if(g==n-1)exit(2);
    int z=1;
    for(int i=0;i<n-2;i++)logq[z]=i%d,z=table[z][g];
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        dif[i][j]=(d+logq[q]-logq[(i==n-1||j==n-1)?1:minus(i,j)])%d;
    generate(0);
    for(int r=0;r<d;r++)for(int x=1;x<=size;x++)for(int y=1;y<=size;y++){
        int c=0;
        for(int i=0;i<d;i++){
            int j=mate[x][i],u=(r+d-i)%d,v=(r+d-j)%d;
            if(i<j && mate[y][u]==v)c++;
        }
        clash[r][x][y]=c;
    }
}
static void change(int i,int x){
    int old=a[i];
    energy+=cost[i][x]-cost[i][old];
    a[i]=x;
    for(int j=0;j<n;j++)if(i!=j){
        int r=dif[i][j];
        for(int y=1;y<=size;y++)cost[j][y]+=clash[r][x][y]-clash[r][old][y];
    }
}
static int best_change(int i){
    int x=0,min=10000,ties=0;
    for(int y=1;y<=size;y++) if(y!=a[i]){
        int c=cost[i][y];
        if(tab[i][y]>step && energy+c-cost[i][a[i]]>=glob)continue;
        if(c<min)min=c,x=y,ties=1;
        else if(c==min && !rnd(++ties))x=y;
    }
    return x;
}
static void solve(int rounds){
    glob=10000;
    for(int trial=0;trial<rounds;trial++){
        memset(cost,0,sizeof(cost));memset(a,0,sizeof(a));memset(tab,0,sizeof(tab));
        energy=0;
        for(int i=0;i<goal;i++) change(i,1+rnd(size));
        for(step=1;step<=5000;step++){
            if(energy<glob) {
                glob=energy;
                printf("q=%d goal=%d trial=%d step=%d conflicts=%d\n",q,goal,trial,step,glob);fflush(stdout);
            }
            if(energy==0){
                for(int i=0;i<n;i++)printf("%d ",a[i]);
                puts("");return;
            }
            int i=0,best=-1,ties=0;
            for(int j=0;j<n;j++)if(a[j]&&cost[j][a[j]]){
                int c=cost[j][a[j]]*4+(int)rnd(12);
                if(c>best) i=j,best=c,ties=1;
                else if(c==best && !rnd(++ties)) i=j;
            }
            int x=best_change(i);
            int gain=cost[i][x]-cost[i][a[i]];
            if(!x || rnd(100)<3)x=1+rnd(size);
            if(gain>=0 && rnd(2)==0) {
                int j;do{j=rnd(n);}while(a[j]);
                tab[i][a[i]]=step+3+rnd(7);
                change(i,0);
                x=best_change(j);
                if(!x)x=1+rnd(size);
                change(j,x);
            }else{
                tab[i][a[i]]=step+3+rnd(7);
                change(i,x);
            }
        }
    }
}
int main(int argc,char **argv){
    if(argc!=4)return 2;
    q=atoi(argv[1]);goal=atoi(argv[2]);
    if((q!=5&&q!=7) || goal<1 || goal>q*q)return 2;
    setup();solve(atoi(argv[3]));
}
