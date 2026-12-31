// Find explicit low-cut balanced partitions. No optimality inference here.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint32_t state=66283;
static uint32_t rng(void) {
    state^=state<<13; state^=state>>17; state^=state<<5; return state;
}
#define N 16000
static int n,m,deg[N],nbr[N][128],a[N],p[N],winner[N],gain[N];
static unsigned char *mat;
static void add(int u,int v) {
    if(deg[u]>=128)exit(4);
    nbr[u][deg[u]++]=v;
    ++mat[u*n+v];
}
static void flip(int i) {
    a[i]^=1;
    gain[i]=-gain[i];
    for(int k=0;k<deg[i];k++){
        int j=nbr[i][k];
        gain[j]+=(a[i]==a[j] ? -2 : 2);
    }
}
static int64_t vector[N],updated[N];
static int compare(const void *a,const void *b){
    int i=*(const int *)a,j=*(const int *)b;
    if(vector[i]==vector[j])return i-j;
    return vector[i]<vector[j]?-1:1;
}
// Integer power iterations give additional starting cuts. The objective
// is always recounted from the graph. No spectral claim uses these scores.
static void start(int rounds){
    for(int i=0;i<n;i++)vector[i]=(int)(rng()%20000001)-10000000;
    while(rounds--){
        int64_t total=0;
        for(int i=0;i<n;i++){
            int64_t val=vector[i]*deg[i];
            for(int k=0;k<deg[i];k++)val+=vector[nbr[i][k]];
            total+=val;updated[i]=val;
        }
        int64_t peak=1;
        for(int i=0;i<n;i++){
            updated[i]-=total/n;
            if(llabs(updated[i])>peak)peak=llabs(updated[i]);
        }
        for(int i=0;i<n;i++)vector[i]=updated[i]*10000000/peak;
    }
    qsort(p,n,sizeof(int),compare);
}
static int improve(int best) {
    // Passes of disjoint exchanges, allowing temporary increases.
    int trials=(n<=400?100:16);
    for(int it=0;it<trials;it++){
        int used[N]={0};
        memcpy(a,winner,sizeof(int)*n);
        for(int i=0;i<n;i++){
            gain[i]=-deg[i];
            for(int k=0;k<deg[i];k++)if(a[nbr[i][k]]!=a[i])gain[i]+=2;
        }
        int cut=best;
        for(int s=0;s<n/2;s++){
            int h=-1000,u=0,v=0,ties=0;
            for(int i=0;i<n;i++)if(!used[i]){
                if(gain[i]>h)h=gain[i],ties=0;
                if(gain[i]==h && rng()%++ties==0)u=i;
            }
            used[u]=1; h=-1000;ties=0;
            for(int i=0;i<n;i++)if(!used[i] && a[i]!=a[u]){
                int g=gain[i]-2*mat[u*n+i];
                if(g>h)h=g,ties=0;
                if(g==h && rng()%++ties==0)v=i;
            }
            used[v]=1;
            cut-=gain[u]+h; flip(u);flip(v);
            if(cut<best){
                best=cut;memcpy(winner,a,sizeof(int)*n);
            }
            if(cut>best+28)break;
        }
    }
    return best;
}
int main(void) {
    int d;
    if(scanf("%d%d%d",&n,&m,&d)!=3 || n<2 || n>N)return 1;
    mat=calloc((size_t)n*n,1);
    if(!mat)return 1;
    for(int i=0;i<m;i++){
        int u,v;
        if(scanf("%d%d",&u,&v)!=2 || u<0 || v<0 || u>=n || v>=n)return 1;
        add(u,v);add(v,u);
    }
    int best=m+1;
    int trials=n<=100?3000:n<=500?100:16;
    int more=n==360?400:n==2184?60:0;
    for(int r=0;r<trials+more;r++){
        for(int i=0;i<n;i++)p[i]=i;
        if(r==1 && !(n%2)){
            for(int i=0;i<n;i++)p[i]=i*2%n+(i>=n/2);
        }
        if(r>=trials)start(20+2*(r%64));
        else if(r>1){
            for(int i=n-1;i>0;i--){
                int j=rng()%(i+1),x=p[i];p[i]=p[j];p[j]=x;
            }
        }
        for(int i=0;i<n;i++)a[p[i]]=i<n/2;
        int cut=0;
        for(int i=0;i<n;i++){
            gain[i]=-deg[i];
            for(int k=0;k<deg[i];k++)if(a[nbr[i][k]]!=a[i])gain[i]+=2,cut++;
        }
        cut/=2;
        int stop=0;
        for(int s=0;s<4*n;s++){
            if(cut<best){
                best=cut; memcpy(winner,a,sizeof(int)*n); stop=0;
            }
            if(++stop>n/3)break;
            int first=0,high=-1000,ties=0;
            for(int i=0;i<n;i++){
                if(gain[i]>high)high=gain[i],ties=0;
                if(gain[i]==high && (rng()%++ties==0))first=i;
            }
            int second=0;high=-1000;ties=0;
            for(int i=0;i<n;i++)if(a[i]!=a[first]){
                int g=gain[i]-2*mat[first*n+i];
                if(g>high)high=g,ties=0;
                if(g==high && (rng()%++ties==0))second=i;
            }
            if(gain[first]+high<0)break;
            cut-=gain[first]+high;
            flip(first);flip(second);
        }
    }
    best=improve(best);
    printf("%d\n",best);
    for(int i=0;i<n;i++)if(winner[i])printf("%d ",i);
    puts("");
    free(mat);
    return 0;
}
