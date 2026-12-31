/* Restricted excision obstruction. Input is the House of Graphs (4,12)
   graph6 file. No symmetry assumptions. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { N=728, D=4, W=8 };
typedef struct { uint64_t v[W]; } Mask;
static inline void add(Mask *a, int v){a->v[v>>6]|=UINT64_C(1)<<(v&63);}
static inline void drop(Mask *a,int v){a->v[v>>6]&=~(UINT64_C(1)<<(v&63));}
static inline int first(const Mask *a){
    for(int i=0;i<W;i++)if(a->v[i])return 64*i+__builtin_ctzll(a->v[i]);
    return -1;
}
static Mask adj[W*64];
static int nb[N][D], deg[N], key[W*64];
static uint8_t dist[N][N], fits[3*N][3*N];
static long long steps;
static void read_graph(void) {
    char s[45000];
    if(scanf("%44999s",s)!=1 || strlen(s)!=44109 || s[0]!=126 ||
       (s[1]-63)*4096+(s[2]-63)*64+s[3]-63!=N) exit(2);
    int bit=0;
    for(int v=0;v<N;v++)for(int u=0;u<v;u++,bit++){
        if(!(((s[4+bit/6]-63)>>(5-bit%6))&1))continue;
        if(deg[u]>=D || deg[v]>=D)exit(2);
        nb[u][deg[u]++]=v;nb[v][deg[v]++]=u;
    }
    memset(dist,255,sizeof(dist));
    for(int i=0;i<N;i++)if(deg[i]!=D)exit(2);
    for(int i=0;i<N;i++){
        int q[N],n=1;
        q[0]=i;dist[i][i]=0;
        for(int j=0;j<n;j++)for(int k=0;k<D;k++){
            int x=q[j],y=nb[x][k];
            if(dist[i][y]==255){
                dist[i][y]=dist[i][x]+1;
                q[n++]=y;
            }
        }
        if(n!=N || dist[i][q[N-1]]!=6)exit(2);
    }
}
/* Each matching on four neighbors is t -> t XOR m for m in {1,2,3}.
   Opposite centers identify their four neighbors by geodesic continuation.
   A matched pair and its image would close a 10-cycle. */
static void compatibility(void){
    for(int u=0;u<N;u++) for(int v=u+1;v<N;v++) if(dist[u][v]==6) {
        int p[4]={0},used=0;
        for(int i=0;i<D;i++){
            int hits=0;
            for(int j=0;j<D;j++) if(dist[nb[u][i]][nb[v][j]]==4){
                p[i]=j;used|=1<<j;hits++;
            }
            if(hits!=1)exit(2);
        }
        if(used!=15)exit(2);
        for(int a=1;a<=3;a++)for(int b=1;b<=3;b++)if((p[0]^b)!=p[a]){
            int x=3*u+a-1,y=3*v+b-1;
            fits[x][y]=fits[y][x]=1;
        }
    }
}
/* Greedily color the candidate subgraph, then branch on its last
   vertex and remove it. The prefix color count bounds every clique. */
static void search(Mask p, int depth) {
    int order[W*64], color[W*64], n=0,k=0;
    ++steps;
    if(depth>=17)exit(1);
    Mask left=p;
    while(first(&left)>=0){
        ++k;Mask q=left;
        int v;
        while((v=first(&q))>=0){
            drop(&left,v);drop(&q,v);
            order[n]=v;color[n++]=k;
            for(int i=0;i<W;i++)q.v[i]&=~adj[v].v[i];
        }
    }
    while(n--){
        if(depth+color[n]<17)break;
        int v=order[n]; Mask child;
        for(int j=0;j<W;j++)child.v[j]=p.v[j]&adj[v].v[j];
        search(child,depth+1);
        drop(&p,v);
    }
}
int main(void){
    read_graph();compatibility();
    for(int root=0;root<3*N;root++){
        int n=0;Mask p={{0}};
        for(int i=root+1;i<3*N;i++)if(fits[root][i]){
            if(n>=W*64)return 2;
            add(&p,n);key[n++]=i;
        }
        memset(adj,0,sizeof(adj));
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(fits[key[i]][key[j]])add(&adj[i],j);
        search(p,1);
    }
    printf("All %d roots, %lld search nodes, no compatible 17-set.\n",3*N,steps);
}
