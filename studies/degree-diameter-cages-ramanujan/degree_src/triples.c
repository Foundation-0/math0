/* Cayley digraphs at out-degree three. Up to simultaneous conjugation
   the first generator is minimal in its conjugacy class. */
#include "action.h"
static uint16_t R[LIMIT][LIMIT];
static unsigned seen[LIMIT],epoch;
static uint64_t trials;
static int D,best;
static inline int missed(int a,int b,int c){
    unsigned mark=++epoch;
    if(!mark){memset(seen,0,sizeof(seen));mark=++epoch;}
    trials++;
    int reached=1,queue[LIMIT],begin=0;queue[0]=0;
    seen[0]=mark;
    for(int d=1;d<=D;d++){
        int end=reached;
        for(int i=begin;i<end;i++){
            int u=queue[i],x=R[a][u],y=R[b][u],z=R[c][u];
            if(seen[x]!=mark){queue[reached++]=x;seen[x]=mark;}
            if(seen[y]!=mark){queue[reached++]=y;seen[y]=mark;}
            if(seen[z]!=mark){queue[reached++]=z;seen[z]=mark;}
        }
        begin=end;
        if(d==D-1&&reached+3*(reached-begin)<=n-best)return n;
    }
    return n-reached;
}
static void search(void){
    int rep[LIMIT],bc[3]={0};best=n;
    trials=0;
    for(int x=0;x<n;x++){
        int v=x;
        for(int y=0;y<n;y++){
            int z=T[T[inv[y]][x]][y];
            if(z<v)v=z;
            R[x][y]=T[y][x];
        }
        rep[x]=v;
    }
    for(int a=1;a<n;a++)if(a==rep[a])
    for(int b=a+1;b<n;b++)if(rep[b]>=a)
    for(int c=b+1;c<n;c++)if(rep[c]>=a){
        int m=missed(a,b,c);
        if(m<best){
            best=m;bc[0]=a;bc[1]=b;bc[2]=c;
            if(!best)goto done;
        }
    }
    done:
    printf("D %d n %d id %d miss %d gens %d %d %d trials %llu\n", D,n,id,best,bc[0],bc[1],bc[2],(unsigned long long)trials);
    fflush(stdout);
}
int main(int argc,char **argv){
    if(argc!=2)return 2;
    D=atoi(argv[1]);
    if(D<1||D>8)return 2;
    while(read_group())search();
}
