/* Deterministic Cayley search on Z_m ⋊ Z_h, (x,a)*(y,b)=(x+r^a*y,a+b).
   Transpose right-action tables for fast evaluation of all three generators.
   Multiplying all x by one unit mod m is an automorphism. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAXN 515
static uint16_t right[MAXN][MAXN];
static unsigned seen[MAXN], epoch;
static uint64_t trials;
static int n,D;
static int missed(int a,int b,int c){
    unsigned mark=++epoch;
    if(!mark){for(int x=0;x<n;x++)seen[x]=0; mark=++epoch;}
    trials++;
    int reached=1, queue[MAXN]={0}, begin=0;
    seen[0]=mark;
    for(int d=1;d<=D;d++){
        int end=reached;
        for(int i=begin;i<end;i++){
            int u=queue[i], x=right[a][u],y=right[b][u],z=right[c][u];
            if(seen[x]!=mark){queue[reached++]=x;seen[x]=mark;}
            if(seen[y]!=mark){queue[reached++]=y;seen[y]=mark;}
            if(seen[z]!=mark){queue[reached++]=z;seen[z]=mark;}
        }
        begin=end;
    }
    return n-reached;
}
static int gcd(int a,int b){return b?gcd(b,a%b):a;}
static void search(int m,int h,int r){
    int fac=1,best=n,bc[3]={0};
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++)right[j][i]=((i/m+j/m)%h)*m+(i%m+fac*(j%m))%m;
        if(i%m==m-1)fac=(fac*r)%m;
    }
    /* For the first generator with nontrivial quotient coordinate, x can
       be reduced by a shear x+a_t -> x+(1-r^t)*z. */
    for(int i=0,d=1;i<h;i++,d=d*r%m){
        int bound=gcd(d-1+m,m);
        for(int a=i*m;a<i*m+bound;a++)if(a && (a%m==0 || gcd(a%m,bound)==a%m)){
            for(int b=a+1;b<n;b++){
                int u=gcd(gcd(i,b/m),h);
                for(int c=b+1;c<n;c++)if(gcd(u,c/m)==1){
                    int miss=missed(a,b,c);
                    if(miss<best){
                        best=miss; bc[0]=a;bc[1]=b;bc[2]=c;
                        if(!miss)goto done;
                    }
                }
            }
        }
    }
    done:
    printf("D %d n %d m %d h %d r %d missed %d generators %d %d %d trials %llu\n",
            D,n,m,h,r,best,bc[0],bc[1],bc[2],(unsigned long long)trials);
    fflush(stdout);
}
int main(int argc,char **argv){
    if(argc!=4)return 2;
    D=atoi(argv[1]);int lo=atoi(argv[2]),hi=atoi(argv[3]);
    if(hi>MAXN||D<1||D>8||lo<3||lo>hi)return 2;
    for(n=lo;n<=hi;n++)for(int h=3;h<=24;h++)if(n%h==0){
        int m=n/h;
        for(int r=2;r<m;r++){
            int y=1,skip=0;
            for(int j=1;j<=h;j++){
                y=y*r%m;
                if(gcd(j,h)==1&&y<r)skip=1;
                if(j<3&&y==1)skip=1;
            }
            if(y==1&&!skip)search(m,h,r);
        }
    }
    return 0;
}
