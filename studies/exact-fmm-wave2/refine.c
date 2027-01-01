// 30-bit masks indicate groups admitting a local coordinate deletion.
// The estimate uses one projective line per block on its first missing edge.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
enum { N=1024, G=30 };
static int table[7][7][10][3][4], begin[3][9], v[3][N][G], mult[G];
static uint32_t hole[3][N][N];
static int readint(void) {
    int x;
    if(scanf("%d",&x)!=1 || x<0)exit(1);
    return x;
}
int main(void){
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)for(int k=0;k<10;k++)
        for(int f=0;f<3;f++)for(int l=0;l<4;l++)table[i][j][k][f][l]=readint();
    int base[3]={3,4,8};
    for(int e=0;e<3;e++)for(int r=0;r<base[e];r++){
        int n=begin[e][r+1]=begin[e][r]+readint();
        if(n>N)return 2;
        for(int i=begin[e][r];i<n;i++)for(int g=0;g<G;g++){
            v[e][i][g]=readint();
            if(v[e][i][g]>(e==2?3:1))return 3;
        }
    }
    for(int e=0;e<3;e++){
        int t=e==2?0:e,u=e==0?1:2;
        for(int i=0;i<begin[t][base[t]];i++)for(int j=0;j<begin[u][base[u]];j++)
            hole[e][i][j]=readint();
    }
    for(int g=0;g<G;g++){
        mult[g]=readint();
        if(mult[g]>3)return 4;
    }
    for(int a=6;a<=18;a++)for(int b=8;b<=24;b++)for(int d=8;d<=24;d++){
        int W[3][5]={{1000000},{1000000},{1000000}};
        for(int i=begin[0][a%3];i<begin[0][a%3+1];i++)
        for(int j=begin[1][b%4];j<begin[1][b%4+1];j++)
        for(int k=begin[2][d%8];k<begin[2][d%8+1];k++){
            int val[3]={0},raw[3]={0};
            uint32_t A=hole[0][i][j],B=hole[1][j][k],C=hole[2][i][k];
            for(int g=0;g<G;g++){
                unsigned bit=1u<<g;
                int e=A&bit?1:B&bit?2:C&bit?3:0;
                int x=a/3+v[0][i][g],y=b/4+v[1][j][g],z=d/8*mult[g]+v[2][k][g];
                for(int f=0;f<3;f++){
                    int *cost=table[x][y][z][f];
                    raw[f]+=cost[0];
                    val[f]+=cost[0]-(e?cost[e]:0);
                }
            }
            for(int f=0;f<3;f++)if(val[f]<W[f][0]){
                W[f][0]=val[f];W[f][1]=raw[f];W[f][2]=i;W[f][3]=j;W[f][4]=k;
            }
        }
        for(int f=0;f<3;f++)printf("%d %d %d %d %d %d %d %d %d\n",a,b,d,f,W[f][0],W[f][1],W[f][2],W[f][3],W[f][4]);
    }
    return 0;
}
