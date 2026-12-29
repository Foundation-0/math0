// Intersect arithmetic-progressions of allowed residues in blocks of 64.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#define M 1024
#define S 36
int main(void){
    uint64_t table[S][M];
    int p[S],k[S],off[S],step[S],n,H,J;
    char good[M];
    if(scanf("%d%d%d",&n,&H,&J)!=3 || H<=0 || J<=0 || H>10000000 || J>10000000 || n<1 || n>S)return 1;
    for(int i=0;i<n;i++){
        if(scanf("%d%d%1023s",&p[i],&k[i],good)!=3||p[i]<2||p[i]>=M)return 1;
        int r=p[i];
        uint64_t mask=0;
        for(int t=r+62;t>=0;--t){
            mask=(mask<<1)|(good[t%r]=='1');
            if(t<r)table[i][t]=mask;
        }
        step[i]=64%r;
    }
    for(int j=-J;j<=J;j++){
        for(int i=0;i<n;i++){
            off[i]=((int)(((int64_t)j*k[i]-H)%p[i])+p[i])%p[i];
        }
        for(int u=-H;u<=H;u+=64){
            uint64_t m=UINT64_MAX;
            for(int i=0;i<9 && i<n;i++){
                m&=table[i][off[i]];
                off[i]+=step[i];
                if(off[i]>=p[i])off[i]-=p[i];
            }
            for(int i=9;i<n&&m;i++){
                int t=((int)(((int64_t)j*k[i]+u)%p[i])+p[i])%p[i];
                m&=table[i][t];
            }
            while(m){
                int x=u+__builtin_ctzll(m);
                if(x<=H)printf("%d %d\n",x,j);
                m&=m-1;
            }
        }
    }
    return 0;
}
