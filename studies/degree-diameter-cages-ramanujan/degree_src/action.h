/* Input per group is order, SmallGroups index, number of generators,
   followed by the right regular permutation of each generator. */
#include <stdlib.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#define LIMIT 1536
static int n,id;
static uint16_t T[LIMIT][LIMIT],inv[LIMIT];
static int read_group(void){
    static uint16_t gen[20][LIMIT];
    int a;
    if(scanf("%d%d%d",&n,&id,&a)!=3)return 0;
    if(n<4||n>LIMIT||a<=0||a>20)exit(2);
    for(int i=0;i<a;i++)for(int j=0;j<n;j++)
        if(scanf("%hu",&gen[i][j])!=1||gen[i][j]>=n)exit(2);
    int known[LIMIT]={1},q[LIMIT]={0},end=1;
    for(int i=0;i<n;i++) T[i][0]=i;
    for(int i=0;i<end;i++)for(int j=0;j<a;j++){
        int x=q[i],y=gen[j][x];
        if(known[y])continue;
        known[y]=1;q[end++]=y;
        for(int z=0;z<n;z++)T[z][y]=gen[j][T[z][x]];
    }
    if(end!=n)exit(2);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(T[i][j]==0)inv[i]=j;
    return 1;
}
