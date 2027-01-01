// One thread. Evaluate all triples of retained profiles on the 30 groups.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
enum { GROUPS = 30, FIELDS = 3 };
typedef struct { int len; uint8_t (*v)[GROUPS]; } pool;
static pool axis[3][25];
static int rank[7][7][10][FIELDS];
static int read_int(void) {
    int n;
    if (scanf("%d", &n)!=1 || n<0 || n>10000) exit(2);
    return n;
}
int main(void) {
    for (int a=0;a<=6;a++) for(int b=0;b<=6;b++) for(int c=0;c<=9;c++)
        for (int k=0;k<FIELDS;k++) rank[a][b][c][k]=read_int();
    for(int i=0;i<3;i++) for(int d=i?8:6;d<=(i?24:18);d++){
        pool *t = &axis[i][d];
        t->len=read_int();
        t->v=calloc(t->len,sizeof *t->v);
        if(!t->v) return 3;
        for(int j=0;j<t->len;j++) for(int g=0;g<GROUPS;g++){
            int x=read_int();
            if(x<1 || x>(i==2?9:6)) return 4;
            t->v[j][g]=x;
        }
    }
    for(int a=6;a<=18;a++) for(int b=8;b<=24;b++) for(int c=8;c<=24;c++){
        pool x=axis[0][a], y=axis[1][b], z=axis[2][c];
        int win[FIELDS][4]={{1000000},{1000000},{1000000}};
        for(int i=0;i<x.len;i++) for(int j=0;j<y.len;j++) {
            int (*tab[GROUPS])[FIELDS];
            for(int g=0;g<GROUPS;g++) tab[g]=rank[x.v[i][g]][y.v[j][g]];
            for(int l=0;l<z.len;l++) {
                int sum[FIELDS]={0};
                for(int g=0;g<GROUPS;g++) for(int k=0;k<FIELDS;k++) sum[k]+=tab[g][z.v[l][g]][k];
                for(int k=0;k<FIELDS;k++) if(sum[k]<win[k][0]){
                    win[k][0]=sum[k];win[k][1]=i;win[k][2]=j;win[k][3]=l;
                }
            }
        }
        for(int k=0;k<FIELDS;k++)printf("%d %d %d %d %d %d %d %d\n",a,b,c,k,win[k][0],win[k][1],win[k][2],win[k][3]);
    }
    for(int i=0;i<3;i++)for(int d=0;d<=24;d++)free(axis[i][d].v);
    return 0;
}
