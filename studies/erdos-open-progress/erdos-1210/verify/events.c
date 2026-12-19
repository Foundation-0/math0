// First-hit cover at every height. A replacement cancels all future events
// for its predecessor by using the next index as a right endpoint.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define N 10000000
#define K (INT64_C(1)<<40)
#define CAP 1024
static int lpf[N], future[N], step[CAP];
static int64_t change[N+2], cost[CAP], down[N+1];

int main(void) {
    int j=0;
    for (int d=1;d<=N;d+=1+d/48) {
        if (j==CAP) return 2;
        step[j]=d;
        cost[j++]=(K+d-1)/d;
    }
    for (int i=2;i<N;++i) if (!lpf[i])
        for (int m=i;m<N;m+=i) if (!lpf[m]) lpf[m]=i;
    for (int a=N-1;a>=1;--a) {
        int p=lpf[a]; // 0 is private to a=1
        int b=future[p] ? future[p] : N;
        int64_t prev=0;
        for (int i=0;i<j && step[i]<=b-a;++i) {
            change[a+step[i]]+=cost[i]-prev;
            prev=cost[i];
        }
        change[b+1]-=prev;
        future[p]=a;
    }
    for (int d=1;d<=N;++d) down[d]=K/d;
    int64_t U=0,S=0;
    int count=0;
    for (int n=2;n<=N;++n) {
        int a=n-1;
        future[lpf[a]]=a;
        if (lpf[a]==a) S+=down[a];
        U+=change[n];
        // 1916/2000 < defect(204). Retain all borderline values.
        if (2000*(U-S)<1916*K) continue;
        if (++count>10000) return 3;
        int64_t tight=0;
        for (int p=0;p<n;++p)
            if (p==0 || lpf[p]==p) {
                int d=n-future[p];
                if (d<=0) return 4;
                tight+=(K+d-1)/d;
            }
        if (tight>U) return 5;
        if (2000*(tight-S)>=1916*K) printf("%d\n",n);
    }
    fprintf(stderr,"N=%d refined=%d\n",N,count);
    return 0;
}
