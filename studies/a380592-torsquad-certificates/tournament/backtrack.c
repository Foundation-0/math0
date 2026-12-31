// Literal labelled fixtures: three separate recursive branches for each game.
// Memoize complete remaining leagues, never partial rows. No pair compression.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t Count;
enum { TABLE = 1<<19 };
static Count keys[TABLE], values[TABLE];
static int want[8];
static Count league(int n);
static Count game(int k,int index) {
    int left=2*k-index;
    if(want[k]<0 || want[k]>3*left) return 0;
    if(!left) return league(k);
    int j=index/2;
    Count result=0;
    for(int choice=0;choice<3;choice++){
        int home=choice==2?3:choice;
        int away=choice==0?3:(choice==2?0:1);
        int u=(index%2?home:away), v=(index%2?away:home);
        want[j]-=u;
        want[k]-=v;
        if(want[j]>=0 && (index%2==0 || want[j]<=6*(k-1)))
            { Count v1=game(k,index+1); if(v1>UINT64_MAX-result) exit(2); result+=v1; }
        want[j]+=u;
        want[k]+=v;
    }
    return result;
}
static Count league(int n){
    if(n==1) return want[0]==0;
    int hist[22]={0};
    for(int i=0;i<n;i++) hist[want[i]]++;
    Count key=1;
    for(int j=0;j<22;j++)
        for(int i=0;i<hist[j];i++) key=32*key+j;
    size_t pos=(key*11400714819323198485ULL)>>(64-19);
    for(int i=0;i<TABLE;i++,pos=(pos+1)%TABLE) {
        if(keys[pos]==key) return values[pos];
        if(!keys[pos]) {
            keys[pos]=key;
            return values[pos]=game(n-1,0);
        }
    }
    fputs("memo full\n",stderr);
    exit(1);
}
int main(void){
    for(int n=1;n<=8;n++) for(int s=2*(n-1);s<=3*(n-1);s++){
        for(int j=0;j<n;j++) want[j]=s;
        printf("%d %d %lu\n",n,s,league(n));
    }
}
