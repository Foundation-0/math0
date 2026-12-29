/* Search for additional matchings after reserving a collection of crosses.
   q is prime, |F_q^*|=h*m, m odd. A color j pairs x with the unique y
   congruent to x mod h and j-x mod m, using the antipode at a fixed point.
   Colors on skew lines may not sum to twice the projection parameter. */
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;

constexpr int Q=24, L=17, V=3000;
int q,m,N,K,Z,best;
int logs[Q],diff[Q][Q],rows[Q],cols[Q];
int degree[V],block[V][L*L+Q],ban[V],rowSize[Q];
bool active[V];
mt19937 rng(17);
int pick(int n){return rng()%n;}
struct Set {
    int n=0,list[V],pos[V];
    void add(int i){pos[i]=n;list[n++]=i;}
    void remove(int i){list[pos[i]]=list[--n];pos[list[pos[i]]]=pos[i];}
} bucket[5];
int cnt[V],sz;
void flip(int x,int delta) {
    if(delta==1) bucket[0].remove(x);
    else bucket[0].add(x);
    sz+=delta; rowSize[x/m/N]+=delta;active[x]=delta==1;
    for(int i=0;i<degree[x];i++){
        int y=block[x][i];
        if(cnt[y]<=4) bucket[cnt[y]].remove(y);
        cnt[y]+=delta;
        if(cnt[y]<=4) bucket[cnt[y]].add(y);
    }
}
void init(){
    for(int g=2;g<q;g++){
        int x=1,i=0;
        do{logs[x]=i;x=x*g%q;i++;}while(x!=1);
        if(i==q-1)break;
    }
    for(int a=0;a<=q;a++)for(int b=0;b<=q;b++)
        diff[a][b]=(a==q || b==q)?0:(2*logs[(a-b+q)%q])%m;
}
void reset(){
    vector<int> all(q+1);iota(all.begin(),all.end(),0);
    shuffle(all.begin(),all.end(),rng);copy_n(all.begin(),N,cols);
    shuffle(all.begin(),all.end(),rng);copy_n(all.begin(),N,rows);
    fill_n(rowSize,Q,0);fill_n(active,Z,false);fill_n(cnt,Z,0);fill_n(ban,Z,0);
    sz=0;
    for(auto &s:bucket)s.n=0;
    for(int x=0;x<Z;x++){
        bucket[0].add(x);
        int i=x/m;degree[x]=0;
        for(int j=0;j<K;j++)if(i==j){
            for(int y=j*m;y<(j+1)*m;y++)if(x!=y)block[x][degree[x]++]=y;
        }else if(i/N!=j/N && i%N!=j%N){
            int R=diff[rows[i/N]][rows[j/N]]-diff[cols[i%N]][cols[j%N]];
            block[x][degree[x]++]=j*m+(R+2*m-x%m)%m;
        }
    }
}
int choose(int step) {
    int start=pick(130)==0 ? 2:0;
    for(int c=start;c<5;c++){
        Set &s=bucket[c];
        if(!s.n)continue;
        int t=pick(s.n);
        for(int j=0;j<s.n;j++){
            int x=s.list[t],u=x/m/N;
            if(ban[x]<=step && rowSize[u]<N-7)return x;
            t++;if(t==s.n)t=0;
        }
    }
    return pick(Z);
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    q=atoi(argv[1]);int len=atoi(argv[2]),its=atoi(argv[3]);
    if(q!=11 && q!=13 && q!=19)return 2;
    m=q-1;while(m%2==0)m/=2;
    N=q+1;
    for(int d=1;d<(q-1)/2;d++)if(d%((q-1)/m))N--;
    K=N*N;Z=K*m;
    init();
    for(int it=0;it<its;it++){
        reset();
        for(int step=0;step<len;step++){
            int x=choose(step);
            if(active[x] || rowSize[x/m/N]>=N-7)continue;
            if(cnt[x]){
                for(int j=0;j<degree[x];j++){
                    int y=block[x][j];
                    if(active[y]){flip(y,-1);ban[y]=step+4+pick(13);}
                }
            }
            flip(x,1);
            if(sz>best){
                best=sz;
                cout<<best<<" "<<it<<" "<<step<<"\n";
                for(int t=0;t<N;t++)cout<<rows[t]<<" ";
                cout<<"\n";
                for(int t=0;t<N;t++)cout<<cols[t]<<" ";
                cout<<"\n";
                for(int t=0;t<K;t++){
                    int v=-1;
                    for(int j=0;j<m;j++)if(active[t*m+j])v=j;
                    cout<<v<<" ";
                }
                cout<<endl;
            }
        }
    }
}
