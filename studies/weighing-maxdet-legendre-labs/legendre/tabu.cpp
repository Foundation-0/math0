// One-thread integer tabu search. Each swap preserves its seed compression.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using V=vector<int>;
struct Generator {
    uint64_t z=0x2ca1c1743e9ULL;
    int operator()(int m) {
        z^=z>>12; z^=z<<25; z^=z>>27;
        return (z*2685821657736338717ULL)%m;
    }
};
struct Run {
    int n,d,m,r,steps,restarts;
    V col;
    Generator gen;
    alignas(64) int x[2][600]{}, y[2][600]{}, locked[2][200]{}, residual[100]{};
    int best=1<<29;
    V bestpair;
    Run(int n,int d,int steps,int restarts,V col):
      n(n),d(d),m(n/d),r(n/2),steps(steps),restarts(restarts),col(col){
        if(n>199 || n%d || n%2==0 || (int)col.size()!=2*d)throw invalid_argument("seed");
    }
    void set(int b,int i,int s){
        for(int k=0;k<3;++k){x[b][i+k*n]=s;y[b][n-1-i+k*n]=s;}
    }
    void randomize(){
        for(int b=0;b<2;++b)for(int j=0;j<d;++j){
            V row(m); iota(row.begin(),row.end(),0);
            for(int i=m-1;i>0;--i)swap(row[i],row[gen(i+1)]);
            int count=(m+col[b*d+j])/2;
            for(int i=0;i<m;++i)set(b,j+d*row[i],i<count?1:-1);
        }
        for(auto& b:locked)fill(begin(b),end(b),0);
    }
    int exact(bool check) {
        int energy=0;
        for(int k=1;k<=r;++k){
            int e=2;
            for(auto& a:x)e+=inner_product(a,a+n,a+k,0);
            if(e%4 || (check && e/4!=residual[k]))throw logic_error("bad update");
            residual[k]=e/4; energy+=residual[k]*residual[k];
        }
        return energy;
    }
    template<bool apply> int swap_score(int b,int i,int j) {
        const int *u=x[b]+i,*v=x[b]+j,*p=y[b]+n-1-i,*q=y[b]+n-1-j;
        int s=u[0];
        int energy=0,lag=min(abs(i-j),n-abs(i-j));
        for(int k=1;k<=r;++k){
            int e=residual[k]+s*(v[k]+q[k]-u[k]-p[k])/2-(k==lag);
            if(apply)residual[k]=e;
            energy+=e*e;
        }
        if(apply){set(b,i,-s);set(b,j,s);}
        return energy;
    }
    void record(int score) {
        if(score>=best)return;
        if(score!=exact(true))throw logic_error("bad score");
        best=score; bestpair.clear();
        for(auto& a:x)bestpair.insert(bestpair.end(),a,a+n);
    }
    void run() {
        for(int rep=0;rep<restarts && best;++rep){
            randomize(); record(exact(false));
            for(int t=1;t<=steps && best;++t){
                int score=1<<29,B=-1,I=0,J=0;
                for(int l=0;l<96;++l){
                    int b=gen(2), i=gen(n), j=i%d+d*gen(m);
                    if(x[b][i]==x[b][j])continue;
                    int s=swap_score<false>(b,i,j);
                    if(s<score && (s<best || max(locked[b][i],locked[b][j])<t)){
                        score=s;B=b;I=i;J=j;
                    }
                }
                if(B==-1)continue;
                swap_score<true>(B,I,J);
                locked[B][I]=locked[B][J]=t+4+gen(10);
                record(score);
            }
        }
        cout<<n<<" "<<d<<" "<<steps<<" "<<restarts<<" "<<best<<" ";
        for(int v:bestpair)cout<<(v>0?'+':'-');
        cout<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    int n=0,d=0;
    for(string line;getline(cin,line);){
        istringstream ss(line);
        string key;ss>>key;
        if(key=="case")ss>>n>>d;
        if(key=="seed" && (d<3 || n<d))throw invalid_argument("missing case");
        if(key!="seed" || n==85 || n==87 || n==117 || n==129 || n==133 || n==147)continue;
        V c;for(int v;ss>>v;)c.push_back(v);
        Run(n,d,stoi(argv[1]),stoi(argv[2]),c).run();
    }
}
