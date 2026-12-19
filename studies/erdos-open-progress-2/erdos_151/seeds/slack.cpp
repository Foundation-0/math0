// For each deletion set of size at most two, minimize the remaining external
// degree budget of an independent b-set. Reads a binary adjacency matrix.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using M=unsigned __int128;
using W=uint64_t;
M one(int i){return M(1)<<i;}
int count(M x){return std::popcount(W(x))+std::popcount(W(x>>64));}
int low(M x){return W(x)?std::countr_zero(W(x)):64+std::countr_zero(W(x>>64));}
void need(bool x){if(!x)throw std::runtime_error("invalid seed or arguments");}
struct Seed {
    int n,b;
    std::vector<M> adj;
    std::vector<std::pair<int,M>> sets;
    void enumerate(M s,int chosen,M p,int cost) {
        if(chosen==b){sets.emplace_back(cost,s);return;}
        while(chosen+count(p)>=b){
            int i=low(p);p^=one(i);
            enumerate(s|one(i),chosen+1,p & ~adj[i],cost+b-count(adj[i]));
        }
    }
    void solve(int x,int y) const {
        M dx=x<0?0:one(x),dy=y<0?0:one(y), opt=0;
        int bound=n*n;
        for(auto [base,s]:sets){
            if(base>=bound)break;
            if(s & (dx|dy))continue;
            int cost=base+(dx?count(s & adj[x]):0)+(dy?count(s & adj[y]):0);
            if(cost<bound){bound=cost;opt=s;}
        }
        std::cout<<n<<'\t'<<b<<'\t'<<x<<'\t'<<y<<'\t'<<(opt?bound:-1)<<'\t'
                 <<W(opt>>64)<<'\t'<<W(opt)<<'\n';
    }
    void run(){
        std::vector<std::string> rows;
        std::string line;
        while(std::cin>>line)rows.push_back(line);
        n=int(rows.size());need(1<=b && b<n && n<100);
        adj.resize(n);
        for(int i=0;i<n;++i){
            need(int(rows[i].size())==n);
            for(int j=0;j<n;++j){
                char a=rows[i][j];need(a=='0'||(a=='1'&&i!=j));
                if(a=='1')adj[i]|=one(j);
            }
            need(count(adj[i])<=b);
        }
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            need(bool(adj[i]&one(j))==bool(adj[j]&one(i)));
            if(adj[i]&one(j))need(!(adj[i]&adj[j]));
        }
        enumerate(0,0,one(n)-1,0);need(!sets.empty());
        std::sort(sets.begin(),sets.end());
        solve(-1,-1);
        for(int i=0;i<n;++i){solve(i,-1);for(int j=i+1;j<n;++j)solve(i,j);}
    }
};
int main(int argc,char**argv){
    try{need(argc==2);Seed g;g.b=std::stoi(argv[1]);g.run();}
    catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}
