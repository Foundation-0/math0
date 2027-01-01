// Bounded candidate search on small alphabets. Each job owns its random stream.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Perm = vector<int>;
using List = vector<int>;
using Family = vector<Perm>;

static bool prime(int k) {
    for(int i=2;i*i<=k;++i) if(k%i==0) return false;
    return k>=2;
}
struct Search {
    int n,d,kind;
    mt19937 rng;
    Perm id;
    Family group, pool;
    vector<vector<unsigned char>> adj;
    List best;
    Search(int n,int d,int kind) : n(n),d(d),kind(kind),
        rng(100000*n+100*d+kind),id(n) {
        iota(id.begin(),id.end(),0);
        for(int sign:{1,-1}) {
            if(sign<0 && kind!=2) break;
            for(int b=0;b<(kind?n:1);++b) {
                Perm g=id;
                for(int &x:g) x=(n+sign*x+b)%n;
                if(g!=id && inner_product(g.begin(),g.end(),id.begin(),0,
                     plus<int>(),not_equal_to<int>())<d) throw logic_error("group distance");
                group.push_back(g);
            }
        }
    }
    int draw(int k) { return int(rng()%k); }
    Perm canonical(Perm w) const {
        if(kind) {
            int a=w[0];
            for(int& x:w) x=(x+n-a)%n;
            if(kind==2) {
                Perm v=w;
                for(int& x:v) x=(n-x)%n;
                w=min(v,w);
            }
        }
        return w;
    }
    // Each entry is the maximum excess agreement count in a pair of cosets.
    int cost(const Perm& a,const Perm& b) const {
        int excess=0;
        for(const auto& g:group) {
            int hits=0;
            for(int x=0;x<n;++x) hits+=g[a[x]]==b[x];
            excess=max(excess,hits-n+d);
        }
        return excess;
    }
    void candidates() {
        set<Perm> seen;
        auto insert=[&](Perm w){
            w=canonical(w);
            Perm v=w;
            sort(v.begin(),v.end());
            if(v!=id) throw logic_error("bijection");
            if(seen.insert(w).second) pool.push_back(w);
        };
        insert(id);
        // Contract a point of an affine map or insert it into a cycle.
        for(int p:{n-1,n,n+1}) if(prime(p)) {
            for(int a=1;a<p;++a) for(int b=0;b<p;++b) {
                Perm w(p);
                for(int i=0;i<p;++i) w[i]=(a*i+b)%p;
                if(p>n) {
                    for(int i=0;i<n;++i) if(w[i]==n) w[i]=w[n];
                    w.pop_back();
                } else if(p<n) {
                    w.push_back(n-1);
                    swap(w[n-1],w[draw(n)]);
                }
                insert(w);
            }
        }
        // Double contraction and extension by up to three symbols.
        for(int p:{n+2,n-2,n-3}) if(prime(p)) for(int h=0;h<60;++h){
            Perm v(p);
            int a=1+draw(p-1),b=draw(p);
            for(int i=0;i<p;++i) v[i]=(a*i+b)%p;
            while(int(v.size())>n){
                int last=int(v.size())-1;
                *find(v.begin(),v.end(),last)=v.back();
                v.pop_back();
            }
            while(int(v.size())<n){
                int extra=v.size();
                v.push_back(extra);
                swap(v[extra],v[draw(extra+1)]);
            }
            insert(v);
        }
        // Projective-line samples, alternating unrestricted and square determinants.
        if(prime(n-1)){
            int p=n-1;
            auto inv=[p](int a){ for(int b=1;b<p;++b) if(a*b%p==1) return b; return 0; };
            for(int h=0;h<160;++h){
                int a=draw(p),d0=draw(p),det=draw(p-1)+1;
                if(h%2) det=det*det%p;
                int b=(a*d0+p-det)%p;
                Perm v(n);
                for(int i=0;i<p;++i)
                    v[i]=(i+d0)%p? (a*i+b)*inv(i+d0)%p:p;
                v[p]=a;
                insert(v);
            }
        }
        // Sample the imprimitive wreath action, then arbitrary swap chains.
        int width=2;
        while(width<n && n%width) ++width;
        if(width<n) for(int t=0;t<64;++t) {
            Perm w=id, blocks(n/width);
            iota(blocks.begin(),blocks.end(),0);
            shuffle(blocks.begin(),blocks.end(),rng);
            for(int i=0;i<n;++i) w[i]=width*blocks[i/width]+i%width;
            for(int i=0;i<n;i+=width) shuffle(w.begin()+i,w.begin()+i+width,rng);
            insert(w);
        }
        Perm w=id;
        for(int i=0;i<500;++i) {
            swap(w[draw(n)],w[draw(n)]);
            insert(w);
        }
        // Keep a bounded graph for a complete branch and bound search.
        shuffle(pool.begin()+1,pool.end(),rng);
        if(pool.size()>104) pool.resize(104);
    }
    // Anneal an additional free representative against a growing clique.
    void anneal() {
        Family seed{id};
        for(int step=0;step<9;++step) {
            auto energy=[&](const Perm& w) {
                int total=0;
                for(auto& u:seed) { int c=cost(u,w); total+=c*c; }
                return total;
            };
            Perm w=id;
            shuffle(w.begin(),w.end(),rng);
            int e=energy(w);
            for(int i=0;i<1600 && e;++i) {
                int x=draw(n),y=draw(n);
                swap(w[x],w[y]);
                int next=energy(w);
                double temp=2.0*(1600-i)/1600+.02;
                if(next<=e || double(rng())/(1.0+rng.max())<exp((e-next)/temp))
                    e=next;
                else swap(w[x],w[y]);
            }
            if(!e) {
                w=canonical(w);
                seed.push_back(w);
                if(find(pool.begin(),pool.end(),w)==pool.end()) pool.push_back(w);
            }
        }
    }
    void graph() {
        int k=int(pool.size());
        adj.assign(k,vector<unsigned char>(k));
        for(int i=0;i<k;++i) for(int j=0;j<i;++j)
            adj[i][j]=adj[j][i]=cost(pool[i],pool[j])==0;
    }
    // Iterated greedy extension with one-conflict exchanges and tabu tenure.
    void tabu() {
        int k=int(pool.size());
        for(int trial=0;trial<8;++trial) {
            List c{draw(k)}, banned(k);
            for(int t=1;t<=160;++t) {
                if(c.size()>best.size()) best=c;
                List add,trade;
                for(int v=0;v<k;++v) if(banned[v]<=t) {
                    if(find(c.begin(),c.end(),v)!=c.end()) continue;
                    int bad=0;
                    for(int u:c) if(!adj[u][v] && ++bad>1) break;
                    if(!bad) add.push_back(v);
                    else if(bad==1) trade.push_back(v);
                }
                if(!add.empty()) c.push_back(add[draw(int(add.size()))]);
                else if(!trade.empty() && t%13) {
                    int v=trade[draw(int(trade.size()))];
                    for(int& u:c) if(!adj[u][v]) { banned[u]=t+7; u=v; break; }
                } else if(!c.empty()) {
                    int j=draw(int(c.size()));
                    banned[c[j]]=t+4;
                    c.erase(c.begin()+j);
                }
            }
        }
    }
    void exact(List& c,List left) {
        if(c.size()>best.size()) best=c;
        List order,colors;
        for(int color=1;!left.empty();++color) {
            List next,independent;
            for(int v:left) {
                bool fits=true;
                for(int w:independent) if(adj[v][w]) { fits=false; break; }
                if(!fits) next.push_back(v);
                else {
                    independent.push_back(v);
                    order.push_back(v);
                    colors.push_back(color);
                }
            }
            left.swap(next);
        }
        while(!order.empty()) {
            if(c.size()+colors.back()<=best.size()) return;
            int v=order.back();
            order.pop_back(); colors.pop_back();
            List sub;
            for(int w:order) if(adj[v][w]) sub.push_back(w);
            c.push_back(v); exact(c,move(sub)); c.pop_back();
        }
    }
    string run() {
        candidates(); anneal(); graph(); tabu();
        List all(pool.size()),empty;
        iota(all.begin(),all.end(),0);
        exact(empty,all);
        for(int i:best) for(int j:best)
            if(i<j && cost(pool[i],pool[j])) throw logic_error("clique");
        ostringstream out;
        out<<n<<' '<<d<<' '<<group.size()<<' '<<pool.size()<<' '
           <<best.size()<<' '<<best.size()*group.size()<<'\n';
        return out.str();
    }
};
int main() {
    vector<array<int,3>> jobs;
    for(int n=10;n<=30;++n) for(int gap:{2,3})
        for(int k=0;k<=2;++k) if(k!=2 || gap>=2) jobs.push_back({n,n-gap,k});
    vector<string> result(jobs.size());
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<int(jobs.size());++i) {
        auto [n,d,k]=jobs[i];
        result[i]=Search(n,d,k).run();
    }
    cout<<"n d order candidates clique rows\n";
    for(auto& line:result) cout<<line;
}
