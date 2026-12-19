// Exhaustion by canonical augmentation, direct rainbow hitting and a maximum-degree root.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask=unsigned;
using Graph=vector<Mask>;
using Classes=array<Mask,4>;
#define FORBIT(i,expr) for(Mask Z##i=(expr),i;Z##i&&((i=countr_zero(Z##i)),true);Z##i&=Z##i-1)
Mask bit(int i){return 1u<<i;}
Mask whole(int n){return bit(n)-1;}
int count(Mask x){return popcount(x);}
bool bip(const Graph& g, Mask m) {
    while(m){
        Mask ring=m&-m;
        m^=ring;
        while(ring){
            Mask next=0;
            FORBIT(j,ring)next|=g[j];
            if(next&ring)return false;
            ring=m&next;
            m^=ring;
        }
    }
    return true;
}
bool local(const Graph& g) {
    for(auto x:g)if(!bip(g,x))return false;
    return true;
}
bool stable(const Graph& g,Mask m,int a) {
    if(!a)return true;
    while(count(m)>=a){
        int j=countr_zero(m);
        m^=bit(j);
        if(stable(g,m&~g[j],a-1))return true;
    }
    return false;
}
bool three(const Graph& g,Mask m){
    if(count(m)<4)return true;
    int v=countr_zero(m);
    Mask rest=m&~bit(v)&~g[v];
    for(Mask a=rest;;a=(a-1)&rest){
        bool ok=true;
        FORBIT(i,a)if(g[i]&a){ok=false;break;}
        if(ok&&bip(g,m^a^bit(v)))return true;
        if(!a)return false;
    }
}
Graph extend(Graph g,Mask w){
    FORBIT(i,w)g[i]|=bit(g.size());
    g.push_back(w);
    return g;
}
// Compare all permutations respecting the degree ordering.
Graph normal(const Graph& g){
    int n=g.size();
    vector<pair<int,int>> order;
    for(int i=0;i<n;i++)order.emplace_back(count(g[i]),i);
    sort(order.begin(),order.end());
    vector<int> seq(n);
    Graph best(n,~0u);
    auto run=[&](auto self,int d,Mask unused)->void{
        if(d==n){
            for(int j=0;j<n;j++){
                Mask w=0;
                for(int i=0;i<n;i++)if(g[seq[j]]&bit(seq[i]))w|=bit(i);
                if(w>best[j])return;
                if(w<best[j]){
                    best[j]=w;
                    fill(best.begin()+j+1,best.end(),~0u);
                }
            }
            return;
        }
        FORBIT(i,unused)if(count(g[i])==order[d].first){
            seq[d]=i;
            self(self,d+1,unused^bit(i));
        }
    };
    run(run,0,whole(n));
    return best;
}
vector<vector<Graph>> collect(){
    vector<vector<Graph>> by(10);
    by[0].emplace_back();
    for(int k=1;k<=9;k++){
        set<Graph> out;
        for(const auto& g:by[k-1])for(Mask w=0;w<bit(k-1);w++){
            if(k>=2&&count(w)<count(g.back())) continue;
            Graph h=extend(g,w);
            if(k==9&&count(w)<3) continue;
            if(k==9&&any_of(h.begin(),h.end(),[](Mask x){return count(x)<3;}))continue;
            if(!local(h))continue;
            if(k==9&&three(h,whole(9)))continue;
            out.insert(normal(h));
        }
        by[k].assign(out.begin(),out.end());
    }
    return by;
}
vector<Classes> colourings(const Graph& g){
    vector<Classes> partitions;
    Classes c{};
    auto visit=[&](auto self,int i,int used)->void{
        if(i==int(g.size())){partitions.push_back(c);return;}
        for(int j=0;j<4&&j<=used;j++)if(!(g[i]&c[j])){
            c[j]|=bit(i);
            self(self,i+1,max(used,j+1));
            c[j]^=bit(i);
        }
    };
    visit(visit,0,0);
    return partitions;
}
// Detect a newly induced forbidden seven-set by trimming vertices of degree <3.
bool allowed(const Graph& h,Mask m,int twice){
    while(m){
        bool changed=false;
        FORBIT(i,m)if(count(m&h[i])<3){m^=bit(i);changed=true;}
        if(!changed)break;
    }
    if(count(m)<7)return true;
    if(twice){
        int sum=0;
        FORBIT(i,m)sum+=count(h[i]&m);
        if(sum<twice)return true;
    }
    return three(h,m);
}
bool newSeven(const Graph& h,int twice){
    int v=int(h.size())-1;
    for(Mask s=63;s<bit(v);){
        if(!allowed(h,s|bit(v),twice))return false;
        Mask t=s+(s&-s);
        s=t|(((s^t)>>2)/(s&-s));
    }
    return true;
}
using Clause=vector<Mask>;
bool canHit(const Graph& g,const vector<Clause>& clauses,int twice){
    if(clauses.empty())return true;
    if(twice==-1&&g.size()>=14)return false; // at most five new rows for a 9-core
    if(g.size()>=30)throw runtime_error("mask width");
    for(Mask w:clauses.front()){
        Graph h=extend(g,w);
        if(!local(h)||!newSeven(h,twice))continue;
        vector<Clause> left;
        for(const auto& x:clauses)if(!binary_search(x.begin(),x.end(),w))left.push_back(x);
        if(canHit(h,left,twice))return true;
    }
    return false;
}
void exclude(const Graph& g){
    int n=g.size(),sum=0;
    for(Mask x:g)sum+=count(x);
    bool direct=n==7&&sum>=26;
    vector<Clause> family;
    for(Classes c:colourings(g)){
        Clause q;
        for(Mask w=1;w<bit(n);w++)
            if((w&c[0])&&(w&c[1])&&(w&c[2])&&(w&c[3])&&local(extend(g,w)))q.push_back(w);
        if(q.empty())return;
        family.push_back(q);
    }
    if(direct)throw runtime_error("direct obstruction failed");
    sort(family.begin(),family.end(),[](auto& a,auto& b){return a.size()<b.size();});
    if(canHit(g,family,n==7?26:(n==9?-1:0)))throw runtime_error("rainbow extension");
}
void crossEdges(const Graph& m,const Graph& b){
    int h=m.size(),d=b.size();
    Graph g=m;
    g.push_back(whole(12)^whole(h+1));
    for(Mask x:b)g.push_back((x<<(h+1))|bit(h));
    auto dfs=[&](auto self,int v)->void{
        if(v==12)throw runtime_error("twelve-vertex graph survived");
        for(Mask a=0;a<bit(h);a++){
            Mask w=a|g[v];
            if(count(w)<5||count(w)>d||stable(g,whole(v)&~w,3))continue;
            bool ok=true;
            g[v]=w;
            FORBIT(i,a)g[i]|=bit(v);
            for(int j=0;j<h;j++)if(count(g[j])>d||count(g[j])+11-v<5)ok=false;
            if(ok)FORBIT(j,a|bit(v))if(!bip(g,g[j]&whole(v+1))){ok=false;break;}
            if(ok)for(Mask s=63;s<bit(v);){
                if(!allowed(g,s|bit(v),0)){ok=false;break;}
                Mask t=s+(s&-s);
                s=t|(((s^t)>>2)/(s&-s));
            }
            if(ok)self(self,v+1);
            g[v]^=a;
            FORBIT(i,a)g[i]^=bit(v);
        }
    };
    dfs(dfs,h+1);
}
int main(){
    auto by=collect();
    for(int n=1;n<=9;n++){
        int num=0;
        for(const Graph& g:by[n]){
            if(three(g,whole(n)))continue;
            bool minimal=true;
            for(int i=0;i<n;i++)if(!three(g,whole(n)^bit(i)))minimal=false;
            if(!minimal)continue;
            if(n<7)throw runtime_error("small obstruction");
            exclude(g);
            num++;
        }
        if(n>=7)cout<<"critical "<<n<<" excluded "<<num<<'\n';
        if(n>=7&&num!=(n==9?124:7))throw runtime_error("unexpected count");
    }
    for(int d:{5,6}){
        int pairs=0;
        for(const Graph& a:by[11-d])if(!stable(a,whole(11-d),3))
            for(const Graph& b:by[d])if(bip(b,whole(d))&&!stable(b,whole(d),4)){
                pairs++;
                crossEdges(a,b);
            }
        if(pairs!=(d==5?112:108))throw runtime_error("root count");
        cout<<"root "<<d<<" pairs "<<pairs<<" survivors 0\n";
    }
}
