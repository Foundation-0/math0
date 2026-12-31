// Orbit unions over Z[phi], phi^2=phi+1. No floating-point arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct F{
    int a=0,b=0;
    auto operator<=>(const F&)const=default;
    F operator+(F v)const{return {a+v.a,b+v.b};}
    F operator-(F v)const{return {a-v.a,b-v.b};}
    F operator-()const{return {-a,-b};}
    F operator*(F v)const{return {a*v.a+b*v.b,a*v.b+b*v.a+b*v.b};}
    F conj()const{return {a+b,-b};}
    F half()const{
        if(a%2 || b%2)throw runtime_error("denominator");
        return {a/2,b/2};
    }
};
using P=array<F,3>;
using Orbit=vector<P>;
P direction(P p,P q){
    for(int i=0;i<3;i++)p[i]=p[i]-q[i];
    F z{};
    for(F x:p)if(x!=F{}){z=x.conj();break;}
    int g=0;
    for(F &x:p){x=x*z;g=gcd(gcd(g,x.a),x.b);}
    if(!g)throw runtime_error("duplicate");
    if(p<P{})g=-g;
    for(F &x:p){x.a/=g;x.b/=g;}
    return p;
}
Orbit orbit(P p,int mode){
    set<P> seen{p};Orbit v{p};
    auto add=[&](P a){if(seen.insert(a).second)v.push_back(a);};
    F t{0,1},u{-1,1};
    for(size_t i=0;i<v.size();i++){
        auto [x,y,z]=v[i];
        add({y,z,x});add({-x,-y,z});
        if(mode==1)add({-y,x,z});
        if(mode==2)add({y,x,z});
        if(mode==3)add({(u*x-t*y+z).half(),(t*x+y+u*z).half(),(-x+u*y+t*z).half()});
        if(v.size()>60)throw runtime_error("order");
    }
    return v;
}
void run(string name,Orbit seeds,int mode){
    set<P> seen;
    vector<Orbit> vs;
    for(auto p:seeds)if(p!=P{} && !seen.count(p)){
        auto a=orbit(p,mode);seen.insert(a.begin(),a.end());
        if(a.size()%2 || a.size()>32)throw runtime_error("orbit size");
        vs.push_back(move(a));
    }
    stable_sort(vs.begin(),vs.end(),[](auto &a,auto &b){return a.size()>b.size();});
    map<P,int> ids;
    Orbit pts;
    vector<int> off{0};
    map<int,int> sizes;
    for(auto &a:vs){pts.insert(pts.end(),a.begin(),a.end());off.push_back(pts.size());sizes[a.size()]++;}
    int n=pts.size();
    vector<int> dir(n*n);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        int k=ids.emplace(direction(pts[i],pts[j]),int(ids.size())).first->second;
        dir[n*i+j]=dir[n*j+i]=k;
    }
    vector<uint64_t> stamp(ids.size());
    vector<int> bad(ids.size()),selected;
    uint64_t clk=0,tests=0;
    int score=0,best=10000;
    auto update=[&](int i){
        clk++;
        for(int j:selected){
            int k=dir[n*i+j];
            if(stamp[k]!=clk){
                stamp[k]=clk;
                score+=1-2*bad[k];bad[k]^=1;
            }
        }
    };
    auto dfs=[&](auto &self,int at)->void{
        for(int i=at;i<int(vs.size());i++){
            if(selected.size()+vs[i].size()>32)continue;
            for(int j=off[i];j<off[i+1];j++){update(j);selected.push_back(j);}
            tests++;
            if(selected.size()>=12)best=min(score,best);
            if(!score){
                cout<<"WITNESS_FIELD "<<selected.size()<<"\n";
                for(int j:selected){for(F x:pts[j])cout<<x.a<<" "<<x.b<<" ";cout<<"\n";}
                cout<<"END\n"<<flush;exit(10);
            }
            self(self,i+1);
            for(int j=off[i+1]-1;j>=off[i];j--){selected.pop_back();update(j);}
        }
    };
    dfs(dfs,0);
    cout<<name<<" sites="<<n<<" orbits";
    for(auto [k,v]:sizes)cout<<" "<<k<<"x"<<v;
    cout<<" unions="<<tests<<" min_odd_losses_at_least12="<<best<<"\n"<<flush;
}
int main(){
    Orbit integer,phi,ico;
    for(int i=-5;i<=5;i++)for(int j=-5;j<=5;j++)for(int k=-5;k<=5;k++)
        integer.push_back(P{F{i},F{j},F{k}});
    vector<F> values;
    for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++)values.push_back({a,b});
    for(F x:values)for(F y:values)for(F z:values)phi.push_back(P{x,y,z});
    for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(a>0 || (!a && b>0)){
        F r{2*a,2*b};
        ico.push_back(P{F{},r,F{0,1}*r});
        ico.push_back(P{r,r,r});
        ico.push_back(P{r,F{},F{}});
    }
    run("A4_integer",integer,0);run("S4_rotations",integer,1);
    run("S4_tetrahedral",integer,2);run("A4_phi",phi,0);
    run("S4_phi",phi,1);run("A5_phi",ico,3);
}
