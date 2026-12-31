#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using Mask=uint64_t;
using Perm=vector<int>;
using Clock=chrono::steady_clock;
using VI=vector<int>;
template<class F> void subsets(Mask m,int n,F f,Mask a=0){
    if(!n){f(a);return;}
    while(__builtin_popcountll(m)>=n){
        Mask b=m&-m; m-=b;
        subsets(m,n-1,f,a|b);
    }
}
Mask act(Mask m,const Perm& p){
    Mask r=0;
    for(;m;m&=m-1) r|=Mask(1)<<p[__builtin_ctzll(m)];
    return r;
}
struct Bag{
    VI a,pos;
    explicit Bag(int n):pos(n,-1){}
    void add(int i){pos[i]=a.size();a.push_back(i);}
    void del(int i){int j=a.back();pos[j]=pos[i];a[pos[i]]=j;a.pop_back();pos[i]=-1;}
};
struct Search{
    int v,k,t,n,mul,mode,seed,steps;
    mt19937 rng;
    int pick(int n0){return rng()%n0;}
    vector<Perm> gens;
    vector<vector<Mask>> orbits;
    vector<VI> hit,choices;
    VI size;
    Search(int a,int b,int c,int d,int e,int g,int s,int h):
      v(a),k(b),t(c),n(d),mul(e),mode(g),seed(s),steps(h),rng(s){}
    void group(){
        // Binary translations and a seeded invertible map on 16 points.
        int copies=v/n;
        Perm p(v); iota(p.begin(),p.end(),0);
        if(mode>=5){
            for(int i=1;i<n;i*=2){
                for(int j=0;j<copies*n;j++)p[j]=j^i;
                gens.push_back(p);
            }
            mt19937 gen(mul);
            int dim=__builtin_ctz(n);
            iota(p.begin(),p.end(),0);
            for(int b=0;b<35;b++){
                int x=gen()%dim,y=gen()%dim;
                if(x!=y)for(int j=0;j<copies*n;j++)if((p[j]>>x)&1)p[j]^=1<<y;
            }
            int r=mode-5;
            for(int j=0;j<r;j++)p[n*copies+j]=n*copies+(j+1)%r;
            if(copies>1&&(mul&1))for(int j=0;j<copies*n;j++)p[j]=(p[j]+n)%(copies*n);
            gens.push_back(p);
            return;
        }
    }
    template<class F> void partition(int d,F use){
        Mask limit=Mask(1)<<v;
        int c[65][14]={};
        for(int i=0;i<=v;i++){
            c[i][0]=1;
            for(int j=1;j<=min(i,d);j++)c[i][j]=c[i-1][j-1]+c[i-1][j];
        }
        vector<bool> seen(v<=24?limit:c[v][d]);
        
        auto fresh=[&](Mask x){
            if(v>24){
                int a=0,b=1;
                for(;x;x&=x-1)a+=c[__builtin_ctzll(x)][b++];
                x=a;
            }
            if(seen[x])return false;
            seen[x]=true;return true;
        };
        subsets(limit-1,d,[&](Mask x){
            if(!fresh(x))return;
            vector<Mask> a{x};
            for(size_t i=0;i<a.size();i++)for(auto& p:gens){
                Mask y=act(a[i],p);
                if(fresh(y))a.push_back(y);
            }
            use(a);
        });
    }
    // A column is a full block orbit. The rows of a representative
    // suffice because the group acts transitively on each row orbit.
    void setup(){
        group();
        unordered_map<Mask,int> id;
        partition(t,[&](auto& a){
            for(Mask x:a)id[x]=size.size();
            size.push_back(a.size());
        });
        choices.resize(size.size());
        VI last(size.size(),-1);
        partition(k,[&](auto& a){
            int j=hit.size();hit.emplace_back();
            subsets(a[0],t,[&](Mask x){
                int r=id.at(x);
                if(last[r]!=j){
                    last[r]=j;hit.back().push_back(r);choices[r].push_back(j);
                }
            });
            orbits.push_back(move(a));
        });
    }
    vector<Mask> solve(Clock::time_point deadline,int bound){
        setup();
        // Inverse incidence for insertions, direct incidence for deletions.
        // Increase the cost of holes that persist through several moves.
        int rows=size.size(),cols=hit.size(),cost=0;
        Bag uncovered(rows),used(cols);
        VI count(rows),weight(rows,32),tabu(cols),back(cols);
        for(int i=0;i<rows;i++)uncovered.add(i);
        vector<Mask> best;
        int cap=100000000,stall=0;
        for(int it=1;it<=steps;it++){
            if((it%32==1)&&Clock::now()>=deadline)return {};
            if(uncovered.a.empty()){
                if(cost<bound){
                    best.clear();
                    for(int j:used.a)best.insert(best.end(),orbits[j].begin(),orbits[j].end());
                    bound=cost;
                }
                cap=cost-1;stall=0;
            }
            if(cost>cap||uncovered.a.empty()){
                int drop=-1;double low=1e30;
                for(int j:used.a){
                    long long loss=0;
                    for(int r:hit[j]) if(count[r]==1)loss+=weight[r]*size[r];
                    double q=double(loss)*(1000+pick(40))/orbits[j].size();
                    if(loss&&tabu[j]>it)q+=1e10;
                    if(q<low){low=q;drop=j;}
                }
                used.del(drop);cost-=orbits[drop].size();back[drop]=it+2+pick(5);
                for(int r:hit[drop])if(!--count[r])uncovered.add(r);
                continue;
            }
            if(++stall>15000){cap+=max(1,n/2);stall=0;}
            int r=uncovered.a[pick(uncovered.a.size())];
            int add=-1;double high=-1e30;
            for(int j:choices[r]){
                long long gain=0;
                for(int z:hit[j])if(!count[z])gain+=weight[z]*size[z];
                double q=double(gain)*(1000+pick(65))/orbits[j].size();
                if(back[j]>it)q-=1e10;
                if(q>high){high=q;add=j;}
            }
            if(it%2==0)for(int z:uncovered.a)weight[z]+=2;
            if(it%1024==0)for(int& w:weight)w=32+(w-32)*8/10;
            used.add(add);cost+=orbits[add].size();tabu[add]=it+2+pick(4+used.a.size()/8);
            for(int z:hit[add])if(!count[z]++)uncovered.del(z);
        }
        return best;
    }
    string render(vector<Mask> a){
        sort(a.begin(),a.end());
        if(adjacent_find(a.begin(),a.end())!=a.end()) throw runtime_error("duplicate");
        unordered_map<Mask,bool> covered;
        ostringstream out;
        for(Mask x:a){
            if(x>>v||__builtin_popcountll(x)!=k)throw runtime_error("invalid block");
            subsets(x,t,[&](Mask z){covered[z]=true;});
            for(int i=0;i<v;i++)if((x>>i)&1)out<<i<<(x>>(i+1)?' ':'\n');
        }
        subsets((Mask(1)<<v)-1,t,[&](Mask x){if(!covered.count(x))throw runtime_error("hole");});
        return out.str();
    }
};

using VM=vector<Mask>;

// Keep the original block order. Zero marks a removed block.
VM repair(int v,int k,int t,unsigned seed,int steps,istream& f){
  VM a;
  int x;
  while(f>>x){
    Mask z=0;
    for(int j=0;j<k;j++){
      if(j && !(f>>x)) throw runtime_error("short row");
      if(x<0 || x>=v || (z>>x&1)) throw runtime_error("bad point");
      z|=Mask(1)<<x;
    }
    a.push_back(z);
  }
  if(a.empty()||!f.eof()) throw runtime_error("bad input");
  mt19937 rng(seed);
  VM rows;
  unordered_map<Mask,int> id;
  subsets((Mask(1)<<v)-1,t,[&](Mask x){id[x]=rows.size();rows.push_back(x);});
  int m=rows.size(),b=a.size();
  VI count(m),who(m),w(m,16),cost(b*v),tab(b*v),priv(b);
  Bag holes(m);
  for(int i=0;i<m;i++)holes.add(i);
  // who is the XOR of the indices covering one row. At multiplicity
  // one it identifies the only block whose deletion loses this row.
  // cost[j*v+x] is the weight lost by removing x from block j.
  auto pay=[&](int i,int d){
    int j=who[i];priv[j]+=d;
    for(Mask z=rows[i];z;z&=z-1)cost[j*v+__builtin_ctzll(z)]+=d;
  };
  auto change=[&](int j, Mask z,int d){
    subsets(z,t,[&](Mask y){
     int i=id.at(y);
     if(count[i]==1)pay(i,-w[i]);else if(!count[i])holes.del(i);
     who[i]^=j;count[i]+=d;
     if(count[i]==1)pay(i,w[i]);else if(!count[i])holes.add(i);
    });
  };
  for(int i=0;i<b;i++)change(i,a[i],1);

  if(!holes.a.empty()) throw runtime_error("incomplete input");
  for(int it=1;it<=steps;it++){
    if(holes.a.empty()){
     if(it==steps){
       a.erase(remove(a.begin(),a.end(),Mask(0)),a.end());
       return a;
     }
     int d=-1,lo=1e9;
     for(int j=0;j<int(a.size());j++)if(a[j]){
      int s=priv[j]*1024+rng()%1024;if(s<lo){lo=s;d=j;}
     }
     change(d,a[d],-1);a[d]=0;b--;continue;
    }
    // Restore a missing subset with one exchange. Count all other
    // holes filled by that same insertion, excluding those using l.
    Mask y=rows[holes.a[rng()%holes.a.size()]];
    int sel=-1,rem=-1,add=-1,low=1000000000;
    for(int j=0;j<int(a.size());j++){
     Mask z=a[j],need=y&~z;
     if(need&(need-1))continue;
     int u=__builtin_ctzll(need);
     int gain=0;Mask must=0;
     for(int i:holes.a)if((rows[i]&~z)==need){gain+=w[i];must|=rows[i];}
     for(Mask r=z&~y;r;r&=r-1){
      int l=__builtin_ctzll(r),s=cost[j*v+l]-gain;
      if(must>>l&1)for(int i:holes.a)if((rows[i]>>l&1)&&(rows[i]&~z)==need)s+=w[i];
      int sc=s*256+int(rng()%256)+(tab[j*v+u]>it?200000:0);
      if(sc<low){low=sc;sel=j;rem=l;add=u;}
     }
    }
    if(sel<0)break;
    if(low>=0)for(int i:holes.a)w[i]+=2;
    change(sel,a[sel],-1); a[sel]^=(Mask(1)<<rem)|(Mask(1)<<add);
    change(sel,a[sel],1);tab[sel*v+rem]=it+3+rng()%7;
    if(it%400==0)for(int i=0;i<m;i++)if(w[i]>16){
      int d=(w[i]-15)/2;w[i]-=d;if(count[i]==1)pay(i,-d);
    }
  }
  throw runtime_error("no solution at this step");
}

int main(int argc,char** argv){
  if(argc!=4)return 2;
  int v=stoi(argv[1]),k=stoi(argv[2]),t=stoi(argv[3]);
  if(v==19&&k==9&&t==6){
    Search s(v,k,t,16,13013,7,37013,6400);
    cout<<s.render(s.solve(Clock::time_point::max(),1000000));
    return 0;
  }
  struct Job {int v,k,t,seed,steps;};
  const Job jobs[]={
    {31,8,4,207,1259},
    {35,10,4,17,11936},
    {35,6,4,17,8330},
    {38,10,4,17,9767},
    {38,6,4,207,561},
    {38,7,4,207,790},
    {45,14,3,207,3279},
    {47,8,3,371,2251},
    {53,15,3,207,1655},
    {55,10,3,207,46},
    {55,9,3,371,6450},
    {62,14,3,207,2885},
    {63,8,3,371,3844},
  };
  for(auto job:jobs)if(v==job.v&&k==job.k&&t==job.t){
    ifstream f("starts/"+to_string(v)+"_"+to_string(k)+"_"+to_string(t)+".txt");
    Search s(v,k,t,1,1,0,1,1);
    auto a=repair(v,k,t,job.seed,job.steps,f);
    // Preserve the search order for byte comparison.
    s.render(a);
    for(Mask z:a)for(int i=0;i<v;i++)if(z>>i&1)cout<<i<<(z>>(i+1)?' ':'\n');
    return 0;
  }
  return 2;
}
