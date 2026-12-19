// Exact edit sensitivity, with cached independence on induced Exoo subgraphs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using Mask=uint64_t;
constexpr int n=41;
constexpr Mask bit(int v){return Mask(1)<<v;}
constexpr Mask all=bit(n)-1;
int size_of(Mask m){return __builtin_popcountll(m);}
int first(Mask m){return __builtin_ctzll(m);}
Mask base[n],graph[n];
Mask cache[1<<24];
int mis(Mask set){
  if(!set)return 0;
  auto &c=cache[(set*0x9e3779b97f4a7c15ULL)>>40];
  if((c&all)==set)return c>>n;
  int v=-1, least=100;
  for(Mask t=set;t;t&=t-1){
    int i=first(t),deg=size_of(base[i]&set);
    if(deg<least){least=deg;v=i;if(deg<=1)break;}
  }
  int val=1+mis(set&~(base[v]|bit(v)));
  if(least>1) val=max(val,mis(set&~bit(v)));
  c=set|(Mask(val)<<n);
  return val;
}
pair<int,int> solve(Mask root){
  int r=size_of(root);
  if(r>6)throw logic_error("root too large");
  int a[6],z=0;
  for(Mask t=root;t;t&=t-1)a[z++]=first(t);
  Mask outside=all^root;
  Mask cm[64]={all}, bad[64]={},adj[64]={};
  bool cl[64]={true},ind[64]={true},reject[64]={};
  int alpha=mis(outside),beta=alpha;
  for(int p=1;p<(1<<r);p++){
    int prev=p&(p-1),i=a[first(p)];
    cm[p]=cm[prev]&graph[i];
    adj[p]=adj[prev]|graph[i];
    cl[p]=cl[prev]&&((cm[prev]&bit(i))!=0);
    ind[p]=ind[prev]&&!(adj[prev]&bit(i));
    if(cl[p]){
      if(prev&&!cm[p])reject[p]=true;
      for(Mask t=cm[p]&outside;t;t&=t-1){
        int v=first(t);
        if(!(graph[v]&cm[p]))bad[p]|=bit(v);
      }
    }
    for(int t=p;t;t&=t-1){
      int sub=p^(t&-t);bad[p]|=bad[sub];reject[p]|=reject[sub];
    }
    int np=size_of(p);
    if(!reject[p])beta=max(beta,np+mis(outside&~bad[p]));
    if(ind[p])alpha=max(alpha,np+mis(outside&~adj[p]));
  }
  return {alpha,beta};
}
using Pair=pair<int,int>;
void toggle(Pair e){auto [u,v]=e;graph[u]^=bit(v);graph[v]^=bit(u);}
Mask ends(Pair e){return bit(e.first)|bit(e.second);}
int main(){
  ifstream in("../witness41/exoo46.txt");
  if(!in)throw runtime_error("missing seed");
  vector<Pair> pairs;
  for(int i=0;i<n;i++){
    string s;getline(in,s);istringstream row(s);int v;
    while(row>>v){if(v<0||v>=46||v==i)throw runtime_error("invalid adjacency");if(v<n)base[i]|=bit(v);}
    graph[i]=base[i];
    for(int j=0;j<i;j++)pairs.emplace_back(j,i);
  }
  for(auto [u,v]:pairs){
    if(bool(base[u]&bit(v))!=bool(base[v]&bit(u)))throw runtime_error("asymmetry");
    if((base[u]&bit(v))&&(base[u]&base[v]))throw runtime_error("triangle");
  }
  Pair plant={17,34};toggle(plant);
  map<tuple<int,int,int,int,int>,int> tab;
  auto record=[&](int s,int d,Mask roots){
    auto [a,b]=solve(roots);if(a>b)throw logic_error("alpha exceeds beta");
    int tr=0;
    for(Mask m=roots;m;m&=m-1){
      int i=first(m);
      for(Mask p=graph[i]&m&(m-1);p;p&=p-1)
        tr+=size_of(graph[first(p)]&graph[i]&((~roots)|(p&(p-1))));
    }
    tab[{s,d,a,b,tr}]++;
  };
  record(0,0,ends(plant));
  for(int i=0;i<int(pairs.size());i++){
    Pair e=pairs[i];bool drop=graph[e.first]&bit(e.second);toggle(e);
    record(1,drop,ends(plant)|ends(e));
    for(int j=0;j<i;j++){
      Pair f=pairs[j];bool drop2=graph[f.first]&bit(f.second);toggle(f);
      record(2,int(drop)+drop2,ends(plant)|ends(e)|ends(f));toggle(f);
    }
    toggle(e);
  }
  cout<<"edits\tdeletions\talpha\tbeta\ttriangles\tcount\n";
  for(auto [key,count]:tab){auto [s,d,a,b,tr]=key;cout<<s<<'\t'<<d<<'\t'<<a<<'\t'<<b<<'\t'<<tr<<'\t'<<count<<'\n';}
}
