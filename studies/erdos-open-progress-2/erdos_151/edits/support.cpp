// Generate by adjoining a minimum-degree vertex. Isomorphism tests only discard
// a graph after constructing a bijection preserving every pair.
#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=10;
using Graph=array<int,N>;
int pc(int s){return __builtin_popcount(unsigned(s));}
int lo(int s){return __builtin_ctz(unsigned(s));}
int bit(int i){return 1<<i;}
int n;
struct Entry{Graph g,col;};
bool same(const Entry& x,const Entry& y,int i,int left,Graph dest){
 if(i==n)return true;
 if(i>=N)throw runtime_error("isomorphism depth");
 for(int t=left;t;t&=t-1){
  int j=lo(t);if(x.col[i]!=y.col[j])continue;
  bool ok=true;
  for(int d=0;d<i;d++)if(bool(x.g[i]&bit(d))!=bool(y.g[j]&bit(dest[d]))){ok=false;break;}
  if(ok){
   dest[i]=j;
   if(same(x,y,i+1,left^bit(j),dest))return true;
  }
 }
 return false;
}
void extend(vector<Graph>&list){
 map<Graph,vector<Entry>> buckets;
 for(Graph g:list)for(int q=0;q<bit(n-1);q++){
  int d=pc(q);bool ok=true;
  for(int i=0;i<n-1;i++)if(pc(g[i])+bool(q&bit(i))<d){ok=false;break;}
  if(!ok)continue;
  Entry x={g,{}};
  x.g[n-1]=q;
  for(int u=q;u;u&=u-1)x.g[lo(u)]|=bit(n-1);
  for(int i=0;i<n;i++){
   unsigned h=pc(x.g[i]);
   for(int u=x.g[i];u;u&=u-1)h+=unsigned(1)<<(3*pc(x.g[lo(u)]));
   x.col[i]=int(h);
  }
  Graph k=x.col;sort(k.begin(),k.begin()+n);
  auto &bucket=buckets[k];
  for(const Entry& y:bucket)if(same(x,y,0,bit(n)-1,Graph{})){ok=false;break;}
  if(ok)bucket.push_back(x);
 }
 list.clear();
 for(auto &b:buckets)for(auto &v:b.second)list.push_back(v.g);
}
thread_local Graph g,t;
bool four(int un,int a,int b,int c,int d){
 if(!un)return true;
 int v=lo(un),m=g[v],r=un^bit(v);
 if(!(a&m)&&four(r,a|bit(v),b,c,d))return true;
 if(a&&!(b&m)&&four(r,a,b|bit(v),c,d))return true;
 if(b&&!(c&m)&&four(r,a,b,c|bit(v),d))return true;
 return c&&!(d&m)&&four(r,a,b,c,d|bit(v));
}
int full;thread_local int common[1<<N],cliques[1<<N],nc,uncovered[1<<N],need[1<<N];
thread_local bool clique[1<<N],free_t[1<<N];
bool cover(int i,int used,int blocked){
 for(;i>=0;i--){
  if(need[i]&used)continue;
  for(int u=need[i]&~blocked;u;u&=u-1){
   int v=lo(u); if(cover(i-1,used|bit(v),blocked|t[v]))return true;
  }
  return false;
 }
 return true;
}
bool good(){
 int nu=0;
 free_t[0]=true;
 for(int i=0;i<nc;i++){
  int q=cliques[i],u=q&(q-1);
  free_t[q]=free_t[u]&&!(u&t[lo(q)]);
  if(free_t[q]&&u){
   if(!common[q])return false;
   uncovered[nu++]=q;
  }
 }
 bool seen[1<<N]={};
 for(int a=0;a<nu;a++){
  int q=uncovered[a];
  for(int p=full&~(q|common[q]),s=p;;s=(s-1)&p){
   int U=s|q,k=0;
   if(seen[U]){if(!s)break; continue;}
   seen[U]=true;
   for(int b=0;b<nu;b++){
    int r=uncovered[b];if((U&r)==r&&!(common[r]&U))need[k++]=r;
   }
   if(k>=2&&!cover(k-1,0,0))return false;
   if(!s)break;
  }
 }
 return true;
}
thread_local int attempts;
bool choose_edges(int i){
 if(++attempts>10000)return false;
 for(;i<nc;i++){
  int q=cliques[i];if(common[q]||pc(q)<2)continue;
  bool hit=false;for(int s=q;s;s&=s-1)if(t[lo(s)]&q){hit=true;break;}
  if(hit)continue;
  for(int s=q;s;s&=s-1)for(int p=s&(s-1);p;p&=p-1){
   int a=lo(s),b=lo(p);if(t[a]&t[b])continue;
   t[a]|=bit(b);t[b]|=bit(a);
   if(choose_edges(i+1))return true;
   t[a]^=bit(b);t[b]^=bit(a);
  }
  return false;
 }
 return good();
}
int solve(){
 if(four(full,0,0,0,0))return 0;
 nc=0;common[0]=full;clique[0]=true;
 for(int s=1;s<=full;s++){
  int p=s&(s-1);common[s]=common[p]&g[lo(s)];
  clique[s]=clique[p]&&bool(common[p]&(s&-s));
  if(clique[s])cliques[nc++]=s;
 }
 t.fill(0);attempts=0;
 if(choose_edges(0))return 1;
 return 2;
}
int main(int argc,char**argv){
 int target=argc==2?stoi(argv[1]):9;if(target<1||target>N)throw runtime_error("bad order");
 vector<Graph> list(1);cout<<"n\tgraphs\tfourcolor\textension\tunresolved\n";
 for(n=1;n<=target;n++){
  extend(list);full=bit(n)-1;
  int count[3]={};
  int totalFour=0,totalExt=0,totalMiss=0;
  #pragma omp parallel for num_threads(6) reduction(+:totalFour,totalExt,totalMiss) schedule(dynamic,128)
  for(size_t ii=0;ii<list.size();ii++){ Graph x=list[ii];
   g=x;int state=solve(); if(state==0)totalFour++;else if(state==1)totalExt++;else totalMiss++;
  }
  count[0]=totalFour;count[1]=totalExt;count[2]=totalMiss;
  cout<<n<<'\t'<<list.size()<<'\t'<<count[0]<<'\t'<<count[1]<<'\t'<<count[2]<<endl;
 }
}
