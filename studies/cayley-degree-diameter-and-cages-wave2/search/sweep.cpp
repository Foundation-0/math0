// Cayley search on a finite group given by faithful permutations.
// Elements in BFS order, composition in reading order.
#include <bits/stdc++.h>
using namespace std;
using U=uint16_t;
using Word=uint64_t;
using Perm=basic_string<U>;
long long lo[2][15][11]; int n,d,D,f,best,par[65000],genid[65000],sz;
string name;
vector<Perm> h,g;
vector<vector<U>> R,L;
vector<int> inv,iv,pairset,reps;
mt19937 rng;
int randn(int t){return uint64_t(rng())*t>>32;}
Perm prod(const Perm&a,const Perm&b){Perm p(a);for(U &x:p)x=b[x];return p;}
void setup(){
 Perm id(sz,0);iota(id.begin(),id.end(),0);
 g={id};map<Perm,int> idx;idx[id]=0;
 L.assign(h.size(),vector<U>(n));
 for(int i=0;i<(int)g.size();i++)
  for(int k=0;k<(int)h.size();k++){
   auto p=prod(h[k],g[i]);auto it=idx.emplace(p,g.size());
   int a=it.first->second;
   if(a>=n)throw runtime_error(name);
   if(it.second){par[a]=i;genid[a]=k;g.push_back(p);}
   L[k][i]=a;
  }
 if((int)g.size()!=n)throw runtime_error(name);
 R.clear();R.resize(n);inv.resize(n);iv.clear();pairset.clear();reps.clear();
 for(int i=1;i<n;i++){
  auto p=g[i];for(int j=0;j<sz;j++)p[g[i][j]]=j;
  inv[i]=idx.at(p);
  if(i==inv[i])iv.push_back(i);
  if(i<inv[i])pairset.push_back(i);
 }
 if(n<2000){
  vector<int> done(n);
  for(int i=1;i<n;i++)if(!done[i]){
   reps.push_back(i);vector<int> q{i};done[i]=1;
   for(int j=0;j<(int)q.size();j++)for(int k=0;k<(int)h.size();k++){
    int a=idx.at(prod(g[L[k][q[j]]],g[inv[L[k][0]]]));
    if(!done[a]){q.push_back(a);done[a]=1;}
   }
  }
 }
}
U* col(int a){
 auto& v=R[a];
 if(v.empty()){
  v.resize(n);v[0]=a;for(int x=1;x<n;x++)v[x]=L[genid[x]][v[par[x]]];
 }
 return v.data();
}
alignas(64) U Q[65536];alignas(64) uint8_t used[65536];
alignas(64) Word bits[1024];
long long trials;
int score(const vector<int>&s){
 trials++;U *r[16];for(int k=0;k<d;k++)r[k]=col(s[k]);
 fill_n(used,n,0);used[0]=1;Q[0]=0;
 int l=0,h1=1,t=1;
 for(int j=1;j<D;j++){
  for(int k=0;k<d;k++){
   auto p=r[k];for(int i=l;i<h1;i++){
    auto x=p[Q[i]];Q[t]=x;t+=!used[x];used[x]=1;
   }
  }
  l=h1;h1=t;
 }
 int count=0;
 if(n<=4096){
  int m=(n+63)>>6;fill_n(bits,m,0);
  auto add=[](U x){bits[x>>6]|=Word(1)<<(x&63);};
  for(int i=0;i<t;i++)add(Q[i]);
  for(int k=0;k<d;k++){auto p=r[k];for(int i=l;i<t;i++)add(p[Q[i]]);}
  for(int i=0;i<m;i++)count+=__builtin_popcountll(bits[i]);
 }else{
  for(int k=0;k<d;k++){auto p=r[k];for(int i=l;i<t;i++) used[p[Q[i]]]=1;}
  for(int i=0;i<n;i++)count+=used[i];
 }
 int miss=n-count;
 best=min(best,miss);
 if(!miss){
  cout<<"HIT "<<name<<' '<<n<<' '<<f<<' '<<d<<' '<<D;
  for(int a:s)cout<<' '<<a;
  cout<<endl;
 }
 return miss;
}
void hunt(int budget){
 // Tabu walk over singles and inverse pairs, with fresh mixes at restarts.
 if(!f&&d==2&&n<2000){
  for(int a:reps)for(int b=1;b<n;b++)if(b!=a&&!score({a,b}))return;
  return;
 }
 while(trials<budget&&best){
  int ni=0;
  if(f){
   vector<int> possible;
   for(int i=d%2;i<=d;i+=2)if(int(iv.size())>=i&&int(pairset.size())>=(d-i)/2)possible.push_back(i);
   if(possible.empty())return;
   ni=possible[randn(min(3,(int)possible.size()))];
  }
  int m=f?(d+ni)/2:d;
  vector<int>s(d),tabu(m);
  auto change=[&](vector<int>&x,int i){
   for(int j=0;j<50;j++){
    int a=f?(i<ni?iv[randn(iv.size())]:pairset[randn(pairset.size())]):1+randn(n-1);
    if(!f&&!i&&!reps.empty())a=reps[randn(reps.size())];
    if(find(x.begin(),x.end(),a)==x.end()){
     x[i]=a;if(f&&i>=ni)x[m+i-ni]=inv[a];return true;
    }
   }return false;
  };
  for(int i=0;i<m;i++)if(!change(s,i))return;
  if(!score(s))return;
  if(m<=3&&n>=5000)continue;
  for(int it=1;it<=36&&trials<budget;it++){
   int v=n+1,pos=-1;vector<int> u;
   for(int j=0;j<20;j++){
    int i=randn(m);if(tabu[i]>it)continue;
    auto x=s;if(!change(x,i))continue;
    int y=score(x);if(!y)return;
    if(y<v){v=y;pos=i;u=x;}
   }
   if(pos<0)break;
   tabu[pos]=it+1+randn(min(m,4));s=u;
  }
 }
}
int main(int argc,char**argv){
 if(argc<2)return 1;
 ios::sync_with_stdio(false);
 int budget=atoi(argv[1]);
 for(f=0;f<=1;f++)for(d=2+f;d<=10+4*f;d++)for(D=2;D<=10;D++)cin>>lo[f][d][D];
 lo[0][3][4]=lo[0][4][3]=72;lo[0][3][6]=360;
 int k;
 while(cin>>name>>n>>k>>sz){
  h.assign(k,Perm(sz,0));for(auto &p:h)for(auto &v:p)cin>>v;
  bool ready=false;
  for(f=0;f<=1;f++)for(d=2+f;d<=10+4*f;d++)for(D=2;D<=10;D++){
   long long lim=lo[f][d][D];int64_t cap=1;for(int j=0;j<D;j++)cap=cap*(d-f)+1;
   if(f)cap=1+(cap-1)*d/(d-1);
   if(argc>2){
    if(f!=atoi(argv[2])||d!=atoi(argv[3])||D!=atoi(argv[4]))continue;
   }else if(n<=lim||n>cap||n>lim*1.30||n>16000)continue;
   if(!ready){setup();ready=true;}
   trials=0;best=n;rng.seed(1234567u*n+d*31+D+f);
   hunt(argc>2?budget:clamp(1500000/n,100,budget));
   cout<<name<<' '<<n<<' '<<f<<' '<<d<<' '<<D<<' '<<trials<<' '<<best<<endl;
  }
 }
 return 0;
}
