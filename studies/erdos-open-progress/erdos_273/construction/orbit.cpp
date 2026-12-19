#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=int64_t;
bool prime(I n){
 if(n<2)return false;
 if(n%2==0)return n==2;
 for(I j=3;j<=n/j;j+=2)if(n%j==0)return false;
 return true;
}
int M,K;
vector<int>D,C;
vector<vector<int>> E;
vector<int>P;
vector<I> nodes;
vector<pair<int,int>> marks;
bool dfs(int l,vector<int> H,int k){
 ++nodes[k];
 vector<int> cached(l+1,-1),hist(l),U;
 for(int d:D){
  int g=gcd(d,l);
  if(cached[g]<0){
   fill_n(hist.begin(),g,0);
   for(int x:H)++hist[x%g];
   cached[g]=*max_element(hist.begin(),hist.begin()+g);
  }
  U.push_back(cached[g]*(M/(l*(d/g))));
 }
 I need=H.size()*(M/l),nt=0,tt=0;
 for(int i=k;i<int(C.size());i++)nt+=U[C[i]];
 for(int i=0;i<int(P.size());i++){
   vector<int>v;I sum=0;
   for(int j:E[i]){sum+=U[j];v.push_back(U[j]);}
   sort(v.rbegin(),v.rend());
   I a=sum/P[i];
   for(int j=1;j<P[i];j++){sum-=v[j-1];a=min(a,sum/(P[i]-j));}
   tt+=a;
 }
 if(need>nt+tt)return true;
 if(k==K||k==(int)C.size()){cerr<<"failed at "<<l<<" "<<k<<" need="<<need<<" nat="<<nt<<" tail="<<tt<<"\n";return false;}
 int d=D[C[k]],g=gcd(d,l),L=l*(d/g);
 if(U[C[k]]==0)return dfs(l,H,k+1);
 vector<vector<int>> signatures;
 for(int r=0;r<g;r++){
  if(none_of(H.begin(),H.end(),[&](int x){return x%g==r;}))continue;
  vector<int> sig;
  for(auto [m,a]:marks) sig.push_back(gcd(gcd(m,d),r-a));
  if(find(signatures.begin(),signatures.end(),sig)!=signatures.end())continue;
  signatures.push_back(sig);
  vector<int>B;
  for(int x:H)for(int y=x;y<L;y+=l)if(y%d!=r)B.push_back(y);
  marks.emplace_back(d,r);
  if(!dfs(L,B,k+1))return false;
  marks.pop_back();
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 M=atoi(argv[1]);K=atoi(argv[2]);nodes.resize(K+1);
 for(int d=2;d<=M;d+=2)if(M%d==0){if(d>=4&&prime(d+1))C.push_back(D.size());D.push_back(d);}
 for(int p=3;p<=int(D.size());p+=2)if(M%p&&prime(p)){
   vector<int> e;
   for(int j=0;j<int(D.size());j++)if(prime(I(p)*D[j]+1))e.push_back(j);
   if((int)e.size()>=p){P.push_back(p);E.push_back(e);}
 }
 bool pass=dfs(1,{0},0);
 cerr<<M<<" "<<pass<<" nodes";
 for(I k:nodes)cerr<<" "<<k;
 cerr<<"\n";
 return !pass;
}
