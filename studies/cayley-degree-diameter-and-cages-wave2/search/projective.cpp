// Projective groups in prime characteristic. Entries use row-major base q.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <numeric>
#include <string>
using namespace std;
int q,n,d,D;
struct Mat{int a,b,c,e;};
vector<Mat> G,P;
vector<int> indexOf,inv,classes;
int key(Mat x){return ((x.a*q+x.b)*q+x.c)*q+x.e;}
int norm(Mat x){
 int i=inv[x.a?x.a:x.b?x.b:x.c?x.c:x.e];
 return key({x.a*i%q,x.b*i%q,x.c*i%q,x.e*i%q});
}
Mat mul(Mat x, Mat y){
 return {(x.a*y.a+x.b*y.c)%q,(x.a*y.b+x.b*y.e)%q,(x.c*y.a+x.e*y.c)%q,(x.c*y.b+x.e*y.e)%q};
}
int conj(int i,int j){
 Mat h=P[i];return indexOf[norm(mul(mul(h,G[j]),{h.e,q-h.b,q-h.c,h.a}))];
}
using U=uint16_t;
vector<vector<U>> R;
void group(bool full){
 inv.resize(q);vector<int> sq(q);
 for(int a=1;a<q;a++){
  sq[a*a%q]=1;
  for(int b=1;b<q;b++)if(a*b%q==1) inv[a]=b;
 }
 indexOf.assign(q*q*q*q,-1);
 for(int a=0;a<2;a++)for(int b=0;b<q;b++)for(int c=0;c<q;c++)for(int e=0;e<q;e++){
  Mat x{a,b,c,e};int det=(a*e-b*c+q*q)%q;
  if(det&&norm(x)==key(x)){
   P.push_back(x);if(full||sq[det]) G.push_back(x);
  }
 }
 swap(G[0],*find_if(G.begin(),G.end(),[](auto x){return x.a==1&&x.b==0&&x.c==0&&x.e==1;}));
 n=G.size(); if(n>65000)exit(2);
 for(int i=0;i<n;i++) indexOf[key(G[i])]=i;
 vector<int> mark(n);
 for(int j=1;j<n;j++)if(!mark[j]){
  classes.push_back(j);
  for(int i=0;i<(int)P.size();i++)mark[conj(i,j)]=1;
 }
 R.resize(n);
}
U *column(int i){
 auto &r=R[i]; if(r.empty()){
  r.resize(n);for(int j=0;j<n;j++) r[j]=indexOf[norm(mul(G[j],G[i]))];
 }
 return r.data();
}
alignas(64) unsigned char used[66048];
alignas(64) U queue1[66048];
int best; long long trials;
int score(const vector<int>&s){
 trials++;U *r[16];for(int k=0;k<d;k++)r[k]=column(s[k]);
 fill_n(used,n,0);used[0]=1;queue1[0]=0;
 int l=0,h=1,t=1;
 for(int j=1;j<D;j++){
  for(int k=0;k<d;k++){
   auto p=r[k];for(int i=l;i<h;i++){
    auto x=p[queue1[i]];queue1[t]=x;t+=!used[x];used[x]=1;
   }
  }
  l=h;h=t;
 }
 for(int k=0;k<d;k++){auto p=r[k];for(int i=l;i<h;i++) used[p[queue1[i]]]=1;}
 int v=0;for(int i=0;i<n;i++)v+=used[i];
 int miss=n-v;
 if(miss<best){
  printf("n %d q %d d %d D %d trial %lld missing %d",n,q,d,D,trials,miss);
  for(auto a:s)printf(" %d",key(G[a]));
  puts("");fflush(stdout);best=miss;
 }
 return miss;
}
void canon(){
 // Nondecreasing conjugacy class labels. Centralizer orbits for second letter.
 vector<int> label(n);
 for(int j:classes)for(int i=0;i<(int)P.size();i++)label[conj(i,j)]=j;
 for(int a:classes){
  vector<int> cent;for(int i=0;i<(int)P.size();i++)if(conj(i,a)==a)cent.push_back(i);
  vector<int> done(n);
  for(int b=1;b<n;b++)if(a!=b&&label[b]>=a&&!done[b]){
   for(int i:cent) done[conj(i,b)]=1;
   if(d==2){if(!score({a,b})) return;continue;}
   for(int c=1;c<n;c++)if(c!=b&&c!=a&&label[c]>=label[b]){
    if(!score({a,b,c})) return;
   }
  }
 }
}
void walk(int limit,int seed){
 mt19937 eng(seed);vector<int>s(d),ss;
 auto draw=[&](){return eng()%(n-1)+1;};
 for(int i=0;i<limit&&best;){
  for(int k=0;k<d;k++){
   do{s[k]=draw();}while(find(s.begin(),s.begin()+k,s[k])!=s.begin()+k);
  }
  int val=score(s);i++;
  for(int j=0;j<((d<4)?0:32)&&best;j++){
   int next=n+1;
   for(int h=0;h<24;h++){
    auto tmp=s;int k=eng()%d, a=draw(); if(find(s.begin(),s.end(),a)!=s.end()) continue;
    tmp[k]=a;
    int v=score(tmp);i++;if(!v)return;
    if(v<next){ss=tmp;next=v;}
   }
   if(next<=val+1||eng()%3==0){s=ss;val=next;}
  }
 }
}
int main(int argc,char**argv){
 if(argc!=7)return 1;
 q=atoi(argv[1]);d=atoi(argv[3]);D=atoi(argv[4]);
 group(atoi(argv[2]));best=n;
 if(!atoi(argv[5]))canon();else walk(atoi(argv[5]),atoi(argv[6]));
 printf("done %d %lld %d\n",n,trials,best);return 0;
}
