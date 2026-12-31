// Direct cyclic factors. The mask for a group element stores all reachable voltages.
#define main sweep_main
#include "sweep.cpp"
#undef main
using V=uint32_t;
alignas(64) V rows[2][16000];
int main(int argc,char**argv){
 if(argc!=7)return 1;
 for(int i=0;i<21*9;i++){long long t;cin>>t;}
 int k;cin>>name>>n>>k>>sz;
 h.assign(k,Perm(sz,0));for(auto&p:h)for(auto &x:p)cin>>x;
 setup();
 int m=atoi(argv[1]),a=atoi(argv[2]),b=atoi(argv[3]),mode=atoi(argv[4]),limit=atoi(argv[5]);
 D=atoi(argv[6]);
 V mask=(V(1)<<m)-1;int r[4]={a,b,(m-a)%m,(m-b)%m};
 rng.seed(427+n*7+m+mode);
 int ord=(mode<=2?2:4);
 vector<int> sym;
 for(int j=1;j<n;j++){
  int x=0,s=0;
  do{x=col(j)[x];s++;}while(x&&s<=ord);
  if(s==ord)sym.push_back(j);
 }
 if(sym.empty()){cout<<"no inner conjugator of requested element order"<<endl;return 0;}
 best=n*m;
 for(int i=0;i<limit;i++){
  int c=sym[randn(sym.size())],x[4]={1+randn(n-1),1+randn(n-1)};
  auto morph=[&](int j){return col(inv[c])[inv[col(inv[c])[inv[j]]]];};
  for(int j=ord==4?1:2;j<4;j++){
   int z=morph(x[j-(ord==4?1:2)]); x[j]=mode%2?z:inv[z];
  }
  if(x[0]==x[2]||x[1]==x[3])continue;
  U* u=col(inv[x[0]]),*v=col(inv[x[1]]),*w=col(inv[x[2]]),*z=col(inv[x[3]]);
  fill_n(rows[0],n,0);rows[0][0]=1;
  for(int j=1;j<=D;j++){
   V *p=rows[(j+1)%2],*q=rows[j%2];
   for(int t=0;t<n;t++){
    V o=p[u[t]],e=p[v[t]],l=p[w[t]],s=p[z[t]];
    q[t]=mask&((o<<a)|(o>>(m-a))|(e<<b)|(e>>(m-b))|(l>>a)|(l<<(m-a))|(s>>b)|(s<<(m-b)));
   }
   q[0]|=1;
  }
  int count=0;for(int t=0;t<n;t++)count+=__builtin_popcount(rows[D%2][t]);
  if(n*m-count<best){
   best=n*m-count;
   cout<<name<<" m "<<m<<" mode "<<mode<<" trial "<<i+1<<" missing "<<best;
   for(int j=0;j<4;j++)cout<<' '<<x[j]<<' '<<r[j];
   cout<<endl;if(best==0)return 0;
  }
 }
 cout<<"done "<<limit<<' '<<best<<endl;
}
