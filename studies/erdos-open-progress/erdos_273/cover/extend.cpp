// Compact system. Record (p,d,a mod d) with a mod p determined by its row index within p.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
using namespace std;
constexpr int D=4680;
using Word=unsigned long;
using Wide=__uint128_t;
mpz_class tree(const vector<int>&primes,const vector<uint8_t>&blocked,int l,int r){
 if(r-l<=16){
  mpz_class v=1;
  for(int i=l;i<r;i++)v*=primes[i]-(blocked.empty()?0:blocked[i]);
  return v;
 }
 int j=(l+r)/2;
 return tree(primes,blocked,l,j)*tree(primes,blocked,j,r);
}
int main(int argc,char**argv){
 if(argc!=3||sizeof(Word)<8)throw runtime_error("expected bound and output stem");
 int N=stoi(argv[1]);
 if(N<10000||N>10000000)throw runtime_error("bound");
 string stem=argv[2];
 ifstream in("project.dat");
 mpz_class L;
 if(!(in>>L)||L<=0)throw runtime_error("LCM");
 vector<int> Y;
 vector<Word> wt(D),hist(D);
 vector<mpz_class> counts(D);
 for(int y=0;y<D;++y){
  if(!(in>>counts[y])||counts[y]<0)throw runtime_error("projection");
  if(counts[y]){
   Y.push_back(y);
   mpz_class w=(counts[y]<<63)/L;
   wt[y]=w.get_ui();
  }
 }
 // Sieve 1+d*p using all primes up to sqrt(1+d*N).
 vector<bool> prime(max(250000,N)+1,true);
 vector<int> P;
 for(int p=2;p<=max(250000,N);p++)if(prime[p]){
  for(int j=2*p;j<int(prime.size());j+=p)prime[j]=false;
  if(p>=5000&&p<=N)P.push_back(p);
 }
 vector<vector<int>> divs(P.size());
 for(int d=2;d<=D;d+=2)if(D%d==0){
  vector<bool> keep(N+1,true);
  for(int t=2;Word(t)*t<=Word(N)*d+1;t++)if(prime[t]&&d%t){
   // solve k*t = 1 (mod d) by incrementing k.
   int k=1;
   while((k*t)%d!=1)++k;
   int r=(k*t-1)/d;
   if(k==1)r+=t;
   for(;r<=N;r+=t)keep[r]=false;
  }
  for(size_t i=0;i<P.size();i++)if(keep[P[i]])divs[i].push_back(d);
 }
 ofstream rows(stem+".rows");
 vector<int> offsets(D+1);
 vector<vector<uint8_t>> blocked(D);
 for(int y:Y)blocked[y].resize(P.size());
 int next=0,miss=0;
 Word total=0,pair=0;
 for(size_t i=0;i<P.size();i++){
  int p=P[i];
  if(p>=next){
   for(int d=2;d<=D;d+=2)if(D%d==0){
    fill_n(hist.begin(),d,0);
    for(int y:Y)hist[y%d]+=wt[y];
    offsets[d]=max_element(hist.begin(),hist.begin()+d)-hist.begin();
   }
   next=p+p/100;
  }
  int j=0;
  for(int d:divs[i]){
   int a=offsets[d];
   if(!miss&&d==2){a=0;miss=p;}
   rows<<p<<" "<<d<<" "<<a<<"\n";
   for(int y=a;y<D;y+=d)if(!blocked[y].empty())++blocked[y][i];
   total++;pair+=(d%13==0);j++;
  }
  if(j>=p||j>=256)throw runtime_error("color overflow");
  for(int y:Y)wt[y]=Wide(wt[y])*(p-blocked[y][i])/p;
 }
 rows.close();
 if(!rows||!miss)throw runtime_error("file");
 Word approx=0;
 for(int y:Y)approx+=wt[y];
 cerr<<"active "<<Y.size()<<" primes "<<P.size()<<" extra "<<total<<" two "<<pair<<" first32 "<<miss<<" estimated_ppb "<<Word((Wide(approx)*1000000000)>>63)<<endl;
 mpz_class even=0,odd=0;
 L*=tree(P,{},0,P.size());
 for(int y:Y)(y%2?odd:even)+=counts[y]*tree(P,blocked[y],0,P.size());
 if(even<=0||odd<=0||even+odd>=L)throw runtime_error("density");
 cerr<<"floor_per_trillion "<<(even+odd)*1000000000000UL/L<<" even part "<<even*1000000000000UL/L<<" odd part "<<odd*1000000000000UL/L<<endl;
 ofstream out(stem+".count");
 out<<even+odd<<"\n"<<L<<"\n"<<even<<"\n"<<odd<<"\n";
}
