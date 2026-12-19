#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
using namespace std;
static bool prime(int64_t n) {
 if (n<2) return false;
 for(int64_t i=2;i*i<=n;++i) if(n%i==0) return false;
 return true;
}
struct Choice{
 int d,r;
 vector<int> ids;
};
int main(int argc, char **argv){
 if(argc!=6){cerr<<"usage: ./attach M base.txt qmax dmax out.txt\n";return 1;}
 int M=atoi(argv[1]),qmax=atoi(argv[3]),dmax=atoi(argv[4]);
 ifstream in(argv[2]);ofstream out(argv[5]);vector<unsigned char> bad(M);
 for(int d,a;in>>d>>a;){out<<d<<" "<<a<<"\n";for(int i=a;i<M;i+=d)bad[i]=1;}
 vector<int> holes;
 for(int i=0;i<M;++i)if(!bad[i])holes.push_back(i);
 int h=holes.size();
 cerr<<h<<"/"<<M<<"\n";
 vector<Choice> ds;
 for(int d=2;d<=dmax;d+=2)if(M%d==0)ds.push_back({d,0,{}});
 vector<uint64_t> wt(h,1ULL<<39);
 vector<mpz_class> R(h,1);
 mpz_class L=M;
 vector<unsigned> used(h),counts(h);
 vector<uint64_t> hist(dmax),losses(32);
 int next=0,nrows=0;
 for(int p=3;p<=qmax;p+=2)if(M%p&&prime(p)){
   if(p>=next) {
    for(auto& [d,r,ids]:ds){
      fill_n(hist.begin(),d,0);
      for(int i=0;i<h;++i)hist[holes[i]%d]+=wt[i];
      r=max_element(hist.begin(),hist.begin()+d)-hist.begin();
      ids.clear();
      for(int i=0;i<h;++i)if(holes[i]%d==r)ids.push_back(i);
    }
    next=p+p/10;
   }
   fill(used.begin(),used.end(),0);fill(counts.begin(),counts.end(),0);
   int j=0;
   for(auto& [d,r,ids]:ds)if(prime(int64_t(p)*d+1)){
     int c=j;
     if(p<32){
       fill(losses.begin(),losses.end(),0);
       for(int i:ids)for(unsigned mask=used[i];mask;mask&=mask-1)losses[__builtin_ctz(mask)]+=wt[i];
       c=min_element(losses.begin(),losses.begin()+p)-losses.begin();
       for(int i:ids)if(!(used[i]>>c&1)){++counts[i];used[i]|=1U<<c;}
     }else if(j<p) for(int i:ids)++counts[i];
     else continue;
     int64_t a=r;
     while(a%p!=c)a+=d;
     out<<int64_t(p)*d<<" "<<a<<"\n";
     ++j;
   }
   if(j==0)continue;
   nrows+=j;L*=p;
   int zero=0;
   for(int i=0;i<h;++i){
     wt[i]=wt[i]*(p-counts[i])/p;
     R[i]*=(p-counts[i]);
     if(!wt[i])++zero;
   }
   if(p<=101||p==251||p==503||p==997||p==2003||p==4999||p==9973){
     mpz_class N=accumulate(R.begin(),R.end(),mpz_class(0));
     cerr<<"q="<<p<<" nrows_extra="<<nrows<<" ppm="<<N*1000000/L<<" zero_score="<<zero<<"\n";
   }
 }
 mpz_class N=accumulate(R.begin(),R.end(),mpz_class(0));
 cerr<<"FINAL nrows_extra="<<nrows<<" ppm="<<N*1000000/L<<"\nN="<<N<<"\nL="<<L<<"\n";
}
