// Independent counter for a family consisting of base divisors and one extra prime per class.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>

using std::vector;
static bool is_prime(int n) {
 if(n<2)return false;
 if(n%2==0)return n==2;
 for(int j=3;j<=n/j;j+=2) if(n%j==0)return false;
 return true;
}
struct Slice {int factor,offset;};
int main(int argc,char **argv) {
 if(argc!=2)throw std::runtime_error("expected one path");
 if(sizeof(unsigned long)<8)throw std::runtime_error("64-bit unsigned long required");
 constexpr int M=9979200;
 std::ifstream in(argv[1]);
 if(!in)throw std::runtime_error("file not readable");
 std::set<int> seen;
 vector<int> index(M,-1),H;
 std::map<int,std::map<int,vector<Slice>>> layers;
 int L0=1;
 int m,r;
 while(in>>m){
   if(!(in>>r)||m<4||m>100000000||r<0||r>=m||!is_prime(m+1)||!seen.insert(m).second)
     throw std::runtime_error("invalid row");
   int d=std::gcd(m,M),p=m/d;
   if(p==1){
     for(int x=r;x<M;x+=d)index[x]=-2;
     L0=std::lcm(L0,d);
   }else{
     if(!is_prime(p)||M%p==0||p>4999)throw std::runtime_error("unsupported prime");
     layers[p][r%p].push_back({d,r%d});
   }
 }
 if(!in.eof()||L0!=M)throw std::runtime_error("invalid period or file");
 for(int x=0;x<M;++x)if(index[x]==-1){index[x]=H.size();H.push_back(x);}
 vector<int> stamp(H.size(),0),choices(H.size());
 vector<unsigned long> chunk(H.size(),1);
 vector<mpz_class> product(H.size(),1);
 int ticket=0,k=0;
 mpz_class L=M;
 for(auto& [p,colors]:layers){
   L*=p;
   std::fill(choices.begin(),choices.end(),p);
   for(auto& [color,slices]:colors){
     ++ticket;
     for(auto [d,a]:slices)for(int x=a;x<M;x+=d){
       int i=index[x];
       if(i>=0&&stamp[i]!=ticket){--choices[i];stamp[i]=ticket;}
     }
   }
   for(size_t i=0;i<H.size();i++)chunk[i]*=choices[i];
   // 4999^5 < 2^64. Store no more than five factors per word.
   if(++k==5){
     for(size_t i=0;i<H.size();i++)product[i]*=chunk[i];
     std::fill(chunk.begin(),chunk.end(),1); k=0;
   }
 }
 mpz_class N=0;
 for(size_t i=0;i<H.size();i++)N+=product[i]*chunk[i];
 std::cout<<"rows="<<seen.size()<<" pmax="<<1+*seen.rbegin()<<" base_holes="<<H.size()
          <<" layers="<<layers.size()<<" ppm_floor="<<N*1000000/L<<"\nN="<<N<<"\nL="<<L<<"\n";
}
