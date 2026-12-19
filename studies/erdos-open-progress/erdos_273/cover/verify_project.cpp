// Independent reconstruction of the 4680 bins. Group rows by the old
// modulus divisor and residue. Each base hole looks up its own list.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
#include <omp.h>
using namespace std;
constexpr int B=9979200, D=4680;
struct Event {int col,tag;};
using Bins=array<mpz_class,D>;
int main(){
 if(sizeof(unsigned long)<8)throw runtime_error("platform");
 ifstream src("../construction/best.txt");
 vector<pair<int,int>> base;
 vector<int> primes;
 map<int,int> loc;
 map<int,vector<vector<Event>>> crossing;
 int m,a;
 while(src>>m>>a){
  int d=gcd(B,m),p=m/d;
  if(p==1){base.emplace_back(d,a);continue;}
  if(!loc.count(p)){loc[p]=primes.size();primes.push_back(p);}
  if(!crossing.count(d))crossing[d].resize(d);
  crossing[d][a%d].push_back({loc[p],a%p});
 }
 if(!src.eof()||!loc.count(13)||primes.size()!=664||base.size()!=139)
  throw runtime_error("bad input");
 // Primality, individual rows and moduli checked separately by audit.cpp.
 int j13=loc.at(13);
 vector<int> holes;
 for(int x=0;x<B;x++){
  bool hit=false;
  for(auto [d,b]:base)if(x%d==b){hit=true;break;}
  if(!hit)holes.push_back(x);
 }
 const int h=holes.size();
 if(h!=911581)throw runtime_error("bad base");
 Bins bins;
 #pragma omp parallel num_threads(4)
 {
  Bins local;
  vector<int> choices;
  vector<array<int,5000>> used(primes.size());
  mpz_class value;
  #pragma omp for schedule(dynamic,512)
  for(int i=0;i<h;++i){
   int x=holes[i];
   choices=primes;
   for(const auto& [d,classes]:crossing){
    for(auto [col,b]:classes[x%d]){
     int &mark=used[col][b];
     if(mark!=i+1){mark=i+1;--choices[col];}
    }
   }
   choices[j13]=1;
   value=1;
   unsigned long word=1;
   for(int k=0;k<int(primes.size());k++){
    word*=choices[k];
    if(k%5==4){value*=word;word=1;}
   }
   value*=word;
   int r=x%D;
   for(int k=0;k<13;k++,r=(r+360)%D)
    if(used[j13][r%13]!=i+1)local[r]+=value;
  }
  #pragma omp critical
  {
   for(int y=0;y<D;y++)bins[y]+=local[y];
  }
 }
 mpz_class actual,period=B;
 for(int p:primes)period*=p;
 ifstream target("project.dat");
 if(!(target>>actual)||actual!=period)throw runtime_error("period");
 int nonzero=0;
 for(int y=0;y<D;y++){
  if(!(target>>actual)||actual!=bins[y])throw runtime_error("different projection");
  nonzero+=(actual!=0);
 }
 cout<<"PASS base "<<h<<" bins "<<D<<" nonempty "<<nonzero<<"\n";
}
