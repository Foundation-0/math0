// Recount the entire periodic numerator from the checked extension list.
// Run after verify_project.cpp and audit.cpp, which check the input conditions.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr unsigned D=4680;
using Z=unsigned long;
// Combine a stream of words with binary carries.
struct Multiply {
 array<mpz_class,32> acc;
 unsigned n=0;
 mpz_class v=1;
 void add(Z word){
  v=word;
  unsigned i=0;
  for(unsigned k=n++;k&1;k>>=1,++i)v*=acc[i];
  swap(v,acc[i]);
 }
 mpz_class result(){
  mpz_class a=1;
  int i=0;
  for(unsigned k=n;k;k>>=1,++i)if(k&1)a*=acc[i];
  return a;
 }
};
mpz_class product(const vector<unsigned>& s){
 Multiply mul;
 Z a=1;
 for(unsigned z:s){
  if(!z) return 0;
  if(a>~Z(0)/z){mul.add(a);a=z;}
  else a*=z;
 }
 mul.add(a);
 return mul.result();
}
int main(){
 ifstream bin("project.dat"),ext("big.rows"),expected("big.count");
 mpz_class L,N,even,odd,period;
 if(!(expected>>N>>period>>even>>odd)||N!=even+odd||!(bin>>L))throw runtime_error("count format");
 vector<mpz_class> X(D);
 for(auto& v:X)if(!(bin>>v))throw runtime_error("projection");
 vector<bool> composite(10000001);
 vector<unsigned> factors;
 vector<int> pos(10000001,-1);
 for(unsigned i=2;i<composite.size();i++)if(!composite[i]){
  for(unsigned t=2*i;t<composite.size();t+=i)composite[t]=true;
  if(i>4999){pos[i]=factors.size();factors.push_back(i);}
 }
 if(L*product(factors)!=period)throw runtime_error("period");
 vector<vector<unsigned>> masks(D+1);
 for(unsigned d=2;d<=D;d+=2)if(D%d==0)masks[d].assign(factors.size(),D);
 unsigned p,d,a;
 while(ext>>p>>d>>a)masks.at(d).at(pos.at(p))=a;
 if(!ext.eof())throw runtime_error("extra rows");
 vector<vector<unsigned>> ids(D);
 // For each class, touch only nonempty projected bins.
 for(unsigned j=2;j<=D;j++)if(!masks[j].empty()){
  for(unsigned i=0;i<factors.size();i++){
   for(unsigned y=masks[j][i];y<D;y+=j)if(X[y]!=0)ids[y].push_back(i);
  }
  vector<unsigned>().swap(masks[j]);
 }
 mpz_class E=0,O=0;
 #pragma omp parallel num_threads(5)
 {
  mpz_class e=0,o=0;
  #pragma omp for schedule(dynamic)
  for(unsigned y=0;y<D;y++)if(X[y]!=0){
   vector<unsigned> allowed=factors;
   for(unsigned idx:ids[y])--allowed[idx];
   (y%2?o:e)+=X[y]*product(allowed);
  }
  #pragma omp critical
  {E+=e;O+=o;}
 }
 if(E!=even||O!=odd)throw runtime_error("incorrect lifts");
 cout<<"PASS N, period, even, odd. Scaled by 10^24 and rounded down\n";
 mpz_class S("1000000000000000000000000");
 cout<<N*S/period<<" "<<even*S/period<<" "<<odd*S/period<<"\n";
}
