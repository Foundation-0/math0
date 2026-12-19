#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <utility>
#include <vector>

using namespace std;
bool prime(int64_t n){
 if (n<2) return false;
 for(int64_t i=2;i*i<=n;++i) if(n%i==0) return false;
 return true;
}
int main(int argc,char**argv){
 if (argc != 6) { cerr<<"usage: ./base M seed nruns nsteps out.txt\n"; return 1; }
 int M=atoi(argv[1]), seed=atoi(argv[2]), nruns=atoi(argv[3]), nsteps=atoi(argv[4]);
 mt19937 gen(seed);
 vector<int>D;
 for(int d=4;d<=M;d+=2)if(M%d==0&&prime(d+1))D.push_back(d);
 int n=D.size(),best=M;
 vector<int> A(n,-1),B;
 vector<unsigned char>T(M);
 vector<int> H(M),order(n);
 auto adjust=[&](int j,int diff){int d=D[j]; if(A[j]<0)return; for(int x=A[j]; x<M; x+=d) T[x]+=diff;};
 auto improve=[&](int j) {
   int d=D[j];adjust(j,-1);
   fill_n(H.begin(),d,0);
   for(int y=0;y<M;y+=d)for(int x=0;x<d;++x)H[x]+=(T[x+y]==0);
   int r=-1,k=-1,t=0;
   for(int x=0;x<d;++x)if(H[x]>=k){
      if(H[x]>k) {r=x;k=H[x];t=1;}
      else if(gen()%(++t)==0)r=x;
   }
   A[j]=r;adjust(j,1);
 };
 for(int run=0;run<nruns;++run){
   fill(A.begin(),A.end(),-1);fill(T.begin(),T.end(),0);
   iota(order.begin(),order.end(),0);
   for(int j:order)improve(j);
   for(int step=0;step<=nsteps;++step){
     int holes=count(T.begin(),T.end(),0);
     if(holes<best){
       B=A;best=holes;
       cerr<<run<<" "<<step<<" holes="<<best<<"/"<<M<<" ppm="<<(1000000LL*best/M)<<"\n";
       ofstream out(argv[5]);
       for(int j=0;j<n;++j)out<<D[j]<<" "<<B[j]<<"\n";
     }
     if(step==nsteps)break;
     shuffle(order.begin(),order.end(),gen);
     if(step%5==4){
       int z=1+gen()%((n+2)/3);
       for(int k=0;k<z;++k){int j=order[k];adjust(j,-1);A[j]=-1;}
     }
     for(int j:order)improve(j);
   }
 }
}
