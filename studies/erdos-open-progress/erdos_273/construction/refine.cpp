#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
struct Item{int d,a=-1;};
int main(int argc,char**argv){
 if (argc != 8) { cerr<<"usage: ./refine M seed nruns nsteps output seed_file cutoff\n"; return 1; }
 int M=atoi(argv[1]), seed=atoi(argv[2]), nruns=atoi(argv[3]), nsteps=atoi(argv[4]);
 mt19937 gen(seed);
 vector<Item> C;
 ifstream input(argv[6]);
 for(int d,r;input>>d>>r;)C.push_back({d,r});
 int cutoff=atoi(argv[7]);
 int n=C.size(),best=M;
 vector<int>order(n),H(M),W(M),pos(M),hist(M),touched(M);
 int h=M;
 auto adjust=[&](int j,int diff){
   auto& [d,a]=C[j];
   if(a<0)return;
   for(int x=a;x<M;x+=d){
    if(!W[x]){
      H[pos[x]]=H[--h];
      pos[H[h]]=pos[x];
    }
    W[x]+=diff;
    if(!W[x]){pos[x]=h;H[h++]=x;}
   }
 };
 auto improve=[&](int j){
   adjust(j,-1);
   auto& [d,a]=C[j];
   int bestc=-1,nties=0;
   int t=0;
   for(int i=0;i<h;++i){
     int r=H[i]%d;
     if(!hist[r]++)touched[t++]=r;
   }
   for(int i=0;i<t;++i){
     int r=touched[i],k=hist[r];hist[r]=0;
     if(k>bestc) {bestc=k;a=r;nties=1;}
     else if(k==bestc&&gen()%(++nties)==0){a=r;}
   }
   adjust(j,1);
 };
 auto save=[&](int run,int step) {
   if(h>=best)return;
   best=h;
   cerr<<run<<" "<<step<<" holes="<<best<<"/"<<M<<" ppm="<<(1000000LL*best/M)<<"\n";
   ofstream out(argv[5]);
   for(auto& [d,a]:C)out<<d<<" "<<a<<"\n";
 };
 vector<Item> elite=C;
 for(int run=0;run<nruns&&best;++run){
   fill(W.begin(),W.end(),0);h=M;iota(H.begin(),H.end(),0);iota(pos.begin(),pos.end(),0);
   iota(order.begin(),order.end(),0);
    C=elite;
    for(int j:order)adjust(j,1);
    for(int j:order)if(C[j].a<0)improve(j);
   for(int step=0;step<=nsteps&&best;++step){
     if(h<best){save(run,step);elite=C;}
     if(step==nsteps||!best)break;
     shuffle(order.begin(),order.end(),gen);
     if(step%3==0){
       int z=1+gen()%((n+2)/2);
       for(int k=0;k<z;++k){int j=order[k];if(C[j].d<cutoff)continue;adjust(j,-1);C[j].a=-1;}
     }
     for(int j:order)if(C[j].d>=cutoff)improve(j);
   }
 }
 cerr<<"done "<<n<<" effective classes\n";
}
