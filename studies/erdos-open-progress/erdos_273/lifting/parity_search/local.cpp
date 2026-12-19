#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
bool prime(int n) { for(int i = 2; i <= n/i; i++) if(n%i==0) return false; return n >= 2; }
int main(int argc,char** argv){
 if(argc!=4) return 2;
 int N=stoi(argv[1]), trials=stoi(argv[2]);
 mt19937 rng(stoi(argv[3]));
 vector<int> Q;
 for(int q=3;q<=N;q++) if(N%q==0 && prime(2*q+1)) Q.push_back(q);
 int n=Q.size();
 vector<int> A(n,-1),bestA(n,-1), perm(n),score(N),U(N),V(N);
 iota(perm.begin(),perm.end(),0); iota(U.begin(),U.end(),0); iota(V.begin(),V.end(),0);
 vector<int> count(N);
 int L=N;
 auto del=[&](int i){
   int q=Q[i],a=A[i];
   if(a==-1) return;
   for(int j=a;j<N;j+=q) if(--count[j]==0) {U[L]=j;V[j]=L++;}
   A[i]=-1;
 };
 auto add=[&](int i,int a){
   if(a==-1) return;
   int q=Q[i]; A[i]=a;
   for(int j=a;j<N;j+=q) if(count[j]++==0){U[V[j]]=U[--L];V[U[L]]=V[j];}
 };
 auto place=[&](int i,bool force) {
  int q=Q[i],a=A[i],before=L;
  del(i);
  int peak=0,npeak=0,win=0;
  if(q>100*L && L>0) {
   for(int u=0;u<L;u++) {int b=U[u]%q; int s=++score[b]; if(s>peak) {peak=s;win=b;npeak=1;} else if(s==peak && rng()%++npeak==0) win=b;}
   for(int u=0;u<L;u++) score[U[u]%q]=0;
  } else{
   for(int u=0;u<L;u++) {int b=U[u]%q; int s=++score[b]; if(s>peak) {peak=s;win=b;npeak=1;} else if(s==peak && rng()%++npeak==0) win=b;}
   fill_n(score.begin(),q,0);
  }
  add(i,peak==L-before&&!force&&a!=-1?a:win);
 };
 int best=N;
 for(int t=0;t<trials;t++){
  if(t%50==0){
   for(int i=0;i<n;i++)del(i);
   iota(perm.begin(),perm.end(),0);
   for(int i=0;i<n;i++) if(rng()%4==1 && i+1<n)swap(perm[i],perm[i+1]);
   for(int i:perm) place(i,true);
  }else{
   shuffle(perm.begin(),perm.end(),rng);
   int nd=1+rng()%(n/3+1);
   for(int i=0;i<nd;i++)del(perm[i]);
   for(int i=0;i<nd;i++)place(perm[i],true);
  }
  int prev=N;
  while(prev>L) {
   prev=L;
   shuffle(perm.begin(),perm.end(),rng);
   for(int i:perm)place(i,rng()%10==0);
  }
  if(L<best) {
   best=L;bestA=A;
   cerr<<t<<" "<<N<<" "<<best<<" "<<int64_t(1000000)*best/N<<endl;
   if(best==0) break;
  }else if(L>best && t%50>1 && rng()%4){
   for(int i=0;i<n;i++)if(A[i]!=bestA[i]){del(i);add(i,bestA[i]);}
  }
 }
 for(int i=0;i<n;i++)cout<<Q[i]<<" "<<bestA[i]<<"\n";
}
