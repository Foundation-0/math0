#include <bits/stdc++.h>
using namespace std;
using I=int64_t; using W=__int128_t;
const I S=10000000000000LL;
I ceildiv(W a,I b){return (a+b-1)/b;}
const int N=10000;
vector<int> primes;
vector<bool> small;
bool possible(I n){
 if(n<(I)small.size())return small[n];
 for(int p:primes) {
  if(p>500)break;
  if(n%p==0)return false;
 }
 return true;
}
struct Node{
 I L=1,D=1,F=0,T2=1;
 // D is the denominator for both losses and probability weights. Only even divisors.
 vector<I> ds={1},ws={1}; vector<int> steps;
 Node(){}
 Node(const Node& x,int p,I r,int t,const vector<I>& n){
   I den=r/p*(p-t);
   L=x.L*r;D=x.D*den; F=x.F*den;
   int z=x.ds.size();
   for(int j=0;j<z;j++)F+=x.ws[j]*max(I(0),n[j]-r/p*t);
   if(p==2) { // q=2, with the first digit mandatory
    ds.clear();ws.clear();
   } else {
    ds=x.ds;ws=x.ws;
    for(I& w:ws)w*=den-r/p;
   }
   I b=(p==2?0:den-r/p);
   int k=(p!=2);
   for(I h=p;h<=r;h*=p){
    ++k;
    I wt=h==r?1:(r/h/p)*(p-1);
    b+=wt*k*k;
    for(int j=0;j<z;j++)ds.push_back(x.ds[j]*h),ws.push_back(x.ws[j]*wt);
   }
   T2=x.T2*b;
   steps=x.steps;steps.push_back(ds.size());
 }
};
I nodes=0,exam=0,miss=0,best=0,worst=0;
I lim;
bool enough(const Node& x,int ix){
 I rem=lim/x.L;
 I loss=ceildiv(W(x.F)*S,x.D);
 W e=ceildiv(W(x.T2)*1000000,x.D);
 while(rem>=primes.at(ix)){
   I p=primes[ix++];rem/=p;
   I h=(p-1)*(p-1);
   loss+=ceildiv(e*(S/1000000)*25,24*h);
   if(loss>=S)return false;
   e=ceildiv(e*(h+6*p-2),h);
 }
 return true;
}
void visit(const Node& x,int ix){
 nodes++;
 if(x.F>=x.D){
   if(++miss<=20)cerr<<"unresolved "<<x.L<<" "<<x.F<<"/"<<x.D<<"\n";
   return;
 }
 if(W(x.F)*S>W(best)*x.D){
  best=W(x.F)*S/x.D;worst=x.L;
 }
 I rem=lim/x.L;
 int z=x.ds.size();
 for(int i=ix;primes.at(i)<=rem;++i){
  if(ix==0&&i>0)return;
  int p=primes[i],t=p<5?0:p/2;
  if(p>=5&&enough(x,i))return;
  if(p>N){cerr<<"limit hit\n";exit(2);}
  vector<I> n(z);
  for(I r=p;r<=rem;r*=p){
   exam+=z;
   for(int j=0;j<z;j++){
    I m=x.ds[j]*r;
    n[j]=n[j]*p+(m>=4&&possible(m+1));
   }
   vector<I> a=n;
   int s=1;
   for(int w:x.steps){
    for(int off=0;off<z;off+=w)
      for(int j=off+s;j<off+w;++j)a[j]+=a[j-s];
    s=w;
   }
   Node y(x,p,r,t,a);
   visit(y,i+1);
  }
 }
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 lim=stoll(argv[1]);
 if(lim<2||lim>100000000000000LL)return 2;
 small.assign(100000001,true);
 for(I p=2;p*p<(I)small.size();++p)if(small[p])for(I j=p*p;j<(I)small.size();j+=p)small[j]=false;
 for(int i=2;i<=N+300;++i)if(small[i])primes.push_back(i);
 visit(Node(),0);
 cout<<"limit "<<lim<<" nodes "<<nodes<<" examined "<<exam<<" worst "<<worst<<" score_floor "<<best<<" unresolved "<<miss<<"\n";
 return miss!=0;
}
