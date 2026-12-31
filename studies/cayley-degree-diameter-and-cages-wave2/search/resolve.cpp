// Finish the candidates passing the split-ball sample. Each fibre is a bit string.
// A right multiplication rotates one fibre and moves it to another fibre.
#include <bits/stdc++.h>
using namespace std;
using I=int64_t;
using W=uint64_t;
I a,b,c,r,t;
struct Step{int source;I shift;};
struct Words{
 vector<W> v;
 I k;
 Words(I m):v(size_t(m+2)*b*c),k(m+2){}
 W* operator[](int x){return v.data()+k*x+1;}
};
int main(int argc,char**argv){
 string tag;
 int d,D,flag,number=0;
 while(cin>>tag>>d>>D>>flag>>a>>b>>c>>r>>t){
  vector<I>s(d);
  for(I&x:s)cin>>x;
  ++number;
  I n=a*b*c;
  if(argc>1&&n>atoll(argv[1]))continue;
  I m=(a+63)/64;
  vector<vector<Step>> incoming(b*c);
  I u=1,v=1;
  for(int i=0;i<b;i++){
   for(int j=0;j<c;j++){
    for(I x:s){
     I k=(i+x%b)%b,l=(j+v*(x/b%c))%c;
     incoming[l*b+k].push_back({int(j*b+i),(u*(x/b/c))%a});
    }
   }
   u=u*r%a;v=v*t%c;
  }
  Words A(m),B(m);A[0][0]=1;
  W mask=~W(0)>>((64-a%64)%64);
  for(int z=0;z<D;z++){
   for(int i=0;i<b*c;i++){
    W *out=B[i],*prev=A[i];
    copy_n(prev,m,out);
    for(auto op:incoming[i]){
     W* p=A[op.source];
     I cut=op.shift/64;
     // Output coordinate j draws input j-shift mod a.
     auto add=[&](I lo,I hi,I delta){
      I h=delta>>6;
      unsigned e=delta&63;
      if(!e)for(I j=lo;j<hi;j++)out[j]|=p[j+h];
      else for(I j=lo;j<hi;j++)out[j]|=(p[j+h]>>e)|(p[j+h+1]<<(64-e));
     };
     add(0,cut,a-op.shift);
     add(cut+1,m,-op.shift);
     I m0=a-(op.shift%64);
     W val=0;
     for(int j=0;j<64;j++){
      if(m0>=a)m0-=a;
      val|=((p[m0>>6]>>(m0&63))&1)<<j;
      m0++;
     }
     out[cut]|=val;
    }
    out[m-1]&=mask;
   }
   swap(A.v,B.v);
  }
  I count=0;for(W x:A.v)count+=__builtin_popcountll(x);
  cout<<number<<','<<tag<<','<<d<<','<<D<<','<<n<<','<<n-count<<endl;
 }
}
