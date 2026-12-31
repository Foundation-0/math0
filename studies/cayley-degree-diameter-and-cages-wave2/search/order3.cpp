// Fix one letter and rotate the other three by conjugation.
#define main projective_main
#include "projective.cpp"
#undef main
int main(){
 q=31;d=4;D=8;group(false);best=n;
 int j=0;
 for(;j<int(P.size());j++){
  auto w=P[j];
  if(norm(w)!=key(G[0])&&norm(mul(w,mul(w,w)))==key(G[0]))break;
 }
 vector<int> fixed,T(n);
 for(int x=1;x<n;x++){
  T[x]=conj(j,x);if(T[x]==x)fixed.push_back(x);
 }
 for(int a:fixed)for(int b=1;b<n;b++){
  if(b<T[b]&&b<T[T[b]]&&!score({a,b,T[b],T[T[b]]}))return 0;
 }
 printf("done %d %lld %d\n",n,trials,best);
}
