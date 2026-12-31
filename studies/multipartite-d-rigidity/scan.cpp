// independent brute scan of window W_d: every multiset parts>=2, Maxwell, d+2<=N<h
#include <cstdio>
#include <cstdlib>
#include <algorithm>
typedef long long L; int d,h; int t[200]; L win=0,flex=0,pflex=0; unsigned long long hs=0;
static inline L D(L x){return x>0?x*(x+1)/2:0;}
void leaf(int k,int N,L c){ int m=N-d-1; if(c>D(m))return; win++;
  bool bad=false,P=false;
  for(int i=0;i<k&&!bad;i++){ L W=0; for(int j=0;j<k;j++){ if(j==i)continue; int z=t[i]+t[j]-m; if(z<=0){ if(j>i)break; continue;} L w=D(z)-t[j]; if(w>0)W+=w;} if(W>t[i])bad=true;}
  if(!bad&&k>=3) for(int a=0;a<k&&!bad;a++)for(int b=a+1;b<k&&!bad;b++){ if(t[a]+t[b]<=m)break; for(int e=b+1;e<k;e++){ if(t[b]+t[e]<=m)break; int T=t[a]+t[b]+t[e]; if(D(t[a]+t[b]-m)+D(t[a]+t[e]-m)+D(t[b]+t[e]-m)-D(T-2*m)>T){bad=true;break;}}}
  if(bad){ flex++; int s=t[0]+t[1]; int de=d-N+s; if(!(de>=2&&s<(de+2)*(de+1)/2)){ pflex++; unsigned long long x=0; for(int i=0;i<k;i++)x=x*1000003ULL+t[i]; hs+=x*x+x; }}}
void rec(int rem_max,int mx,int k,int N,L c){ if(N>=d+2&&k>=1)leaf(k,N,c);
  for(int n=std::min(mx,rem_max);n>=2;n--){t[k]=n;rec(rem_max-n,n,k+1,N+n,c+n*(n-1)/2);} }
int main(int a,char**v){d=atoi(v[1]);h=(d+2)*(d+1)/2; if(d==2)h=7; int r=atoi(v[2]),M=atoi(v[3]); 
  for(int n=2;n<h;n++) if(n%M==r){t[0]=n;rec(h-1-n,n,1,n,n*(n-1)/2);} printf("%d %lld %lld %lld %llu\n",d,win,flex,pflex,hs);}
