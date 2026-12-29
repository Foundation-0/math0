// Exhaust a ball, or certify a missing product using two half balls.
#include <bits/stdc++.h>
using namespace std;
using I=int64_t;
mt19937_64 rng(273933);
I a,b,c,n,ra[65],rc[65];
int d,D;
I enc(I x,I y,I z){return (x*c+y)*b+z;}
I mul(I v,I w){
 I i=v%b,j=w%b;
 return enc((v/b/c+ra[i]*(w/b/c))%a,(v/b%c+rc[i]*(w/b%c))%c,(i+j)%b);
}
I inverse(I v){I i=(b-v%b)%b;return enc((a-v/b/c)*ra[i]%a,(c-v/b%c)*rc[i]%c,i);}
vector<I> ball(const vector<I>&s,int steps){
 vector<I> layer={0};
 for(int r=0;r<steps;r++){
  vector<I> next;next.reserve(layer.size()*d+1);next.push_back(0);
  for(auto x:layer)for(auto y:s)next.push_back(mul(x,y));
  sort(next.begin(),next.end());next.erase(unique(next.begin(),next.end()),next.end());
  swap(layer,next);
 }
 return layer;
}
bool prime(I v){
 if(v%2==0)return v==2;
 for(I i=3;i*i<=v;i+=2)if(v%i==0)return false;
 return v>1;
}
I power(I x,I y,I m){
 I r=1;while(y){if(y&1)r=r*x%m;y/=2;x=x*x%m;}return r;
}
bool configure(I lo,I hi,int k){
 b=2+rng()%min<I>(31,max<I>(1,lo/4));c=k%2?1:2+rng()%6;
 if(lo>1000000000&&b<8)b+=8;
 if(k%3||lo>100000){
  a=(lo/(b*c)/b)*b+1;
  while(a*b*c<=lo||!prime(a)){a+=b;if(a*b*c>hi)return false;}
 }else{
  b=2*(1+rng()%min<I>(16,max<I>(1,lo/6)));
  a=lo/(b*c)+1+rng()%4;
 }
 n=a*b*c;if(a<3||n>hi||n<=lo)return false;
 I r=a-1;
 if(prime(a)&&(a-1)%b==0){
  r=1;while(r==1)r=power(2+rng()%(a-2),(a-1)/b,a);
 }
 I t=(b%2||c==1)?1:c-1;
 ra[0]=1;rc[0]=1;
 for(int i=1;i<=b;i++){ra[i]=ra[i-1]*r%a;rc[i]=rc[i-1]*t%c;}
 return ra[b]==1&&rc[b]==1%c;
}
bool sample(vector<I>&s,bool und){
 for(int j=0;j<150&&int(s.size())<d;j++){
  I x=1+rng()%(n-1);
  if(und&&int(s.size())==d-1)x=enc(0,0,b/2);
  if(!x||find(s.begin(),s.end(),x)!=s.end())continue;
  I y=inverse(x);if(und&&x!=y&&int(s.size())==d-1)continue;
  s.push_back(x);if(und&&x!=y)s.push_back(y);
 }
 return int(s.size())==d;
}
I test(const vector<I>&s){
 if(n<=60000){
  vector<unsigned char> used(n);used[0]=1;
  vector<I> q{0};size_t l=0;
  for(int j=1;j<=D;j++){
   auto t=q.size();
   for(;l<t;l++)for(auto y:s){
    auto z=mul(q[l],y);if(!used[z]){q.push_back(z);used[z]=1;}
   }
  }
  return n-q.size();
 }
 auto x=ball(s,D/2),y=D%2?ball(s,D-D/2):x;
 if(I(x.size())*I(y.size())<n)return -1;
 unordered_set<I> left(x.begin(),x.end());
 for(auto &v:y)v=inverse(v);
 for(int t=0;t<256;t++){
  I w=rng()%n;bool found=false;
  for(auto u:y)if(left.count(mul(w,u))){found=true;break;}
  if(!found)return -1;
 }
 return -2;
}
int main(){
 cout<<"class,d,D,floor,moore,groups,full_balls,partial_rejections,unresolved,min_miss_full\n";
 string title; I floor;
 while(cin>>title>>d>>D>>floor){
  bool und=title[0]=='U';I moore=1,r=d;
  for(int i=0;i<D;i++){moore+=r;r*=d-und;}
  int ng=0,full=0,partial=0,unclear=0;I best=INT64_MAX;
  I hi=min<I>(moore-(!und),floor+max<I>(30,floor/4));
  int limit=floor<16000?45:floor<5000000?12:5;
  if(floor<hi)for(int k=0;k<3000&&ng<limit;k++){
   if(!configure(floor,hi,k))continue;
   bool tried=false;
   for(int i=0;i<(floor<16000?60:2);i++){
    vector<I>s;if(!sample(s,und))continue;
    tried=true;I v=test(s);
    if(v==-1)partial++;
    else if(v==-2)unclear++;
    else {full++;best=min(best,v);}
    if(v==0||v==-2){
     cerr<<title<<" "<<d<<" "<<D<<" "<<v<<" "<<a<<" "<<b<<" "<<c<<" "<<ra[1]<<" "<<rc[1];
     for(I x:s)cerr<<" "<<x;
     cerr<<endl;
    }
   }
   ng+=tried;
  }
  cout<<title<<','<<d<<','<<D<<','<<floor<<','<<moore<<','<<ng<<','<<full<<','<<partial<<','<<unclear<<','<<(best==INT64_MAX?-1:best)<<endl;
 }
}
