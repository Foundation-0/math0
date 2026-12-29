// Ternary support search with invertible shears and shared-factor flips.
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <random>
#include <cmath>
#include <cstdint>
using namespace std;
using Mask=uint64_t;
struct V{
  Mask p=0,n=0;
  int wt()const{return __builtin_popcountll(p|n);}
  V neg()const{return {n,p};}
  bool operator==(V v)const{return v.p==p && v.n==n;}
  int get(int i)const{return int((p>>i)&1)-int((n>>i)&1);}
  void set(int i,int x){Mask m=Mask(1)<<i;p=(p&~m)|(x==1?m:0);n=(n&~m)|(x==-1?m:0);}
  bool plus(V v,V &r)const{
    if((p&v.p)|(n&v.n))return false;
    r={(p|v.p)&~(n|v.n),(n|v.n)&~(p|v.p)};
    return (r.p|r.n)!=0;
  }
};
using T=vector<array<V,3>>;
int weight(const T &t){int w=0;for(auto &r:t)for(auto v:r)w+=v.wt();return w;}
struct Move {int i,j,h;};
vector<Move> pairs(const T &t){
  vector<Move> out;
  for(int h=0;h<3;h++)for(int i=0;i<int(t.size());i++)for(int j=0;j<i;j++)
    if(t[i][h]==t[j][h]||t[i][h]==t[j][h].neg())out.push_back({i,j,h});
  return out;
}
int d[3];
bool shear(T &t,int h,int i,int j,int s){
  for(auto &r:t)for(int u=0;u<2;u++){
    int m=(h+3-u)%3,w=d[(h+1+u)%3];
    V &v=r[m];
    for(int k=0;k<w;k++){
      auto pos=[&](int z){return ((m==2)==bool(u))?z*w+k:k*d[h]+z;};
      int dst=pos(u?j:i),src=pos(u?i:j);
      int x=v.get(dst)+(u?-s:s)*v.get(src);
      if(abs(x)>1)return false;
      v.set(dst,x);
    }
  }
  return true;
}
int main(int argc,char** argv){
  if(argc!=3)return 2;
  mt19937 gen(stoul(argv[1]));
  int loops=stoi(argv[2]),r;
  if(!(cin>>d[0]>>d[1]>>d[2]>>r)||r<1)return 2;
  for(int k:d)if(k<2||k>8)return 2;
  T init(r);
  for(auto &z:init)for(int m=0;m<3;m++)for(int k=0;k<d[m]*d[(m+1)%3];k++){
    int x;if(!(cin>>x)||abs(x)>1)return 2;z[m].set(k,x);
  }
  T best=init;int low=weight(best);
  vector<Move> ops;
  for(int h=0;h<3;h++)for(int i=0;i<d[h];i++)for(int j=0;j<d[h];j++)if(j!=i)ops.push_back({i,j,h});
  for(int it=0;it<loops;it++){
    T t=it%3==0?init:best;
    if(it%4==0){
      shuffle(ops.begin(),ops.end(),gen);
      for(auto [i,j,h]:ops)for(int s:{-1,1}){
        T a=t;
        if(shear(a,h,i,j,s)&&weight(a)<=weight(t))t=move(a);
      }
    }
    int score=weight(t);
    auto moves=pairs(t);
    if(score<low){low=score;best=t;}
    double t0=it%3==0?4.0:(it%3==1?1.6:0.5);
    for(int step=0;step<8000;step++){
      double temp=t0*(1.0-step/8000.);
      if(step%200==0){
        auto [i,j,h]=ops[gen()%ops.size()];
        T a=t;
        if(shear(a,h,i,j,(gen()&1)?1:-1)){
          int q=weight(a);
          if(q<=score||gen()<exp((score-q)/temp)*gen.max()){score=q;t=move(a);}
        }
      }
      if(moves.empty())break;
      Move edge=moves[gen()%moves.size()]; int i=edge.i,j=edge.j,h=edge.h;
      if(gen()&1)swap(i,j);
      int a=(h+1)%3,b=(h+2)%3;
      V x=t[i][a],y=t[j][b],p=t[j][a],q=t[i][b],z,u;
      if(t[i][h]==t[j][h])q=q.neg();
      if(gen()&1){p=p.neg();q=q.neg();}
      if(!x.plus(p,z)||!y.plus(q,u))continue;
      int inc=z.wt()+u.wt()-x.wt()-y.wt();
      if(inc>0 && gen()>=exp(-inc/temp)*gen.max())continue;
      score+=inc;t[i][a]=z;t[j][b]=u;
      moves.erase(remove_if(moves.begin(),moves.end(),[&](Move v){
        return (v.h==a&&(v.i==i||v.j==i))||(v.h==b&&(v.i==j||v.j==j));
      }),moves.end());
      for(int k=0;k<r;k++){
        if(k!=i&&(t[k][a]==z||t[k][a]==z.neg()))moves.push_back({i,k,a});
        if(k!=j&&(t[k][b]==u||t[k][b]==u.neg()))moves.push_back({j,k,b});
      }
      if(score<low){low=score;best=t;}
    }
  }
  cout<<low<<'\n';
  for(auto &z:best){for(int m=0;m<3;m++)for(int k=0;k<d[m]*d[(m+1)%3];k++)cout<<z[m].get(k)<<' ';cout<<'\n';}
}
