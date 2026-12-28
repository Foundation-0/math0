#include "search_twists.hpp"
#include <numeric>
#include <random>
#include <tuple>

// A check-to-check step passes through one qubit. Label parallel paths
// with their net translation. A collision after one step is a 4-cycle.
// The next two counts penalise collisions after short walks.
using Cost=array<int,3>;
Cost evaluate(const Lift &L){
  const int p=L.p, m=L.A.size(), c=L.pi.size();
  vector<vector<pair<int,int>>> adj(m),cols(c);
  for(int i=0;i<m;i++)for(auto [j,s]:L.A[i])cols[j].push_back({i,s});
  vector<int> used(m*p),cnt(m*p),touched;
  for(int i=0;i<m;i++)for(auto [j,s]:L.A[i])for(auto [l,t]:cols[j])if(l!=i){
    int d=L.mod(s-t);
    if(used[l*p+d]==i+1)return {1,0,0};
    used[l*p+d]=i+1;
    adj[i].push_back({l,d});
  }
  Cost ans{};
  for(int i=0;i<m;i++){
    for(auto [r,d]:adj[i])for(auto [l,e]:adj[r]){
      int f=d+e;if(f>=p)f-=p;
      int end=l*p+f;
      if(cnt[end]==0)touched.push_back(end);
      ans[2]+=cnt[end]++;
    }
    for(auto [r,d]:adj[i])ans[1]+=cnt[r*p+d];
    for(int end:touched)cnt[end]=0;
    touched.clear();
  }
  return ans;
}
void batch(mt19937& rng,int w,int cyclic,int dihedral,int which,int rounds) {
  // When dihedral > 1, use C_cyclic x (C_dihedral semidirect C2).
  if(gcd(cyclic,dihedral)!=1)throw invalid_argument("coprime factors required");
  int p=cyclic*dihedral,kept=0;
  Cost best{1,0,0};
  vector<int> shifts;
  for(int i=0;i<rounds;i++){
    vector<int>a(w);
    for(int j=0;j<w-2;j++)a[j]=int(rng()%cyclic)*dihedral;
    for(int j=w-2;j<w;j++)a[j]=dihedral==1?int(rng()%p):int(rng()%dihedral)*cyclic;
    if(a[w-1]==0||a[w-2]==0)continue;
    auto lift=double_cover(w,p,which,a);
    auto score=evaluate(lift);
    if(score[0])continue;
    ++kept;
    if(score<best){best=score;shifts=a;check_pairs(lift);}
  }
  cout<<"{\"w\":"<<w<<",\"p\":"<<p<<",\"dihedral_factor\":"<<dihedral
      <<",\"twist\":"<<which<<",\"draws\":"<<rounds<<",\"kept\":"<<kept;
  if(kept){
    cout<<",\"short_walk_counts\":["<<best[1]<<","<<best[2]<<"],\"shifts\":[";
    for(int i=0;i<w;i++)cout<<(i?",":"")<<shifts[i];
    cout<<"]";
  }
  cout<<"}\n";
}
// For twist 0 the row shifts between columns 0 and 6 on the first
// sheet differ from the row-0 difference by -rm and -m.
// In Z/(13m), two translates of <m> then give a cycle of weight 26.
void plant(mt19937 &rng,int m,int ratio,int rounds){
  const int p=13*m;
  Cost best{1,0,0};
  vector<int> shifts;
  int kept=0;
  for(int it=0;it<rounds;it++){
    vector<int> a(8);
    for(int& x:a)x=int(rng()%p);
    a[3]=(a[2]+m)%p;
    a[1]=(a[5]-a[6]+2*a[7]+m*(ratio-1)+2*p)%p;
    auto lift=double_cover(8,p,0,a);
    auto score=evaluate(lift);
    if(score[0])continue;
    ++kept;
    if(score<best){best=score;shifts=a;check_pairs(lift);}
  }
  cout<<"{\"w\":8,\"p\":"<<p<<",\"dihedral_factor\":1,\"twist\":0,\"draws\":"<<rounds
      <<",\"planted_ratio\":"<<ratio<<",\"kept\":"<<kept;
  if(kept){
    cout<<",\"short_walk_counts\":["<<best[1]<<","<<best[2]<<"],\"shifts\":[";
    for(int i=0;i<8;i++)cout<<(i?",":"")<<shifts[i];
    cout<<"]";
  }
  cout<<"}\n";
}
#ifndef SIX_ORBITS
int main(){
  mt19937 rng(285719U);
  for(int t=0;t<3;t++){
    for(int p:{43,83,157})batch(rng,6,p,1,t,10000);
    batch(rng,6,13,3,t,10000);
    batch(rng,6,31,5,t,10000);
  }
  for(int t=0;t<2;t++){
    for(int p:{97,193,401})batch(rng,8,p,1,t,10000);
    batch(rng,8,19,5,t,10000);
    batch(rng,8,79,5,t,10000);
  }
  mt19937 planted(914247U);
  for(int m:{7,13,17,23,29,31})for(int r:{4,5,6,7,8})plant(planted,m,r,10000);
}
#endif
