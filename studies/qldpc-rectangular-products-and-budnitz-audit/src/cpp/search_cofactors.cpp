/*
  Cyclic monomial lifts. Each m-minor is computed once by Laplace
  recursion. The expansion uses (row r, column r+s), so each determinant
  term of exponent S gives qubit residue -S.
*/
#include "search_twists.hpp"
using Bits=vector<uint64_t>;
static void toggle(Bits& x,int bit){x.at(bit/64)^=uint64_t(1)<<(bit%64);}
struct Basis {
  vector<Bits> b;
  int rank=0;
  explicit Basis(int n): b(n){}
  bool outside(Bits x,bool add=false){
    for(int i=int(x.size())-1;i>=0;i--) while(x[i]){
      int q=64*i+63-__builtin_clzll(x[i]);
      if(b.at(q).empty()){
        if(add){b[q]=move(x);++rank;}
        return true;
      }
      for(int k=0;k<=i;k++)x[k]^=b[q][k];
    }
    return false;
  }
};
static void array_json(vector<int> a){
  sort(a.begin(),a.end());
  cout<<"[";
  for(size_t i=0;i<a.size();++i)cout<<(i?",":"")<<a[i];
  cout<<"]";
}
template<int S>
void scan(const Lift &M) {
  const int p=M.p,m=M.A.size(),c=M.pi.size(),n=c*p;
  if(p<1||p>S) throw invalid_argument("period");
  auto X=M.rows(false), Z=M.rows(true);
  Basis stab(n);
  vector<vector<int>> syn(n);
  for(int q=0;q<n;q++)if(M.D(M.D(q))!=q)throw runtime_error("duality");
  for(int i=0;i<int(X.size());++i)for(int q:X[i])syn.at(q).push_back(i);
  vector<int> check(X.size());
  auto cycle=[&](const vector<int>& z){
    for(int q:z)for(int r:syn.at(q))check[r]^=1;
    if(find(check.begin(),check.end(),1)!=check.end()) throw runtime_error("syndrome");
  };
  for(auto &r:Z){
    cycle(r);
    Bits b((n+63)/64);
    for(int q:r)toggle(b,q);
    stab.outside(move(b),true);
  }
  vector<bitset<S>> delta(1<<c);
  vector<int> perm(1<<c);
  bitset<S> low;
  for(int x=0;x<p;++x)low.set(x);
  delta[0].set(0); perm[0]=1;
  for(int mask=1;mask<(1<<c);mask++){
    int count=__builtin_popcount(unsigned(mask));
    if(count>m)continue;
    for(auto [j,s]:M.A[count-1]) if(mask>>j & 1){
      int rest=mask^(1<<j), k=M.mod(-s);
      perm[mask]+=perm[rest];
      auto a=delta[rest];
      delta[mask]^=((a<<k)&low)^(a>>(p-k));
    }
  }
  int total=0,logical=0,zero=0,best=n+1,sv=numeric_limits<int>::max();
  vector<int> J,U;
  for(int mask=1;mask<(1<<c);mask++)if(__builtin_popcount(unsigned(mask))==m+1) {
    ++total;
    vector<int> js,z;
    int cost=0;
    for(int j=0;j<c;j++)if(mask>>j & 1){
      js.push_back(j);
      int rest=mask^(1<<j);
      cost+=perm[rest];
      auto &a=delta[rest];
      for(size_t k=a._Find_first();k<size_t(p);k=a._Find_next(k))z.push_back(j*p+int(k));
    }
    if(cost)sv=min(sv,cost);
    if(z.empty()){++zero;continue;}
    cycle(z);
    Bits b((n+63)/64);
    for(int q:z)toggle(b,q);
    if(!stab.outside(move(b)))continue;
    ++logical;
    if(int(z.size())<best){best=int(z.size());J=js;U=z;}
  }
  if(U.empty())throw runtime_error("all full cofactors trivial");
  cout<<"{\"n\":"<<n<<",\"k\":"<<n-2*stab.rank<<",\"p\":"<<p<<",\"m\":"<<m
      <<",\"columns\":"<<c<<",\"subsets\":"<<total<<",\"zero\":"<<zero<<",\"logical\":"<<logical
      <<",\"min_positive_permanent_sum\":"<<sv<<",\"min_logical_cofactor_weight\":"<<best<<",\"J\":";
  array_json(J);cout<<",\"Z\":";array_json(U);
  for(int &q:U) q=M.D(q);
  cout<<",\"X\":";array_json(U);cout<<"}\n";
}
int main(int argc,char**argv){
  if(argc==1){
    for(auto &M:vector<Lift>{
      six(55,44,1,8,30),six(84,47,1,69,56),six(85,74,1,61,39),
      six(86,38,1,74,64),six(87,17,1,24,58),six(88,64,1,38,78),
      eight(189,60,131,54,72,68,179),eight(193,112,22,140,55,142,168),
      eight(194,80,152,100,82,31,161),eight(196,178,171,52,128,116,157),
      eight(197,6,99,87,176,49,48),eight(198,21,166,22,126,38,23),
      eight(200,23,131,83,199,126,161)}) scan<256>(M);
    return 0;
  }
  vector<int> a;
  for(int i=1;i<argc;i++)a.push_back(stoi(argv[i]));
  if(argc==6)scan<1024>(six(a[0],a[1],a[2],a[3],a[4]));
  else if(argc==8)scan<1024>(eight(a[0],a[1],a[2],a[3],a[4],a[5],a[6]));
  else if(argc==12 && a[0]==8)scan<512>(double_cover(8,a[1],a[2],vector<int>(a.begin()+3,a.end())));
  else return 1;
}

