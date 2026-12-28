#define LARGE_SOLVER
#define CUSTOM_SOLVER
#include "distance.cpp"
#include "search_twists.hpp"
int main(int argc,char**argv) {
  if(argc<6)return 2;
  int d=stoi(argv[1]); w=stoi(argv[2]);p=stoi(argv[3]);int t=stoi(argv[4]);
  if((w!=6&&w!=8)||d<3||d>30||argc!=w+5||p<2||p>(w==6?200:450))return 2;
  vector<int> a;
  for(int i=5;i<argc;i++)a.push_back(mod(stoi(argv[i])));
  auto L=double_cover(w,p,t,a);
  check_pairs(L);
  X=L.rows(false);Z=L.rows(true);
  n=L.pi.size()*p; m=X.size();
  assert(n<=N&&m<=M);
  int k=check();
  auto ptr=make_unique<Solver>();
  bool found=ptr->run(d);
  cout<<"{\"w\":"<<w<<",\"p\":"<<p<<",\"twist\":"<<t<<",\"shifts\":[";
  for(int i=0;i<w;i++)cout<<(i?",":"")<<a[i];
  cout<<"],\"n\":"<<n<<",\"k\":"<<k<<",\"limit\":"<<d<<",\"nodes\":"<<ptr->nodes
      <<",\"leaves\":"<<ptr->leaves<<",\"found\":"<<(found?"true":"false");
  if(found){
    assert(basis.nonzero(ptr->answer));
    for(auto &row:X){int z=0;for(int q:row)z^=ptr->answer[q];assert(!z);}
    cout<<",\"weight\":"<<ptr->answer.count()<<",\"Z\":[";
    bool comma=false;
    for(int i=0;i<n;i++)if(ptr->answer[i]){cout<<(comma?",":"")<<i;comma=true;}
    cout<<"]";
  }
  cout<<"}"<<endl;
}
