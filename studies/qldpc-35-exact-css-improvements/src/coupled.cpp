// Two polynomial rows, with the second half reflected into the first.
#include "css.hpp"
#include <sstream>
using V=vector<int>;
using Poly=vector<V>;
int best[9][321][15];
void read(const string& name){
 ifstream f(name);
 string s;getline(f,s);
 while(getline(f,s)){
  replace(s.begin(),s.end(),',',' ');
  int n,k,d,w;if(!(istringstream(s)>>n>>k>>d>>w))throw runtime_error("csv");
  for(int i=w;i<=8;i++)for(int j=n;j<=320;j++)for(int l=4;l<=min(14,d);l++)
    best[i][j][l]=max(best[i][j][l],k);
 }
}
// Pair the individual monomials in the off-diagonal product. Each pair
// imposes a difference on two unknown shifts in the lower row.
bool draw(mt19937& rng,int p,int w,Poly& A,Poly& B){
 const int t=w-6;
 V ord={0,1,2,3,4,5}; shuffle(ord.begin(),ord.end(),rng);
 A.assign(6,V{0}); B.assign(6,V{0});
 for(auto& v:A)v[0]=rng()%p;
 for(int i=0;i<t;i++)A[ord[i]].push_back((A[ord[i]][0]+1+rng()%(p-1))%p);
 shuffle(ord.begin(),ord.end(),rng);
 for(int i=0;i<t;i++)B[ord[i]].push_back(0);
 vector<pair<int,int>> terms;
 int j=0;
 for(int i=0;i<6;i++)for(size_t k=0;k<B[i].size();k++){
  for(int z:A[(i+3)%6])terms.emplace_back(j,z);
  j++;
 }
 if(terms.size()%2)return false;
 shuffle(terms.begin(),terms.end(),rng);
 int values[8];fill(values,values+w,-1);
 for(int i=0;i<w;i++)if(values[i]==-1){
    values[i]=rng()%p;
    bool change=true;
    while(change){
      change=false;
      for(int h=0;h<int(terms.size());h+=2){
        auto [a,x]=terms[h];auto [b,y]=terms[h+1];
        if(values[a]<0&&values[b]<0)continue;
        if(values[a]<0){values[a]=(values[b]+y-x+p)%p;change=true;}
        else if(values[b]<0){values[b]=(values[a]+x-y+p)%p;change=true;}
        else if((values[a]+x-values[b]-y)%p)return false;
      }
    }
 }
 j=0;
 for(auto& v:B){for(int& e:v)e=values[j++];if(v.size()==2&&v[0]==v[1])return false;}
 return true;
}
bool girth(const Poly& a,const Poly& b,int p){
 for(auto u:{&a,&b}){
  uint64_t bits=0;
  for(auto& v:*u)for(int x:v)for(int y:v)if(x!=y){
    uint64_t m=1ULL<<((p+x-y)%p);
    if(bits&m)return false;
    bits|=m;
  }
 }
 uint64_t bits=0;
 for(int j=0;j<6;j++)for(int x:a[j])for(int y:b[j]){
    uint64_t m=1ULL<<((p+x-y)%p);
    if(bits&m)return false;
    bits|=m;
 }
 return true;
}
int main(int argc,char** argv){
 if(argc<2 || argc>4)return 1;
 read("data/board.csv");read("data/earlier.csv");
 mt19937 rng(52891);
 bool wide=argc>2;
 vector<int> periods={20,19,18,17,16,15,14,13,12,11,10,9,8,23,22,24,25,26,27,28,29,30,31,32,21};
 if(argc>3)periods={20,23,19,18,17,16,14};
 else if(wide)periods={53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33};
 for(int w:{8,7,6})for(int p:periods){
  if((wide && w==6) || (argc>3 && w!=8))continue;
  int n=6*p,d=5;
  while(d<=14&&best[w][n][d]>=2*p)d++;
  int tried=0,ok=0,pass=0;
  Poly a,b;
  for(int trial=0;trial<stoi(argv[1]);trial++){
    if(!draw(rng,p,w,a,b))continue;
    tried++;
    if(!girth(a,b,p))continue;
    ok++;
    Code c(n,2*p);
    for(int i=0;i<2*p;i++){
       auto& row=i<p?a:b;
       for(int j=0;j<6;j++)for(int x:row[j]){
         c.h[0][i].push_back(p*j+(i+x)%p);
         c.h[1][i].push_back(p*((j+3)%6)+(p+i-x)%p);
       }
    }
    // Both sectors are isomorphic by reflection and swapping half-blocks.
    Sector s(c,1);
    int k=n-2*s.stab.rank,goal=d;
    while(goal>5&&best[w][n][goal-1]<k)goal--;
    if(wide)goal=max(goal,stoi(argv[2])-(w==7?2:0));
    if(goal>10||s.through(4,p)||s.through(goal-1,p))continue;
    c.check(w);
    cout<<"hit "<<n<<" "<<k<<" "<<goal<<" "<<w;
    for(auto r:{a,b})for(auto v:r){cout<<" |";for(int x:v)cout<<" "<<x;}
    cout<<endl;
    if(++pass==2)break;
  }
  cout<<"period "<<p<<" w "<<w<<" target "<<d<<" paired "<<tried<<" girth6 "<<ok<<" pass "<<pass<<endl;
 }
}
