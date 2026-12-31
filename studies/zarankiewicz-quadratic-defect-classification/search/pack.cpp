// C++20. Link against the SCIP 10 shared library. Only integer-checked successes are emitted.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
int card(int x){return popcount(unsigned(x));}
bool valid(int l,int q,const V &matrix){
 if(l<1||l>8||q<0||q>=6*l)return false;
 int n=30*l-3*q-2,total=0;
 if(int(matrix.size())!=n)return false;
 for(int x:matrix){
  if(x<0||x>=1024)return false;
  total+=card(x);
 }
 if(total!=4*n+2*q)return false;
 for(int t=1;t<1024;t++)if(card(t)==3){
  int c=0;
  for(int x:matrix)c+=((x&t)==t);
  if(c>l)return false;
 }
 return true;
}
#ifdef REPLAY
int main(){
 int l,q,count=0;
 while(cin>>l>>q){
  if(l<1||l>8||q<0||q>=6*l)return 1;
  V blocks(30*l-3*q-2);
  for(int &x:blocks)if(!(cin>>x))return 1;
  if(!valid(l,q,blocks))return 1;
  ++count;
 }
 if(!cin.eof()||count!=23)return 1;
 cout<<count<<" exact seeds verified"<<endl;
}
#else
using Handle=void*;
extern "C" {
int SCIPcreate(Handle*), SCIPincludeDefaultPlugins(Handle), SCIPcreateProbBasic(Handle,const char*);
int SCIPsetIntParam(Handle,const char*,int), SCIPsetRealParam(Handle,const char*,double);
int SCIPcreateVarBasic(Handle,Handle*,const char*,double,double,double,int);
int SCIPaddVar(Handle,Handle), SCIPreleaseVar(Handle,Handle*);
int SCIPcreateConsBasicLinear(Handle,Handle*,const char*,int,Handle*,double*,double,double);
int SCIPaddCons(Handle,Handle), SCIPreleaseCons(Handle,Handle*);
int SCIPsolve(Handle), SCIPfree(Handle*);
Handle SCIPgetBestSol(Handle);
double SCIPgetSolVal(Handle,Handle,Handle);
}
void check(int code){if(code!=1){cerr<<"SCIP error "<<code<<endl; exit(1);}}
V perm(string cycles){
 V p(10); iota(p.begin(),p.end(),0);
 for(size_t i=0;i<cycles.size();){
  auto end=cycles.find('.',i); if(end==string::npos)end=cycles.size();
  for(size_t j=i;j<end;j++)p[cycles[j]-'0']=cycles[j+1==end?i:j+1]-'0';
  i=end+1;
 }
 return p;
}
int act(int x,const V &p){
 int y=0; for(int i=0;i<10;i++)if(x>>i&1)y|=1<<p[i];return y;
}
vector<V> orbits(vector<string> gs){
 vector<V> g,res; for(auto s:gs)g.push_back(perm(s));
 set<int> used;
 for(int x=1;x<1024;x++)if(!used.count(x)){
  V o{x};used.insert(x);
  for(size_t i=0;i<o.size();i++)for(auto &p:g){
   int y=act(o[i],p); if(used.insert(y).second)o.push_back(y);
  }
  res.push_back(o);
 }
 return res;
}
V solve(int l,int q,const vector<V>& os,int u,int z,double seconds){
 int X=30*l-5*q-2-2*u+z,Y=2*q+u-2*z;
 if(min(X,Y)<0)return {};
 int target[]={0,0,0,u,X,Y,z};
 vector<V> blocks; V triples;
 for(auto &o:os){
  int k=card(o[0]); if(k==3)triples.push_back(o[0]);
  if(k<3||k>6||int(o.size())>target[k])continue;
  blocks.push_back(o);
 }
 for(int k=3;k<=6;k++){
  int d=0;for(auto &o:blocks)if(card(o[0])==k)d=gcd(d,int(o.size()));
  if(target[k]&&(!d||target[k]%d))return {};
 }
 Handle s=nullptr;check(SCIPcreate(&s));check(SCIPincludeDefaultPlugins(s));
 check(SCIPsetIntParam(s,"display/verblevel",0));check(SCIPsetIntParam(s,"parallel/maxnthreads",1));
 check(SCIPsetRealParam(s,"limits/time",seconds));check(SCIPcreateProbBasic(s,"packing"));
 vector<Handle> vars;
 for(size_t i=0;i<blocks.size();i++){
  Handle v;check(SCIPcreateVarBasic(s,&v,("x"+to_string(i)).c_str(),0,l,0,1));
  check(SCIPaddVar(s,v));vars.push_back(v);
 }
 for(int j=-6;j<int(triples.size());j++){
  if(j==-2||j==-1)continue;
  int rhs=j<0?target[-j]:l;
  vector<double> row;
  for(auto &o:blocks){
   int n=0; for(auto x:o)n+=j<0?card(x)==-j:((x&triples[j])==triples[j]);
   row.push_back(n);
  }
  Handle c;check(SCIPcreateConsBasicLinear(s,&c,("r"+to_string(j)).c_str(),vars.size(),vars.data(),row.data(),j<0||3*u+4*z==8?rhs:0,rhs));
  check(SCIPaddCons(s,c));check(SCIPreleaseCons(s,&c));
 }
 check(SCIPsolve(s));V out;
 if(Handle sol=SCIPgetBestSol(s)){
  for(size_t i=0;i<vars.size();i++){
   int num=int(SCIPgetSolVal(s,sol,vars[i])+0.5);
   while(num-->0)out.insert(out.end(),blocks[i].begin(),blocks[i].end());
  }
  if(!valid(l,q,out))abort();
 }
 for(auto &v:vars)check(SCIPreleaseVar(s,&v));
 check(SCIPfree(&s));return out;
}
int main(int argc,char**argv){
 vector<vector<string>> groups={
 {"012.345.678","12.45.78.09"},
 {"012.345","12.45"},
 {"012.345","03.14.25.67"},
 {"012.345","03.15.24.67.89"},
 {"012.345","678"},
 {"012.345","67.89"},
 {"012.345","67"},
 {"012.345.678","345.687"},
 {"012.345.678","03.14.25"},
 {"012.345.678","03.14.25.78"},
 {"012.345.678","03.15.24.67"},
 {"012.345.678","03.14.25.67"},
 {"012.345.678","12.45"},
 {"012.345.678","12"},
 {"0123.4567","13.57.89"},
 {"0123.4567","13.46"},
 {"0123.4567","04.15.26.37"},
 {"0123.4567","04.17.26.35"},
 {"0123.4567","04.17.26.35.89"},
 {"0123.4567","89"},
 {"0123.4567.89","02.46"},
 {"0123.4567.89","02.57"},
 {"0123.4567.89","02.46.89"},
 {"0123.4567.89","13.46.89"},
 {"0123.4567.89","04.17.26.35"},
 {"0123.4567.89","04.17.26.35.89"},
 {"0123.4567.89","04.15.26.37.89"},
 {"0123.4567","02.46.89"},
 {"012345.67.89"},
 {"012345.67"},
 {"012345.678"},
 {"012345"},
 {"01234567.89"},
 {"01234567"},
 {"012.345.67.89"},
 {"012.345.67"},
 {"0123.45.67.89"},
 {"0123.45.67"},
 {"0123.45"},
 {"012.34.56.78"},
 {"01","23"},
 {"01","23.45"},
 {"01","23.45.67"},
 {"01.23","45.67"},
 {"01.23","45.67.89"},
 {"01.23","01.45"},
 {"01.23","01.45.67"},
 {"01.23","01.45.67.89"},
 {"01.23.45","01.67.89"},
 {"02.13","01.23"},
 {"02.13","01.23.45"},
 {"02.13","01.23.45.67"},
 {"02.13","01.23.45.67.89"},
 {"02.13.45","01.23.67"},
 {"02.13.45","01.23.67.89"},
 {"02.13.45.67","01.23.45.89"},
 {"02.13.46.57","01.23.45.67"},
 {"02.13.46.57","01.23.45.67.89"},
 {"01234567","0246.1357.89"},{"0123.4567","04.15.26.37.89","13.57"},
 {"012.345.678","036.147.258"},{"0123.4567","13.57.89"},
 {"012.345.678","12.45.78"},{"0123.4567.89","04.15.26.37"},
 {"01.23.45.67","02.13.46.57","04.15.26.37"},{"012.345.678","03.15.24.78"},
 {"0123.4567","02.57.89"},{"012345.678"},{"0123.4567.89"},
 {"0123.4567"},{"01.23.45.67","02.13.46.57"},{"012.345","12.45.67.89"},
 {"012.345.678"},{"012.345"},{"01.23.45.67.89"},{"01.23.45.67"},{}};
 // Optional arguments specify the first group, exclusive end and seconds per model.
 int start=argc>1?atoi(argv[1]):0,end=argc>2?atoi(argv[2]):int(groups.size());
 double seconds=argc>3?atof(argv[3]):0.15;
 set<pair<int,int>> done;int l,q;
 while(cin>>l>>q){string tail;getline(cin,tail);done.insert({l,q});}
 auto mark=[&](int l,int q,auto&& self)->void{
  if(l>8||!done.insert({l,q}).second)return;
  self(l+1,q,self);self(l+3,q+18,self);
 };
 auto initial=done;done.clear();for(auto [a,b]:initial)mark(a,b,mark);
 for(int i=start;i<end;i++){
  auto os=orbits(groups.at(i));cerr<<"group "<<i<<" covered "<<done.size()<<endl;
  for(int a=1;a<=8;a++)for(int b=0;b<6*a;b++){
   if(done.count({a,b})||(a==1&&b>0)||(a%3!=0&&b==6*a-1)||(a%3==2&&b==6*a-2))continue;
   for(auto [u,z]:vector<pair<int,int>>{{0,0},{0,2},{1,0},{0,1},{2,0},{1,1}}){
    auto sol=solve(a,b,os,u,z,seconds);if(sol.empty())continue;
    cout<<a<<" "<<b;for(auto x:sol)cout<<" "<<x;cout<<endl;mark(a,b,mark);break;
   }
  }
 }
}
#endif
