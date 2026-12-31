// Input: integer triples (one per point), coordinates of absolute value <= 100000.
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using I=long long;
using P=array<I,3>;
static P sub(P a,P b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
static P cross(P a,P b){
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    ifstream in(argv[1]);
    set<P> pts,dirs;
    string s;
    while(getline(in,s)){
        istringstream row(s);
        P p;
        string extra;
        if(!(row>>p[0]>>p[1]>>p[2]) || (row>>extra))return 2;
        for(I x:p)if(x>100000 || x< -100000)return 2;
        if(!pts.insert(p).second)return 2;
    }
    if(!in.eof() || pts.empty())return 2;
    for(P a:pts)for(P b:pts)if(b<a){
        P d=sub(a,b);
        I g=gcd(gcd(d[0],d[1]),d[2]);
        for(I &x:d)x/=g;
        dirs.insert(d);
    }
    bool spans=false;
    P p=*pts.begin();
    for(P a:pts)for(P b:pts){
        P n=cross(sub(a,p),sub(b,p));
        for(P c:pts){
            P v=sub(c,p);
            if(inner_product(n.begin(),n.end(),v.begin(),0LL)!=0)spans=true;
        }
    }
    size_t odd=0;
    map<size_t,int> hist;
    for(P d:dirs){
        set<P> lines;
        for(P a:pts)lines.insert(cross(d,a));
        hist[lines.size()]++;
        odd+=lines.size()%2;
    }
    cout<<"n="<<pts.size()<<" spans="<<spans<<" directions="<<dirs.size()<<" odd="<<odd;
    for(auto [k,v]:hist)cout<<" "<<k<<"x"<<v;
    cout<<"\n";
    return (spans && !odd && pts.size()%2==0)?0:1;
}
