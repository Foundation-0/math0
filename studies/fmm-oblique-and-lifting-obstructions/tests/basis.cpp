// Direct evaluation of the three signed programs on pairs of matrix units.
// Uses no optimizer types, parsers, symbolic forms or test vectors.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Number=long long;
using Values=std::vector<Number>;
void ensure(bool ok){
    if(!ok)throw std::runtime_error("invalid circuit or tensor");
}
int read(std::istream& f,int lo,int hi) {
    int t=0;
    ensure((f>>t)&&lo<=t&&t<=hi);
    return t;
}
struct Network {
    std::vector<std::array<int,2>> sums;
    std::vector<int> out;
    Network(std::istream& f,int width,int end,bool binary){
        auto index=[&](){
            int x=read(f,binary?1:-width,width);
            ensure(x!=0);
            return x;
        };
        int gates=read(f,0,2048);
        while(gates-->0){
            sums.push_back({index(),index()});
            read(f,1,1);
            ++width;
        }
        while(end-->0)out.push_back(index());
    }
    Values operator()(Values data,bool binary)const{
        auto fetch=[&](int i){return i>0?data.at(i-1):-data.at(-i-1);};
        for(auto edge:sums){
            const auto z=fetch(edge[0])+fetch(edge[1]);
            ensure(std::abs(z)<(1LL<<40));
            data.push_back(binary?z%2:z);
        }
        Values result;
        for(int i:out)result.push_back(fetch(i));
        return result;
    }
};
using Basis=std::vector<Values>;
Basis units(int m,int n,int type){
    Basis mats;
    for(int i=0;i<m;i++)for(int j=0;j<n;j++){
        if(type&&i>j)continue;
        if(type==2&&i==j)continue;
        Values a(m*n);
        a[i*n+j]=1;
        if(type)a[j*n+i]=type==2?-1:1;
        mats.push_back(a);
    }
    return mats;
}
int main(int argc,char **argv){
    ensure(argc>1);
    int total=0;
    for(int q=1;q<argc;q++){
        std::ifstream file(argv[q]);
        int m=read(file,1,16),k=read(file,1,16),n=read(file,1,16);
        int s=read(file,0,2),p=read(file,0,2),r=read(file,1,512);
        read(file,1,1);
        int d=read(file,1,4096);
        ensure((!s||(m==4&&k==4&&n==4))&&(!p||(p==2&&d==1)));
        Basis x=units(m,k,s),y=units(k,n,s);
        Network left(file,int(x.size()),r,p),right(file,int(y.size()),r,p),out(file,r,m*n,p);
        file>>std::ws;
        ensure(file.eof());
        for(size_t i=0;i<x.size();i++)for(size_t j=0;j<y.size();j++){
            Values a(x.size()),b(y.size());
            a[i]=1;b[j]=1;
            a=left(a,p);b=right(b,p);
            for(int l=0;l<r;l++){
                ensure(std::abs(a[l])<65536&&std::abs(b[l])<65536);
                a[l]*=b[l];
            }
            auto got=out(a,p);
            for(int u=0;u<m;u++)for(int v=0;v<n;v++){
                Number expected=0;
                for(int h=0;h<k;h++)expected+=x[i][u*k+h]*y[j][h*n+v];
                ensure(got[u*n+v]==expected*d);
                ++total;
            }
        }
    }
    std::cout<<argc-1<<" schedules, "<<total<<" exact coefficient checks\n";
}
