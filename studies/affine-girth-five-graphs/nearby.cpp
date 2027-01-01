// Maximum edge counts after adding or removing just one vertex.
// Input consists of graph6 lines, one published example per line.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
using Set=bitset<256>;
Set compatible[256];
int direct[256],extended[256],reduced[256],counted[256];

// Colour the candidates greedily. A clique takes at most one vertex
// per colour. The prefixes have at most as many colours as the last one.
void expand(Set left,int value,int& best) {
    best=max(best,value);
    if(value+int(left.count())<=best) return;
    int vs[256],bound[256],k=0,col=0;
    Set unused=left;
    while(unused.any()) {
        ++col;
        Set cls=unused;
        while(cls.any()) {
            int v=int(cls._Find_first());
            vs[k]=v;
            bound[k++]=col;
            unused.reset(v);
            cls.reset(v);
            cls&=~compatible[v];
        }
    }
    while(k>0) {
        --k;
        if(value+bound[k]<=best) return;
        int v=vs[k];
        left.reset(v);
        expand(left & compatible[v],value+1,best);
    }
}

int main() {
    string s;
    while(cin>>s) {
        if(s.size()<4 || s.front()!='~' || s[1]!='?') throw runtime_error("graph6 header");
        int n=(s[2]-63)*64+s[3]-63;
        if(n<185 || n>210 || int(s.size())!=4+(n*(n-1)/2+5)/6) throw runtime_error("order");
        Set neighbours[256],vertices;
        int m=0,p=0;
        for(int i=0;i<n;i++) {
            vertices.set(i);
            for(int j=0;j<i;j++,p++) if((s[4+p/6]-63)>>(5-p%6)&1) {
                neighbours[i].set(j);
                neighbours[j].set(i);
                ++m;
            }
        }
        ++counted[n];
        direct[n]=max(direct[n],m);
        for(int i=0;i<n;i++) {
            reduced[n-1]=max(reduced[n-1],m-int(neighbours[i].count()));
            auto banned=neighbours[i];
            banned.set(i);
            for(size_t j=neighbours[i]._Find_first();j<256;j=neighbours[i]._Find_next(j))
                banned|=neighbours[j];
            compatible[i]=vertices & ~banned;
        }
        expand(vertices,m,extended[n+1]);
    }
    for(int i=185;i<=211;++i)
        cout<<i<<" "<<counted[i]<<" "<<direct[i]<<" "<<extended[i]<<" "<<reduced[i]<<"\n";
}
