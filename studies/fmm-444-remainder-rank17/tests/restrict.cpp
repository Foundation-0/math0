// In each case enumerate linear maps into four removed coordinates
// and one parity bit. Test restrictions using sums on hyperplanes.
#include <array>
#include <iostream>
#include <vector>
using namespace std;
int tableRank[128][16], value[128], lower[128];
vector<int> kernel[129][128];
vector<array<int,7>> planes;

bool compatible(int n,int sum) {
    int capacity=6*n;
    if(sum>capacity) return false;
    if(n<8) return true;
    int least=0, most=(capacity-sum)/(n/2);
    for(int j=1;j<n;++j) {
        int inside=0;
        for(int i:kernel[n][j]) inside+=lower[i];
        // If m columns restrict to j, at most 12-m are active
        // on its kernel. On the other coset they contribute at most
        // (12+m)n/4 in total, including the m constant ones.
        int upper=12-(4*inside+n-1)/n;
        int minimum=max(0,(4*(sum-inside)+n-1)/n-12);
        if(upper<minimum) return false;
        least+=minimum;
        most+=upper;
    }
    return least<=12 && most>=12;
}
void enumerate(int n,int total,int id) {
    if(n==128) {
        for(auto &p:planes) {
            int s=0;
            for(int x:p) s+=lower[x];
            if(s>48) return;
        }
        cout<<id;
        for(int v:lower) cout<<' '<<v;
        cout<<'\n';
        return;
    }
    for(int bitPattern=0;bitPattern<32;bitPattern++) {
        int sum=total;
        for(int i=0;i<n;i++) {
            int q=value[i]^bitPattern;
            value[n+i]=q;
            int b=tableRank[n+i][q%16];
            lower[n+i]=b+((b+q/16)%2);
            sum+=lower[n+i];
        }
        if(compatible(2*n,sum)) enumerate(2*n,sum,id);
    }
}
int main() {
    for(int n=8;n<=128;n*=2) for(int j=1;j<n;j++)
        for(int i=1;i<n;i++) if(!__builtin_parity(i&j)) kernel[n][j].push_back(i);
    for(int x=1;x<128;x++) for(int y=x+1;y<128;y++) if((x^y)>y)
        for(int z=y+1;z<128;z++) if(min(min(x^z,y^z),x^y^z)>z)
            planes.push_back({x,y,z,x^y,x^z,y^z,x^y^z});
    int count;
    if(!(cin>>count)) return 2;
    for(int id=0;id<count;++id) {
        for(auto &row:tableRank) for(int &v:row)
            if(!(cin>>v) || v<0 || v>8) return 3;
        enumerate(1,0,id);
    }
}
