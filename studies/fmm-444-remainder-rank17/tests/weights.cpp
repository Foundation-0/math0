// Independent support test using intersections of translated Hamming balls.
// On a prefix of the domain, equal columns are consecutive. Split each
// block into zeros followed by ones when appending a row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Word=uint64_t;
int bound[256], imageRow[256], length, dimension;
Word allowed[10][64][1024];
long long counts[9];
void extend(int depth, int size, unsigned equalNext) {
    ++counts[depth];
    if(depth==dimension) return;
    vector<int> q(size);
    for(int i=0;i<size;++i) q[i]=i;
    sort(q.begin(),q.end(),[&](int a,int b){return bound[size+a]>bound[size+b];});
    // With four rows fixed, cache the allowed masks for each new coset.
    // A compatible selection for four independent cosets must satisfy
    // all eleven remaining XOR constraints as well.
    bool join=(depth==4 && dimension==8);
    static Word cache[16][1024];
    vector<int> list[16];
    for(int h=1;h<=(join?15:1);++h) {
        int start=size*h;
        if(h>1) sort(q.begin(),q.end(),[&](int a,int b){return bound[start+a]>bound[start+b];});
        for(int j=0;j<(1<<(length-6));++j) {
            Word bits=~Word(0);
            for(int i:q) {
                int offset=imageRow[i];
                bits &= allowed[bound[start+i]][offset&63][j^(offset>>6)];
                if(!bits) break;
            }
            if(join) {
                cache[h][j]=bits;
                if(h&(h-1)) continue;
            }
            while(bits) {
                int x=(j<<6)+__builtin_ctzll(bits);
                bits &= bits-1;
                if(h==1 && (x & ~(x>>1) & equalNext)) continue;
                if(join) list[h].push_back(x);
                else {
                    for(int i=0;i<size;++i) imageRow[size+i]=x^imageRow[i];
                    extend(depth+1,2*size,equalNext & ~(x^(x>>1)));
                }
            }
        }
        if(join && !(h&(h-1)) && list[h].empty()) return;
    }
    if(!join) return;
    auto fits=[](int c,int x) {
        return (cache[c][x>>6]>>(x&63))&1;
    };
    for(int x:list[1]) {
        ++counts[5];
        vector<int> ys;
        for(int y:list[4]) if(fits(5,x^y)) ys.push_back(y);
        if(ys.empty()) continue;
        for(int u:list[2]) if(fits(3,x^u)) {
            for(int y:ys) if(fits(6,u^y)&&fits(7,x^u^y))
                for(int z:list[8])
                    if(fits(9,x^z)&&fits(10,u^z)&&fits(11,x^u^z)&&
                       fits(12,y^z)&&fits(13,x^y^z)&&fits(14,u^y^z)&&
                       fits(15,x^u^y^z)) ++counts[8];
        }
    }
}
int main() {
    for(int w=0;w<=9;++w) for(int u=0;u<64;++u)
        for(int v=0;v<65536;++v) if(__builtin_popcount(u^v)>=w)
            allowed[w][u][v/64] |= Word(1)<<(v%64);
    while(cin>>length>>dimension) {
        if(!((length==16 && dimension==8)||(length==12 && dimension==7))) return 2;
        for(int i=0;i<(1<<dimension);++i)
            if(!(cin>>bound[i]) || bound[i]<0 || bound[i]>9) return 3;
        fill(counts,counts+9,0);
        extend(0,1,(1u<<(length-1))-1);
        for(int i=0;i<=dimension;++i) if(dimension==7 || i<=5 || i==8) cout<<counts[i]<<' ';
        cout<<endl;
        if(counts[dimension]) return 1;
    }
}
