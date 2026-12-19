// Direct enumeration at period 180. Anchor a short string of gaps.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Word=vector<int>;
constexpr U M=3ULL*5*11*13*19*37*61;
constexpr int ps[]={3,5,7,11,13,19,31,37,41,61,73,109,151,331,631,1321,181};
static bool orbit[17][1321];
static int power2[17][180];
static U bit[180];
static set<Word> before,after;
static unordered_multimap<U,Word> heads;
static Word canonical(const Word& a) {
    Word best=a;
    for(int x:a) {
        Word b;
        for(int z:a) b.push_back((z-x+180)%180);
        sort(b.begin(),b.end());
        best=min(best,b);
    }
    return best;
}
static void accept(Word t) {
    for(int j=0;j<17;j++) {
        if(j==16) before.insert(t);
        int r=0;
        for(int x:t) r+=power2[j][x];
        if(orbit[j][r%ps[j]]) return;
    }
    after.insert(t);
}
static void halves(int u,int end,int depth,U total,Word& t,bool front) {
    if(front) heads.emplace((M-total%M)%M,t);
    else {
        auto [a,b]=heads.equal_range(total%M);
        for(;a!=b;a++) {
            Word v=a->second;
            if(!t.empty() && t.front()<=v.back()) continue;
            v.insert(v.end(),t.begin(),t.end());
            accept(canonical(v));
        }
    }
    if(depth) for(int x=u;x<=end;x++) {
        t.push_back(x);
        halves(x+1,end,depth-1,total+bit[x],t,front);
        t.pop_back();
    }
}
int main() {
    for(int j=0;j<17;j++) {
        int p=ps[j],r=1,d=0;
        for(int f=2;f*f<=p;f++) if(p%f==0) throw logic_error("prime");
        do {orbit[j][r]=true; r=2*r%p; d++;} while(r!=1);
        if(180%d || (j<16 && d>60) || (M%p==0 && d!=p-1))
            throw logic_error("order");
        for(int i=0;i<180;i++) {
            power2[j][i]=r;
            r=2*r%p;
        }
    }
    bit[0]=1;
    for(int i=1;i<180;i++) bit[i]=(2*bit[i-1])%M;
    Word first{0},second;
    halves(1,67,3,1,first,true);
    halves(1,179,4,0,second,false);
    if(before.size()!=110 || after.size()!=21) throw logic_error("counts");
    int late=0;
    for(const auto& t:before) for(int start:t) {
        Word s;
        for(int z:t) s.push_back((z-start+180)%180);
        sort(s.begin(),s.end());
        if(s.size()!=8) throw logic_error("light");
        if(s.back()<150) continue;
        late++;
        bool hit=false;
        for(int p=3;p<=509 && !hit;p+=2) {
            int sum=0;
            for(int i=179;i>=0;i--)
                sum=(2*sum+binary_search(s.begin(),s.end(),i))%p;
            int r=1;
            for(int j=1;j<=149;j++) {
                r=(r+r)%p;
                if(r==sum) {hit=true; break;}
            }
        }
        if(!hit) throw logic_error("uncovered small input");
    }
    for(auto t:after) {
        for(int i=0;i<4;i++) if(t[i+4]!=t[i]+90) throw logic_error("unpaired");
        for(int j=0;j<8;j++) cout<<t[j]<<(j==7?'\n':' ');
    }
    cerr<<"before=110 after=21 checked_rotations="<<late<<"\n";
}
