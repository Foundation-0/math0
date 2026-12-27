// Repeat the successful cyclic searches from their integer shift forms.
#include "css.hpp"
#include <set>
using Point=vector<int>;
struct Edge {int row,block; Point form;};

int main() {
    int cols,rx,rz,edges,freeVars,p,d,limit,seed,unit;
    if (!(cin>>cols>>rx>>rz>>edges>>freeVars>>p>>d>>limit>>seed>>unit))return 1;
    if (p<2 || p>63 || cols<1 || cols>400/p || min(rx,rz)<1 || max(rx,rz)>200/p ||
        edges<1 || edges>8*(rx+rz) || freeVars<1 || freeVars>edges || d<8)return 2;
    vector<Edge> a(edges);
    for(auto& e:a) {
        if(!(cin>>e.row>>e.block) || e.row<0 || e.row>=rx+rz || e.block<0 || e.block>=cols)return 3;
        e.form.resize(freeVars);
        for(int& q:e.form)if(!(cin>>q) || q>10000 || q< -10000)return 4;
    }
    mt19937 rng(seed);
    Point u(freeVars);
    vector<Point> shift(rx+rz,Point(cols,-1));
    set<Point> used;
    int tested=0, passed=0;
    for(int draw=1;draw<=limit;draw++) {
        for(int& q:u)q=rng()%p;
        if(unit)u.front()=1;
        // Multiplication by a unit relabels every point of a cyclic block.
        if(freeVars<=5) {
            if(!used.insert(u).second)continue;
            for(int h=2;h<p;h++)if(gcd(h,p)==1) {
                Point key=u;
                for(int& v:key)v=v*h%p;
                used.insert(key);
            }
        }
        tested++;
        for(auto& e:a) {
            int dot=inner_product(u.begin(),u.end(),e.form.begin(),0);
            shift[e.row][e.block]=(dot%p+p)%p;
        }
        // Two checks on the same side must not meet twice in this search.
        bool good=true;
        for(int i=0;i<rx+rz;i++)for(int j=i+1;j<(i<rx?rx:rx+rz);j++) {
            U seen=0;
            for(int r=0;r<cols;r++)if(shift[i][r]>=0 && shift[j][r]>=0) {
                U bit=U(1)<<((p+shift[i][r]-shift[j][r])%p);
                if(seen&bit)good=false;
                seen|=bit;
            }
        }
        if(!good)continue;
        passed++;
        Code c(p*cols,p*rx);
        c.h[1].resize(p*rz);
        for(auto& e:a) {
            int t=e.row>=rx;
            for(int i=0;i<p;i++)c.h[t][p*(e.row-t*rx)+i].push_back(
                p*e.block+(i+shift[e.row][e.block])%p);
        }
        Sector x(c,0);
        if((d>8 && x.through(6,p)) || (d>10 && x.through(8,p)) || x.through(d-1,p))continue;
        Sector z(c,1);
        if(z.through(d-1,p))continue;
        c.check(c.h[0][0].size());
        cout<<draw<<" "<<tested<<" "<<passed<<" "<<dimension(c);
        for(int j:u)cout<<" "<<j;
        cout<<endl;
        return 0;
    }
    return 5;
}
