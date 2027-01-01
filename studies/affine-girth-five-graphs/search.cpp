// Optional discovery run. The stable reconstruction uses masks.txt.
#include "fibres.hpp"
#include <cmath>
#include <numeric>
#include <random>
using namespace std;
using namespace affine;

struct Sweep {
    mt19937 generator{38973};
    vector<int> incidence[242];
    int optimum[221]{}, ports[242]{};
    Masks winner[221], current{};
    Sweep() {
        for(int a=0;a<11;++a) for(int x=0;x<11;++x) for(int b=0;b<11;++b) {
            int u=11*a+b, v=121+11*x+(b+a*x)%11;
            incidence[u].push_back(v);
            incidence[v].push_back(u);
        }
    }
    // Toggling x changes eleven incidence counts and one fibre score.
    int toggle(int x) {
        int block=x/11, bit=1<<(x%11);
        int& mask=current[block];
        const auto& f=family[block>=11];
        int delta=(mask & bit) ? -1 : 1;
        int before=int(f[mask].size());
        mask ^= bit;
        for(int v:incidence[x]) ports[v]+=delta;
        return int(f[mask].size())-before+delta*ports[x];
    }
    void sample(int n,int steps) {
        fill(ports,ports+242,0);
        current.fill(0);
        int order[242];
        iota(order,order+242,0);
        shuffle(order,order+242,generator);
        int total=0;
        for(int i=0;i<n;++i) total+=toggle(order[i]);
        for(int t=0;t<steps;++t) {
            int i=generator()%n, j=n+generator()%(242-n);
            int diff=toggle(order[i]);
            diff+=toggle(order[j]);
            double temp=0.52-0.51*t/steps;
            if(diff>=0 || generator()<4294967296.0*exp(diff/temp)) {
                total+=diff;
                swap(order[i],order[j]);
                if(t>steps/2 && total>optimum[n]) {
                    optimum[n]=total;
                    winner[n]=current;
                }
            } else {
                toggle(order[j]);
                toggle(order[i]);
            }
        }
        if(total>optimum[n]) {optimum[n]=total;winner[n]=current;}
    }
    void run(int lo,int hi,int steps) {
        for(int pass=0;pass<300;++pass)
            for(int n=lo;n<=hi;++n) sample(n,steps);
        for(int n=max(186,lo);n<=hi;++n) {
            cout<<n;
            for(int x:winner[n]) cout<<" "<<x;
            cout<<"\n";
        }
    }
};
int main() {
    Sweep().run(176,193,94000);
    Sweep().run(194,220,80000);
}
