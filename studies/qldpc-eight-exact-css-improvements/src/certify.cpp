#include "css.hpp"
// Read n, #X, #Z, max row weight, then length-prefixed support lists.
// Re-run the distance proof without assuming any qubit symmetry.
int main() {
    int w;
    auto c=readCode(cin,w);
    int n=c.n;
    int k=dimension(c);
    if (!k) return 4;
    cout<<"n "<<n<<" k "<<k<<" w "<<w<<" rankX "<<Span(c.h[0]).rank<<" rankZ "<<Span(c.h[1]).rank<<endl;
    mt19937 rng(20261227);
    for (int t:{0,1}) {
        Sector sector(c,t);
        int ub=sector.screen(rng,128,0);
        cout<<(t?"Z":"X")<<" sampled "<<ub<<endl;
        if (ub>n) return 5;
        for (int d=1;d<=ub;d++) {
            sector.nodes=sector.zero=0;
            bool found=sector.through(d);
            cout<<"limit "<<d<<" visits "<<sector.nodes<<" zero "<<sector.zero;
            if (found) {
                if (sector.answer.size()!=d) return 6;
                cout<<" logical";
                for (int j=0;j<n;j++) if (sector.answer.has(j)) cout<<" "<<j;
                cout<<endl;
                break;
            }
            cout<<" excluded"<<endl;
            if (d==ub) return 7;
        }
    }
}
