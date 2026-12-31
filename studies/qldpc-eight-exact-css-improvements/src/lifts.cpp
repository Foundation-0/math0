#include "css.hpp"
// Enumerate cyclic voltages in the supplied pair-partition template.
int main(int argc,char** argv) {
    if (argc!=6) { cerr<<"lifts BASE period floor samples seed\n"; return 2; }
    ifstream inp(argv[1]);
    int L,w,r;
    if (!(inp>>L>>w>>r) || (L<8 || L>16 || L%2 || w<6 || w>8 || r<1 || r>8)) return 2;
    int p=stoi(argv[2]),d=stoi(argv[3]),samples=stoi(argv[4]);
    if (p<2 || p*L>192 || d<4) return 2;
    int t=w*(L-2),m=(L-2)/2;
    vector<int> col(t),v(t),x(r);
    vector<vector<int>> base(r,vector<int>(t));
    for (int& j:col) inp>>j;
    for (auto& row:base) for (auto& j:row) inp>>j;
    if (!inp) return 2;
    mt19937 rng(stoul(argv[5]));
    int tested=0,clean=0;
    for (int trial=0;trial<samples;trial++) {
        int g=p;
        for (int& a:x) { a=rng()%p; g=gcd(g,a); }
        if (g!=1) continue;
        tested++;
        unsigned seen[2][16][16]{};
        bool ok=true;
        for (int i=0;i<t && ok;i++) {
            int z=0;
            for (int j=0;j<r;j++) z+=x[j]*base[j][i];
            v[i]=(z%p+p)%p;
            for (int k=i-i%w;k<i;k++) {
                unsigned& mask=seen[i/(t/2)][col[k]][col[i]];
                unsigned bit=1u<<((v[i]+p-v[k])%p);
                if (mask&bit) {ok=false; break;}
                mask|=bit;
            }
        }
        if (!ok) continue;
        clean++;
        Code c(L*p,m*p);
        for (int i=0;i<t;i++) for (int j=0;j<p;j++)
            c.h[i/(t/2)][i/w%m*p+j].push_back(col[i]*p+(j+v[i])%p);
        c.check(w);
        if (!passes(c,d,p,rng,3)) continue;
        cout<<"hit "<<L<<" "<<p<<" "<<dimension(c)<<" "<<d<<" trial "<<trial<<" coefficients";
        for (int a:x) cout<<" "<<a;
        cout<<endl;
        break;
    }
    cout<<"summary "<<L<<" "<<p<<" primitive "<<tested<<" clean "<<clean<<endl;
}
