// Exhaustive Hamming shells 1 through 5 around each benchmark witness.
// E(x)=n(n-1)/2 + 2 sum_{a<c, a=c mod 2} x_a*x_c
//                +4 sum_{a<b<c<d, a+d=b+c} x_a*x_b*x_c*x_d.
// This follows from expanding the lag squares. A shared index yields
// the quadratic term. Each distinct quadruple admits two equal-gap pairings.
// For flips f in {0,1} expand x_i -> x_i*(1-2*f_i). Store the degree
// 1..3 coefficients. Degree 4 has sparse, explicitly known support.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
using namespace std;

constexpr int M=130;
struct Polynomial {
    int L[M]{}, P[M][M]{}, T[M][M][M]{};
    int x[M]{};
    int n, energy;
    int best[6]{};
    uint64_t count[6]{};
    array<int,5> path{}, argmin[6]{};

    int score(const string& bits) const {
        int ans=0;
        for(int k=1; k<n; ++k) {
            int c=0;
            for(int i=k; i<n; ++i) c += bits[i]==bits[i-k] ? 1 : -1;
            ans += c*c;
        }
        return ans;
    }
    Polynomial(const string& bits, int e) : n(int(bits.size())),energy(e) {
        if(n>M || n<5 || bits.find_first_not_of("01")!=string::npos ||
           score(bits)!=e) throw runtime_error("bad center");
        fill_n(best,6,100000000);
        int base=n*(n-1)/2;
        for(int a=0; a<n; ++a) x[a]=bits[a]=='1'?1:-1;
        for(int a=0; a<n; ++a) for(int c=a+2; c<n; c+=2) {
            int v=2*x[a]*x[c];
            base+=v;
            L[a]-=2*v; L[c]-=2*v;
            P[a][c]+=4*v;
        }
        for(int a=0; a<n; ++a) for(int b=a+1; b<n; ++b)
            for(int c=b+1; c+b-a<n; ++c) {
                int d=c+b-a, v=4*x[a]*x[b]*x[c]*x[d];
                base+=v;
                L[a]-=2*v; L[b]-=2*v; L[c]-=2*v; L[d]-=2*v;
                P[a][b]+=4*v; P[a][c]+=4*v; P[a][d]+=4*v;
                P[b][c]+=4*v; P[b][d]+=4*v; P[c][d]+=4*v;
                T[a][b][c]-=8*v; T[a][b][d]-=8*v;
                T[a][c][d]-=8*v; T[b][c][d]-=8*v;
            }
        if(base!=energy) throw runtime_error("polynomial mismatch");
    }
    // Track the actual minimum on each shell and a witnessing flip set.
    void consider(int depth, int value) {
        ++count[depth];
        if(value<best[depth]) {
            best[depth]=value;
            argmin[depth]=path;
        }
    }
    // Fast proof mode. For k=4,5 distribute terms of degrees 1..3 among
    // containing triples. f_k is 6 times a triple's share. A k-set of
    // nonpositive energy change must have a minimum-share triple small
    // enough to be offset by quartics. See NOTES.md for the offsets.
    template<int k>
    int share(int a, int b, int c) const {
        if(a>b) swap(a,b);
        if(b>c) swap(b,c);
        if(a>b) swap(a,b);
        return (k==4?2:1)*(L[a]+L[b]+L[c]) +
               (k==4?3:2)*(P[a][b]+P[a][c]+P[b][c])+6*T[a][b][c];
    }
    int quartic6(int a,int b,int c,int d) const {
        if(a+b!=c+d && a+c!=b+d && a+d!=b+c) return 0;
        return 384*x[a]*x[b]*x[c]*x[d];
    }
    template<int k>
    bool extend(int a,int b,int c,int f) const {
        const int allowance = k==4 ? 384 : 1152;
        int pos[M], cost[M], used=0;
        for(int d=0; d<n; ++d) {
            if(d==a || d==b || d==c) continue;
            int ab=share<k>(a,b,d), ac=share<k>(a,c,d), bc=share<k>(b,c,d);
            if(min({ab,ac,bc})<f) continue; // only extend a minimum triple
            int g=ab+ac+bc;
            if(k==4) {
                if(f+g+quartic6(a,b,c,d)<=0) return false;
            } else if(7*f+g<=allowance) { // six unaccounted triples >= f
                pos[used]=d;
                cost[used++]=g;
            }
        }
        for(int u=0; u<used; ++u) for(int v=u+1; v<used; ++v) {
            if(4*f+cost[u]+cost[v]>allowance) continue;
            int d=pos[u], h=pos[v];
            int delta6=f+cost[u]+cost[v]+share<5>(a,d,h)+
                       share<5>(b,d,h)+share<5>(c,d,h)+
                       quartic6(a,b,c,d)+quartic6(a,b,c,h)+
                       quartic6(a,b,d,h)+quartic6(a,c,d,h)+quartic6(b,c,d,h);
            if(delta6<=0) return false;
        }
        return true;
    }
    bool strict() const {
        for(int a=0;a<n;++a) {
            if(L[a]<=0) return false;
            for(int b=a+1;b<n;++b) {
                if(L[a]+L[b]+P[a][b]<=0) return false;
                for(int c=b+1;c<n;++c) {
                    int s=L[a]+L[b]+L[c], p=P[a][b]+P[a][c]+P[b][c], t=T[a][b][c];
                    if(s+p+t<=0) return false;
                    int f4=2*s+3*p+6*t, f5=s+2*p+6*t;
                    if(4*f4<=384 && !extend<4>(a,b,c,f4)) return false;
                    if(10*f5<=1152 && !extend<5>(a,b,c,f5)) return false;
                }
            }
        }
        return true;
    }
    void search() {
        int u[M];
        for(int a=0; a<n; ++a) {
            path[0]=a;
            int ea=energy+L[a];
            consider(1,ea);
            for(int b=a+1; b<n; ++b) {
                path[1]=b;
                int eb=ea+L[b]+P[a][b];
                consider(2,eb);
                for(int c=b+1; c<n; ++c) {
                    path[2]=c;
                    int ec=eb+L[c]+P[a][c]+P[b][c]+T[a][b][c];
                    consider(3,ec);
                    // u[d] is the exact marginal cost after flipping a,b,c.
                    for(int d=c+1; d<n; ++d)
                        u[d]=L[d]+P[a][d]+P[b][d]+P[c][d]+
                             T[a][b][d]+T[a][c][d]+T[b][c][d];
                    if(c+b-a<n) u[c+b-a]+=64*x[a]*x[b]*x[c]*x[c+b-a];
                    for(int d=c+1; d<n; ++d) {
                        path[3]=d;
                        int ed=ec+u[d];
                        consider(4,ed);
                        // The three possible quartics involving d and a
                        // fifth index are the only remaining degree-4 terms.
                        for(int f=d+1; f<n; ++f) {
                            path[4]=f;
                            int q=(f-d==b-a ? x[a]*x[b] : 0)+
                                  (f-d==c-a ? x[a]*x[c] : 0)+
                                  (f-d==c-b ? x[b]*x[c] : 0);
                            int ef=ed+u[f]+P[d][f]+T[a][d][f]+T[b][d][f]+
                                    T[c][d][f]+64*x[d]*x[f]*q;
                            consider(5,ef);
                        }
                    }
                }
            }
        }
    }
    void write(const string& bits) const {
        uint64_t total=1;
        for(int k=1; k<=5; ++k) {
            total=total*(n-k+1)/k;
            string t=bits, flips;
            for(int i=0; i<k; ++i) {
                int pos=argmin[k][i];
                t[pos]=(t[pos]=='1'?'0':'1');
                flips+=(i?" ":"")+to_string(pos);
            }
            if(total!=count[k] || score(t)!=best[k])
                throw runtime_error("wrong shell count or energy");
            cout << n << ',' << k << ',' << count[k] << ',' << energy << ','
                 << best[k] << ',' << flips << '\n';
        }
    }
};

// Independent bit-parallel cross-check of both modes on all short inputs.
void self_test() {
    int tested = 0;
    for (int n = 5; n <= 10; ++n) {
        auto direct = [n](int m) {
            int e = 0;
            for (int k=1; k<n; ++k) {
                int diff = (m^(m>>k)) & ((1<<(n-k))-1);
                int v = n-k-2*__builtin_popcount(diff);
                e += v*v;
            }
            return e;
        };
        for (int m = 0; m < (1<<n); ++m) {
            string bits(n,'0');
            for (int i=0; i<n; ++i) if ((m>>i)&1) bits[i]='1';
            auto p = make_unique<Polynomial>(bits,direct(m));
            p->search();
            bool strict = true;
            int best[6] = {0,99999,99999,99999,99999,99999};
            for (int other=0; other<(1<<n); ++other) {
                int k=__builtin_popcount(m^other);
                if (k>=1 && k<=5) best[k]=min(best[k],direct(other));
            }
            for (int k=1; k<=5; ++k) {
                if (p->best[k]!=best[k]) throw runtime_error("wrong shell minimum");
                strict &= best[k]>direct(m);
            }
            if (p->strict()!=strict) throw runtime_error("wrong strictness");
            ++tested;
        }
    }
    cout << "PASS all " << tested << " short centers\n";
}

int main(int argc,char**argv) {
    if (argc==2 && string(argv[1])=="--self-test") {
        self_test();
        return 0;
    }
    bool quick=argc==2 && string(argv[1])=="--strict";
    if (argc>1 && !quick) throw runtime_error("expected --strict, --self-test or no arguments");
    int seen=0;
    string line;
    if (!getline(cin,line) || line!="n,energy,source,bits") throw runtime_error("bad CSV header");
    if (!quick) cout << "n,radius,evaluated,center_energy,min_energy,flip_indices\n";
    while (getline(cin,line)) {
        replace(line.begin(),line.end(),',',' ');
        istringstream ss(line);
        int n,e;
        string tag,bits,extra;
        if (!(ss>>n>>e>>tag>>bits) || n!=int(bits.size()) || n!=67+seen || (ss>>extra))
            throw runtime_error("bad row");
        auto p=make_unique<Polynomial>(bits,e);
        if (quick) {
            if (!p->strict()) throw runtime_error("non-strict center");
        } else {
            p->search();
            p->write(bits);
        }
        ++seen;
    }
    if (seen!=64) throw runtime_error("expected 64 centers");
    if (quick) cout << "PASS strict local minima at Hamming radii 1..5 for 64 centers\n";
}
