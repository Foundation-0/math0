// Complete F2 search for XOR4. Each 4x4 matrix fits in 16 bits.
// A term is a triple of nonzero 4-bit masks. Compile with assertions enabled.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Scheme = array<array<int,3>,8>;
using Vec = array<int,4>;
using Factors = array<array<Vec,8>,3>;
using Bits = __uint128_t;

// Dynamic programming on available 4-bit linear forms. Free copies and fanout.
int cost[65536];
void linear_costs() {
    fill_n(cost,65536,100);
    cost[(1<<1)|(1<<2)|(1<<4)|(1<<8)] = 0;
    for (int m=0; m<65536; ++m) if (cost[m]<100) {
        for (int i=1;i<16;i++) if (m>>i&1)
            for (int j=1;j<i;j++) if (m>>j&1) {
                int n=m|(1<<(i^j));
                cost[n]=min(cost[n],cost[m]+1);
            }
    }
    // Any superset of the desired outputs is acceptable.
    for (int m=65535;m>=0;--m)
        for (int i=1;i<16;i++) cost[m]=min(cost[m],cost[m|(1<<i)]);
}
Vec normal(Vec v) {
    for (int x:v) if (x) {
        if (x<0) for (int& y:v) y=-y;
        break;
    }
    return v;
}
// Sufficient signed CSE test. Try building only requested forms, up to sign.
// This filter is used to find a witness, never to exclude a smaller circuit.
int signed_cost(const Factors& f) {
    int n=4; // transposition correction
    for (auto& block:f) {
        set<Vec> have, want;
        for (int i=0;i<4;i++) { Vec x{}; x[i]=1; have.insert(x); }
        for (auto v:block) want.insert(normal(v));
        for (;;) {
            auto next=have;
            for (auto x:have) for (auto y:have) for (int s:{-1,1}) {
                Vec z;
                for (int i=0;i<4;i++) z[i]=x[i]+s*y[i];
                if (want.count(normal(z))) next.insert(normal(z));
            }
            if (next==have) break;
            have=next;
        }
        if (!includes(have.begin(),have.end(),want.begin(),want.end())) return 100;
        n+=int(have.size())-4;
    }
    return n;
}
bool exact(const Factors& f) {
    for (int i=0;i<4;i++) for (int j=0;j<4;j++) for (int k=0;k<4;k++) {
        int sum=0;
        for (int r=0;r<8;r++) sum+=f[0][r][i]*f[1][r][j]*f[2][r][k];
        if (sum!=int((i^j)==k)) return false;
    }
    return true;
}
long long signs_tested=0, attempts=0;
bool found=false;
void publish(const Factors& f) {
    for (int k=0;k<3;k++) {
        ofstream out(string("certificates/")+"UVW"[k]+".txt");
        for (int i=0;i<4;i++) for (int r=0;r<8;r++)
            out << f[k][r][i] << (r==7?'\n':' ');
        assert(out.good());
    }
}
// Hensel step with fixed support. An odd coefficient is 1+2s mod 4.
// Fix two leading signs per term, retaining the third. Enumerate the
// affine F2 solution space, interpreting residue 3 as -1, then check in Z.
void lift(const Scheme& s) {
    ++attempts;
    Bits eq[64]={}, rows[97]={};
    int multiplicity[64]={}, id[8][3][4]={}, n=0;
    for (int r=0;r<8;r++) {
        for (int p=0;p<3;p++) for (int j=0;j<4;j++) if (s[r][p]>>j&1) {
            if (p<2 && j==__builtin_ctz(s[r][p])) continue;
            id[r][p][j]=++n;
        }
        for (int i=0;i<4;i++) if (s[r][0]>>i&1)
            for (int j=0;j<4;j++) if (s[r][1]>>j&1)
                for (int k=0;k<4;k++) if (s[r][2]>>k&1) {
                    int h=16*i+4*j+k;
                    ++multiplicity[h];
                    for (int g:{id[r][0][i],id[r][1][j],id[r][2][k]})
                        if (g) eq[h]|=Bits(1)<<g;
                }
    }
    for (int u=0;u<64;u++) {
        // T is 0 or 1, so bit 1 of the count is (count-T)/2 mod 2.
        Bits e=eq[u]|((multiplicity[u]>>1)&1);
        while (e>1) {
            int j=(e>>64) ? 127-__builtin_clzll(e>>64) : 63-__builtin_clzll(e);
            if (!rows[j]) { rows[j]=e; break; }
            e^=rows[j];
        }
        if (e==1) return;
    }
    vector<int> freevars;
    for (int i=1;i<=n;i++) if (!rows[i]) freevars.push_back(i);
    assert(freevars.size()<31);
    for (unsigned c=0;c<(1u<<freevars.size());c++) {
        Bits sol=1;
        for (unsigned j=0;j<freevars.size();j++) if (c>>j&1) sol|=Bits(1)<<freevars[j];
        for (int i=1;i<=n;i++) if (rows[i]) {
            Bits w=sol&rows[i];
            if (__builtin_parityll(w)^__builtin_parityll(w>>64)) sol|=Bits(1)<<i;
        }
        Factors f{};
        for (int k=0;k<3;k++) for (int r=0;r<8;r++) for (int j=0;j<4;j++)
            if (s[r][k]>>j&1) {
                int g=id[r][k][j];
                f[k][r][j]=(g && (sol>>g&1)) ? -1 : 1;
            }
        ++signs_tested;
        if (exact(f) && signed_cost(f)==19) {
            publish(f);
            found=true;
            return;
        }
    }
}

int slice[4], left_mask[65536], right_mask[65536];
vector<int> cls[65536], keys;
long long hist[64],outputs_only[64],spaces[5],full[5];
void process(const int* orig,const int* basis,const int* repr) {
    Scheme s{};
    for (int i=0;i<8;i++) s[i]={left_mask[orig[i]],right_mask[orig[i]],0};
    for (int k=0;k<4;k++) {
        int h=slice[k];
        while (h) {
            int g=__builtin_ctz(h);
            assert(basis[g]);
            h^=basis[g];
            for (int i=0;i<8;i++) s[i][2]^=((repr[g]>>i)&1)<<k;
        }
        int check=0;
        for (int r=0;r<8;r++) if (s[r][2]>>k&1) check^=orig[r];
        assert(check==slice[k]);
    }
    int targets=4;
    int score=4; // cost(W) = cost(W^t) + 8 - 4
    for (int k=0;k<3;k++) {
        int m=0;
        for (auto p:s) { assert(p[k]); m|=1<<p[k]; }
        constexpr int inputs=(1<<1)|(1<<2)|(1<<4)|(1<<8);
        targets+=__builtin_popcount(m & ~inputs);
        score+=cost[m];
    }
    assert(targets<=score);
    ++outputs_only[targets];
    ++hist[score];
    if (score==19 && !found) lift(s);
}
// Enumerate all independent 8-subsets, tracking the coordinate change.
void bases(const vector<int>& list) {
    int basis[16]={},repr[16]={},orig[8];
    auto visit=[&](auto&& self,int j,int z)->void {
        if (z==8) { process(orig,basis,repr); return; }
        for (;j<=int(list.size())-(8-z);j++) {
            int h=list[j],idx=1<<z;
            while (h) {
                int k=__builtin_ctz(h);
                if (basis[k]) { h^=basis[k]; idx^=repr[k]; }
                else {
                    basis[k]=h; repr[k]=idx; orig[z]=list[j];
                    self(self,j+1,z+1);
                    basis[k]=0;
                    break;
                }
            }
        }
    };
    visit(visit,0,0);
}
int span_words[16];
void inspect(int dim,int count) {
    ++spaces[dim];
    if (count<4+dim) return;
    int basis[16]={},rank=0;
    for (int i=0;i<(1<<dim);i++) for (int h:cls[span_words[i]]) {
        while (h) {
            int k=__builtin_ctz(h);
            if (basis[k]) h^=basis[k];
            else { basis[k]=h; ++rank; break; }
        }
    }
    if (rank!=4+dim) return;
    ++full[dim];
    if (dim==4) {
        vector<int> list;
        for (int i=0;i<16;i++) for (int h:cls[span_words[i]]) list.push_back(h);
        bases(list);
    }
}
// Canonical greedy basis in the quotient. Reject a trial x when its
// new coset contains an earlier available key (including zero).
void walk(int start,int dim,int count) {
    inspect(dim,count);
    if (dim==4) return;
    int z=1<<dim;
    for (int j=start;j<int(keys.size());j++) {
        int x=keys[j], total=count;
        bool ok=true;
        for (int l=0;l<z;l++) {
            int y=span_words[l]^x;
            if (y<x && !cls[y].empty()) { ok=false; break; }
            span_words[z+l]=y;
            total+=cls[y].size();
        }
        if (ok) walk(j+1,dim+1,total);
    }
}
int main() {
    linear_costs();
    for (int i=0;i<4;i++) for (int j=0;j<4;j++) slice[i^j]|=1<<(4*i+j);
    for (int x=1;x<=15;x++) for (int y=1;y<=15;y++) {
        int h=0;
        for (int i=0;i<4;i++) if (x>>i&1) h|=y<<(4*i);
        int u=h;
        for (int i=0;i<4;i++) if (u>>i&1) u^=slice[i];
        cls[u].push_back(h); left_mask[h]=x; right_mask[h]=y;
    }
    assert(cls[0].size()==1);
    for (int i=1;i<65536;i++) if (!cls[i].empty()) keys.push_back(i);
    walk(0,0,1);
    cout<<"dimension quotient_spaces full_preimages\n";
    for (int i=0;i<=4;i++) {
        cout<<i<<" "<<spaces[i]<<" "<<full[i]<<"\n";
        if (i<4) assert(!full[i]);
    }
    int best=64;
    long long total=0;
    for (int i=0;i<64;i++) if (hist[i]) {
        best=min(best,i);
        cout<<"adds="<<i<<" bases="<<hist[i]<<"\n";
        total+=hist[i];
    }
    int floor=find_if(outputs_only,outputs_only+64,[](long long n){return n!=0;})-outputs_only;
    assert(floor==19);
    cout<<"distinct_noninput_forms_plus_four_min="<<floor
        <<" attaining="<<outputs_only[floor]<<"\n";
    cout<<"rank8_schemes="<<total<<" best="<<best<<" lift_attempts="<<attempts
        <<" sign_assignments="<<signs_tested<<" integer_witness="<<found<<"\n";
    assert(found && best==19 && total==113568);
}
