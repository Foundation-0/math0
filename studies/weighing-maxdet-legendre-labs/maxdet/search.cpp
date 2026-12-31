// Single-threaded exact maximization experiments, g++ -std=c++20 -O3 -march=native.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using Z = mpz_class;
using Mat = vector<vector<int>>;
using I = __int128_t;
static mt19937_64 rng(20261229);
static Mat source[46];
static Z record[46];
static Z largest;
static unsigned long moves, flips, rank2test, tested;

static void check(bool ok) { if (!ok) throw logic_error("invariant failed"); }
static Z powi(int n, int a) { Z z; mpz_ui_pow_ui(z.get_mpz_t(), n, a); return z; }
static Z exact(const Z& a, const Z& b) {
    check(mpz_divisible_p(a.get_mpz_t(), b.get_mpz_t()));
    Z val;
    mpz_divexact(val.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return val;
}

struct State {
    int n;
    Mat m;
    Z d = 1;
    vector<vector<Z>> a;
    // Fraction-free Gauss-Jordan gives d = +/- det m and m a = d I.
    State(const Mat& x): n(x.size()), m(x), a(n, vector<Z>(2*n)) {
        for (int i=0;i<n;i++) {
            for (int j=0;j<n;j++) a[i][j]=x[i][j];
            a[i][i+n]=1;
        }
        for (int k=0;k<n;k++) {
            int p=k;
            while (p<n && !a[p][k]) ++p;
            if (p==n) { d=0; return; }
            swap(a[p],a[k]);
            for(int i=0;i<n;i++) if(i!=k) {
                for(int j=k+1;j<2*n;j++)
                    a[i][j]=exact(a[i][j]*a[k][k]-a[i][k]*a[k][j],d);
            }
            d=a[k][k];
        }
        for (auto& row:a) row.erase(row.begin(),row.begin()+n);
    }
    void validate() const {
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            Z v=0;
            for(int k=0;k<n;k++) v+=m[i][k]*a[k][j];
            check(v==(i==j?d:0));
        }
    }
    void observe() const {
        ++tested;
        if(abs(d)>largest) largest=abs(d);
        if(abs(d)>record[n]) {
            ofstream out("candidate_"+to_string(n)+".txt");
            out << n << ' ' << abs(d) << '\n';
            for(auto& row:m) { for(int s:row) out<<(s>0?'+':'-'); out<<'\n'; }
            out.close();
            throw logic_error("strict improvement saved for independent verification");
        }
    }
    // Sherman-Morrison on d and d*m^{-1}, using the old row and column.
    void flip(int i,int j) {
        int delta=-2*m[i][j];
        Z e=d+delta*a[j][i];
        check(e!=0);
        auto row=a[j];
        for(int u=0;u<n;u++) {
            Z coef=delta*a[u][i];
            for(int v=0;v<n;v++) a[u][v]=exact(e*a[u][v]-coef*row[v],d);
        }
        m[i][j]*=-1; d=e;
        ++moves;
        observe();
    }
    void optimize() {
        observe();
        if(!d) return;
        for(int step=0;step<4*n;step++) {
            Z best=abs(d);
            int r=-1,c=-1;
            for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
                Z next=abs(d-(2*m[i][j])*a[j][i]);
                ++flips;
                if (next>best) {best=next;r=i;c=j;}
            }
            if(r<0) break;
            flip(r,c);
        }
        validate();
    }
    // For any pair of rows p,q, project each coordinate k to the two
    // inverse columns. The signed sums form a planar zonotope.
    void replace_two() const {
        Z g=abs(d);
        for(auto& row:a) for(auto& v:row) mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),v.get_mpz_t());
        Z den=exact(abs(d),g);
        check(den<(Z(1)<<55));
        I D=den.get_si();
        long b[45][45];
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            Z num=exact(a[i][j],g);
            check(abs(num)<(Z(1)<<55));
            b[i][j]=num.get_si();
        }
        for(int trans=0;trans<2;trans++) {
            if(trans) for(int i=0;i<n;i++) for(int j=0;j<i;j++) swap(b[i][j],b[j][i]);
            for(int p=0;p<n;p++) for(int q=0;q<p;q++) {
                I best=0;
                for(int t=0;t<n;t++) {
                    I h=b[t][p],k=b[t][q],x=0,y=0;
                    if(!h && !k) continue;
                    // Consider a normal infinitesimally clockwise from
                    // (-k,h), up to global negation. This visits every vertex.
                    for(int j=0;j<n;j++) {
                        I u=b[j][p],v=b[j][q],z=h*v-k*u;
                        int s=(z>0 || (z==0 && h*u+k*v>0)) ? 1 : -1;
                        x+=s*u; y+=s*v;
                    }
                    I value=0;
                    for(int j=0;j<n;j++) {
                        I z=x*b[j][q]-y*b[j][p];
                        value+=(z<0 ? -z:z);
                    }
                    if(value>best) best=value;
                }
                check(best==D*D);
                ++rank2test;
            }
        }
    }
};

struct Stats {
    unsigned long tested=0, better=0, possible=0;
    Z threshold;
    Stats(int n):threshold(record[n]*record[n]){}
    // Enumerate integer partitions with uniform signed within-block correction.
    void gram(int n,int left,int lo,int base,int edge,int cross,int count,Z prod,Z sum) {
        if(!left) {
            ++tested;
            Z det=powi(base,n-count)*(prod+cross*sum);
            if(det>threshold) {
                ++better;
                if(mpz_divisible_2exp_p(det.get_mpz_t(),2*(n-1))
                   && mpz_perfect_square_p(det.get_mpz_t())) ++possible;
            }
            return;
        }
        for(int m=lo;m<=left;m++) {
            int f=base+edge*m;
            if (f<=0 && cross<0) break;
            gram(n,left-m,m,base,edge,cross,count+1,prod*f,sum*f+prod*m);
        }
    }
};

// PAF complement hash search for the Ehlich-Wojtas two-circulant Gram.
static string two_circulant(int n) {
    int m=n/2;
    for(int r=1;r<=m;r+=2) for(int s=r;s<=m;s+=2) {
        if (r*r+s*s!=2*n-2) continue;
        unordered_map<string,unsigned> seen;
        for(int h=0;h<2;h++) {
            int wt=(m-(h?s:r))/2;
            for(unsigned mask=0;mask<(1u<<m);mask++) {
                if(popcount(mask)!=wt) continue;
                string key;
                for(int k=1;k<=m/2;k++) {
                    unsigned y=((mask<<k)|(mask>>(m-k)))&((1u<<m)-1);
                    int v=m-2*popcount(mask^y);
                    key.push_back(char(64+(h?2-v:v)));
                }
                if (!h) { seen.emplace(key,mask); continue; }
                auto it=seen.find(key);
                if(it==seen.end()) continue;
                unsigned aa=it->second, bb=mask;
                Mat x(n, vector<int>(n));
                for(int i=0;i<m;i++) for(int j=0;j<m;j++) {
                    int k=(j-i+m)%m;
                    x[i][j]=x[j+m][i+m]=1-2*int((aa>>k)&1);
                    x[i][j+m]=1-2*int((bb>>k)&1);
                    x[j+m][i]=-x[i][j+m];
                }
                for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
                    int dot=inner_product(x[i].begin(),x[i].end(),x[j].begin(),0);
                    check(dot==(i==j?n:i/m==j/m?2:0));
                }
                State st(x);
                st.observe();
                check(abs(st.d)==record[n]);
                return to_string(aa)+"+"+to_string(bb);
            }
        }
    }
    for(int r=1;r<=m;r+=2) for(int s=r;s<=m;s+=2) check(r*r+s*s!=2*n-2);
    return "sum_of_squares_impossible";
}

static Mat border(int n) {
    if(n%4==3) {
        Mat x=source[n+1];
        shuffle(x.begin(),x.end(),rng);
        x.pop_back();
        int j=rng()%(n+1);
        for(auto& row:x) row.erase(row.begin()+j);
        return x;
    }
    int m=n-n%4;
    Mat x=source[m];
    shuffle(x.begin(),x.end(),rng);
    // Orrick-Solomon section 3. First three rows have product +1 in each column.
    for(int j=0;j<m;j++) {
        int s=x[0][j]*x[1][j]*x[2][j];
        for(auto& row:x) row[j]*=s;
    }
    int excess=0;
    for(auto& row:x) {
        int w=accumulate(row.begin(),row.end(),0);
        if(w<0) for(int& val:row) val*=-1;
        excess+=abs(w);
    }
    for(int j=0;j<m;j++) if(x[0][j]==1 && x[1][j]==1 && x[2][j]==1)
        for(int i=3;i<m;i++) x[i][j]*=-1;
    for(auto& row:x) row.insert(row.begin(),-1);
    x.insert(x.begin(),vector<int>(m+1,1));
    State base(x);
    check(abs(base.d)==powi(m,m/2-1)*(2*m+excess));
    if(n==m+1) base.observe();
    else check(abs(base.d)<=record[m+1]);
    if (n==m+2) {
        for(auto& row:x) row.push_back(rng()%2 ? 1:-1);
        x.push_back(vector<int>(n));
        for(int& val:x.back()) val=rng()%2 ? 1:-1;
    }
    return x;
}

int main() {
    for(int n=1;n<=45;n++) {
        int order;
        cin>>order>>record[n];
        check(n==order);
        for(int i=0;i<n;i++) {
            string row; cin>>row;
            check(int(row.size())==n);
            vector<int> r;
            for(char c:row) {check(c=='+'||c=='-'); r.push_back(c=='+'?1:-1);}
            source[n].push_back(r);
        }
    }
    cout<<"n,record,row_or_column_pairs,gram_partitions,larger_gram,pass_square,EW_masks,restarts,observed,flip_scores,accepted_flips,search_peak\n";
    for(int n=1;n<=45;n++) {
        moves=flips=rank2test=tested=0;
        State st(source[n]); st.validate();
        check(abs(st.d)==record[n]);
        st.replace_two();
        check(rank2test==unsigned(n*(n-1)));
        Stats stats(n);
        largest=0;
        string ew="-";
        int runs=0;
        if(n>=19 && n%4!=0) {
            if(n%4==1) {
                for(int s:{-4,4}) stats.gram(n,n,1,n-1-s,s,1,0,1,0);
            } else if(n%4==3) stats.gram(n,n,1,n-3,4,-1,0,1,0);
            else ew=two_circulant(n);
            // Retain the exact two-circulant search result if available.
            for(int trial=0;trial<64;trial++) {
                Mat x=trial%2 ? border(n) : source[n];
                int changes=trial%2 ? trial%9 : 2+(rng()%(n+2));
                while(changes--) x[rng()%n][rng()%n]*=-1;
                State a(x); a.optimize(); ++runs;
            }
        }
        cout<<n<<','<<record[n]<<','<<rank2test<<','<<stats.tested<<','<<stats.better<<','
            <<stats.possible<<','<<ew<<','<<runs<<','<<tested<<','<<flips<<','<<moves<<','<<largest<<endl;
    }
}
