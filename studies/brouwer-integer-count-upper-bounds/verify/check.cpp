// C++17. GMP holds the convolution coefficients and the final signed margin.
#include <algorithm>
#include <array>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using Point = std::array<int, 4>;
using std::string;
using std::vector;

static void check(bool ok) {
    if (!ok) throw std::runtime_error("bad certificate");
}

static Z number(const string& s, bool signed_value=false) {
    check(!s.empty() && s.size() <= 150);
    Z v(s, 10);
    check(v.get_str() == s && (signed_value || v >= 0));
    return v;
}

static int small(const string& s) {
    Z v=number(s);
    check(v<=10000000);
    return static_cast<int>(v.get_si());
}

static Z product(int n, int k) {
    Z z=1;
    for (int u=0; u<k; ++u) z *= n-u;
    return z;
}

static vector<Z> polynomial(int q, int n, int w, int x) {
    int top=w ? w : n;
    vector<Z> a(top+1);
    a[0]=1;
    if (w==0) {
        // Multiply the one-coordinate generating factors.
        for (int i=0; i<n; ++i)
            for (int k=i+1; k>0; --k) a[k] += (i<x ? q-1 : -1)*a[k-1];
        for (int k=1; k<=n; ++k) a[k] *= product(k,k);
    } else {
        // Exponential generating functions of equal and crossed pairs.
        // Their k-th derivatives at zero count oriented pair selections.
        vector<Z> eq(x+1,1), cross(w-x+1,1);
        for (int i=1; i<=x; ++i)
            eq[i]=eq[i-1]*(x-i+1)*(n-2*w+x-i+1);
        for (int j=1; j<=w-x; ++j)
            cross[j]=-cross[j-1]*(w-x-j+1)*(w-x-j+1);
        for (int i=0; i<=x; ++i) {
            Z bin=1;
            for (int j=0; j<=w-x; ++j) {
                if (i+j>0) a[i+j] += bin*eq[i]*cross[j];
                bin=bin*(i+j+1)/(j+1);
            }
        }
    }
    return a;
}

static void verify(std::istream& file, std::istream& targets) {
    std::map<Point,int> known;
    string line, ref;
    while (std::getline(targets,ref)) {
        check(bool(std::getline(file,line)) && !file.eof() && line.size()<4096);
        std::istringstream stream(line);
        vector<string> f;
        string token;
        while (std::getline(stream,token,' ')) f.push_back(token);
        check(f.size()>=8 && line.back()!=' ');
        check(f[0]+"\t"+f[1]+"\t"+f[2]+"\t"+f[3]+"\t"+f[4]+"\t"+f[5]==ref);
        int q=small(f[0]), n=small(f[1]), d=small(f[2]), w=small(f[3]);
        int old=small(f[4]), b=small(f[5]), m=b+1;
        check(2<=q && q<=5 && d>=1 && d<=n && n<=64 && b<old);
        check(!w || (q==2 && w>1 && w*2<=n && d%2==0 && d<=2*w));
        check(!known.count({q,n,d,w}));
        std::ostringstream result;
        for (int i=0; i<7; ++i) result<<f[i]<<' ';
        if (f[6]=="S") {
            check(f.size()==8);
            int s=small(f[7]);
            check(s<=1 && (w || !s));
            int prior=known.at({q,n-1,d,w-s});
            check(b==(w ? prior*n/(s ? w : n-w) : q*prior));
            result<<s<<' '<<prior;
        } else {
            bool nested=f[6]=="N";
            check((nested || f[6]=="D") && f.size()>=13 && f.size()%2==1);
            int r=small(f[7]), top=w ? w : n;
            Z A=0, B=0, u=0, v=0;
            if (nested) {
                check(f.size()>=17 && w>r);
                A=number(f[8]); B=number(f[9]); u=number(f[10]); v=number(f[11],true);
                int z=small(f[12]), p=n-r, y=w-r;
                Z g=A*y*y-B*p;
                check(A>0 && B>0 && g>0 && z<=1500 && g*(2*z+p)>u*p);
                if (z) check(g*(2*z-2+p)<=u*p);
                // Exhaust all possible loads, including the finite proof prefix.
                for (int e=0; e<=std::max(m,z+p); ++e) {
                    int j=e*y/p;
                    Z moment=Z(2*j+1)*e*y-Z(j)*(j+1)*p;
                    check(A*moment >= B*e*e+u*e+v);
                }
                f.erase(f.begin()+8,f.begin()+12);
                f[8]="0";
            }
            int t=small(f[8]);
            check(1<=r && r<=top);
            Z c=number(f[9]), cap=number(f[10],true);
            check(c>0);
            vector<Z> coef(top+1);
            int last=0;
            for (size_t i=11; i<f.size(); i+=2) {
                int k=small(f[i]);
                check(last<k && k<=top);
                last=k;
                coef[k]=number(f[i+1]);
                check(coef[k]>0);
            }
            Z slots=product(n,r);
            if (w==0) for (int j=0;j<r;++j) slots*=q;
            Z used=product(top,r)*m;
            if (!nested) check(used/slots==t);
            Z low=c*((2*t+1)*used-slots*t*(t+1));
            if (nested) low=c*(u*used+v*slots);
            if (w==0 && q==2 && m%2)
                for (int k=1;k<=n;++k) low+=product(n,k)*coef[k];
            Z diag;
            bool tight=false;
            for (int x=top; x>=0; --x) {
                if (x<top && (w?2:1)*(top-x)<d) continue;
                vector<Z> a=polynomial(q,n,w,x);
                Z z=product(x,r)*c;
                if (nested) z*=A*(x-r)-B;
                for (int k=1; k<=top; ++k) z+=a[k]*coef[k];
                if (x==top) diag=z;
                else {
                    check(z<=cap);
                    if (z==cap) tight=true;
                }
            }
            Z surplus=low-m*(diag+b*cap);
            check(tight && surplus>0);
            result<<diag<<' '<<cap<<' '<<surplus;
        }
        known[{q,n,d,w}]=b;
        std::cout<<result.str()<<'\n';
    }
    check(!known.empty() && !std::getline(file,line) && file.eof());
}

int main(int argc, char** argv) {
    try {
        check(argc==2);
        std::ifstream file(argv[1]), targets("targets.tsv");
        check(file.good() && targets.good());
        verify(file,targets);
        return 0;
    } catch (const std::exception&) {
        return 1;
    }
}
