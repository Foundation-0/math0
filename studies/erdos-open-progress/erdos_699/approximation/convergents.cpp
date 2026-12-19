#include <iostream>
#include <stdexcept>
#include <gmpxx.h>
using Z=mpz_class;
using namespace std;
long bands=0,tests=0,nearby=0,eligible=0;
Z pow2(int n) { return Z(1)<<n; }
void test(int g,int l,int r,int s,int d,int E,int T) {
    ++tests;
    Z H=pow2(3*E+8), Qmax=pow2(E+2*T+1)/g;
    Z N,M=(H*H*H*r*g << (3*E+d))/(2*s);
    mpz_root(N.get_mpz_t(),M.get_mpz_t(),3);
    Z margin=s*r+6*g*g*g*pow2(20);
    if(2*margin*Qmax*Qmax>=H*s*r) throw logic_error("Legendre bound");
    // Each remainder is |N*q-H*b| for the next convergent b/q.
    Z f=N,w=H,q0=0,q1=1,a,z,q;
    while(w!=0){
        mpz_fdiv_qr(a.get_mpz_t(),z.get_mpz_t(),f.get_mpz_t(),w.get_mpz_t());
        q=a*q0+q1;
        if(q>Qmax) break;
        if(z*r*s<=q*margin) {
            ++nearby;
            int t=mpz_scan1(q.get_mpz_t(),0);
            if(t<=T) {
                Z v=q>>t,u=v*g;
                int h=3*(E+t)+d;
                Z n=u<<h;
                if(h>=61 && n>Z("1000000000000000000000000") && 3*u*u*u<pow2(h)
                    && pow2(h)<=4096*u*u*u) {
                    ++eligible;
                    Z B=(N*q+H/2)/H;
                    if(B*B*B*s+l*B==r*v*v*(n/2-1)) {
                        cerr<<"surviving equation "<<n<<" "<<B<<endl;
                        throw runtime_error("further verification required");
                    }
                }
            }
        }
        swap(f,w); swap(w,z); swap(q1,q0); swap(q0,q);
    }
}
int main(int argc,char** argv){
    if(argc!=2) throw invalid_argument("max e");
    int stop=stoi(argv[1]);
    if(stop<20 || stop>12000) throw invalid_argument("range");
    for(int E=20;E<=stop;){
        int T=min(stop-E,(E-20)/6);
        ++bands;
        for(int g:{1,3}) for(int l:{1,3}) if(g*l<=3) {
            int limit=256*g*g*g*g*l*l*l;
            for(int r=1;r*r<=limit;++r) for(int s=1;r*r*s<=limit;++s) {
                if(r%2 ? s%8!=0 : r%4!=0) continue;
                if(g==3 && s%3!=0 && r%9!=0) continue;
                if(l==3 && r*s%3==0) continue;
                for(int d:{0,1,2}) test(g,l,r,s,d,E,T);
            }
        }
        cout<<E<<" "<<E+T<<" "<<tests<<" "<<nearby<<" "<<eligible<<endl;
        E+=T+1;
    }
    cout<<"h=61.."<<3*stop+2<<" bands="<<bands<<" tests="<<tests
        <<" near="<<nearby<<" eligible="<<eligible<<" survivors=0\n";
}
