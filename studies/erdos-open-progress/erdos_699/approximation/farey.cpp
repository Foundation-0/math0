// Verify an open interval contains no fraction with bounded denominator.
// Positive target x^3=t/w. Error bound err/scale.
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
using I=mpz_class;
using namespace std;
void ensure(bool b){ if(!b) throw runtime_error("failed rational bracket"); }
I cube(const I& n){ return n*n*n; }
I root(const I& n){ I r; mpz_root(r.get_mpz_t(),n.get_mpz_t(),3); return r; }
long exact=0, irrational=0;
void check(const I& t,const I& w,const I& err,const I& scale,const I& Q){
    I m=root(t),n=root(w);
    if(cube(m)==t && cube(n)==w){
        ++exact;
        ensure(scale>err*n*Q);
        return;
    }
    ++irrational;
    I h=scale*scale, X=root(t*cube(h)/w);
    I a=0,b=1,c=1,d=0, low=X,high=h;
    while (b+d<=Q) {
        if(low>high) {
            I k=(low-1)/high;
            if (d && k*d>Q-b) k=(Q-b)/d;
            a+=k*c; b+=k*d; low-=k*high;
        } else {
            I k=high/low;
            if(k*b>Q-d) k=(Q-d)/b;
            c+=k*a; d+=k*b; high-=k*low;
            ensure(high>0 || b+d>Q);
        }
    }
    ensure(b>0 && d>0 && b*c-a*d==1 && b+d>Q);
    ensure(w*cube(c)>=t*cube(d));
    ensure(w*cube(scale*a+err*b)<t*cube(scale*b));
}
int main(){
    for(int e=20;e<=1200;){
        int end=std::min(1200,e+(e-20)/7);
        for(int g=1;g<4;g+=2) for(int l=1;l<=3/g;l+=2) {
            long D=256*l*l*l*g*g*g*g;
            for(int s=1;s<=D;++s) for(int r=1;r*r*s<=D;++r) {
                if(r%4 && s%8) continue;
                if(g==3 && (s%3 && r%9)) continue;
                if(l==3 && (r*s)%3==0) continue;
                for(int i=0;i<3;++i) {
                    I t=I(g*r)<<(3*e+i),w=2*s,z=gcd(t,w);
                    check(t/z,w/z,6*4096*g*g*g,I(r*s)<<(3*e),
                          (I(2)<<(2*end-e))/g);
                }
            }
        }
        cout<<e<<" "<<end<<" "<<exact<<" "<<irrational<<endl;
        e=end+1;
    }
}
