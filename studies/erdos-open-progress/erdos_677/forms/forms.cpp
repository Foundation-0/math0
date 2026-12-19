// Lattice reduction is heuristic. Only the final integer test is trusted.
#include <gmpxx.h>
#include <array>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <vector>
#include <set>
#include <algorithm>
using namespace std;
using Z=mpz_class;
using Vec=array<Z,3>;
using Mat=array<Vec,3>;
using I=long;
using Row=array<I,3>;
using Small=array<Row,3>;
using Wide=__int128_t;
Z two(int t){return Z(1)<<t;}
Z power(const Z &x,int k){Z y; mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),k);return y;}
Z root(int k,int u,int v,int p){
    Z n=two(k*p)*u/v,r;
    mpz_root(r.get_mpz_t(),n.get_mpz_t(),k);
    return r;
}
Mat mul(const Mat &A,const Mat &B){
    Mat C{};
    for(int i=0;i<3;++i)for(int j=0;j<3;++j)for(int l=0;l<3;++l)
        mpz_addmul(C[i][j].get_mpz_t(),A[i][l].get_mpz_t(),B[l][j].get_mpz_t());
    return C;
}
Wide dot(const Row &a,const Row &b){
    Wide z=0;for(int i=0;i<3;++i)z+=Wide(a[i])*b[i];return z;
}
void subtract(Row &a,I n,const Row &b){
    for(int i=0;i<3;++i){
        Wide z=Wide(a[i])-Wide(n)*b[i];
        if(z<-(Wide(1)<<59)||z>(Wide(1)<<59))throw runtime_error("reduction overflow");
        a[i]=I(z);
    }
}
Mat leaf(Small A){
    Small U{{{1,0,0},{0,1,0},{0,0,1}}};
    for(int steps=0;;steps++){
        if(steps>500)throw runtime_error("reduction steps");
        Wide norm[3];
        for(int i=0;i<3;++i){
            norm[i]=dot(A[i],A[i]);
            if(!norm[i])throw runtime_error("precision");
            for(int j=i;j && norm[j]<norm[j-1];--j){
                swap(A[j],A[j-1]);swap(U[j],U[j-1]);swap(norm[j],norm[j-1]);
            }
        }
        bool changed=false;
        for(int i=1;i<3;++i)for(int j=i-1;j>=0;--j){
            Wide z=dot(A[i],A[j]),w=norm[j];
            if(z+z<=w && z+z>=-w)continue;
            I q=I((z+(z>0?w/2:-w/2))/w);
            subtract(A[i],q,A[j]);subtract(U[i],q,U[j]);
            norm[i]=dot(A[i],A[i]);changed=true;
        }
        if(!changed){
            for(I e:{-1,1})for(I f:{-1,1}){
                Row t=A[2];subtract(t,e,A[0]);subtract(t,f,A[1]);
                if(dot(t,t)<norm[2]){
                    A[2]=t;norm[2]=dot(t,t);subtract(U[2],e,U[0]);subtract(U[2],f,U[1]);changed=true;
                }
            }
        }
        if(!changed)break;
    }
    Mat T{};
    for(int i=0;i<3;++i)for(int j=0;j<3;++j)T[i][j]=U[i][j];
    return T;
}
constexpr int guard=56;
// A is scaled by 2^(3h+guard). Increase the relative weight of
// the first column by 2^(3h). Return the accumulated row operations.
Mat reduce_forms(const Mat &A,int h){
    if(h<=11){
        Small B{};
        for(int i=0;i<3;++i)for(int j=0;j<3;++j){
            Z w=A[i][j]>>(guard-16+(j?3*h:0));
            if(abs(w)>two(59))throw runtime_error("short input");
            B[i][j]=w.get_si();
        }
        return leaf(B);
    }
    int l=h/2,r=h-l;
    Mat C{};
    for(int i=0;i<3;++i)for(int j=0;j<3;++j)C[i][j]=A[i][j]>>(3*r);
    Mat U=reduce_forms(C,l);
    Mat B=mul(U,A);
    for(auto &v:B)for(int j=0;j<3;++j)v[j]>>=(j?4*l:l);
    return mul(reduce_forms(B,r),U);
}
struct Slope{
    int k,prec;
    Z R,v,w,beta;
    Slope(int k0,const Z &alpha,int P):k(k0),prec(P),R(two(P)),v(alpha),
         w((v*v)>>P),beta(((v+two(2*P)/v)*(k*k-1))>>1){}
    bool excludes(int s,int t,const Vec &z)const{
        const Z &a=z[0], &b=z[1],&d=z[2];
        Z gap=(b*beta)&(R-1);
        if(2*gap>R)gap=R-gap;
        Z eps=abs(a*R+b*v+d*w)+abs(b)+(2*k+1)*abs(d);
        Z cost=((3*eps)<<(2*t))+2*k*k*abs(b)
              + ((6*power(Z(k),6)*(abs(b)+abs(d)))<<(prec-2*s));
        return gap>cost;
    }
};
int certify(int k,int u,int v,int end,ostream &out){
    int s=64,P=3*(end+16)+guard,count=0;
    Z alpha=root(k,u,v,P);
    while(s<end){
        int t=min(end,2*s-48);
        bool ok=false;
        for(int h=t+6;h<=t+16 && !ok;h+=2){
            int p=3*h+guard;
            Slope a(k,alpha>>(P-p),p);
            Mat B{{{a.R,Z(0),Z(0)},{a.v,a.R,Z(0)},{a.w,Z(0),a.R}}};
            Mat U=reduce_forms(B,h);
            for(const auto &row:U)if(a.excludes(s,t,row)){
                out<<k<<' '<<u<<' '<<v<<' '<<s<<' '<<t<<' '<<p<<' '<<row[0].get_str(16)<<' '<<row[1].get_str(16)<<' '<<row[2].get_str(16)<<'\n';
                ok=true;count++;break;
            }
        }
        if(!ok)throw runtime_error("no form at "+to_string(s));
        s=t;
    }
    return count;
}
#include "ratios.hpp"
int main(int argc,char **argv){
    if(argc!=4)return 2;
    int k=stoi(argv[1]),end=stoi(argv[2]);
    if(k<8 || k>22 || end<=64 || end>10000000)return 2;
    ofstream out(argv[3]);
    out.exceptions(ios::badbit|ios::failbit);
    auto r=ratios(k);
    for(auto [u,v]:r){
        cerr<<k<<" "<<u<<"/"<<v<<" "<<flush;
        int count=certify(k,u,v,end,out);
        cerr<<count<<endl;
    }
    out.close();
    cout<<"k="<<k<<" ratios="<<r.size()<<" centered_exponents=[64,"<<end<<"]\n";
}
