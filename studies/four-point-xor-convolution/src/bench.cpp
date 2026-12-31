// Batched AoS tiles. No fast-math or source-level machine intrinsics.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <type_traits>
#include <vector>
using namespace std;
template<class T> using Tile=array<T,4>;
template<class T> Tile<T> direct(Tile<T> x,Tile<T> y) {
    auto [a,b,c,d]=x; auto [e,f,g,h]=y;
    return {a*e+b*f+c*g+d*h,a*f+b*e+c*h+d*g,
            a*g+b*h+c*e+d*f,a*h+b*g+c*f+d*e};
}
template<class T> Tile<T> lifted(Tile<T> x,Tile<T> y) {
    auto [a,b,c,d]=x; auto [e,f,g,h]=y;
    T ac=a+c,ad=a-d,bc=b-c,acd=ac-d,alt=acd-b;
    T ef=e+f,fg=f+g,gh=g+h,eg=e+g,all=ef+gh;
    T s=b*e+a*fg+acd*h,t=bc*ef-s,u=s-ad*gh,v=ac*all,w=alt*eg;
    return {t+v,u,w-t-alt*all,v-u-w};
}
template<class T> Tile<T> walsh(Tile<T> x) {
    auto [a,b,c,d]=x;
    T p=a+b,q=a-b,r=c+d,s=c-d;
    return {p+r,q+s,p-r,q-s};
}
template<class T> Tile<T> spectral(Tile<T> x,Tile<T> y) {
    x=walsh(x); y=walsh(y);
    for (int i=0;i<4;i++) x[i]*=y[i];
    x=walsh(x);
    for (auto& v:x) v/=4;
    return x;
}
// Split-complex ring, j^2=+1. Gauss trick uses three products.
template<class T> struct Pair {
    T a,b;
    Pair operator+(Pair v) const {return {a+v.a,b+v.b};}
    Pair operator-(Pair v) const {return {a-v.a,b-v.b};}
    Pair operator*(Pair v) const {
        T p=a*v.a+b*v.b;
        return {p,(a+b)*(v.a+v.b)-p};
    }
};
template<class T> Tile<T> gauss(Tile<T> x,Tile<T> y) {
    Pair<T> a{x[0],x[1]}, b{x[2],x[3]}, c{y[0],y[1]}, d{y[2],y[3]};
    auto r=a*c+b*d,s=(a+b)*(c+d)-r;
    return {r.a,r.b,s.a,s.b};
}
template<class T> Tile<T> strassen(Tile<T> x,Tile<T> y) {
    // First row of [[a,b],[b,a]] [[c,d],[d,c]].
    // Strassen M3=M4. M2,M6 do not feed either requested entry.
    Pair<T> a{x[0],x[1]}, b{x[2],x[3]}, c{y[0],y[1]}, d{y[2],y[3]};
    auto m1=(a+a)*(c+c),m3=a*(d-c),m5=(a+b)*c,m7=(b-a)*(c+d);
    auto r=m1+m3-m5+m7,s=m3+m5;
    return {r.a,r.b,s.a,s.b};
}
template<class T,auto kernel>
[[gnu::noinline]] void batch(const Tile<T>* __restrict a,const Tile<T>* __restrict b,
                              Tile<T>* __restrict c,int n) {
    for (int i=0;i<n;i++) c[i]=kernel(a[i],b[i]);
}
template<class T> void run() {
    constexpr int n=1024,reps=2048,rounds=11;
    using F=void (*)(const Tile<T>*,const Tile<T>*,Tile<T>*,int);
    F funcs[]={batch<T,direct<T>>,batch<T,gauss<T>>,batch<T,strassen<T>>,
               batch<T,spectral<T>>,batch<T,lifted<T>>};
    const char* names[]={"direct","Gauss2","StrassenPair","WalshDiv4","lifted"};
    vector<Tile<T>> a(n),b(n),c(n),ref(n);
    mt19937 gen(2727);
    for (auto* xs:{&a,&b}) for (auto& tile:*xs) for (T& x:tile) x=T(int(gen()%255)-127);
    for (int i=0;i<n;i++) ref[i]=direct(a[i],b[i]);
    vector<double> times[5];
    double checksum=0;
    for (int trial=-1;trial<rounds;trial++) for (int j=0;j<5;j++) {
        int idx=(j+trial+5)%5;
        auto fn=funcs[idx];
        auto start=chrono::steady_clock::now();
        for (int r=0;r<reps;r++) {
            fn(a.data(),b.data(),c.data(),n);
            asm volatile("" : : "r"(c.data()) : "memory");
        }
        auto end=chrono::steady_clock::now();
        assert(c==ref);
        for (auto tile:c) for (auto x:tile) checksum+=x;
        if (trial>=0) times[idx].push_back(chrono::duration<double,nano>(end-start).count()/(reps*n));
    }
    cout<<(is_integral_v<T>?"int32":"fp64")<<" tiles="<<n<<" reps="<<reps<<" rounds="<<rounds
        <<" exact_checks_per_method="<<n*4<<" checksum="<<int64_t(checksum)<<"\n";
    cout<<"method median_ns/tile min max median_Mtiles/s\n";
    for (int j=0;j<5;j++) {
        auto& v=times[j]; sort(v.begin(),v.end());
        double t=v[rounds/2];
        cout<<fixed<<setprecision(3)<<names[j]<<" "<<t<<" "<<v.front()<<" "<<v.back()<<" "<<1000/t<<"\n";
    }
}
int main() { run<int32_t>(); run<double>(); }
