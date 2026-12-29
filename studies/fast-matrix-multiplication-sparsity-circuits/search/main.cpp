#include "walk.hpp"
#include "lift.hpp"
#include <chrono>
using Clock=chrono::steady_clock;

static void counters(const Stats& st) {
    cout<<','<<st.flips<<','<<st.plus<<','<<st.reduced<<','<<st.linear<<','<<st.shears<<','<<st.reset;
}
static Scheme<T> direct(const vector<int>& target,Shape d){
    Scheme<T> s;
    for(int x=0;x<int(target.size());++x) if(target[x]){
        int i=x/d[2]/d[1],j=x/d[2]%d[1],k=x%d[2];
        s.push_back({T{unit(i)},T{unit(j)},T{unit(k)}});
    }
    return s;
}
int main(int argc,char** argv) try {
    if(argc!=7) throw runtime_error("usage: walk input output_prefix MMdimensions_or_000 seed steps2 steps3");
    Shape d,nm;
    auto s=readSeed(argv[1],d);
    string prefix=argv[2],fmt=argv[3];
    Word seed=stoull(argv[4]);
    int steps2=stoi(argv[5]),steps3=stoi(argv[6]);
    if(fmt.size()!=3) throw runtime_error("format");
    for(int j=0;j<3;++j) nm[j]=fmt[j]-'0';
    auto target=tensor(s,d,2);
    if(fmt!="000") {
        auto [a,b,c]=nm;
        if(a<=0 || b<=0 || c<=0 || d!=Shape{a*b,b*c,c*a}) throw runtime_error("shape mismatch");
        vector<int> mm(target.size());
        for(int i=0;i<a;++i) for(int j=0;j<b;++j) for(int k=0;k<c;++k)
            mm[flat(d,i*b+j,j*c+k,i*c+k)]=1;
        if(mm!=target) throw runtime_error("wrong matrix product");
    }
    Walk<B> w2(s,nm,seed);
    auto start=Clock::now();
    w2.run(steps2);
    auto middle=Clock::now();
    auto f2ticks=w2.stats.flips;
    w2.polish(128);
    if(tensor(w2.best,d,2)!=target) throw runtime_error("binary invariant");
    Lift a,b;
    auto signs=a.run(w2.best,d,target);
    bool fallback=signs.empty();
    if(fallback) signs=b.run(s,d,target);
    bool lifted=!signs.empty();
    if(!lifted) signs=direct(target,d);
    Walk<T> w3(signs,nm,seed+1);
    auto mid3=Clock::now();
    w3.run(steps3);
    auto stop=Clock::now();
    auto f3ticks=w3.stats.flips;
    w3.polish(32);
    if(tensor(w3.best,d,3)!=target) throw runtime_error("ternary invariant");
    bool integral=tensor(w3.best,d,0)==target;
    if(prefix!="-") {
        writeScheme(prefix+".f2",w2.best,d);
        writeScheme(prefix+".f3",w3.best,d);
        if(lifted) writeScheme(prefix+".lift",signs,d);
    }
    cout<<s.size()<<','<<weight(s)<<','<<w2.best.size()<<','<<weight(w2.best);
    counters(w2.stats);
    cout<<','<<a.status<<','<<a.rank<<','<<a.sat.size()<<','<<a.nodes<<','<<(fallback?b.status:"unused");
    cout<<','<<signs.size()<<','<<weight(signs)<<','<<w3.best.size()<<','<<weight(w3.best)<<','<<integral;
    counters(w3.stats);
    cout<<"\n";
    cerr<<f2ticks<<" "<<f3ticks<<" "<<chrono::duration_cast<chrono::nanoseconds>(middle-start).count()<<" "
        <<chrono::duration_cast<chrono::nanoseconds>(stop-mid3).count()<<"\n";
    return 0;
} catch(const exception& e) {
    cerr<<e.what()<<"\n"; return 1;
}
