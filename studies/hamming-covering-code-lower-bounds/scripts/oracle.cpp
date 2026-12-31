// g++ -std=c++20 -O3 -march=native scripts/oracle.cpp -o <executable>
// This checker uses incidence masks and enumerates prefix error supports.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
using namespace std;

using Key = array<int,3>;
using Wide = __uint128_t;
static void check(bool ok, const string &why) {
    if (!ok) throw runtime_error(why);
}

// The snapshot has one flat, numeric object per line.
static map<Key,int> previous(const string &path) {
    ifstream input(path);
    string s;
    map<Key,int> records;
    check(bool(getline(input,s)) && s=="[","snapshot header");
    while (getline(input,s) && s!="]") {
        for (char &c:s)
            if (string("{}\":,").find(c)!=string::npos) c=' ';
        istringstream in(s);
        string name;
        int value;
        map<string,int> fields;
        int best=0;
        while (in>>name) {
            check(bool(in>>value) && value>0,"snapshot number");
            check(fields.emplace(name,value).second,"duplicate field");
            if (name!="q" && name!="n" && name!="R" && name!="baseline")
                best=max(best,value);
        }
        check(fields.at("baseline")==best && fields.at("keri")<=best,"snapshot maximum");
        Key k{fields.at("q"),fields.at("n"),fields.at("R")};
        check(records.emplace(k,best).second,"repeated baseline");
    }
    check(s=="]" && !getline(input,s),"snapshot trailer");
    return records;
}
static int contribution(bool left, bool right) {
    return left && right ? 2 : left || right ? 3 : 0;
}
static long long profiles=0;
static int residual(int q,int L,int H) {
    int best=q*H;
    for(int deleted=0;deleted<q;++deleted) {
        int side=q-deleted, deficit=0;
        for(int a=0;a<=side;++a) for(int b=0;b<=side;++b) {
            // Tally the four rectangles of a plane through one symbol.
            int bill=0;
            for(int j=0;j<side;++j) for(int k=0;k<side;++k)
                bill+=contribution(j<a,k<b);
            deficit=max(deficit,bill-2*L*max(a,b));
            ++profiles;
        }
        int allowance=(deficit+1)/2;
        best=min(best,side*side*side-side*allowance+deleted*H);
    }
    return best;
}
int main(int argc,char **argv) try {
    check(argc==3,"usage: oracle bounds.tsv baselines.json");
    auto expected=previous(argv[2]);
    for (int mask=0;mask<8;++mask) {
        int bill=0;
        for(int i=0;i<3;++i)
            bill+=contribution(mask&(1<<i),mask&(1<<((i+1)%3)));
        check(bill+(mask==0 ? 6:0)>=6,"triple charge");
    }
    ifstream data(argv[1]);
    string line;
    check(bool(getline(data,line)) && line=="q\tn\tR\tprevious\tlower\tL\tH\tD","table header");
    int rows=0, patterns=0;
    while(getline(data,line)) {
        istringstream row(line);
        int q,n,r,old,claimed,L,H,D;
        string extra;
        check(bool(row>>q>>n>>r>>old>>claimed>>L>>H>>D) && !(row>>extra),"bad table line");
        Key k{q,n,r};
        check(expected.at(k)==old && claimed>old,"baseline or strict inequality");
        expected.erase(k);
        // These limits keep plane arithmetic in int. Even with 2^8 supports,
        // the largest comparison below is below 2^8 * 20^8 * 10000 * 2^31.
        check(q>=5 && q<=21 && n>=5 && n<=11 && r>=2 && r<=5 && n>=r+3,"parameters");
        check(0<L && L<=63 && 0<H && H<=1400 && 0<D && D<=10000,"weights");
        check(residual(q,L,H)==D,"cubic section value");
        Wide mass=0, demand=D;
        for(int i=0;i<n-3;++i) demand*=q;
        for(unsigned mask=0;mask<(1u<<(n-3));++mask) {
            int budget=r-popcount(mask);
            Wide weight=budget<0 ? 0 : budget==0 ? 1 : budget==1 ? L : budget==2 ? H : D;
            for(unsigned bits=mask;bits;bits&=bits-1) weight*=q-1;
            mass+=weight;
            ++patterns;
        }
        check((claimed-1)*mass<demand && demand<=claimed*mass,"threshold");
        ++rows;
    }
    check(data.eof() && expected.empty() && rows==116,"incomplete table");
    cout<<"C++ PASS  "<<rows<<" strict bounds, 8 masks, "<<profiles
        <<" degree pairs, "<<patterns<<" error supports\n";
    return 0;
} catch(const exception &e) {
    cerr<<"FAIL  "<<e.what()<<"\n";
    return 1;
}
