// Independent witness check by intersections and by uniqueness of four-subsets.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Row = array<int,7>;

static void require(bool ok, const string &what) {
    if (!ok) throw runtime_error(what);
}

static int check(int n, int expected, int old) {
    ifstream file("data/code"+to_string(n)+".txt",ios::binary);
    require(file.good(),"cannot open witness");
    vector<Row> rows;
    vector<bool> occupied(1u<<24,false);
    string line;
    int subsets=0;
    while (getline(file,line)) {
        require(!file.eof() && int(line.size())==n,"width or missing newline");
        Row r{};
        int k=0;
        for (int i=0;i<n;++i) {
            require(line[i]=='0' || line[i]=='1',"alphabet");
            if (line[i]=='1') {
                require(k<7,"excess weight");
                r[k++]=i;
            }
        }
        require(k==7,"low weight");
        for (int a=0;a<4;++a) for (int b=a+1;b<5;++b)
            for (int c=b+1;c<6;++c) for (int d=c+1;d<7;++d) {
                int id=(((r[a]*64+r[b])*64+r[c])*64+r[d]);
                require(!occupied[id],"repeated four-subset");
                occupied[id]=true;
                ++subsets;
            }
        rows.push_back(r);
    }
    require(file.eof() && !file.bad(),"file read");
    require(int(rows.size())==expected && expected>old,"cardinality");
    require(subsets==35*expected,"subset count");
    array<int64_t,8> hist{};
    for (int i=0;i<expected;++i) for (int j=0;j<i;++j) {
        int a=0,b=0,common=0;
        while (a<7 && b<7) {
            if (rows[i][a]==rows[j][b]) {++a; ++b; ++common;}
            else if (rows[i][a]<rows[j][b]) ++a;
            else ++b;
        }
        require(common<=3,"distance");
        ++hist[common];
    }
    require(hist[3]>0,"minimum not attained");
    cout<<n<<" "<<expected<<" "<<subsets;
    for (int i=3;i>=0;--i) cout<<" "<<hist[i];
    cout<<"\n";
    return expected;
}

int main() {
    try {
        cout<<"n words four_subsets d8 d10 d12 d14\n";
        int total=0;
        total+=check(44,2498,2497);
        total+=check(45,2619,2577);
        total+=check(46,2708,2577);
        total+=check(47,2786,2644);
        total+=check(53,4333,4319);
        cout<<total<<" words\n";
    } catch (const exception &e) {
        cerr<<e.what()<<"\n";
        return 1;
    }
}
