// Check every pair directly. Each distance gets a single slot across the family.
#include <algorithm>
#include <charconv>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
namespace fs = std::filesystem;

struct Claim { int n, k, scope, old; };
constexpr Claim claims[] = {
    {6, 6, 143, 144},
    {7, 6, 169, 170},
    {8, 6, 194, 196},
    {9, 6, 219, 221},
    {10, 6, 245, 247},
    {11, 6, 271, 273},
    {13, 6, 320, 322},
    {9, 7, 316, 317},
    {10, 7, 350, 351},
    {11, 7, 389, 391},
    {13, 7, 460, 461},
    {14, 7, 497, 498},
};

void require(bool pass, const string &message) {
    if (!pass) throw runtime_error(message);
}

int main(int argc, char **argv) try {
    require(argc==2, "expected a witness directory");
    set<string> files;
    for (const auto &f:fs::directory_iterator(argv[1])) files.insert(f.path().filename().string());
    int total=0;
    for (auto [n,k,m,old]:claims) {
        string name="n"+to_string(n)+"k"+to_string(k)+".txt";
        require(files.erase(name)==1 && m<old, "inventory or comparison");
        ifstream input(fs::path(argv[1])/name,ios::binary);
        vector<bool> seen(m+1);
        int largest=0, count=0;
        for (int i=0; i<n; ++i) {
            string line;
            require(bool(getline(input,line)) && !input.eof(), "missing line or newline");
            istringstream stream(line);
            vector<int> marks(k+1);
            string normalized;
            for (int j=0; j<=k; ++j) {
                int &x=marks[j];
                require(bool(stream>>x), "unreadable mark");
                require(x<=m && (j==0 ? x==0 : x>marks[j-1]), "origin, order or scope");
                normalized+=(j?" ":"")+to_string(x);
                largest=max(largest,x);
                for (int a=0; a<j; ++a) {
                    int difference=x-marks[a];
                    require(!seen[difference], "distance collision");
                    seen[difference]=true;
                    ++count;
                }
            }
            require(normalized==line,"format or width");
        }
        require(input.peek()==EOF && !input.bad() && largest==m, "trailing data or maximum");
        require(count==n*k*(k+1)/2,"distance count");
        cout<<name<<"  "<<old<<" > "<<m<<"  "<<count<<" distinct distances\n";
        total+=count;
    }
    require(files.empty(),"unexpected witness file");
    cout<<"C++ verified "<<total<<" distances\n";
} catch (const exception &e) {
    cerr<<"Rejected by C++, "<<e.what()<<'\n';
    return 1;
}
