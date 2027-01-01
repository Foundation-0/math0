// Deterministic reconstruction from the retained field elements in each fibre.
#include "fibres.hpp"
using namespace std;
using namespace affine;
static Edges reconstruct(int n,const Masks& mask) {
    int id[22][11],count=0;
    for(int b=0;b<22;++b) {
        if (mask[b]<0 || mask[b]>2047) throw runtime_error("bad mask");
        for(int i=0;i<11;++i) id[b][i]=(mask[b]>>i)&1 ? count++ : -1;
    }
    if(count!=n) throw runtime_error("wrong order");
    Edges out;
    for(int a=0;a<11;++a) for(int x=0;x<11;++x) for(int b=0;b<11;++b) {
        int u=id[a][b], v=id[x+11][(b+a*x)%11];
        if(u>=0 && v>=0) out.emplace_back(u,v);
    }
    for(int b=0;b<22;++b)
        for(auto [i,j]:family[b>=11][mask[b]]) out.emplace_back(id[b][i],id[b][j]);
    sort(out.begin(),out.end());
    return out;
}

int main(int argc,char** argv) {
    try {
        if (argc!=3) throw runtime_error("usage: replay masks.txt output_directory");
        ifstream in(argv[1]);
        for(int n=186;n<=220;++n) {
            Masks s;
            int k;
            if (!(in>>k) || k!=n) throw runtime_error("bad index");
            for(int& m:s) if(!(in>>m)) throw runtime_error("missing mask");
            auto e=reconstruct(n,s);
            int gain=0, fixedCount=0, chosen=0;
            for(int b=0;b<22;++b) {
                const auto& f=family[b>=11];
                for(auto [i,j]:f[2047])
                    if((s[b] & (1<<i)) && (s[b] & (1<<j))) ++fixedCount;
                chosen+=int(f[s[b]].size());
                gain+=int(f[s[b]].size())-f.restriction(s[b]);
            }
            cout<<n<<" "<<e.size()<<" "<<gain<<" "<<(chosen-fixedCount)<<"\n";
            ofstream out(string(argv[2])+"/"+to_string(n)+".edges");
            out<<n<<" "<<e.size()<<"\n";
            for(auto [u,v]:e) out<<u<<" "<<v<<"\n";
            out.close();
            if(!out) throw runtime_error("write failure");
        }
        string extra;
        if (in>>extra) throw runtime_error("trailing data");
    } catch (const exception& e) {cerr<<e.what()<<"\n";return 1;}
}
