// Search deletions of qubits in opposite CSS sectors, guided by a census
// of parent minimum words. No transferred distance assumption in the test.
#include "css.hpp"

using Set = vector<int>;
bool contains(const Set& s, int x) { return find(s.begin(),s.end(),x)!=s.end(); }

Matrix omit(const Matrix& mat,const Set& cut) {
    Matrix keep;
    for (auto& row:mat)
        if (none_of(row.begin(),row.end(),[&](int j){return contains(cut,j);}))
            keep.push_back(row);
    return keep;
}

Code shorten(const Code& c,const Set& x,const Set& z) {
    vector<int> index(c.n,-1);
    int n=0;
    for (int j=0;j<c.n;j++) if (!contains(x,j) && !contains(z,j)) index[j]=n++;
    if (n+int(x.size()+z.size())!=c.n) throw runtime_error("invalid sets");
    Code out(n,1);
    out.h[0]=omit(c.h[0],x);
    out.h[1]=omit(c.h[1],z);
    for (auto& m:out.h) for (auto& row:m) {
        Set newrow;
        for (int q:row) if (index[q]>=0) newrow.push_back(index[q]);
        row.swap(newrow);
    }
    return out;
}

bool viable(const Matrix& same,int rank,const vector<Word>& opposite,const Set& cut,int loss) {
    for (const Word& v:opposite) {
        int hits=0;
        for (int j:cut) hits+=v.has(j);
        if (hits>loss) return false;
    }
    return Span(omit(same,cut)).rank==rank-int(cut.size());
}

// In replay mode, follow the selected branches from cuts.json. In exploration
// mode, greedily extend from fresh random permutations with restarts.
int main(int argc,char** argv) {
    int w;
    Code parent=readCode(cin,w);
    int d,floor;
    if (!(cin>>d>>floor) || d<floor || floor<4 || d>12) return 2;
    mt19937 rng(argc>1 ? stoul(argv[1]) : 999);
    Set drops[2];
    vector<Word> census[2];
    int rank[2];
    for (int t:{0,1}) {
        int length;
        if (!(cin>>length) || length<1 || length>parent.n/2) return 3;
        drops[t].resize(length);
        for (int& j:drops[t]) if (!(cin>>j) || j<0 || j>=parent.n) return 3;
        Sector s(parent,t);
        rank[t]=s.stab.rank;
        if (s.screen(rng,12,d)<d || s.through(d-1)) return 4;
        s.collect=&census[t];
        s.through(d);
        if (census[t].empty()) return 5;
    }
    cout<<"parent "<<parent.n<<" k "<<dimension(parent)<<" d "<<d
        <<" minimum_X "<<census[0].size()<<" minimum_Z "<<census[1].size()<<endl;
    for (int iter=0;iter<(argc>1 ? 1000 : 1);iter++) {
        Set cuts[2];
        for (int t:{0,1}) {
            Set order=drops[t];
            if (argc>1) {
                order.resize(parent.n);
                iota(order.begin(),order.end(),0);
                shuffle(order.begin(),order.end(),rng);
            }
            for (int i:order) {
                if (t && contains(cuts[0],i)) continue;
                cuts[t].push_back(i);
                if (!viable(parent.h[t],rank[t],census[1-t],cuts[t],d-floor)) cuts[t].pop_back();
                if (cuts[t].size()==drops[t].size()) break;
            }
        }
        if (cuts[0].size()!=drops[0].size() || cuts[1].size()!=drops[1].size()) continue;
        auto child=shorten(parent,cuts[0],cuts[1]);
        child.check(w,false);
        if (dimension(child)!=dimension(parent) || !passes(child,floor,1,rng,32)) continue;
        cout<<"child "<<child.n<<" k "<<dimension(child)<<" w "<<w<<" floor "<<floor;
        for (auto& cut:cuts) { cout<<" |"; for (int j:cut) cout<<" "<<j; }
        cout<<endl;
        return 0;
    }
    return 6;
}
