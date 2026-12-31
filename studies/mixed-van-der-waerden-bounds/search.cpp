// Deterministic search in a family of prime-periodic colourings.
// Indices in the code start at zero.
#include <algorithm>
#include <array>
#include <cstdint>
#include <utility>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef PROFILE
#include <chrono>
static thread_local long long trials=0, accepted=0;
#endif
using namespace std;

struct Random {
    uint64_t state;
    unsigned next(unsigned n) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return (state >> 16) % n;
    }
};

struct Template {
    string lengths;
    int p;
    string classes;
    // Each repeated column chooses one row and one replacement colour.
    vector<int> extra;
    vector<int> base;
    Template(string ks, int prime, int g, string pattern, int z, vector<int> changes)
        : lengths(ks), p(prime), classes(pattern),
          extra(changes), base(p, -1) {
        base[0] = z;
        int x = 1;
        for (int j = 0; j < p-1; ++j) {
            if (base[x] >= 0) throw runtime_error("generator");
            base[x] = classes[j % classes.size()] - '0';
            x = x * g % p;
        }
        // In the split case, zero denotes a whole class to be partitioned.
        // First check the three four-term classes before splitting.
        for (int a = 0; a < p; ++a) for (int d = 1; d < p; ++d) {
            int j = 1, k = lengths=="33344" ? 4 : lengths[base[a]] - '0';
            while (j < k && base[(a+j*d)%p] == base[a]) ++j;
            if (j == k) throw runtime_error("period");
        }
    }
};

struct Clause {
    array<int,5> terms{};
    int size = 0, left = 0, id = -1, mismatch = 0;
};

// A literal is a column assignment. A clause forbids matching all its literals.
// At one mismatch its unique missing literal gets a unit of flip cost.
struct Repair {
    int q;
    vector<Clause> clauses;
    vector<vector<int>> incident;
    vector<int> active, cost, choice, used, repairs;
    vector<vector<int>> options;
    bool reflect = false;
    Repair(int m, int width) : q(width), incident(m*q), cost(m*q),
                                 choice(m,-1), used(m), repairs(m), options(m) {
        for (int x=0; x<m; ++x)
            for (int u=0; u<q; ++u) options[x].push_back(x*q+u);
    }
    void add(Clause c) {
        c.left = c.size;
        for (int j=0; j<c.size; ++j) {
            int t=c.terms[j];
            c.mismatch ^= t;
            incident[t].push_back(int(clauses.size()));
        }
        if (c.size==1) ++cost[c.mismatch];
        clauses.push_back(c);
    }
    void update(int t, int delta) {
        for (int i : incident[t]) {
            Clause &c=clauses[i];
            if (c.left==1) --cost[c.mismatch];
            if (c.left==0) {
                for (int j=0; j<c.size; ++j) --repairs[c.terms[j]/q];
                clauses[active.back()].id=c.id;
                active[c.id]=active.back();
                active.pop_back();
            }
            c.left+=delta;
            c.mismatch^=t;
            if (c.left==1) ++cost[c.mismatch];
            if (c.left==0) {
                for (int j=0; j<c.size; ++j) ++repairs[c.terms[j]/q];
                c.id=int(active.size());
                active.push_back(i);
            }
        }
    }
    void put(int x, int t) {
        if (choice[x]>=0) update(choice[x],1);
        choice[x]=t;
        update(t,-1);
    }
    bool solve(Random &rng, const vector<int>& warm, int limit, int start) {
        for (int x=0; x<int(choice.size()); ++x) if (used[x]) {
            const auto &opts=options[x];
            int t=opts[rng.next(opts.size())];
            if (start%5==1) t=opts[x%opts.size()];
            if (start%5==2) t=opts[min(x,int(choice.size())-1-x)%opts.size()];
            if (start%5==3) {
                // Quadratic character modulo 17 as a binary warm start.
                int u=1;
                for (int i=0; i<8; ++i) u=u*x%17;
                t=opts[(u==1)%opts.size()];
            }
            if (start%5==4 || start==0) {
                if (x<int(warm.size()) && rng.next(10)>0 &&
                    find(opts.begin(),opts.end(),warm[x])!=opts.end()) t=warm[x];
            }
            // For a centred, even strip, mirror the changed row as well.
            if (reflect && (start%5==2 || start==0) && x>=int(choice.size())/2) {
                int other=choice[int(choice.size())-1-x]%q;
                t=q*x+4*(other/4)+3-other%4;
            }
            put(x,t);
        }
        vector<int> tabu(choice.size(),-1);
        if (reflect && (start%5==2 || start==0)) {
            for (int x=0; x<int(choice.size())/2; ++x) if (used[x]) {
                int a=choice[x]%q, b=choice[choice.size()-1-x]%q;
                if (a/4!=b/4 || a%4+b%4!=3) throw runtime_error("reflection");
            }
        }
        int low=int(active.size()), budget=limit;
        // Fixed-point cooling. Moves with a loss of one or more violations
        // lose a factor of 4 per unit in the acceptance probability.
        for (int iter=0; !active.empty() && iter<budget; ++iter) {
            if (low<=2) budget=limit*3;
            const Clause &c=clauses[active[rng.next(active.size())]];
            int pick=-1, least=1000000000, ties=0;
            bool walk=rng.next(100)<6;
            for (int j=0; j<c.size; ++j) {
                int x=c.terms[j]/q;
                for (int t:options[x]) if (t!=choice[x]) {
                    // Removing the old assignment repairs all its active clauses.
                    // Its break count is shared by all alternatives at this site.
                    int score=walk ? 0 : cost[t]-repairs[x]+(iter<tabu[x]?3:0);
                    if (score<least) {least=score; ties=0;}
                    if (score==least && rng.next(++ties)==0) pick=t;
                }
            }
            int x=pick/q, old=choice[x], before=int(active.size());
            put(x,pick);
#ifdef PROFILE
            ++trials;
#endif
            int loss=int(active.size())-before;
            unsigned heat=900-800*(iter%2048)/2048;
            if (!walk && loss>0 && rng.next(1024)>=(heat >> min(10,2*(loss-1)))) {
                put(x,old);
            } else {
#ifdef PROFILE
                ++accepted;
#endif
                tabu[x]=iter+2+rng.next(4);
                low=min(low,int(active.size()));
            }
        }
        return active.empty();
    }
};

struct Result {
    string word;
    vector<int> witness;
    int offset=0, lane=0, start=0;
};
long long verify(const string& ks, const string& s) {
    long long total=0;
    for (char b:s) if (b<'0' || b>='0'+int(ks.size())) throw runtime_error("colour");
    for (int c=0; c<int(ks.size()); ++c) {
        int k=ks[c]-'0';
        for (int d=1; (k-1)*d<int(s.size()); ++d)
            for (int a=0; a+(k-1)*d<int(s.size()); ++a) {
                ++total;
                int j=0;
                while (j<k && s[a+j*d]=='0'+c) ++j;
                if (j==k) throw runtime_error("monochromatic progression");
            }
    }
    return total;
}

Result run(const Template &t, int offset, int m, int lane, int starts, int limit,
           const vector<int>& warm) {
    const int p=t.p, n=3*p+m, q=4*int(t.extra.size());
    const bool split=t.lengths=="33344";
    Repair solver(split ? m+n : m,q);
    string word;
    for (int i=0; i<n; ++i) word+=char('0'+t.base[(offset+i)%p]);
    for (int x=0; x<min(m,p); ++x) solver.used[x]=t.lengths[word[x]-'0']=='4';
    solver.reflect = !split && m<=p && m%2==0 &&
                     equal(word.begin(), word.end(), word.rbegin());
    if (split) for (int i=0; i<n; ++i) if (word[i]=='0') {
        solver.used[m+i]=1;
        solver.options[m+i].clear();
        for (int z=0; z<3; ++z) solver.options[m+i].push_back((m+i)*q+4*z);
        word[i]='?';
    }
    // A column with five copies has two overlapping four-term windows.
    // Change a common entry. No change can create an AP of a donor colour.
    for (int x=0; x<m-p; ++x) {
        auto &v=solver.options[x];
        v.erase(remove_if(v.begin(),v.end(),[](int t){return t%4==0;}),v.end());
    }
    for (int z=0; z<int(t.extra.size()); ++z) {
        int col=t.extra[z], k=t.lengths[col]-'0';
        for (int d=1; (k-1)*d<n; ++d) for (int a=0; a+(k-1)*d<n; ++a) {
            Clause c;
            bool possible=true;
            for (int i=a,j=0; j<k; ++j,i+=d) {
                if (word[i]=='0'+col) continue;
                if (word[i]=='?') {
                    c.terms[c.size++]=q*(m+i)+4*z;
                    continue;
                }
                int x=i%p;
                if (x>=m || !solver.used[x] || i/p>=4 || (x<m-p && i/p==0)) {possible=false;break;}
                int term=q*x+4*z+i/p;
                for (int h=0; h<c.size; ++h)
                    if (c.terms[h]/q==x) possible=false;
                c.terms[c.size++]=term;
            }
            if (possible) {
                if (!c.size) return {};
                solver.add(c);
            }
        }
    }
    for (int b=0; b<starts; ++b) {
        Random rng{123456789ULL+98765431ULL*lane+113ULL*offset+1837ULL*m+65497ULL*b};
        if (solver.solve(rng,warm,limit,b)) {
            for (int x=0; x<min(m,p); ++x) if (solver.used[x]) {
                int u=solver.choice[x]%q;
                word[x+p*(u%4)]=char('0'+t.extra[u/4]);
            }
            if (split) for (int i=0; i<n; ++i)
                if (word[i]=='?') word[i]=char('0'+(solver.choice[m+i]%q)/4);
            verify(t.lengths,word);
            return {word,solver.choice,offset,lane,b};
        }
    }
    return {};
}

Template makeTemplate(const string &s) {
    if (s=="33344") return {s,97,5,"034",3,{0,1,2}};
    if (s=="445") return {s,97,5,"012",2,{2}};
    if (s=="455") return {s,131,2,"01122",0,{1,2}};
    if (s=="3444") return {s,97,5,"123",1,{0}};
    if (s=="33444") return {s,97,5,"234",2,{0,1}};
    if (s=="34444") return {s,349,2,"1234",1,{0}};
    throw runtime_error("unknown tuple");
}

int main(int argc, char** argv) {
    if (argc!=7 && !(argc==2 && (string(argv[1])=="3344" || string(argv[1])=="33334"))) {
        cerr<<"usage: search tuple offset first_m last_m starts iterations\n";
        return 2;
    }
    string ks=argv[1];
    if (ks=="3344" || ks=="33334") {
        // Split a cubic coset into its two sixth-power cosets.
        Template cyc = ks=="3344" ? Template(ks,97,5,"023123",2,{})
                                 : Template(ks,97,5,"402413",4,{});
        string longest;
        for (int off=0; off<97; ++off) {
            string w;
            for (int i=0; i<4*97; ++i) {
                int col=cyc.base[(i+off)%97];
                if (i>=97*(ks[col]-'0'-1)) break;
                w+=char('0'+col);
            }
            if (w.size()>longest.size()) longest=w;
        }
        cerr<<"AP tests "<<verify(ks,longest)<<"\n";
        cout<<longest<<"\n";
        return 0;
    }
    Template t=makeTemplate(ks);
    int off=stoi(argv[2]), lo=stoi(argv[3]), hi=stoi(argv[4]);
    int starts=stoi(argv[5]), cap=stoi(argv[6]);
    if (cap>100000000 || starts>1000000) return 2;
    if (lo<1 || hi>(t.lengths=="33444" ? 2*t.p : t.p) || lo>hi || off< -1 || off>=t.p || starts<1 || cap<1) return 2;
    Result best;
    for (int m=lo; m<=hi; ++m) {
        Result pair[2];
#ifdef PROFILE
        long long count[2]={}, flips[2]={};
        auto begin=chrono::steady_clock::now();
#endif
        #pragma omp parallel for num_threads(2) schedule(static)
        for (int lane=0; lane<2; ++lane) {
#ifdef PROFILE
            trials=accepted=0;
#endif
            for (int i=(off<0?lane:off); i<t.p; i+=2) {
                pair[lane]=run(t,i,m,lane,starts,cap,best.witness);
                if (off>=0 || !pair[lane].word.empty()) break;
            }
#ifdef PROFILE
            count[lane]=trials;
            flips[lane]=accepted;
#endif
        }
#ifdef PROFILE
        double secs=chrono::duration<double>(chrono::steady_clock::now()-begin).count();
        cerr<<m<<" proposed "<<count[0]+count[1]<<" accepted "<<flips[0]+flips[1]<<" sec "<<secs<<"\n";
#endif
        if (pair[0].word.empty() && pair[1].word.empty()) break;
        best=pair[pair[0].word.empty()];
        cerr<<t.lengths<<" "<<best.word.size()<<" "<<best.offset<<" "<<best.lane<<" "<<best.start<<"\n";
    }
    if (best.word.empty()) return 1;
    cerr<<"AP tests "<<verify(t.lengths,best.word)<<"\n";
    cout<<best.word<<"\n";
}
