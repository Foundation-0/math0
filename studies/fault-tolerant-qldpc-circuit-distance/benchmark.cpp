// One noisy cycle, two CSS decoders, one joint Pauli sample per shot.
// Input via run_bench.py. Bits within a wire are X (1) and Z (2).
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;

static void require(bool ok, const char* what) {
    if (!ok) throw runtime_error(what);
}
struct Word {
    array<U,3> w{};
    void flip(int i) { w[i/64] ^= U(1)<<(i%64); }
    bool bit(int i) const { return (w[i/64]>>(i%64))&1; }
    bool empty() const { return !(w[0]|w[1]|w[2]); }
    int top() const {
        for (int t=2;t>=0;--t) {
            if (w[t]) return t*64+63-__builtin_clzll(w[t]);
        }
        return -1;
    }
    Word& operator^=(const Word& b) {
        for (int i=0;i<3;++i) w[i]^=b.w[i];
        return *this;
    }
    bool operator==(const Word& v) const { return w==v.w; }
};
struct Hash {
    size_t operator()(const Word& d) const {
        return (d.w[0]*0x0348dbc383b12ec3ULL + d.w[1])*0x9e3779b97f4a7c15ULL + d.w[2];
    }
};
struct Effect {
    Word det, data;
    Effect& operator^=(const Effect& other) {
        det ^= other.det; data ^= other.data; return *this;
    }
    bool operator==(const Effect& other) const {
        return data==other.data && det==other.det;
    }
};
using Event = array<Effect,2>;
using Rows = vector<vector<int>>;
struct Location {
    int a,b,m; // m outcomes conditional on a fault
    vector<Event> channel;
};
struct Circuit {
    int n, r[2], depth;
    Rows rows[2];
    Word piv[2][192];
    vector<Location> loc;
    Circuit() {
        cin>>n>>r[0]>>r[1]>>depth;
        require(cin && n>0 && n<=192 && r[0]>0 && r[1]>0 &&
                max(r[0],r[1])<=96 && depth>0, "unsupported size");
        for (int s:{0,1}) {
            rows[s].resize(r[s]);
            for (auto& row:rows[s]) {
                int k; cin>>k;
                require(cin && k>0 && k<=n,"check weight");
                row.resize(k);
                Word v;
                for (int& i:row) {
                    cin>>i;
                    require(cin && i>=0 && i<n && !v.bit(i),"check support");
                    v.flip(i);
                }
                while (!v.empty()) {
                    int p=v.top();
                    if (piv[s][p].empty()) { piv[s][p]=v; break; }
                    v ^= piv[s][p];
                }
            }
        }
        int wires=n+r[0]+r[1];
        for (int t=0;t<=depth+1;t++) {
            vector<bool> used(wires,false);
            if (t==0 || t==depth+1) {
                for (int a=n;a<wires;a++) {
                    loc.push_back({a,-1,1,{}}); used[a]=true;
                }
            } else {
                int g; cin>>g;
                require(cin && g>0 && g<=wires/2, "layer size");
                vector<pair<int,int>> gates;
                for (int i=0;i<g;i++) {
                    int a,b; cin>>a>>b;
                    require(cin && a>=0 && a<wires && b>=0 && b<wires &&
                            a!=b && !used[a] && !used[b], "bad gate");
                    used[a]=used[b]=true; gates.emplace_back(a,b);
                }
                sort(gates.begin(),gates.end());
                for (auto [a,b]:gates) loc.push_back({a,b,15,{}});
            }
            for (int a=0;a<wires;a++) if (!used[a]) loc.push_back({a,-1,3,{}});
        }
        for (int j=0;j<int(loc.size());j++) {
            for (int b=1;b<=loc[j].m;b++)
                loc[j].channel.push_back(trace({{j,b}}));
        }
    }
    // Direct chronological Pauli-frame propagation. Same-site multiple
    // alternatives are mutually exclusive in trace and in random sampling.
    Event trace(const vector<pair<int,int>>& faults) const {
        array<unsigned,384> q{};
        auto f=faults.begin();
        for (int j=0;j<int(loc.size());j++) {
            const auto& l=loc[j];
            if (l.m==15) {
                q[l.b]^=q[l.a]&1U;
                q[l.a]^=q[l.b]&2U;
            }
            if (f!=faults.end() && f->first==j) {
                int b=f++->second;
                if (l.m==1) b=(l.a<n+r[0]?2:1);
                q[l.a]^=b&3;
                if (l.m==15) q[l.b]^=b>>2;
            }
        }
        require(f==faults.end(),"fault order");
        Event out{};
        for (int s:{0,1}) {
            auto& [det,data]=out[s];
            unsigned mask=1U<<s;
            for (int i=0;i<n;i++) if (q[i]&mask) data.flip(i);
            int start=n+(s==0?r[0]:0), h=r[1-s];
            for (int i=0;i<h;i++) {
                unsigned b=q[start+i];
                if (b&mask) det.flip(i);
                for (int j:rows[1-s][i]) b^=q[j];
                if (b&mask) det.flip(i+h);
            }
            // Take the unique reduced representative modulo same-type rows.
            for (int j=n-1;j>=0;--j) if (data.bit(j)) data^=piv[s][j];
        }
        return out;
    }
};

struct Correction {
    Word data;
    bool osd;
};
struct Decoder {
    int h; // detector count
    vector<Effect> cols;
    vector<int> prior, post, starts, edge, msg, order;
    unordered_map<Word,Correction,Hash> cache;
    Decoder(const Circuit& c,int s,int u) : h(2*c.r[1-s]) {
        unordered_map<Word,int,Hash> colid;
        vector<double> q;
        for (const auto& l:c.loc) {
            map<int,int> mult;
            for (const Event& event:l.channel) {
                const auto& e=event[s];
                if (e.det.empty()) {
                    require(e.data.empty(),"undetected elementary logical");
                    continue;
                }
                auto p=colid.emplace(e.det,int(cols.size()));
                if (p.second) { cols.push_back(e); q.push_back(0.0); }
                int i=p.first->second;
                require(cols[i]==e,"ambiguous elementary action");
                ++mult[i];
            }
            for (auto [i,m]:mult) {
                double b=double(m*u)/(1000*l.m);
                q[i]+=b*(1-2*q[i]);
            }
        }
        for (double x:q) prior.push_back(int(lround(64*log((1-x)/x))));
        for (int j=0;j<h;++j) {
            starts.push_back(int(edge.size()));
            for (int i=0;i<int(cols.size());++i) if (cols[i].det.bit(j)) edge.push_back(i);
            require(int(edge.size())>starts.back()+1,"small detector");
        }
        starts.push_back(int(edge.size()));
        post.resize(cols.size()); order.resize(cols.size());
        msg.resize(edge.size());
        cache.reserve(131072);
    }

    // Each check reads extrinsic beliefs from all its neighbors, then
    // immediately incorporates the new check messages in those beliefs.
    void sweep(const Word& target) {
        for (int j=0;j<h;++j) {
            int a=starts[j], b=starts[j+1], lo=1000000, second=1000000;
            int parity=target.bit(j);
            for (int t=a;t<b;++t) {
                int v=post[edge[t]]-msg[t], mag=abs(v);
                parity^=v<0;
                second=min(second,max(lo,mag));
                lo=min(lo,mag);
            }
            int small=min(2047,3*lo/4), large=min(2047,3*second/4);
            for (int t=a;t<b;++t) {
                int i=edge[t], v=post[i]-msg[t];
                int m=(abs(v)==lo ? large : small);
                if (parity^(v<0)) m=-m;
                msg[t]=m;
                post[i]=v+m;
            }
        }
    }

    // Greedy independent basis in increasing reliability order. Eliminate
    // the residual online. Once it vanishes all later coefficients are zero.
    Correction osd0(Effect residual) {
        iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](int i,int j){
            return abs(post[i])<abs(post[j]);
        });
        Effect basis[192];
        for (int i:order) {
            Effect v=cols[i];
            while (!v.det.empty()) {
                int t=v.det.top();
                if (basis[t].det.empty()) {
                    basis[t]=v;
                    while (!residual.det.empty()) {
                        int j=residual.det.top();
                        if (basis[j].det.empty()) break;
                        residual^=basis[j];
                    }
                    if (residual.det.empty()) return {residual.data,true};
                    break;
                }
                v^=basis[t];
            }
        }
        throw runtime_error("OSD failed to span target");
    }
    Correction solve(const Word& target) {
        post=prior;
        fill(msg.begin(),msg.end(),0);
        Effect residual;
        for (int pass=0;pass<12;++pass) {
            sweep(target);
            residual={target,{}};
            for (int i=0;i<int(cols.size());++i) if (post[i]<0) residual^=cols[i];
            if (residual.det.empty()) return {residual.data,false};
        }
        return osd0(residual);
    }
    Correction decode(const Word& target) {
        if (target.empty()) return {{},false};
        auto it=cache.find(target);
        if (it!=cache.end()) return it->second;
        Correction ans=solve(target);
        cache.emplace(target,ans);
        return ans;
    }
};
template<U m> static inline U draw(mt19937_64& rng) {
    U v;
    do { v=rng(); } while (v < (-m)%m);
    return v%m;
}
static ostream& operator<<(ostream& out,const Word& v) {
    return out<<"["<<v.w[0]<<","<<v.w[1]<<","<<v.w[2]<<"]";
}
int main(int argc,char** argv) {
    require(argc==4,"usage: benchmark u shots seed < input");
    const int u=stoi(argv[1]), shots=stoi(argv[2]);
    const U seed=stoull(argv[3]);
    require(u>0 && u<=5 && shots>0,"invalid protocol");
    Circuit c;
    Decoder dec[]={Decoder(c,0,u),Decoder(c,1,u)};
    mt19937_64 rng(seed);
    int fail[2]{}, osd[2]{}, both=0, hits[3]{}, sites[3]{};
    ostringstream audit;
    for (const auto& l:c.loc) ++sites[l.m==1?0:l.m==3?1:2];
    vector<pair<int,int>> faults;
    for (int shot=0;shot<shots;++shot) {
        Event actual{};
        faults.clear();
        for (int j=0;j<int(c.loc.size());++j) {
            if (draw<1000>(rng)>=U(u)) continue;
            const Location& l=c.loc[j];
            const int b=(l.m==1?0:l.m==3?draw<3>(rng):draw<15>(rng));
            for (int s:{0,1}) actual[s]^=l.channel[b][s];
            faults.emplace_back(j,b+1);
            ++hits[l.m==1?0:l.m==3?1:2];
        }
        if (shot%1024==0) require(actual==c.trace(faults),"propagation mismatch");
        bool bad[2]{}, save=shot<4;
        Correction ans[2];
        for (int s:{0,1}) {
            ans[s]=dec[s].decode(actual[s].det);
            bad[s]=!(ans[s].data==actual[s].data);
            if ((bad[s] && !fail[s]) || (ans[s].osd && !osd[s])) save=true;
            fail[s]+=bad[s]; osd[s]+=ans[s].osd;
        }
        both+=bad[0]&&bad[1];
        if (save) {
            if (shot) audit<<",";
            audit<<"{\"shot\":"<<shot<<",\"faults\":[";
            for (size_t i=0;i<faults.size();i++) {
                if (i) audit<<",";
                audit<<"["<<faults[i].first<<","<<faults[i].second<<"]";
            }
            audit<<"],\"sectors\":[";
            for (int s:{0,1}) {
                if (s) audit<<",";
                audit<<"{\"det\":"<<actual[s].det<<",\"data\":"<<actual[s].data
                     <<",\"correction\":"<<ans[s].data<<",\"osd\":"<<ans[s].osd
                     <<",\"failure\":"<<bad[s]<<"}";
            }
            audit<<"]}";
        }
    }
    cout<<"{\"u\":"<<u<<",\"shots\":"<<shots<<",\"seed\":"<<seed
        <<",\"x\":"<<fail[0]<<",\"z\":"<<fail[1]<<",\"both\":"<<both
        <<",\"fail\":"<<fail[0]+fail[1]-both
        <<",\"osd\":["<<osd[0]<<","<<osd[1]<<"]"
        <<",\"sites\":["<<sites[0]<<","<<sites[1]<<","<<sites[2]<<"]"
        <<",\"hits\":["<<hits[0]<<","<<hits[1]<<","<<hits[2]<<"]"
        <<",\"columns\":["<<dec[0].cols.size()<<","<<dec[1].cols.size()<<"]"
        <<",\"audit\":["<<audit.str()<<"]}\n";
}
