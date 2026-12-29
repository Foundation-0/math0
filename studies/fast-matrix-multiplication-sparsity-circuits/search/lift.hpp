#pragma once
#include "fields.hpp"
#include <map>

// A fixed-support sign is 1 - 2x. Modulo 4 each occupied triple imposes
// a linear equation over F2 in the sign bits. The remaining constraints
// require an exact number of negative contributions in each coordinate.
struct Lift {
    using Row = vector<Word>;
    using Monomial = array<int,3>;
    struct Cardinality { vector<Row> parity; int count; };
    vector<Row> pivots;
    vector<Cardinality> sat;
    Row assignment,known;
    int n=0,words=0,rank=0,nodes=0;
    string status="inconsistent_mod4";

    static void toggle(Row& r,int v) { r[v>>6]^=unit(v&63); }
    static bool get(const Row& r,int v){return (r[v>>6]>>(v&63))&1;}
    static int first(const Row& r){
        for(int i=0;i<int(r.size());++i) if(r[i]) return i*64+low(r[i]);
        return -1;
    }
    void add(Row& dst,const Row& src) const {
        for(int k=0;k<words;++k) dst[k]^=src[k];
    }
    bool insert(Row r) {
        while(true) {
            int j=first(r);
            if(j<0) return true;
            if(j==n) return false;
            if(pivots[j].empty()) {pivots[j]=move(r); ++rank; return true;}
            add(r,pivots[j]);
        }
    }
    int value(const Row& r) const {
        Word parity=0;
        for(int i=0;i<words;++i) {
            if(r[i]&~known[i]) return -1;
            parity^=r[i]&assignment[i];
        }
        return bits(parity)&1;
    }
    // XOR-SAT search. Each branch fixes an affine parity of sign bits.
    // Propagate full or empty cardinalities as new linear equations.
    struct Restriction { Row parity; int pivot; };
    vector<Restriction> trail;
    void reduce(Row& r) const {
        for(auto& eq:trail) if(get(r,eq.pivot)) add(r,eq.parity);
    }
    bool force(Row r,int bit) {
        if(bit) toggle(r,n);
        reduce(r);
        int pivot=first(r);
        if(pivot==n) return false;
        if(pivot>=0) trail.push_back({move(r),pivot});
        return true;
    }
    bool solve() {
        if(++nodes>2048) return false;
        int score=1<<30;
        Row choice;
        int prefer=0;
        size_t before;
        do {
            before=trail.size(); score=1<<30; choice.clear();
            for(auto& c:sat) {
                int need=c.count;
                vector<Row> un;
                for(auto r:c.parity) {
                    reduce(r);
                    int i=first(r);
                    if(i==n) --need;
                    else if(i>=0) un.push_back(move(r));
                }
                int k=int(un.size());
                if(need<0 || need>k) return false;
                if(k==0) continue;
                if(!need || need==k) {
                    for(auto& r:un) if(!force(move(r),need!=0)) return false;
                    continue;
                }
                int s=8*k+min(need,k-need);
                if(s<score) {
                    score=s;
                    choice=move(un.front());
                    // Filling a minority quota gives maximum propagation.
                    prefer=need*2<=k;
                }
            }
        } while(trail.size()!=before);
        if(choice.empty()){
            for(auto it=trail.rbegin();it!=trail.rend();++it) {
                int v=0;
                for(int j=0;j<words;++j) v^=bits(assignment[j]&it->parity[j])&1;
                if(v) toggle(assignment,it->pivot);
            }
            return true;
        }
        for(int bit:{prefer,1-prefer}) {
            if(force(choice,bit) && solve()) return true;
            trail.resize(before);
        }
        return false;
    }
    Scheme<T> run(const Scheme<B>& s,Shape d,const vector<int>& target) {
        // Normalize the signs of the first U and V coefficients of each term.
        vector<array<array<int,64>,3>> id(s.size());
        for(size_t r=0;r<s.size();++r) for(int j=0;j<3;++j) {
            Word m=s[r][j].mask();
            id[r][j].fill(-1);
            if(j<2) m&=m-1;
            for(;m;m&=m-1) id[r][j][low(m)]=n++;
        }
        vector<vector<Monomial>> cells(target.size());
        expand(s,d,[&](int x,int r,int i,int j,int k,int){
            cells[x].push_back({id[r][0][i],id[r][1][j],id[r][2][k]});
        });
        words=(n+64)/64;
        pivots.resize(n);
        // A sign change at each coordinate that fixes every target
        // triple is another gauge. Choose independent sign normalizations
        // by adjoining rows to the target incidence space over F2.
        int offsets[3]={0,d[0],d[0]+d[1]};
        int width=d[0]+d[1]+d[2];
        vector<Row> incidence(width);
        auto extend=[&](Row row){
            for(;;) {
                int k=first(row);
                if(k<0) return false;
                if(incidence[k].empty()) {incidence[k]=move(row); return true;}
                for(size_t l=0;l<row.size();++l) row[l]^=incidence[k][l];
            }
        };
        for(int x=0;x<int(target.size());++x) if(target[x]) {
            Row row((width+63)/64);
            toggle(row,x/d[2]/d[1]);
            toggle(row,d[0]+x/d[2]%d[1]);
            toggle(row,d[0]+d[1]+x%d[2]);
            extend(move(row));
        }
        for(size_t r=0;r<s.size();++r) for(int j=0;j<3;++j)
            for(int k=0;k<d[j];++k) if(id[r][j][k]>=0) {
                Row row((width+63)/64);
                toggle(row,offsets[j]+k);
                if(j!=1) toggle(row,low(s[r][0].mask()));
                if(j!=0) toggle(row,d[0]+low(s[r][1].mask()));
                if(extend(move(row))) {
                    Row fix(words); toggle(fix,id[r][j][k]); insert(move(fix));
                }
            }
        for(size_t x=0;x<cells.size();++x) {
            auto& terms=cells[x];
            int diff=int(terms.size())-target[x];
            if(diff%2) throw runtime_error("seed has wrong parity");
            if(terms.empty()) continue;
            Row row(words);
            for(auto t:terms) for(int i:t) if(i>=0) toggle(row,i);
            if((diff/2)&1) toggle(row,n);
            if(!insert(move(row))) return {};
        }
        // Express every pivot in the free bits and the constant bit n.
        for(int j=n-1;j>=0;--j){
            if(pivots[j].empty()) continue;
            toggle(pivots[j],j);
            for(int k=j+1;k<n;++k)
                if(!pivots[k].empty() && get(pivots[j],k)) add(pivots[j],pivots[k]);
        }
        for(size_t x=0;x<cells.size();++x) {
            auto& terms=cells[x];
            if(terms.empty()) continue;
            Cardinality c{{},(int(terms.size())-target[x])/2};
            map<Row,int> signedCount;
            for(auto t:terms) {
                Row row(words);
                for(int j:t) if(j>=0) {
                    if(pivots[j].empty()) toggle(row,j);
                    else add(row,pivots[j]);
                }
                bool negative=get(row,n);
                if(negative) {toggle(row,n); --c.count;}
                if(first(row)>=0) signedCount[row]+=negative?-1:1;
            }
            for(auto& kv:signedCount) {
                Row r=kv.first;
                int count=kv.second;
                if(count<0) {toggle(r,n); c.count-=count;}
                for(int i=0;i<abs(count);++i) c.parity.push_back(r);
            }
            if(!c.parity.empty() || c.count) sat.push_back(move(c));
        }
        known.assign(words,0); assignment.assign(words,0);
        toggle(known,n); toggle(assignment,n);
        if(!solve()) {
            status=nodes>2048?"node_limit":"unsat_signs";
            return {};
        }
        fill(known.begin(),known.end(),~Word(0));
        Scheme<T> out(s.size());
        for(size_t r=0;r<s.size();++r) for(int j=0;j<3;++j) {
            for(Word m=s[r][j].mask();m;m&=m-1) {
                int k=low(m),v=id[r][j][k];
                bool neg=v>=0 && (pivots[v].empty() ? get(assignment,v) : value(pivots[v]));
                (neg?out[r][j].n:out[r][j].p)|=unit(k);
            }
        }
        if(tensor(out,d,0)!=target) throw runtime_error("sign lift verification");
        status="exact";
        return out;
    }
};
