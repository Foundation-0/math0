#pragma once
#include "fields.hpp"

// A transvection X -> (I + t E_ij) X on one flattening is paired
// with Y -> Y (I - t E_ij) on the preceding one, treating W as W^T.
struct Shear {
    int axis,t,stride[2];
    Word select[2];
    Shear(Shape nm, int a,int i,int j,int s):axis(a),t(s) {
        int b=(a+1)%3,c=(a+2)%3;
        select[0]=select[1]=0;
        for(int k=0;k<nm[b];++k) select[0]|=unit(a==2 ? k*nm[a]+j : j*nm[b]+k);
        for(int k=0;k<nm[c];++k) select[1]|=unit(c==2 ? i*nm[c]+k : k*nm[a]+i);
        stride[0]=(i-j)*(a==2 ? 1 : nm[b]);
        stride[1]=(j-i)*(c==2 ? nm[c] : 1);
    }
    template<class F> int apply(Scheme<F>& v,bool commit) const {
        int delta=0;
        for(auto& u:v) for(int k=0;k<2;++k) {
            F& f=u[(axis+3-k)%3];
            F h=f+f.extract(select[k],stride[k]).scale(k?-t:t);
            delta+=bits(h.mask())-bits(f.mask());
            if(commit) f=h;
        }
        return delta;
    }
};
template<class F> vector<Shear> generators(Shape nm) {
    vector<Shear> g;
    for(int a=0;a<3;++a) for(int i=0;i<nm[a];++i)
        for(int j=0;j<nm[a];++j) if(i!=j) {
            g.emplace_back(nm,a,i,j,1);
            if constexpr (F::field==3) g.emplace_back(nm,a,i,j,-1);
        }
    return g;
}

// For a common projective first factor, find a dependence among the
// second factors by elimination. Substitute it into the third factors.
// Return after one reduction, as indices may change.
template<class F> bool dependency(Scheme<F>& s) {
    for(int a=0;a<3;++a) {
        vector<bool> done(s.size());
        for(int i=0;i<int(s.size());++i) if(!done[i]) {
            vector<int> group{i};
            for(int k=i+1;k<int(s.size());++k) if(s[i][a].relative(s[k][a])) {
                group.push_back(k); done[k]=true;
            }
            if(group.size()<2) continue;
            for(int shift=1;shift<=2;++shift) {
                int b=(a+shift)%3,c=3-a-b;
                F base[64]{};
                // Up to 64 independent rows. Store their coordinates as
                // original row indices in the group, in order of arrival.
                F repr[64]{};
                for(int u=0;u<int(group.size());++u) {
                    int k=group[u];
                    F v=s[k][b],co{};
                    while(v.mask()){
                        int j=low(v.mask());
                        if(!base[j].mask()) break;
                        int scale=-v.at(j)*base[j].at(j);
                        v=v+base[j].scale(scale);
                        co=co+repr[j].scale(scale);
                    }
                    if(v.mask()) {
                        int j=low(v.mask());
                        base[j]=v;
                        repr[j]=co+F{unit(u)};
                        continue;
                    }
                    // b_k = - sum_l co_l b_l
                    for(Word m=co.mask();m;m&=m-1) {
                        int l=low(m),h=group[l];
                        int scale=-co.at(l)*s[h][a].relative(s[k][a]);
                        s[h][c]=s[h][c]+s[k][c].scale(scale);
                    }
                    s[k]=s.back();
                    s.pop_back();
                    s.erase(remove_if(s.begin(),s.end(),[c](auto& t){return !t[c].mask();}),s.end());
                    return true;
                }
            }
        }
    }
    return false;
}

struct Stats {
    long long flips=0,plus=0,reduced=0,linear=0,shears=0,reset=0;
};

// Intrusive lists indexed by a mixed hash of (mode, projective factor).
// Only buckets with potential collisions occur in the dense sample set.
// A candidate always undergoes an exact factor equality check.
template<class F> class Walk {
    static constexpr int H=13,NB=1<<H,MAXR=1024;
    struct Bucket {short head,pos;};
    struct Link {short next,prev,key;};
    Bucket buckets[NB];
    Link links[3*MAXR];
    short active[3*MAXR];
    int used=0,nnz=0,bestWeight=0;
    Rng rng;
    vector<Shear> action;
    Scheme<F> cur;

    inline void link(int id){
        Word k=cur[id/3][id%3].key();
        int h=((k+(id%3)*0xA24BAED4963EE407ULL)*0x9e3779b97f4a7c15ULL)>>(64-H);
        auto& b=buckets[h];
        int old=b.head;
        links[id]={short(old),-1,short(h)};
        if(old>=0){
            if(links[old].next<0) {b.pos=used; active[used++]=h;}
            links[old].prev=id;
        }
        b.head=id;
    }
    inline void unlink(int id){
        auto& l=links[id]; auto& b=buckets[l.key];
        if(l.prev<0) b.head=l.next;
        else links[l.prev].next=l.next;
        if(l.next>=0) links[l.next].prev=l.prev;
        if(b.head>=0 && links[b.head].next<0) {
            int h=active[--used];
            active[b.pos]=h;
            buckets[h].pos=b.pos;
        }
    }
    inline void replace(int i,int a,F f) {
        int id=3*i+a;
        unlink(id);
        nnz+=bits(f.mask())-bits(cur[i][a].mask());
        cur[i][a]=f;
        link(id);
    }
    void erase(int i) {
        for(int a=0;a<3;++a){unlink(3*i+a); nnz-=bits(cur[i][a].mask());}
        int k=int(cur.size())-1;
        if(i!=k) {
            for(int a=0;a<3;++a) unlink(3*k+a);
            cur[i]=cur[k];
            for(int a=0;a<3;++a) link(3*i+a);
        }
        cur.pop_back();
        ++stats.reduced;
    }
    void rebuild() {
        for(int i=0;i<NB;++i) buckets[i].head=-1;
        used=0;
        for(int i=0;i<int(cur.size())*3;++i) link(i);
        nnz=weight(cur);
    }
    bool plus() {
        if(cur.size()<2 || cur.size()>=best.size()+2) return false;
        for(int q=0;q<32;++q) {
            int i=rng.pick(cur.size()),j=rng.pick(cur.size());
            if(i==j) continue;
            int a=rng.pick(3),b=(a+1+rng.pick(2))%3,c=3-a-b;
            F x=cur[i][a]+cur[j][a].scale(-1);
            F y=cur[j][b]+cur[i][b];
            F z=cur[i][c]+cur[j][c].scale(-1);
            if(!x.mask() || !y.mask() || !z.mask()) continue;
            Term<F> add;
            add[a]=cur[j][a]; add[b]=cur[i][b]; add[c]=z;
            replace(i,a,x); replace(j,b,y);
            int k=cur.size();
            cur.push_back(add);
            for(int l=0;l<3;++l){link(3*k+l); nnz+=bits(add[l].mask());}
            ++stats.plus;
            return true;
        }
        return false;
    }
    inline bool pairFlip(int x,int y,Word coin) {
        int a=x%3;
        if(y%3!=a) return false;
        int i=x/3,j=y/3;
        int s=cur[i][a].relative(cur[j][a]);
        if(!s) return false;
        int b=(a+1+(coin&1))%3,c=3-a-b;
        int t=(coin&2)?1:-1;
        F f=cur[i][b]+cur[j][b].scale(t);
        F g=cur[j][c]+cur[i][c].scale(-s*t);
        replace(i,b,f); replace(j,c,g);
        ++stats.flips;
        if(!f.mask() || !g.mask()) {
            if(!f.mask() && !g.mask()) {erase(max(i,j)); erase(min(i,j));}
            else erase(!f.mask()?i:j);
        }
        return true;
    }
    bool flip() {
        if(!used) return false;
        for(int tries=0;tries<8;++tries){
            Word r=rng.draw();
            int b=active[((r>>32)*used)>>32];
            int x=buckets[b].head,y=links[x].next;
            if(links[y].next>=0){
                int list[3*MAXR],count=0;
                for(int j=x;j>=0;j=links[j].next) list[count++]=j;
                int u=rng.pick(count),v=rng.pick(count-1);
                x=list[u]; y=list[v+(v>=u)];
            }
            if(pairFlip(x,y,r)) return true;
        }
        for(int p=0;p<used;++p)
            for(int i=buckets[active[p]].head;i>=0;i=links[i].next)
                for(int j=links[i].next;j>=0;j=links[j].next)
                    if(pairFlip(i,j,rng.draw())) return true;
        return false;
    }
    void update(){
        if(cur.size()<best.size() || (cur.size()==best.size() && nnz<bestWeight)) {
            best=cur;
            bestWeight=nnz;
        }
    }
    void restart(bool optimize) {
        cur=best;
        if(optimize && !action.empty()) {
            if(stats.reset>0) {
                int count=rng.pick(4);
                while(count--) {action[rng.pick(action.size())].apply(cur,true); ++stats.shears;}
            }
            for(int step=0;step<32;++step) {
                int pick=-1,score=0;
                for(int j=0;j<int(action.size());++j) {
                    int z=action[j].apply(cur,false);
                    if(z<score){pick=j; score=z;}
                }
                if(pick<0) break;
                action[pick].apply(cur,true);
                ++stats.shears;
            }
        }
        rebuild();
        update();
        ++stats.reset;
    }
public:
    Stats stats;
    Scheme<F> best;
    Walk(Scheme<F> s,Shape nm,Word seed)
        :bestWeight(weight(s)),rng{seed},action(generators<F>(nm)),best(move(s)){
        if(best.empty() || best.size()+2>MAXR || !seed) throw runtime_error("walk parameters");
        cur.reserve(MAXR);
        restart(true);
    }
    // Diversification followed by best-improvement flips and shears.
    void polish(int rounds) {
        for(int rep=0;rep<rounds;++rep) {
            cur=best;
            if(rep && !action.empty()){
                int k=rng.pick(5);
                while(k--){action[rng.pick(action.size())].apply(cur,true); ++stats.shears;}
            }
            rebuild();
            if(rep) for(int j=rng.pick(12);j>0;--j) if(!flip()) break;
            update();
            for(int iter=0;iter<80;++iter) {
                int winner=-1,score=0,ties=0;
                for(int j=0;j<int(action.size());++j) {
                    int z=action[j].apply(cur,false);
                    if(z<score){winner=j; score=z; ties=1;}
                    else if(z<0 && z==score && !rng.pick(++ties)) winner=j;
                }
                int left=-1,right=-1,mv=0;
                for(int h=0;h<used;++h)
                    for(int x=buckets[active[h]].head;x>=0;x=links[x].next)
                        for(int y=links[x].next;y>=0;y=links[y].next) {
                            int i=x/3,j=y/3,a=x%3;
                            if(y%3!=a) continue;
                            int s=cur[i][a].relative(cur[j][a]);
                            if(!s) continue;
                            for(int coin=0;coin<(F::field==2?2:4);++coin){
                                int b=(a+1+(coin&1))%3,c=3-a-b;
                                int t=(coin&2)?1:-1;
                                F f=cur[i][b]+cur[j][b].scale(t);
                                F g=cur[j][c]+cur[i][c].scale(-s*t);
                                int z=bits(f.mask())+bits(g.mask())-bits(cur[i][b].mask())-bits(cur[j][c].mask());
                                if(!f.mask() || !g.mask()) z-=512;
                                if(z<score || (z<0 && z==score && !rng.pick(++ties))){
                                    if(z<score) ties=1;
                                    score=z;winner=-1;left=x;right=y;mv=coin;
                                }
                            }
                        }
                if(winner>=0){
                    action[winner].apply(cur,true);
                    ++stats.shears;
                    rebuild();
                } else if(left>=0) pairFlip(left,right,mv);
                else break;
                update();
            }
        }
    }
    void run(int steps) {
        for(int k=0;k<steps;++k) {
            if((k&4095)==0){
                while(dependency(cur)) ++stats.linear;
                rebuild(); update();
                if(k && ((k&16383)==0 || cur.size()>best.size())) restart((k&65535)==0);
            }
            if(!cur.size()) break;
            if((k&511)==511 && plus()) continue;
            if(!flip() && !plus()) {
                if(best.size()<2) break;
                restart(false);
            }
            update();
        }
        while(dependency(cur)) ++stats.linear;
        rebuild(); update(); restart(true);
    }
};
