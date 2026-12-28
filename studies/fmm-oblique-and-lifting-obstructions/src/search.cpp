// Signed or binary linear circuits, with transposition on the output leg.
#include "maps.hpp"
using namespace mm;
using Key=uint64_t;
using Keys=vector<Key>;
mt19937 gen;
int draw(int n){return int(gen()%n);}
int norm(const V& v){int w=0;for(int x:v)w+=abs(x);return w;}
int height(const V& v){int w=0;for(int x:v)w=max(w,abs(x));return w;}
int sz(const V& x){return int(x.size());}
Stage live(const Stage& z,int n){
    Stage out;
    V idx(n+1+z.g.size());
    for(int x:z.taps)idx[abs(x)]=1;
    for(int j=int(z.g.size())-1;j>=0;j--)if(idx[n+1+j])idx[abs(z.g[j].x)]=idx[abs(z.g[j].y)]=1;
    auto remap=[&](int x){return x<0?-idx[-x]:idx[x];};
    iota(idx.begin(),idx.begin()+n+1,0);
    for(int j=0;j<int(z.g.size());j++)if(idx[n+1+j])idx[n+1+j]=out.add(n,remap(z.g[j].x),remap(z.g[j].y));
    for(int x:z.taps)out.taps.push_back(remap(x));
    return out;
}
// Fingerprints only guide search. Full vector reconstruction checks each winner.
template<class T,int N> struct Table {
    struct Cell{Key key; T val; unsigned tag;};
    Cell entries[1<<N]{};
    unsigned stamp=1;
    void reset(){if(++stamp==0){for(auto& c:entries)c.tag=0;stamp=1;}}
    Cell& cell(Key x){
        unsigned i=unsigned((x*0x9e3779b97f4a7c15ULL)>>(64-N));
        while(entries[i].tag==stamp&&entries[i].key!=x)i=(i+1)&((1u<<N)-1);
        return entries[i];
    }
    T get(Key x){auto& c=cell(x);return c.tag==stamp?c.val:T{};}
    T& operator[](Key x){auto& c=cell(x);if(c.tag!=stamp)c={x,T{},stamp};return c.val;}
};
Table<int,11> ids;
struct Edge{int a,b,score;};
Table<Edge,19> pairsTable;
struct Builder{
    bool bin;
    int n;
    Keys units,targets,need,w;
    const Mat& rows;
    Stage plan;
    Key neg(Key x)const{return bin?x:-x;}
    Key plus(Key x,Key y)const{return bin?x^y:x+y;}
    Key tag(Key x)const{return min(x,neg(x));}
    int lookup(Key x)const{return ids.get(x);}
    void enter(Key x){
        require(w.size()<500);
        w.push_back(x);
        if(!bin)ids[-x]=1-int(w.size());
        ids[x]=int(w.size())-1;
    }
    Builder(const Mat& m,bool binary):bin(binary),n(sz(m[0])),rows(m){
        mt19937_64 rng(131713);
        for(int i=0;i<n;++i)units.push_back(bin?(1ULL<<i):rng());
        clear();
        for(auto& v:rows){
            Key x=0;
            for(int j=0;j<n;j++)x+=units[j]*v[j];
            targets.push_back(x);
            if(!lookup(x)&&find(need.begin(),need.end(),tag(x))==need.end())need.push_back(tag(x));
        }
    }
    void clear(){
        ids.reset();w.assign(1,0);plan.g.clear();plan.taps.clear();
        for(Key x:units)enter(x);
    }
    bool take(Key x){
        if(lookup(x))return false;
        for(int j=1;j<int(w.size());j++){
            if(int t=lookup(plus(x,neg(w[j])))){plan.add(n,j,t);enter(x);return true;}
            if(!bin)if(int t=lookup(x+w[j])){plan.add(n,-j,t);enter(x);return true;}
        }
        return false;
    }
    int close(){
        int left;
        size_t old;
        do{
            old=w.size();left=0;
            for(Key x:need)if(!lookup(x)&&!take(x))++left;
        }while(left&&old!=w.size());
        return left;
    }
    Stage result(){
        plan.taps.clear();
        for(Key x:targets){int t=lookup(x);require(t!=0);plan.taps.push_back(t);}
        return live(plan,n);
    }
    void grow(size_t from){
        for(int i=int(from);i<int(w.size());i++)for(int j=1;j<=i;j++){
            for(int h=0;h<=(bin?0:1);h++){
                Key x=plus(w[i],h?neg(w[j]):w[j]);
                if(!x||lookup(x))continue;
                int sig=x==tag(x)?1:-1;
                auto& e=pairsTable[tag(x)];
                if(!e.a)e={sig*i,(h?-sig:sig)*j,0};
            }
        }
    }
    // If no form lies within one helper, decompose a shortest residual.
    void bridge(){
        int best=100000,ways=0;
        V pieces;
        for(size_t i=0;i<rows.size();i++)if(!lookup(targets[i])){
            int weight=norm(rows[i]);
            if(weight>best)continue;
            if(weight<best){ways=0;best=weight;}
            if(draw(++ways))continue;
            pieces.clear();
            for(int j=0;j<n;j++)for(int l=0;l<abs(rows[i][j]);l++)pieces.push_back(rows[i][j]<0?-j-1:j+1);
        }
        require(sz(pieces)>1);
        while(sz(pieces)>1){
            int j=draw(sz(pieces));swap(pieces[j],pieces.back());
            int a=pieces.back();pieces.pop_back();
            int q=draw(sz(pieces)),b=pieces[q];
            Key x=plus(a>0?w[a]:neg(w[-a]),b>0?w[b]:neg(w[-b]));
            if(!lookup(x)){enter(x);plan.add(n,a,b);}
            pieces[q]=lookup(x);
        }
        require(!pieces.empty());
    }
    Stage solve(int jitter){
        clear();pairsTable.reset();size_t prev=1;
        while(close()){
            grow(prev);prev=w.size();
            Keys opts;
            auto flag=[&](Key v){
                Key x=tag(v);auto& e=pairsTable.cell(x);
                if(e.tag!=pairsTable.stamp||lookup(x))return;
                if(!e.val.score)opts.push_back(x);
                e.val.score+=8;
            };
            for(Key x:need)if(!lookup(x)){
                for(size_t i=1;i<w.size();i++){
                    flag(plus(x,neg(w[i])));
                    if(!bin)flag(x+w[i]);
                }
            }
            if(opts.empty()){bridge();continue;}
            for(Key x:need)if(!lookup(x))for(Key y:need)if(!lookup(y)&&y<x){
                auto credit=[&](Key z){auto& e=pairsTable.cell(tag(z));if(e.tag==pairsTable.stamp&&e.val.score)++e.val.score;};
                credit(plus(x,neg(y)));if(!bin)credit(x+y);
            }
            Key win=0;int high=-1;
            for(Key x:opts){
                auto& e=pairsTable[x];int score=e.score*100+draw(jitter);e.score=0;
                if(score>high){high=score;win=x;}
            }
            auto [a,b,score]=pairsTable[win];(void)score;
            plan.add(n,a,b);enter(win);
        }
        return result();
    }
    Keys helpers(const Stage& z){
        Keys extra;
        clear();
        for(auto [a,b,d]:z.g){
            require(d==1);
            auto val=[&](int j){return j<0?neg(w[-j]):w[j];};
            Key x=plus(val(a),val(b));enter(x);
            if(find(need.begin(),need.end(),tag(x))==need.end()&&x)extra.push_back(tag(x));
        }
        return extra;
    }
    bool cover(const Keys& extra){
        clear();
        for(;;){
            if(!close())return true;
            size_t before=w.size();
            for(Key x:extra)take(x);
            if(before==w.size())return false;
        }
    }
    Stage refine(Stage best,int trials){
        Keys h=helpers(best);
        for(int t=0;t<trials&&!h.empty();t++){
            Keys g=h;
            int j=draw(int(g.size()));swap(g[j],g.back());
            Key old=g.back();g.pop_back();
            if(!cover(g)){
                bool success=false;
                // A replacement either completes a target or enables a later helper.
                Keys avail=w,wait=need;
                wait.insert(wait.end(),g.begin(),g.end());
                Keys candidates;
                pairsTable.reset();grow(1);
                for(Key x:wait)if(!lookup(x)){
                    auto attempt=[&](Key y){y=tag(y);if(y!=old&&pairsTable.get(y).a&&!lookup(y))candidates.push_back(y);};
                    for(size_t i=1;i<avail.size();i++){
                        attempt(plus(x,neg(avail[i])));if(!bin)attempt(x+avail[i]);
                    }
                }
                for(int a=0;a<20&&!candidates.empty();a++){
                    int pick=draw(int(candidates.size()));
                    g.push_back(candidates[pick]);
                    if(cover(g)){success=true;break;}
                    g.pop_back();candidates[pick]=candidates.back();candidates.pop_back();
                }
                if(!success)continue;
            }
            Stage test=result();
            if(test.g.size()<=best.g.size()){best=test;h=helpers(best);}
        }
        return best;
    }
};
int cost(const SLP& z){int k=0;for(auto& s:z.stages)k+=int(s.g.size());return k;}
SLP synth(Shape h,const Factors& t,int rounds,int refine){
    h.r=int(t[0].size());SLP z(h);
    for(int i=0;i<3;i++){
        Builder a(t[i],h.p);Stage best;
        for(int j=0;j<rounds;j++){
            Stage g=a.solve(1+draw(2000));
            if(!j||g.g.size()<best.g.size())best=g;
            if(best.g.size()==a.need.size())break;
        }
        best=a.refine(best,refine);
        z.stages[i]=i==2?reverseGraph(best,h.c()):best;
    }
    require(z.maps()==t,"map mismatch");verify(h,t);return z;
}
// A rank-preserving flip along a signed common factor. A zero term is removed.
bool flip(Factors& t,bool bin){
    int count=0,d=0,a=0,b=0,sg=1;
    for(int u=0;u<3;u++)for(int i=1;i<int(t[u].size());i++)for(int j=0;j<i;j++){
        auto& x=t[u][i];auto& y=t[u][j];
        int s=1;
        if(x!=y){
            if(bin||!equal(x.begin(),x.end(),y.begin(),[](int p,int q){return p==-q;}))continue;
            s=-1;
        }
        if(!draw(++count)){d=u;a=i;b=j;sg=s;}
    }
    if(!count)return false;
    if(draw(2))swap(a,b);
    int e=(d+1)%3,f=(d+2)%3,s=draw(2)?1:-1;
    for(int k=0;k<sz(t[e][a]);k++)t[e][a][k]+=s*t[e][b][k];
    for(int k=0;k<sz(t[f][b]);k++)t[f][b][k]-=s*sg*t[f][a][k];
    if(bin)for(auto v:{&t[e][a],&t[f][b]})for(int& x:*v)x&=1;
    for(int i=int(t[0].size())-1;i>=0;i--)if(!norm(t[e][i])||!norm(t[f][i]))
        for(auto& m:t)m.erase(m.begin()+i);
    return true;
}
void shear(Factors& t,const Shape& h){
    int axis=draw(3),q=h.s?4:V{h.m,h.k,h.n}[axis];
    int a=draw(q),b=(a+1+draw(q-1))%q,s=draw(2)?1:-1;
    auto row=[&](int u,int cols,int dst,int src,int d){
        for(auto& x:t[u])for(int j=0;j<cols;j++)x[dst*cols+j]+=d*x[src*cols+j];
    };
    auto col=[&](int u,int cols,int dst,int src,int d){
        for(auto& x:t[u])for(int j=0;j<sz(x);j+=cols)x[dst+j]+=d*x[src+j];
    };
    if(h.s){
        // A' = S A S^T, B' = S^-T B S^-1, AB = S^-1 (A'B') S.
        auto congruence=[&](Mat& l,int i,int j,int d){
            for(auto& v:l){
                V z=v;
                auto scatter=[&](int x,int y,int coeff){
                    if(h.s==2&&x==y)return;
                    z[h.idx(x,y,4)]+=h.s==2&&x>y?-coeff:coeff;
                };
                for(int x=0;x<4;x++)for(int y=x+(h.s==2);y<4;y++){
                    int c=v[h.idx(x,y,4)];
                    if(x==i)scatter(j,y,d*c);
                    if(y==i)scatter(x,j,d*c);
                    if(x==i&&y==i)scatter(j,j,c);
                }
                v=z;
            }
        };
        congruence(t[0],a,b,s);congruence(t[1],b,a,-s);
        row(2,4,a,b,-s);col(2,4,b,a,s);
    }else if(axis==0){row(0,h.k,b,a,s);row(2,h.n,a,b,-s);}
    else if(axis==1){col(0,h.k,a,b,-s);row(1,h.n,b,a,s);}
    else {col(1,h.n,a,b,-s);col(2,h.n,b,a,s);}
    if(h.p)for(auto& side:t)for(auto& v:side)for(int& x:v)x&=1;
}
int peak(const Factors& t){
    int mx=0;for(auto& l:t)for(auto& v:l)mx=max(mx,height(v));return mx;
}
int metric(const Factors& t,const Shape& h){
    int c=0;
    for(auto& l:t){
        Builder a(l,h.p);
        c+=1000*int(a.need.size())+190*a.close();
        for(auto& v:l)c+=norm(v)*(h.s||h.den>1?20:3);
    }
    return c;
}
// Move one power of two between two factors of the same summand.
bool balance(Factors& t){
    int i=0,j=0,num=0;
    for(int a=0;a<3;a++)for(int b=0;b<int(t[a].size());b++)
        if(all_of(t[a][b].begin(),t[a][b].end(),[](int x){return x%2==0;})&&!draw(++num)){i=a;j=b;}
    if(!num)return false;
    for(int& x:t[i][j])x/=2;
    for(int& x:t[(i+1+draw(2))%3][j])x*=2;
    return true;
}
#ifndef REDUCE_TABLE
int main(int argc,char** argv){
    require(argc>=4);
    string out=argv[1];int trials=stoi(argv[2]);
    cout<<"seed tries flips basis transfers accepted shortlist rank_in rank_out height_in height_out fixed_cse left right output final changed"<<endl;
    for(int arg=3;arg<argc;arg++){
        string name=argv[arg];
        gen.seed(241);
        Shape h;auto t=readfac("seeds/"+name+".fac",h);verify(h,t);
        SLP best=synth(h,t,60,300);
        int initial=cost(best);
        Factors cur=t,lo=t;
        int current=metric(cur,h),low=current,flips=0,bases=0,transfers=0,accepted=0;
        map<int,Factors> top;
        for(int j=0;j<trials;j++){
            if(!(j%200)){cur=draw(2)?t:lo;current=metric(cur,h);}
            auto v=cur;
            int op=draw(10);
            if(op<5&&flip(v,h.p))flips++;
            else if(op<8&&h.den>1&&balance(v))transfers++;
            else {shear(v,h);bases++;}
            if(peak(v)>peak(t))continue;
            int score=metric(v,h)+1000000*(int(v[0].size())-h.r);
            if(score<current+draw(1+(200-j%200)*15)){
                accepted++;cur=v;current=score;
                if(score<low){low=score;lo=v;}
            }
            if(score<=low+6000){
                top.emplace(score,v);
                if(top.size()>20)top.erase(prev(top.end()));
            }
        }
        for(auto& entry:top){
            auto z=synth(h,entry.second,6,12);
            if(z.r<best.r||(z.r==best.r&&cost(z)<cost(best)))best=z;
        }
        auto z=synth(h,best.maps(),90,350);
        for(int j=0;j<3;j++)if(z.stages[j].g.size()<best.stages[j].g.size())best.stages[j]=z.stages[j];
        verify(best,best.maps());
        best.write(out+"/"+name+".slp");
        cout<<name<<" "<<trials<<" "<<flips<<" "<<bases<<" "<<transfers<<" "<<accepted<<" "<<top.size()<<" "<<h.r<<" "<<best.r<<" "<<peak(t)<<" "<<peak(best.maps())<<" "<<initial;
        for(auto& s:best.stages)cout<<" "<<s.g.size();
        cout<<" "<<cost(best)<<" "<<(best.maps()!=t)<<endl;
    }
}
#endif
