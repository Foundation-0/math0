#include "lift.hpp"
#include "walk.hpp"

// Exact binary coordinate descent. A change of basis at one vertex of
// the triangle acts by a basis of rows X and dual columns Y. Enumerate
// X up to row permutations. Bound the cost of the unseen rows by greedy
// basis completion in two binary vector matroids.
struct Axis {
    int a,b,c,n,sz;
    Shape shape;
    int f[64]{},g[64]{},xf[64]{},yg[64]{};
    int row[6]{},col[6]{},rows[6]{},cols[6]{};
    int score=0;
    long long calls=0;
    Axis(int a_,Shape nm,const Scheme<B>& v)
        :a(a_),b((a+1)%3),c((a+2)%3),n(nm[a]),sz(1<<n),shape(nm){
        for(auto& t:v) for(int side=0;side<2;++side) {
            int w=shape[side?c:b];
            for(int j=0;j<w;++j){
                int coord=extract(t[side?c:a],j,side);
                for(int m=1;m<sz;++m) (side?g:f)[m]+=bits(m&coord)&1;
            }
        }
        iota(xf,xf+sz,0); iota(yg,yg+sz,0);
        stable_sort(xf+1,xf+sz,[&](int i,int j){return f[i]<f[j];});
        stable_sort(yg+1,yg+sz,[&](int i,int j){return g[i]<g[j];});
        for(int j=0;j<n;++j) {
            rows[j]=cols[j]=1<<j;
            score+=f[1<<j]+g[1<<j];
        }
    }
    int pos(int i,int k,int side) const {
        return (a==2 && !side) || (c!=2 && side)
            ? k*n+i : i*shape[side?c:b]+k;
    }
    int extract(B word,int j,int side) const {
        int c=0;
        for(int i=0;i<n;++i)c|=word.at(pos(i,j,side))<<i;
        return c;
    }
    void apply(Scheme<B>& v) const {
        for(auto& t:v) for(int side=0;side<2;++side) {
            int w=shape[side?c:b];
            B out{};
            for(int j=0;j<w;++j){
                int vec=extract(t[side?c:a],j,side);
                for(int i=0;i<n;++i) if(bits(vec&(side?cols:rows)[i])&1)
                    out.p|=unit(pos(i,j,side));
            }
            t[side?c:a]=out;
        }
    }
    // Insert a row into the row space represented by a mask of members.
    static Word extend(Word old,int vec) {
        Word next=old;
        for(Word k=old;k;k&=k-1)next|=unit(low(k)^vec);
        return next;
    }
    void visit(int d,int start,int sofar,Word space) {
        ++calls;
        int bound=sofar;
        Word trial=space;
        int need=n-d;
        for(int j=start;j<sz && need;++j) {
            int x=xf[j];
            if(space&unit(x) || trial&unit(x)) continue;
            trial=extend(trial,x); bound+=f[x]; --need;
        }
        if(need || bound>=score) return;
        int missing=(1<<d)-1;
        Word dual=1;
        need=n-d;
        for(int j=1;j<sz && (missing||need);++j) {
            int y=yg[j];
            int prod=0;
            for(int k=0;k<d;++k) prod|=(bits(row[k]&y)&1)<<k;
            if(!prod && need && !(dual&unit(y))) {
                dual=extend(dual,y); bound+=g[y]; --need;
            } else if((prod&missing) && bits(prod)==1) {
                missing^=prod;
                col[low(prod)]=y;
                bound+=g[y];
            }
            if(bound>=score) return;
        }
        if(missing || need) throw runtime_error("incomplete dual");
        if(d==n) {
            score=bound;
            copy(row,row+n,rows); copy(col,col+n,cols);
            return;
        }
        for(int j=start;j<sz;++j) {
            int x=xf[j];
            if(sofar+f[x]*(n-d)>=score) break;
            if(space&unit(x)) continue;
            row[d]=x;
            visit(d+1,j+1,sofar+f[x],extend(space,x));
        }
    }
    bool optimize(Scheme<B>& s) {
        int initial=score;
        visit(0,1,0,1);
        if(initial==score) return false;
        int nnz=weight(s);
        apply(s);
        if(weight(s)!=nnz+score-initial) throw runtime_error("orbit cost");
        return true;
    }
};
int main(int argc,char** argv) try {
    if(argc!=4) throw runtime_error("basis seed xyz outprefix");
    Shape d,nm;
    auto v=readSeed(argv[1],d);
    string dims=argv[2],prefix=argv[3];
    if(dims.size()!=3 || dims.find_first_not_of("23456")!=string::npos) throw runtime_error("dimensions");
    for(int m=0;m<3;++m) nm[m]=dims[m]-'0';
    auto [a,b,c]=nm;
    if(d!=Shape{a*b,b*c,c*a}) throw runtime_error("flattening");
    vector<int> target(d[0]*d[1]*d[2]);
    for(int i=0;i<a;++i) for(int j=0;j<b;++j) for(int k=0;k<c;++k)
        target[flat(d,i*b+j,j*c+k,i*c+k)]=1;
    if(tensor(v,d,2)!=target) throw runtime_error("matrix product");
    cout<<weight(v);
    long long nodes=0;
    bool changed=true;
    while(changed) {
        changed=false;
        for(int m=0;m<3;++m) {
            Axis opt(m,nm,v);
            changed|=opt.optimize(v);
            nodes+=opt.calls;
        }
    }
    if(tensor(v,d,2)!=target) throw runtime_error("basis invariant");
    Lift l;
    auto signs=l.run(v,d,target);
    writeScheme(prefix+".f2",v,d);
    if(!signs.empty()) writeScheme(prefix+".lift",signs,d);
    cout<<" "<<weight(v)<<" "<<l.status<<" "<<nodes<<"\n";
    return 0;
} catch(const exception& e) {
    cerr<<e.what()<<"\n";
    return 1;
}
