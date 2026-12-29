// Undirected covers. Nonbacktracking capacities apply even to permutation lifts.
#include <bits/stdc++.h>
using namespace std;
using Count=long long;
using Row=vector<int>;
using Matrix=vector<Row>;
void require(bool good){if(!good)throw runtime_error("lift invariant");}
struct Base{
    string name;
    int n,d;
    Matrix adj;
    vector<pair<int,int>> chord;
    Base(string name,int n,int d):name(name),n(n),d(d),adj(n){}
    void add(int i,int j){
        require(0<=i&&i<n&&0<=j&&j<n&&i!=j);
        if(find(adj[i].begin(),adj[i].end(),j)!=adj[i].end())return;
        adj[i].push_back(j);adj[j].push_back(i);
    }
    void prepare(){
        Matrix tree(n,Row(n));
        Row seen(n);seen[0]=1; Row q{0};
        for(int i=0;i<(int)q.size();i++)for(int v:adj[q[i]])if(!seen[v]){
            tree[q[i]][v]=tree[v][q[i]]=1;
            q.push_back(v);seen[v]=1;
        }
        require((int)q.size()==n);
        for(int i=0;i<n;i++){
            require((int)adj[i].size()==d);
            for(int j:adj[i])if(i<j&&!tree[i][j])chord.emplace_back(i,j);
        }
    }
    vector<Count> capacities() const{
        vector<Count> caps(11,1LL<<60);
        for(int s=0;s<n;s++){
            vector<Count>b(n),a(n),total(n);
            a[s]=total[s]=1;
            for(int k=1;k<=10;k++){
                vector<Count>c(n);
                for(int i=0;i<n;i++){
                    for(int j:adj[i])c[i]+=a[j];
                    c[i]-=(k==2?d:d-1)*b[i];
                    require(c[i]>=0);total[i]+=c[i];caps[k]=min(caps[k],total[i]);
                }
                b.swap(a);a.swap(c);
            }
        }
        return caps;
    }
};
vector<Base> bases(){
    vector<Base> w;
    for(int d=3;d<=14;d++){
        Base v("K"+to_string(d+1),d+1,d);
        for(int i=0;i<=d;i++)for(int j=i+1;j<=d;j++)v.add(i,j);
        w.push_back(v);
    }
    Base p("Petersen",10,3);
    for(int i=0;i<5;i++){p.add(i,(i+1)%5);p.add(i,i+5);p.add(i+5,5+(i+2)%5);}
    w.push_back(p);
    auto lcf=[&](string name,int n,Row c){
        Base v(name,n,3);
        for(int i=0;i<n;i++){v.add(i,(i+1)%n);v.add(i,(i+n+c[i%c.size()])%n);}
        w.push_back(v);
    };
    lcf("McGee",24,{12,7,-7});lcf("TutteCoxeter",30,{-13,-9,7,-7,9,13});
    Base h("HoffmanSingleton",50,7);
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        h.add(5*i+j,5*i+(j+1)%5);h.add(25+5*i+j,25+5*i+(j+2)%5);
        for(int k=0;k<5;k++)h.add(5*i+j,25+5*k+(i*k+j)%5);
    }
    w.push_back(h);
    for(int q:{3,5,7,11,13}){
        Matrix pts;
        for(int i=0;i<q;i++)for(int j=0;j<q;j++)pts.push_back({1,i,j});
        for(int i=0;i<q;i++)pts.push_back({0,1,i});
        pts.push_back({0,0,1});
        Base v("Polarity"+to_string(q),pts.size(),q+1);Row iso;
        for(int i=0;i<v.n;i++)for(int j=i;j<v.n;j++){
            if(inner_product(pts[i].begin(),pts[i].end(),pts[j].begin(),0)%q)continue;
            if(i==j)iso.push_back(i);else v.add(i,j);
        }
        require((int)iso.size()==q+1);
        for(int i=0;i<=q;i+=2)v.add(iso[i],iso[i+1]);
        w.push_back(v);
    }
    for(auto& v:w)v.prepare();
    return w;
}
struct Lift {
    const Base& v;
    int m,D,n;
    bool dih;
    Matrix label,right;
    Row inv,Q,seen;
    int stamp=0;
    Count trials=0,success=0,covered=0;
    Matrix autom;
    int best;
    Lift(const Base& v,int m,int D,bool dih):v(v),m(m),D(D),n(m*v.n),dih(dih),
        label(v.n,Row(v.n)),right(m,Row(m)),inv(m),Q(n),seen(n),best(n){
        int p=dih?m/2:m;
        for(int y=0;y<m;y++){
            for(int x=0;x<m;x++)right[y][x]=((x/p)^(y/p))*p+(x+(x>=p?m-y:y))%p;
            auto it=find(right[y].begin(),right[y].end(),0);
            require(it!=right[y].end());inv[y]=int(it-right[y].begin());
        }
    }
    void set(int j,int z){
        auto [x,y]=v.chord[j];label[x][y]=z;label[y][x]=inv[z];
    }
    int missing(int s){
        ++stamp;
        int b=0,t=1;seen[Q[0]=s*m]=stamp;
        for(int i=0;i<D;i++){
            int end=t;
            for(;b<end;b++){
                int x=Q[b]/m,z=Q[b]%m;
                for(int y:v.adj[x]){
                    int p=y*m+right[label[x][y]][z];
                    if(seen[p]!=stamp){
                        seen[p]=stamp;Q[t++]=p;
                        if(t==n)return 0;
                    }
                }
            }
        }
        return n-t;
    }
    int evaluate(Count weight){
        trials++;covered+=weight;
        int score=missing(0);
        best=min(best,score);
        if(!score){
            for(int x=1;x<v.n;x++)if(missing(x))return 0;
            if(!success){
                cerr<<"positive "<<v.name<<" "<<D<<" "<<m<<" "<<dih;
                for(auto [i,j]:v.chord)cerr<<" "<<label[i][j];
                cerr<<endl;
            }
            success+=weight;
        }
        return score;
    }
    void enumerate(int j,const Row& active){
        if(j==(int)v.chord.size()){
            require(autom.size()%active.size()==0);evaluate(autom.size()/active.size());return;
        }
        Row fix;
        for(int z=0;z<m;z++){
            fix.clear();bool minimal=true;
            for(int a:active){
                if(autom[a][z]<z){minimal=false;break;}
                if(autom[a][z]==z)fix.push_back(a);
            }
            if(minimal){set(j,z);enumerate(j+1,fix);}
        }
    }
    void exhaust(Count size){
        int p=dih?m/2:m;
        for(int a=1;a<p;a++)if(gcd(a,p)==1)for(int b=0;b<(dih?p:1);b++){
            Row f(m);
            for(int z=0;z<m;z++)f[z]=(z/p)*p+(z*a+(z/p)*b)%p;
            autom.push_back(f);
        }
        Row all(autom.size());iota(all.begin(),all.end(),0);enumerate(0,all);
        require(covered==size);
    }
    void sample(int budget){
        mt19937 gen(1913171*m+137*D+17*v.n+dih);
        int k=v.chord.size();
        while(trials<budget&&!success){
            for(int i=0;i<k;i++)set(i,gen()%m);
            int e=evaluate(1);
            for(int step=0;step<79&&trials<budget&&!success;step++){
                int j=gen()%k;auto [x,y]=v.chord[j];int old=label[x][y];
                set(j,(old+1+gen()%(m-1))%m);
                int q=evaluate(1);
                if(q>e&&gen()%32) set(j,old);else e=q;
            }
        }
    }
};
#ifndef AUXILIARY_DECKS
int main(){
    Count ref[15][11];
    for(int d=3;d<=14;d++)for(int D=2;D<=10;D++)require(bool(cin>>ref[d][D]));
    cout<<"base,degree,D,reference,cap,deck,m,method,trials,represented,success,min_missing_at_root"<<endl;
    for(const auto& v:bases()){
        auto caps=v.capacities();
        for(int D=2;D<=10;D++){
            Count limit=ref[v.d][D],lo=limit/v.n+1,hi=caps[D];
            auto prefix=[&](){cout<<v.name<<','<<v.d<<','<<D<<','<<limit<<','<<hi<<',';};
            if(lo>hi){prefix();cout<<"any,0,capacity,0,0,0,-"<<endl;continue;}
            if(lo*v.n>8192){prefix();cout<<"none,0,size,0,0,0,-"<<endl;continue;}
            for(int dih=0;dih<2;dih++){
                int first=dih?max(6LL,lo+(lo&1)):lo;
                for(int m=first;m<=hi&&v.n*m<=8192;m+=1+dih){
                    Count size=1;
                    for(size_t i=0;i<v.chord.size()&&size<=50000000;i++)size*=m;
                    bool exact=size<=50000000;
                    if(!exact&&m>first)break;
                    Lift g(v,m,D,dih);
                    if(exact)g.exhaust(size);else g.sample(max(1000,10000000/(g.n*v.d)));
                    prefix();
                    cout<<(dih?"dihedral":"cyclic")<<','<<m<<','<<(exact?"exhaustive":"sample")
                        <<','<<g.trials<<','<<g.covered<<','<<g.success<<','<<g.best<<endl;
                }
            }
        }
    }
}

#endif
