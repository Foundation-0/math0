// Independent audit by ordered row generation, exact graph matching and forbidden patterns.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
namespace B {
using std::vector;
constexpr int cap=22;
struct Matrix {
    int size=0;
    bool data[cap][cap]{};
    int deg[cap]{};
    int links=0;
    explicit Matrix(int n):size(n){}
    void assign(int i,int j,bool yes){
        int delta=int(yes)-int(data[i][j]);
        deg[i]+=delta;
        deg[j]+=delta;
        links+=delta;
        data[i][j]=data[j][i]=yes;
    }
    bool two(int target)const{
        int paint[cap]{},queue[cap]{};
        for(int r=0;r<size;r++)if(!paint[r]&&(target<0||data[target][r])){
            int k=1;
            queue[0]=r;
            paint[r]=1;
            for(int t=0;t<k;t++){
                int u=queue[t];
                for(int v=0;v<size;v++)if(data[u][v]&&(target<0||data[target][v])){
                    if(paint[v]==paint[u])return false;
                    if(!paint[v]){
                        paint[v]=-paint[u];
                        queue[k++]=v;
                    }
                }
            }
        }
        return true;
    }
    bool check()const{
        for(int i=0;i<size;i++)if(!two(i))return false;
        return true;
    }
    bool stableLimit(int limit,int last)const{
        for(int i=last;i<size;i++)for(int j=0;j<i;j++)if(!data[i][j])
            for(int k=0;k<j;k++)if(!data[i][k]&&!data[j][k]){
                if(limit==2)return false;
                for(int l=0;l<k;l++)if(!data[i][l]&&!data[j][l]&&!data[k][l])return false;
            }
        return true;
    }
    bool three(int skip)const{
        int c[cap]{};
        auto go=[&](auto recur,int p)->bool{
            if(p==size)return true;
            if(p==skip)return recur(recur,p+1);
            unsigned seen=0;
            for(int j=0;j<p;j++)if(j!=skip&&data[p][j])seen|=1u<<c[j];
            for(int a=0;a<3;a++)if(!(seen>>a&1)){
                c[p]=a;
                if(recur(recur,p+1))return true;
            }
            return false;
        };
        return go(go,0);
    }
    bool isomorphic(const Matrix& y)const{
        if(links!=y.links||size!=y.size)return false;
        int perm[cap]{};
        bool used[cap]{};
        auto place=[&](auto recur,int i)->bool{
            if(i==size)return true;
            for(int j=0;j<size;j++)if(!used[j]&&deg[i]==y.deg[j]){
                int k=0;
                while(k<i&&data[i][k]==y.data[j][perm[k]])k++;
                if(k<i)continue;
                perm[i]=j;
                used[j]=true;
                if(recur(recur,i+1))return true;
                used[j]=false;
            }
            return false;
        };
        return place(place,0);
    }
};
// Order by nondecreasing degree. Once a row is fixed, it cannot fall below its predecessor.
enum class Kind{core,inner,outer};
vector<Matrix> inventory(int n,Kind kind){
    Matrix x(n);
    vector<Matrix> reps;
    auto fill=[&](auto visit,int i)->void{
        if(i<n){
            for(int code=0;code<(1<<(n-1-i));code++){
                for(int j=i+1;j<n;j++)x.assign(i,j,code>>(j-1-i)&1);
                if(i&&x.deg[i]<x.deg[i-1])continue;
                if(kind==Kind::core&&x.deg[i]<3)continue;
                bool ok=true;
                for(int j=i+1;j<n;j++)if(x.deg[j]+n-i-2<x.deg[i])ok=false;
                // Lexicographically least matrix among degree-ordered labellings.
                if(i && x.deg[i]==x.deg[i-1]){
                    for(int j=0;j<n;j++){
                        if(j==i-1||j==i||x.data[i-1][j]==x.data[i][j])continue;
                        if(x.data[i-1][j])ok=false;
                        break;
                    }
                }
                if(!ok)continue;
                visit(visit,i+1);
            }
            return;
        }
        if(kind==Kind::inner&&(!x.two(-1)||!x.stableLimit(3,0)))return;
        if(kind==Kind::outer&&!x.stableLimit(2,0))return;
        if(!x.check())return;
        if(kind==Kind::core){
            if(x.three(-1))return;
            for(int j=0;j<n;j++)if(!x.three(j))return;
        }
        for(auto& y:reps)if(y.isomorphic(x))return;
        reps.push_back(x);
    };
    fill(fill,0);
    return reps;
}
// Independent labelled pattern dictionary. Value 1 means an immediate obstruction, 2 a derived one.
using Septet=std::array<int,7>;
unsigned char dictionary[1u<<21]{};
int number(const Matrix& x,const Septet& p){
    int code=0;
    for(int i=1;i<7;i++)for(int j=0;j<i;j++)code=2*code+int(x.data[p[i]][p[j]]);
    return code;
}
void registerGraph(const Matrix& x,int rank){
    Septet ids{0,1,2,3,4,5,6};
    do{dictionary[number(x,ids)]=rank;}while(std::next_permutation(ids.begin(),ids.end()));
}
vector<Septet> ends[cap];
void setup(){
    for(int r=6;r<cap;r++){
        Septet p{};
        p[6]=r;
        auto pick=[&](auto body,int i,int start)->void{
            if(i==6){ends[r].push_back(p);return;}
            for(int j=start;j<r;j++){
                p[i]=j;
                body(body,i+1,j+1);
            }
        };
        pick(pick,0,0);
    }
}
bool forbidden(const Matrix& x,int rank){
    for(auto& q:ends[x.size-1]){
        int label=dictionary[number(x,q)];
        if(label&&label<=rank)return true;
    }
    return false;
}
Matrix attach(Matrix x,int footprint){
    if(x.size>=cap-1)throw std::runtime_error("matrix overflow");
    int p=x.size++;
    for(int j=0;j<p;j++)if(footprint>>j&1)x.assign(p,j,true);
    return x;
}
// For each row record the four-colourings (represented by their indices) that fail on it.
using Colours=std::array<int,9>;
struct Rainbow {
    vector<Colours> proper;
    vector<int> rows;
    vector<vector<int>> clashes;
    vector<vector<int>> options;
    Rainbow(const Matrix& x){
        int n=x.size;
        for(int i=0;i<(1<<(2*n));i++){
            Colours word{};
            bool ok=true;
            for(int u=0;u<n;u++){
                word[u]=(i>>(2*u))&3;
                for(int v=0;v<u;v++)if(x.data[u][v]&&word[u]==word[v])ok=false;
            }
            if(ok)proper.push_back(word);
        }
        options.resize(proper.size());
        for(int a=(1<<n)-1;a>0;a--)if(attach(x,a).check()){
            vector<int> conflict;
            for(int r=0;r<int(proper.size());r++){
                int seen=0;
                for(int i=0;i<n;i++)if(a>>i&1)seen|=1<<proper[r][i];
                if(seen==15){
                    conflict.push_back(r);
                    options[r].push_back(rows.size());
                }
            }
            clashes.push_back(conflict);
            rows.push_back(a);
        }
    }
    bool immediate()const{
        for(auto& q:options)if(q.empty())return true;
        return false;
    }
    bool possible(const Matrix& x,vector<int>& taken,int rank)const{
        int best=-1;
        for(int i=0;i<int(taken.size());i++)if(!taken[i]&&(best<0||options[i].size()<options[best].size()))best=i;
        if(best<0)return true;
        if(x.size==14&&rank==3)return false; // at most five new rows for a 9-core
        for(int id:options[best]){
            Matrix y=attach(x,rows[id]);
            if(!y.check()||forbidden(y,rank))continue;
            for(int u:clashes[id])taken[u]++;
            bool success=possible(y,taken,rank);
            for(int u:clashes[id])taken[u]--;
            if(success)return true;
        }
        return false;
    }
};
void critical(){
    for(int n=4;n<=9;n++){
        auto cores=inventory(n,Kind::core);
        if(n<7&&!cores.empty())throw std::runtime_error("small graph");
        if(n==7)for(auto& q:cores)if(Rainbow(q).immediate())registerGraph(q,1);
        for(auto& q:cores){
            Rainbow a(q);
            vector<int> taken(a.proper.size());
            if(a.possible(q,taken,n==7?1:(n==9?3:2)))throw std::runtime_error("extension survived");
        }
        if(n==7)for(auto& q:cores)if(!Rainbow(q).immediate())registerGraph(q,2);
        if(n>=7){
            if(cores.size()!=(n==9?124:7))throw std::runtime_error("critical count");
            std::cout<<"critical "<<n<<" excluded "<<cores.size()<<'\n';
        }
    }
}
void gluing(const Matrix& near,const Matrix& far){
    int d=near.size;
    Matrix base=near;
    base.size++;
    for(int i=0;i<d;i++)base.assign(i,d,true);
    // Grow the outside one vertex at a time from a fixed rooted closed neighbourhood.
    vector<vector<int>> masks(far.size);
    for(int p=0;p<far.size;p++)for(int code=0;code<(1<<d);code++){
        int total=far.deg[p];
        for(int j=0;j<d;j++)total+=(code>>j)&1;
        if(total>=5&&total<=d)masks[p].push_back(code);
    }
    auto grow=[&](auto rec,const Matrix& x,int p)->void{
        if(p==far.size)throw std::runtime_error("gluing survived");
        for(int code:masks[p]){
            Matrix z=attach(x,code);
            for(int i=0;i<p;i++)z.assign(x.size,d+1+i,far.data[p][i]);
            bool viable=true;
            for(int j=0;j<d;j++)if(z.deg[j]>d||z.deg[j]+12-z.size<5)viable=false;
            if(!viable||!z.stableLimit(3,x.size)||!z.check()||forbidden(z,2))continue;
            rec(rec,z,p+1);
        }
    };
    grow(grow,base,0);
}
void bound(){
    for(int d=5;d<=6;d++){
        auto near=inventory(d,Kind::inner);
        auto far=inventory(11-d,Kind::outer);
        for(auto& u:near)for(auto& v:far)gluing(u,v);
        auto pairs=near.size()*far.size();
        if(pairs!=(d==5?112u:108u))throw std::runtime_error("pairs");
        std::cout<<"root "<<d<<" pairs "<<pairs<<" survivors 0\n";
    }
}
}
int main(){
    B::setup();
    B::critical();
    B::bound();
}
