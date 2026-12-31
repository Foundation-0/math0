// Generate signs from the mod 4 nullspace. Hash two symmetric blocks,
// then stream the other two against random feasible triples (U,V,S).
#define JOIN_SEARCH
#include "hinge.cpp"
complex<double> roots[16][32];
struct Word{
    string data; u64 hsh=0;int square=0;
    vector<double> psd;
    Word(int r) {
        int s=0;
        for(int i=0;i<m;i++)s+=a[r][i],data+="-0+"[a[r][i]+1];
        square=s*s;
        for(int k=1;k<=l;k++){
            int p=0;for(int i=0;i<m;i++)p+=a[r][i]*a[r][i+k];
            hsh=hsh*11995408973635179863ULL+p;
            complex<double> f;
            for(int i=0;i<m;i++)f+=double(a[r][i])*roots[k][i];
            psd.push_back(norm(f));
        }
    }
};
vector<Word> signs(int r,int w){
    vector<int> pos;
    for(int i=0;i<=l;i++)if(a[r][i])pos.push_back(i);
    if(pos.empty())return {Word(r)};
    vector<Word> ans;
    for(int i=0;i<(1<<(pos.size()-1));i++){
        if(i)flip({r,pos[__builtin_ctz(i)]});
        Word t(r);
        if(mult[r]*t.square<=w&&mult[r]*(*max_element(t.psd.begin(),t.psd.end()))<w+0.01)ans.push_back(t);
    }
    mt19937 g(pick(1<<30));shuffle(ans.begin(),ans.end(),g);
    return ans;
}
struct Pair{u64 key;int i,j,sq;};
bool check(int w,vector<string> const& b){
    auto val=[](char x){return (x=='+')-(x=='-');};
    for(int t=0;t<m;t++){
        int z=0;
        for(auto& row:b)for(int i=0;i<m;i++)z+=val(row[i])*val(row[mod(i+t)]);
        if(z!=(t?0:w))return false;
    }
    cout<<8*m<<" "<<w;
    for(auto& row:b)cout<<" "<<row;
    cout<<endl;return true;
}
long long probes;
bool join(int w,int iters){
    vector<vector<Word>> vec;
    for(int r=3;r<7;r++)vec.push_back(signs(r,w));
    sort(vec.begin(),vec.end(),[](auto&x,auto&y){return x.size()>y.size();});
    auto &c=vec[0], &d=vec[1], &e=vec[2], &f=vec[3];
    auto s=signs(2,w);
    if(s.empty()||f.empty())return false;
    // Fix the exact squared-sum split before the join.
    int totals[256]={},wanted=-1;
    vector<int> byD[256],byF[256];
    for(int i=0;i<(int)d.size();i++)byD[d[i].square].push_back(i);
    for(int i=0;i<(int)f.size();i++)byF[f[i].square].push_back(i);
    for(auto& x:c)for(int k=0;k+x.square<=w;k++)totals[x.square+k]+=byD[k].size();
    int best=*max_element(totals,totals+w+1);
    if(!best)return false;
    do {wanted=pick(w+1);}while(totals[wanted]<max(1,min(3000000,best/3)));
    int size=1;while(size<min(1<<23,totals[wanted]*2))size*=2;
    vector<uint32_t> tab(size),tag(size);
    for(int i=0;i<(int)c.size();i++)if(c[i].square<=wanted)for(int j:byD[wanted-c[i].square]){
        if((size_t)i*totals[wanted]>size_t(13000000)*c.size())break;
        int k=0;while(k<l&&c[i].psd[k]+d[j].psd[k]<w+.01)k++;
        if(k<l)continue;
        u64 z=c[i].hsh+d[j].hsh;
        int p=(z>>25)&(size-1);tab[p]=1+i*d.size()+j;tag[p]=z;
    }
    vector<Pair> buckets[256];
    bool built[256]={};
    vector<vector<Move>> uv;
    for(auto&b:moves)if(b[0].row<2)uv.push_back(b);
    long long stop=probes+iters;
    for(int step=0;probes<stop&&step<20000;step++){
        for(auto&b:uv)if(pick(2))for(auto t:b)flip(t);
        Word u(0),v(1);
        auto &z=s[pick(s.size())];
        int lim=w-u.square-v.square-2*z.square-wanted;
        if(lim<0)continue;
        int k=0;while(k<l&&u.psd[k]+v.psd[k]+2*z.psd[k]<w+.01)k++;
        if(k<l)continue;
        auto &ef=buckets[lim];
        if(!built[lim]){
            built[lim]=true;
            for(int i=0;i<(int)e.size()&&ef.size()<150000;i++)if(e[i].square<=lim)
                for(int j:byF[lim-e[i].square]){
                    int k=0;while(k<l&&e[i].psd[k]+f[j].psd[k]<w+.01)k++;
                    if(k==l)ef.push_back({e[i].hsh+f[j].hsh,i,j,lim});
                }
        }
        u64 need=0-u.hsh-v.hsh-2*z.hsh;
        probes+=ef.size();
        for(auto &y:ef){
            u64 key=need-y.key;
            int p=(key>>25)&(size-1);
            if(tag[p]!=uint32_t(key)||!tab[p])continue;
            int i=(tab[p]-1)/d.size(),j=(tab[p]-1)%d.size();
            if(c[i].square+d[j].square+y.sq!=lim+wanted)continue;
            if(check(w,{u.data,z.data,v.data,z.data,c[i].data,d[j].data,e[y.i].data,f[y.j].data}))return true;
        }
    }
    return false;
}
int main(int argc,char**argv){
    if(argc<6)return 1;
    m=atoi(argv[1]);l=m/2;
    if(m<17||m>31||!(m%2))return 1;
    for(int k=1;k<=l;k++)for(int j=0;j<m;j++)roots[k][j]=polar(1.,(2*M_PI/m)*j*k);
    for(int i=5;i<argc;i++){
        int w=atoi(argv[i]); if(w<4*m||w>8*m-3||!(w&1))return 2;
        seed=123456789ULL*w+atoi(argv[4]);probes=0;
        int good=0;bool hit=false;
        for(int j=0;j<20000&&good<atoi(argv[2]);j++){
            if(!init(w))continue;
            good++;
            if(join(w,atoi(argv[3]))){hit=true;break;}
        }
        cerr<<8*m<<" "<<w<<" "<<good<<" "<<probes<<" "<<hit<<endl;
    }
}
