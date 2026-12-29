// Search unions of stabilizer orbits in finite transitive permutation actions.
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
using VV=vector<V>;
using LL=long long;
using Row=vector<uint16_t>;
struct Hasher {
  size_t operator()(const V &v) const {
    size_t h=v.size();
    for(int e:v) h=h*1000003+e;
    return h;
  }
};
LL bound[3][15][11];
int budget=1000000, maxH=64, limitH=200;
int maxN=10000;
bool focused=false;
mt19937 rng(0);
string format(const V& a){
  ostringstream s;
  s<<"[";
  for(int i=0;i<(int)a.size();i++){if(i)s<<",";s<<a[i];}
  s<<"]";
  return s.str();
}
struct Group {
  string name;
  int N,k,len;
  VV p,L,R,C;
  V inv;
  // Right translations for a dictionary of short words, then factorizations.
  VV fast,blocks;
  int mul(int x,int y) const{
    for(int b:blocks[y]) x=fast[b][x];
    return x;
  }
  int conj(int h,int x) const{return mul(mul(x,h),inv[x]);}
  bool read(){
    if(!(cin>>name>>N>>k>>len))return false;
    p.assign(k,V(len));
    for(V& a:p)for(int& z:a)cin>>z;
    return true;
  }
  void build(){
    unordered_map<V,int,Hasher> ids;
    V e(len);
    iota(e.begin(),e.end(),0);
    VV els={e};
    ids[e]=0;
    V parent={0},label={-1};
    R.assign(k,V(N));L=R;C=R;
    inv.resize(N);
    for(int x=0;x<(int)els.size();x++){
      if(x>=N)throw runtime_error("excess order "+name);
      V y(len);
      for(int j=0;j<k;j++){
        for(int i=0;i<len;i++)y[i]=els[x][p[j][i]];
        auto it=ids.emplace(y,els.size());
        if(it.second){els.push_back(y);parent.push_back(x);label.push_back(j);}
        R[j][x]=it.first->second;
      }
    }
    if((int)els.size()!=N)throw runtime_error("short order "+name+" "+to_string(els.size()));
    V y(len);
    for(int x=0;x<N;x++){
      for(int i=0;i<len;i++)y[els[x][i]]=i;
      inv[x]=ids.at(y);
    }
    for(int x=0;x<N;x++)for(int j=0;j<k;j++){
      for(int i=0;i<len;i++)y[i]=p[j][els[x][i]];
      L[j][x]=ids.at(y);
    }
    for(int x=0;x<N;x++)for(int j=0;j<k;j++)C[j][x]=L[j][inv[L[j][inv[x]]]];
    int width=min(N,max(k+1,min(300,5000000/N)));
    fast.assign(width,V(N));
    iota(fast[0].begin(),fast[0].end(),0);
    blocks.assign(N,V{});
    for(int x=1;x<N;x++){
      int par=parent[x],j=label[x];
      if(x<width){
        blocks[x]={x};
        for(int z=0;z<N;z++)fast[x][z]=R[j][fast[par][z]];
      }else{
        blocks[x]=blocks[par];
        int last=blocks[x].back();
        if(R[j][last]<width)blocks[x].back()=R[j][last];
        else blocks[x].push_back(R[j][0]);
      }
    }
  }
};
struct Action {
  Group& g;
  V H,normal;
  int n,r;
  V id,rep,orb,oRep,weight,invOrb;
  VV act,orbits;
  vector<Row> M;
  Action(Group& g,const V& H,const V& normal):g(g),H(H),normal(normal),n(g.N/H.size()){}
  void prepare(){
    id.assign(g.N,-1);
    for(int x=0;x<g.N;x++)if(id[x]<0){
      for(int h:H)id[g.mul(x,h)]=rep.size();
      rep.push_back(x);
    }
    if((int)rep.size()!=n)throw runtime_error("cosets");
    act.assign(g.k,V(n));
    for(int j=0;j<g.k;j++)for(int i=0;i<n;i++)act[j][i]=id[g.L[j][rep[i]]];
    orb.assign(n,-1);
    for(int x=0;x<n;x++)if(orb[x]<0){
      int o=orbits.size();
      V O;
      for(int h:H){
        int y=id[g.mul(h,rep[x])];
        if(orb[y]<0){O.push_back(y);orb[y]=o;}
      }
      orbits.push_back(O);oRep.push_back(x);weight.push_back(O.size());
    }
    r=orbits.size();
    for(int x:oRep)invOrb.push_back(orb[id[g.inv[rep[x]]]]);
  }
  void table(){
    // Q[y,i] = orbital of H c_i^-1 c_y H, with c_i H = i.
    // For y=z y', Q[y,i]=Q[y', z^-1 i], z a group generator.
    vector<Row> Q(n);
    Q[0].resize(n);
    for(int i=0;i<n;i++)Q[0][i]=orb[id[g.inv[rep[i]]]];
    V queue={0};
    for(int a=0;a<(int)queue.size();a++){
      int x=queue[a];
      for(auto& f:act){
        int y=f[x];
        if(!Q[y].empty())continue;
        Q[y].resize(n);
        for(int i=0;i<n;i++)Q[y][f[i]]=Q[x][i];
        queue.push_back(y);
      }
    }
    V from;
    for(int x:oRep)from.push_back(id[g.inv[rep[x]]]);
    M.resize(n);
    for(int y=0;y<n;y++){
      M[y].resize(r);
      for(int i=0;i<r;i++)M[y][i]=Q[y][from[i]];
    }
  }
  struct Atom {int o,deg; bool fixed,first; V points;};
  vector<Atom> atoms;
  void choices(bool undirected){
    atoms.clear();
    for(int o=1;o<r;o++){
      if(undirected&&o>invOrb[o])continue;
      V pts=orbits[o];
      if(undirected&&o!=invOrb[o]){
        auto& t=orbits[invOrb[o]];pts.insert(pts.end(),t.begin(),t.end());
      }
      if((int)pts.size()>(undirected?14:10))continue;
      atoms.push_back({o,(int)pts.size(),weight[o]==1,true,pts});
    }
    shuffle(atoms.begin(),atoms.end(),rng);
    stable_sort(atoms.begin(),atoms.end(),[](const Atom&a,const Atom&b){
      if(a.fixed!=b.fixed)return !a.fixed;
      return a.deg>b.deg;
    });
    V pos(r,-1);
    int m=atoms.size();
    for(int i=0;i<m;i++){
      int o=atoms[i].o;
      pos[o]=i;if(undirected)pos[invOrb[o]]=i;
    }
    // N_G(H)/H acts by conjugation. For a directed atom, also use full reversal.
    for(int i=0;i<m;i++){
      auto& a=atoms[i];
      if(a.fixed){a.first=false;continue;}
      int x=rep[oRep[a.o]];
      for(int t:normal)if(t==rep[id[t]]){
        int u=orb[id[g.conj(x,t)]];
        if(pos[u]<i||pos[invOrb[u]]<i){a.first=false;break;}
      }
    }
  }
  LL trials=0,nodes=0,cap=0;
  int d=0,D=0;
  int best=INT_MAX,kind=0;
  V points,seen,queue;
  bool winner=false;
  vector<vector<uint64_t>> masks;
  int test(){
    if(r<=64){
      uint64_t ball=1,front=1;
      for(int depth=0;depth<D;depth++){
        uint64_t pending=0;
        while(front){
          int x=__builtin_ctzll(front);
          front&=front-1;
          for(int p:points)pending|=masks[p][x];
        }
        front=pending&~ball;
        if(!front)break;
        ball|=front;
      }
      return r-__builtin_popcountll(ball);
    }
    const int mark=(int)trials;
    int lo=0,hi=1;
    queue[0]=0;seen[0]=mark;
    for(int depth=0;depth<D&&lo<hi;depth++){
      int end=hi;
      while(lo<end){
        int x=queue[lo++];
        for(int p:points){
          int y=M[p][x];
          if(seen[y]!=mark){
            seen[y]=mark;queue[hi++]=y;
          }
        }
      }
    }
    return r-hi;
  }
  string signature(){
    V os;
    for(int x:points)os.push_back(orb[x]);
    return format(os);
  }
  void save(){
    string filename=g.name+"_"+to_string(H.size())+"_"+to_string(kind)+"_"+to_string(d)+"_"+to_string(D)+"_"+to_string(n)+".json";
    cerr<<"HIT "<<filename<<" "<<format(H)<<" "<<signature()<<"\n";
    ofstream out("work/"+filename);
    out<<"{\"construction\":\"Left action of "<<g.name<<" on xH, H="<<format(H)<<", base neighbours "<<format(points)<<" in breadth-first group numbering.\",\"adj\":[";
    for(int i=0;i<n;i++){
      V row;
      for(int p:points)row.push_back(id[g.mul(rep[i],rep[p])]);
      if(i)out<<",";
      out<<format(row);
    }
    out<<"],\"aut\":[";
    for(int j=0;j<g.k;j++){
      if(j)out<<",";
      out<<format(act[j]);
    }
    out<<"]}\n";
  }
  void visit(int i,int left){
    nodes++;
    if(left==0){
      trials++;
      int miss=test();best=min(best,miss);
      if(!miss){winner=true;save();}
      return;
    }
    for(int j=i;j<(int)atoms.size();j++){
      auto& a=atoms[j];
      if(a.deg>left||(!i&&!a.first))continue;
      for(int p:a.points)points.push_back(p);
      visit(j+1,left-a.deg);
      points.resize(points.size()-a.points.size());
      if(trials>=cap||nodes>cap*20+200||winner)return;
    }
  }
  void search(){
    prepare();
    if(r<=2)return;
    for(kind=0;kind<2;kind++){
      choices(kind);
      if(atoms.empty()||atoms[0].fixed)continue;
      for(d=(kind?3:2);d<=(kind?14:10);d++){
        LL paths=d,total=d+1;
        for(D=2;D<=10;D++){
          paths*=d-kind;total+=paths;
          if(total>=n)break;
        }
        if(D>10||bound[kind][d][D]>=n)continue;
        if((kind&&d%2&&n%2)||(!kind&&D==2))continue;
        if((d==3&&D==6&&n<=360&&!kind)||(d==3&&D==4&&n<=72&&!kind)||(d==4&&D==3&&n<=72&&!kind))continue;
        if(focused){
          LL prior=bound[kind?2:0][d][D];
          if(!kind){
            if(d==2||d>6||D<4)continue;
            if(d==4&&D==6)prior=1440;
            if(d==3&&D==5)prior=168;
            if(d==3&&D==8)prior=2184;
            if(d==3&&D==9)prior=6072;
            if(d==3&&D==10)prior=12180;
          }
          if(kind&&D<3)continue;
          if(n<=prior||n*100>prior*116)continue;
        }
        if(M.empty()){
          table();
          if(r<=64){
            masks.assign(n,vector<uint64_t>(r));
            for(int p=0;p<n;p++)for(int i=0;i<r;i++)masks[p][i]=1ULL<<M[p][i];
          }
        }
        best=INT_MAX;
        trials=nodes=0;winner=false;
        seen.assign(r,0);queue.resize(r);
        cap=max(100,budget/max(1,r));
        if(!kind&&d<=4)cap*=4;
        if(!kind&&d<=3)cap=max(cap,LL(10000));
        if(kind&&n<=bound[2][d][D])cap=max(100LL,cap/4);
        visit(0,d);
        if(trials>0)cout<<g.name<<","<<g.N<<","<<H.size()<<","<<n<<","<<r<<","<<kind<<","<<d<<","<<D<<","<<trials<<","<<(trials>=cap||nodes>cap*20+200||winner)<<","<<best<<"\n";
      }
    }
  }
};
struct Enumerator {
  Group& g;
  unordered_set<V,Hasher> encountered;
  VV subgroups,gens;
  Enumerator(Group& g):g(g){}
  bool inside(int x,const V& H){return binary_search(H.begin(),H.end(),x);}
  bool add(const V& E,const V& vs){
    if(!encountered.insert(E).second)return false;
    VV q={E};
    V core=E,buf;
    for(int i=0;i<(int)q.size();i++){
      for(auto& f:g.C){
        V K;
        for(int a:q[i])K.push_back(f[a]);
        sort(K.begin(),K.end());
        if(encountered.insert(K).second){
          q.push_back(K);
          if(core.size()>1){
            buf.clear();
            set_intersection(core.begin(),core.end(),K.begin(),K.end(),back_inserter(buf));
            core.swap(buf);
          }
        }
      }
    }
    if(core.size()==1){subgroups.push_back(E);gens.push_back(vs);}
    return true;
  }
  void run(){
    subgroups={{0}};gens={{}};
    for(int ix=0;ix<(int)subgroups.size()&&ix<=limitH;ix++){
      V H=subgroups[ix],vs=gens[ix],norm;
      int h=H.size();
      for(int x=0;x<g.N;x++){
        bool yes=true;
        for(int a:vs)if(!inside(g.conj(a,x),H)){yes=false;break;}
        if(yes)norm.push_back(x);
      }
      int n=g.N/h;
      if(ix&&n>8&&n<=maxN){
        Action a(g,H,norm);a.search();
      }
      if(h*2>maxH||n<18||(int)subgroups.size()>limitH)continue;
      for(int x:norm)if(!inside(x,H)){
        int y=g.mul(x,x),p=2;
        while(p<=7&&!inside(y,H)){y=g.mul(y,x);p++;}
        if((p!=2&&p!=3&&p!=5&&p!=7)||h*p>maxH||n<9*p)continue;
        V E=H;
        y=x;
        for(int j=1;j<p;j++){
          for(int a:H)E.push_back(g.mul(a,y));
          y=g.mul(y,x);
        }
        sort(E.begin(),E.end());
        V z=vs;z.push_back(x);
        add(E,z);
      }
    }
    cerr<<"done "<<g.name<<" "<<g.N<<" "<<subgroups.size()-1<<"\n";
    cout.flush();
  }
};
int main(int argc,char** argv){
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  for(int k=0;k<3;k++)for(int d=k?3:2;d<=(k?14:10);d++)for(int D=2;D<=10;D++)cin>>bound[k][d][D];
  int shard=atoi(argv[1]),stride=atoi(argv[2]);
  if(argc>3)budget=atoi(argv[3]);
  if(argc>4)maxH=atoi(argv[4]);
  if(argc>5)limitH=atoi(argv[5]);
  if(argc>6)maxN=atoi(argv[6]);
  if(argc>7)focused=atoi(argv[7]);
  Group g;int i=0;
  while(g.read()){
    if((i++%stride)!=shard)continue;
    rng.seed(i);
    g.build();
    Enumerator en(g);
    en.run();
  }
}
