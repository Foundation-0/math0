// Exhaustive search: BH(n,12) of bordered form [[1,1],[1,C]] with C developed over an
// abelian group G of order n-1, G = K u gK, K = Z_m1 x ... x Z_mr, g^2 = kappa in K.
// Core c: G -> mu_12, sum c = -1, |chi(c)|^2 = n for all nontrivial chi.
// Write c = e + g*o with e,o: K -> mu_12.  For psi in K^, chi(g) = +-s, s^2 = psi(kappa):
//   psi=1 :  e(K)+o(K) = -1,  |e(K)-o(K)|^2 = n
//   psi!=1:  |psi(e)|^2 + |psi(o)|^2 = n,  Re(conj(psi(e)) s psi(o)) = 0.
// All arithmetic exact in Z[zeta_M], M = lcm(12, 2 exp K).
// usage: core_search n m1 [m2 ..] : k1 [k2 ..]
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int M, PH; vector<vector<int>> RED; // RED[k] = power-basis vector of zeta^k, k<M
vector<int> cyclo(int m){ // integer coefficients of Phi_m
  vector<ll> p(m+1,0); p[0]=-1; p[m]=1;
  for(int d=1; d<m; d++) if(m%d==0){ vector<int> c=cyclo(d); // divide p by c
    vector<ll> a=p; int dc=c.size()-1; vector<ll> qv(a.size()-dc,0);
    for(int k=(int)a.size()-1-dc; k>=0; k--){ ll f=a[k+dc]; qv[k]=f; for(int j=0;j<=dc;j++) a[k+j]-=f*c[j]; }
    p=qv; }
  vector<int> r(p.begin(),p.end()); while(r.size()>1 && r.back()==0) r.pop_back(); return r; }
typedef vector<ll> E; // length PH
E zero(){ return E(PH,0); }
E mul(const E& a,const E& b){ vector<ll> t(2*PH,0); for(int i=0;i<PH;i++) if(a[i]) for(int j=0;j<PH;j++) t[i+j]+=a[i]*b[j];
  E r=zero(); for(int k=0;k<2*PH-1;k++) if(t[k]){ const vector<int>& v=RED[k%M]; for(int i=0;i<PH;i++) r[i]+=t[k]*v[i]; } return r; }
E conjE(const E& a){ E r=zero(); for(int i=0;i<PH;i++) if(a[i]){ const vector<int>& v=RED[(M-i)%M]; for(int j=0;j<PH;j++) r[j]+=a[i]*v[j]; } return r; }
E rootE(int k){ const vector<int>& v=RED[((k%M)+M)%M]; return E(v.begin(),v.end()); }
int main(int argc,char**argv){
  int n=atoi(argv[1]); vector<int> mdim, kap; int i=2; for(;string(argv[i])!=":";i++) mdim.push_back(atoi(argv[i])); i++;
  for(;i<argc;i++) kap.push_back(atoi(argv[i]));
  int r=mdim.size(), Ks=1, ex=1; for(int m: mdim){ Ks*=m; ex=lcm(ex,m); }
  M=lcm(12,2*ex);
  vector<int> phi=cyclo(M); PH=phi.size()-1;
  RED.assign(M, vector<int>(PH,0));
  { vector<ll> cur(PH,0); cur[0]=1; for(int k=0;k<M;k++){ for(int j=0;j<PH;j++) RED[k][j]=cur[j];
      // multiply by x mod phi
      vector<ll> nx(PH+1,0); for(int j=0;j<PH;j++) nx[j+1]=cur[j]; ll f=nx[PH]; for(int j=0;j<=PH;j++) nx[j]-=f*phi[j]; for(int j=0;j<PH;j++) cur[j]=nx[j]; } }
  // elements of K and characters
  vector<vector<int>> el(Ks, vector<int>(r));
  for(int x=0;x<Ks;x++){ int t=x; for(int a=0;a<r;a++){ el[x][a]=t%mdim[a]; t/=mdim[a]; } }
  auto chexp=[&](int psi,int x){ ll s=0; for(int a=0;a<r;a++) s+= (ll)el[psi][a]*el[x][a]*(M/mdim[a]); return (int)(s%M); };
  // s_psi: exponent of a square root of psi(kappa): psi(kappa)=zeta_M^{e}, e even? M has factor 2*ex so e=chexp(psi,kap) is multiple of M/ex, even.
  int kapidx=0; { int mul=1; for(int a=0;a<r;a++){ kapidx+=kap[a]*mul; mul*=mdim[a]; } }
  vector<int> sexp(Ks); for(int p=0;p<Ks;p++){ int e=chexp(p,kapidx); if(e%2){ fprintf(stderr,"odd\n"); return 1;} sexp[p]=e/2; }
  int step=M/12;
  // candidate pool: all e in mu_12^K with |2 sum+1|^2 = n
  E nE=zero(); nE[0]=n;
  long long total=1; for(int k=0;k<Ks;k++) total*=12;
  // precompute zeta12 elements
  vector<E> Z12(12); for(int a=0;a<12;a++) Z12[a]=rootE(a*step);
  // Enumerate multisets first for speed: check condition on sum by counts
  struct Cand{ vector<int> ex; vector<E> ps; E sum; };
  unordered_map<string, vector<int>> byKey; vector<Cand> pool;
  vector<int> e(Ks,0);
  long long cnt=0;
  for(long long idx=0; idx<total; idx++){
    ll t=idx; for(int k=0;k<Ks;k++){ e[k]=t%12; t/=12; }
    E s=zero(); for(int k=0;k<Ks;k++) for(int j=0;j<PH;j++) s[j]+=Z12[e[k]][j];
    E w=s; for(int j=0;j<PH;j++) w[j]*=2; w[0]+=1;
    if(mul(w,conjE(w))!=nE) continue;
    Cand c; c.ex=e; c.sum=s; c.ps.resize(Ks);
    string key;
    bool bad=false;
    for(int p=1;p<Ks;p++){ E v=zero(); for(int k=0;k<Ks;k++){ const vector<int>& rr=RED[(e[k]*step+chexp(p,k))%M]; for(int j=0;j<PH;j++) v[j]+=rr[j]; }
      c.ps[p]=v; E nv=mul(v,conjE(v)); for(int j=0;j<PH;j++){ key+=to_string(nv[j]); key+=','; } key+=';'; }
    byKey[key].push_back(pool.size()); pool.push_back(c); cnt++;
  }
  fprintf(stderr,"pool %lld keys %zu\n",cnt,byKey.size());
  // complement key
  long long found=0, pairs=0;
  for(size_t a=0;a<pool.size();a++){
    const Cand& A=pool[a];
    // need o.sum = -1 - A.sum
    string key;
    for(int p=1;p<Ks;p++){ E nv=mul(A.ps[p],conjE(A.ps[p])); for(int j=0;j<PH;j++){ ll v=(j==0?n:0)-nv[j]; key+=to_string(v); key+=','; } key+=';'; }
    auto it=byKey.find(key); if(it==byKey.end()) continue;
    for(int b: it->second){
      const Cand& B=pool[b];
      bool ok=true;
      for(int j=0;j<PH;j++) if(A.sum[j]+B.sum[j]!=(j==0?-1:0)) { ok=false; break; }
      if(!ok) continue;
      pairs++;
      for(int p=1;p<Ks && ok;p++){ E sp=rootE(sexp[p]); E x=mul(conjE(A.ps[p]), mul(sp,B.ps[p])); E y=conjE(x); for(int j=0;j<PH;j++) if(x[j]+y[j]!=0){ok=false;break;} }
      if(!ok) continue;
      // trivial character: |e(K)-o(K)|^2=n holds automatically given |2a+1|^2=n and sums add to -1
      found++;
      if(found<=5){ printf("SOL e:"); for(int x: A.ex) printf(" %d",x); printf(" o:"); for(int x: B.ex) printf(" %d",x); printf("\n"); }
    }
  }
  printf("n=%d K=",n); for(int m: mdim) printf("%d,",m); printf(" kappa="); for(int k: kap) printf("%d,",k);
  printf(" pool=%lld sumpairs=%lld solutions=%lld\n",cnt,pairs,found);
}
