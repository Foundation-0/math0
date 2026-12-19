// Exact (integer-only) exhaustive search: for n in [n0,n1], find m>=n+k with F_k(m)=N*F_k(n).
// Candidates: m in [ceil(lam_lo*(n+1))-1, floor(lam_hi*(n+k))-k] where lam_lo<N^(1/k)<lam_hi are
// rationals A_lo/2^S, A_hi/2^S (certified externally). Filter: congruence mod two 61-bit primes.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static const u64 P1=2305843009213693951ULL; // 2^61-1
static u64 P2;
static inline u64 mm(u64 a,u64 b,u64 p){return (u64)((u128)a*b%p);}
static u64 Fk(u64 a,int k,u64 p){u64 r=1;for(int i=1;i<=k;i++)r=mm(r,(a+i)%p,p);return r;}
int main(int c,char**v){
  int k=atoi(v[1]); u64 N=strtoull(v[2],0,10); u64 n0=strtoull(v[3],0,10), n1=strtoull(v[4],0,10);
  u64 Alo=strtoull(v[5],0,10), Ahi=strtoull(v[6],0,10); int S=atoi(v[7]); P2=strtoull(v[8],0,10);
  u64 hits=0, cands=0;
  #pragma omp parallel for schedule(dynamic,65536) reduction(+:hits,cands)
  for(u64 n=n0;n<=n1;n++){
    u128 lo=((u128)Alo*(n+1)+(((u128)1<<S)-1))>>S; // ceil
    u128 hi=((u128)Ahi*(n+k))>>S;                    // floor
    if(lo<1) lo=1;
    u64 mlo=(u64)lo-1;
    if(hi<(u128)k) continue;
    u64 mhi=(u64)hi-k;
    if(mlo<n+k) mlo=n+k;
    if(mlo>mhi) continue;
    u64 t1=mm(N%P1,Fk(n,k,P1),P1); u64 t2=0; int t2d=0;
    for(u64 m=mlo;m<=mhi;m++){
      cands++;
      if(Fk(m,k,P1)!=t1) continue;
      if(!t2d){t2=mm(N%P2,Fk(n,k,P2),P2);t2d=1;}
      if(Fk(m,k,P2)!=t2) continue;
      #pragma omp critical
      { printf("SURVIVOR k=%d N=%llu n=%llu m=%llu\n",k,(unsigned long long)N,(unsigned long long)n,(unsigned long long)m); fflush(stdout);}
      hits++;
    }
  }
  printf("DONE k=%d N=%llu n=[%llu,%llu] candidates=%llu survivors=%llu\n",k,(unsigned long long)N,(unsigned long long)n0,(unsigned long long)n1,(unsigned long long)cands,(unsigned long long)hits);
  return 0;
}
