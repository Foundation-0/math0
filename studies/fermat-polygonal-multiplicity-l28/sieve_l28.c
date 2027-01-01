/* Exact exhaustive minimality check for L(28) on [3,H], H = 14189300403201.
 * Integer arithmetic only. Written from the statement of Lemma 2.1/5.2 and the
 * definition of C_g in arXiv:2612.04215v1 (no author code exists).
 * T_r=r(r-1)/2.  r occurs for n  <=>  n>=r+T_r and n==r (mod T_r).
 * C_g = #{(r,n): r>=81 occurs for n, n in group g=[16g+3,16g+18]}.
 * Lemma 5.2 (<=19 occurring r in 2..80) => A(n)>=K forces C_g>=K-19.
 * We use K=26, so A=26 and A=27 witnesses act as positive controls.
 * Global checksum: sum of all C_g must equal sum_{r=81..R} F_r(H) exactly
 * (detects a dropped term or any uint8 wrap).
 * usage: sieve_l28 H   build: gcc -O3 -march=native -fopenmp */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
#define K 26
#define SEGG (1u<<19)            /* groups per segment   */
#define NSEG 512                 /* segments per block: block = 2^28 groups = 2^32 integers */
#define RS 4096                  /* r<RS: strided in-segment; r>=RS: bucketed */
#define CAP 16384
static inline u64 T(u64 r){return r*(r-1)/2;}
static int occ(u64 n,u64 r){u64 t=T(r);return n>=r+t&&(n-r)%t==0;}
int main(int argc,char**argv){
  if(argc<2)return 2;
  u64 H=strtoull(argv[1],0,10),R=2; while(R+1+T(R+1)<=H)R++;
  u64 NG=(H-3)/16+1, BG=(u64)SEGG*NSEG, NB=(NG+BG-1)/BG;
  u64 want=0; for(u64 r=81;r<=R;r++)want+=(H-r)/T(r);
  u64 total=0,rowg[4]={0},rowt[4]={0},row28[4]={0},cand7=0,test26=0; int fail=0,maxc=0;
  printf("H=%lu R=%lu groups=%lu blocks=%lu expected_terms=%lu\n",H,R,NG,NB,want);fflush(stdout);
  #pragma omp parallel reduction(+:total,cand7,test26) reduction(|:fail) reduction(max:maxc)
  {
    u8*c=aligned_alloc(4096,SEGG); u32*bk=malloc((size_t)NSEG*CAP*4); u32 bn[NSEG]; static __thread u64 pos[RS];
    if(!c||!bk){fail=1;}
    #pragma omp for schedule(dynamic,1)
    for(u64 b=0;b<NB;b++){ if(fail)continue;
      /* work in shifted coordinate x=n-3, group=x>>4 */
      u64 x0=b*BG*16, x1=x0+BG*16; if(x1>H-3+1)x1=H-3+1;
      memset(bn,0,sizeof bn);
      for(u64 r=81;r<=R;r++){ u64 t=T(r), f=r+t-3; /* first x */
        if(f>=x1){ for(u64 q=r;q<RS;q++)pos[q]=~0ull>>1; break; }
        if(f<x0){u64 m=(x0-f)%t; f=m?x0+(t-m):x0;}
        if(r<RS){pos[r]=f;continue;}
        for(;f<x1;f+=t){u32 g=(u32)((f-x0)>>4),s=g/SEGG; if(bn[s]>=CAP){fail=1;break;} bk[(size_t)s*CAP+bn[s]++]=g%SEGG;}
      }
      int row=b/16<52?0:b/16<104?1:b/16<156?2:3;
      for(u32 s=0;s<NSEG;s++){ u64 y0=x0+(u64)s*SEGG*16,y1=y0+(u64)SEGG*16; if(y0>=x1)break; if(y1>x1)y1=x1;
        memset(c,0,SEGG);
        u64 rm=R<RS?R:RS-1;
        for(u64 r=81;r<=rm;r++){u64 t=T(r),p=pos[r]; if(p>=y1)continue; p-=y0; u64 e=y1-y0; for(;p<e;p+=t)c[p>>4]++; pos[r]=p+y0;}
        for(u32 i=0;i<bn[s];i++)c[bk[(size_t)s*CAP+i]]++;
        u64 sum=0; for(u32 i=0;i<SEGG;i++)sum+=c[i]; total+=sum;
        for(u32 i=0;i<SEGG;i+=64){ u8 any=0; for(int j=0;j<64;j++)any|=(c[i+j]>=K-19); if(!any)continue;
          for(int j=0;j<64;j++){int C=c[i+j]; if(C<K-19)continue; cand7++; if(C>maxc)maxc=C;
            if(C>=9){
              #pragma omp atomic
              rowg[row]++;
            }
            u64 a=y0+(u64)(i+j)*16+3; int l[16]={0};
            for(u64 r=2;r<=80;r++){u64 t=T(r); if(a>=r+t){u64 m=(a-r)%t,o=m?t-m:0; for(;o<16;o+=t)l[o]++;}
              else for(int q=0;q<16;q++)l[q]+=occ(a+q,r);}
            for(int q=0;q<16;q++){u64 n=a+q; if(n>H||l[q]+C<K)continue; test26++;
              int A=0; for(u64 r=2;r+T(r)<=n;r++)A+=occ(n,r);
              #pragma omp critical
              { if(C>=9&&l[q]+C>=28){rowt[row]++; printf("tested28 n=%lu A=%d row=%d\n",n,A,row);} if(A>=28)row28[row]++;
                if(A>=K){printf("hit n=%lu A=%d\n",n,A);fflush(stdout);} }
            }
          }}
      }
    }
    free(c);free(bk);
  }
  for(int i=0;i<4;i++)printf("row%d groups_ge9=%lu tested=%lu A_ge28=%lu\n",i,rowg[i],rowt[i],row28[i]);
  printf("groups_ge7=%lu tested26=%lu maxC=%d\n",cand7,test26,maxc);
  printf("terms_counted=%lu expected=%lu checksum=%s bucket_overflow=%d\n",total,want,total==want?"OK":"BAD",fail);
  return !(total==want&&!fail);
}
