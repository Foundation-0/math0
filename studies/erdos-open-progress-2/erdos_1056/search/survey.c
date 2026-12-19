/* Survey primes 5<=p<=N: max fiber size of n!(mod p), 0<=n<=p-1, and fiber size of residue 1.
   Output histogram lines: "M m count" (max fiber = m) and "ONE m count" (fiber of 1 = m),
   and "PM1 count" = primes whose (first) max fiber is attained at residue 1 or p-1. Integers only. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10);
  uint8_t*comp=calloc(N+1,1); for(uint64_t i=2;i*i<=N;i++) if(!comp[i]) for(uint64_t j=i*i;j<=N;j+=i) comp[j]=1;
  uint8_t*cnt=calloc(N+1,1); uint64_t hM[64]={0},h1[64]={0},pm1=0,np=0;
  for(uint64_t p=5;p<=N;p++){ if(comp[p]) continue; np++;
    uint64_t f=1; unsigned best=0,one=0; uint64_t bv=0;
    for(uint64_t n=0;n<p;n++){ if(n) f=f*n%p; cnt[f]++; if(cnt[f]>best){best=cnt[f];bv=f;} }
    one=cnt[1]; hM[best]++; h1[one]++; if(bv==1||bv==p-1) pm1++;
    f=1; for(uint64_t n=0;n<p;n++){ if(n) f=f*n%p; cnt[f]=0; } }
  printf("N=%llu primes=%llu\n",(unsigned long long)N,(unsigned long long)np);
  for(int m=0;m<64;m++) if(hM[m]) printf("M %d %llu\n",m,(unsigned long long)hM[m]);
  for(int m=0;m<64;m++) if(h1[m]) printf("ONE %d %llu\n",m,(unsigned long long)h1[m]);
  printf("PM1 %llu\n",(unsigned long long)pm1); return 0; }
