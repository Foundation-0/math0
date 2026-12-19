/* For a prime p: compute n! mod p for 0<=n<p-1... (all n in [0,p-1]),
   find the residue class with the largest fiber, print it and its indices.
   Exact 64-bit integer arithmetic only. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  if(argc<2){fprintf(stderr,"usage: maxfiber p [topcount]\n");return 2;}
  uint64_t p=strtoull(argv[1],0,10);
  uint8_t *cnt=calloc(p,1); if(!cnt){fprintf(stderr,"oom\n");return 1;}
  uint64_t f=1; unsigned best=0; uint64_t bestv=0;
  for(uint64_t n=0;n<p;n++){ if(n) f=f*n%p; if(cnt[f]<255) cnt[f]++; if(cnt[f]>best){best=cnt[f];bestv=f;} }
  printf("p=%llu maxfiber=%u value=%llu\nindices:",(unsigned long long)p,best,(unsigned long long)bestv);
  f=1; for(uint64_t n=0;n<p;n++){ if(n) f=f*n%p; if(f==bestv) printf(" %llu",(unsigned long long)n);} printf("\n");
  free(cnt); return 0; }
