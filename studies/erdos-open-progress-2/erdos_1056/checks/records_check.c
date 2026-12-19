/* Second record checker for Erdos #1056 tuples (C, exact 64/128-bit integers, no floats, no assert.h).
   Independent method: deterministic Miller-Rabin primality; tuple PASS iff every consecutive
   block (a_j, a_{j+1}] has product == 1 mod p, computed by direct multiplication of the block
   (no factorial table). Family lines: q! mod p == 1 by direct product, then block check on the
   sorted 5-set {0,1,q,p-1-q,p-2}. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static uint64_t mulm(uint64_t a,uint64_t b,uint64_t m){return (uint64_t)((u128)a*b%m);}
static uint64_t powm(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1%m;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime_mr(uint64_t n){
  static const uint64_t B[]={2,3,5,7,11,13,17,19,23,29,31,37};
  if(n<2) return 0;
  for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  uint64_t d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ uint64_t x=powm(B[i],d,n); if(x==1||x==n-1) continue; int c=0;
    for(int r=1;r<s;r++){ x=mulm(x,x,n); if(x==n-1){c=1;break;} } if(!c) return 0; }
  return 1; }
static int blocks_ok(uint64_t p,uint64_t*a,int k){
  if(!isprime_mr(p)||k<2) return 0;
  for(int i=0;i+1<k;i++) if(a[i]>=a[i+1]) return 0;
  if(a[k-1]>=p) return 0;
  for(int i=0;i+1<k;i++){ uint64_t pr=1; for(uint64_t m=a[i]+1;m<=a[i+1];m++) pr=mulm(pr,m,p); if(pr!=1) return 0; }
  return 1; }
static int cmpu(const void*x,const void*y){uint64_t a=*(const uint64_t*)x,b=*(const uint64_t*)y;return a<b?-1:a>b;}
static int family_ok(uint64_t q,uint64_t p){
  if(q<3||q%2==0||!isprime_mr(p)||q>=p) return 0;
  uint64_t f=1; for(uint64_t m=2;m<=q;m++) f=mulm(f,m,p); if(f!=1) return 0;
  if(p==q+2||p==2*q+1) return 0;
  uint64_t s[5]={0,1,q,p-1-q,p-2}; qsort(s,5,sizeof s[0],cmpu);
  for(int i=0;i<4;i++) if(s[i]==s[i+1]) return 0;
  return blocks_ok(p,s,5); }
int main(int argc,char**argv){
  FILE*fp=fopen(argv[1],"r"); if(!fp){fprintf(stderr,"cannot open\n");return 2;}
  char line[1<<16]; int no=0,tot=0,good=0,neg=0,negok=0;
  while(fgets(line,sizeof line,fp)){ no++; char*tok[512]; int nt=0; char*sv;
    for(char*t=strtok_r(line," \t\r\n",&sv);t&&nt<512;t=strtok_r(0," \t\r\n",&sv)) tok[nt++]=t;
    if(nt==0||tok[0][0]=='#') continue;
    char kind=tok[0][0]; int ok=0; uint64_t a[512];
    if(kind=='W'||kind=='N'){ int off=(kind=='W')?1:2; uint64_t p=strtoull(tok[off],0,10); int k=0;
      for(int i=off+1;i<nt;i++) a[k++]=strtoull(tok[i],0,10); ok=blocks_ok(p,a,k); }
    else if(kind=='F'){ ok=family_ok(strtoull(tok[1],0,10),strtoull(tok[2],0,10)); }
    else if(kind=='G'){ ok=family_ok(strtoull(tok[2],0,10),strtoull(tok[3],0,10)); }
    printf("%d %c %s\n",no,kind,ok?"PASS":"FAIL"); tot++;
    int pos=(kind=='W'||kind=='F'); if(pos==ok) good++; if(!pos){neg++; if(!ok) negok++;} }
  printf("SUMMARY expected_matches=%d/%d negative_controls=%d/%d\n",good,tot,negok,neg);
  return good==tot?0:1; }
