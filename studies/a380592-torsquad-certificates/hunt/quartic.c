// Sieve A*u^4+B*u^2*v^2+C*v^4 = square with exact integer arithmetic.
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define S 16
static const unsigned primes[S]={19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83};
static uint64_t table[S][83][83];
static unsigned gcd(unsigned a,unsigned b){while (b){unsigned c=a%b;a=b;b=c;}return a;}
int main(void){
    mpz_t A,B,C,f,g;
    mpz_inits(A,B,C,f,g,NULL);
    unsigned id,U,V;
    while(gmp_scanf("%u%u%u%Zd%Zd%Zd",&id,&U,&V,A,B,C)==6){
        for(unsigned k=0;k<S;k++){
            unsigned p=primes[k],a=mpz_fdiv_ui(A,p),b=mpz_fdiv_ui(B,p),c=mpz_fdiv_ui(C,p);
            unsigned qr[83]={0};
            for(unsigned i=0;i<p;i++)qr[i*i%p]=1;
            for(unsigned v=0;v<p;v++){
                uint64_t mask=0;
                unsigned v2=v*v%p;
                for(unsigned u=p+63;u>0;){
                    u--;
                    unsigned u2=u*u%p;
                    unsigned z=(a*u2*u2+b*u2*v2+c*v2*v2)%p;
                    mask=(mask<<1)|qr[z];
                    if(u<p)table[k][v][u]=mask;
                }
            }
        }
        for(unsigned v=1;v<=V;v++){
            const uint64_t *T[S];
            for(unsigned k=0;k<S;k++)T[k]=table[k][v%primes[k]];
            for(unsigned u=1;u<=U;u+=64){
                uint64_t m=UINT64_MAX;
                for(unsigned k=0;k<S && m;k++)m&=T[k][u%primes[k]];
                while(m){
                    unsigned t=u+__builtin_ctzll(m);
                    m&=m-1;
                    if(t>U || gcd(t,v)!=1)continue;
                    unsigned long t2=(unsigned long)t*t,v2=(unsigned long)v*v;
                    mpz_mul_ui(f,A,t2);
                    mpz_addmul_ui(f,B,v2);
                    mpz_mul_ui(f,f,t2);
                    mpz_mul_ui(g,C,v2);
                    mpz_addmul_ui(f,g,v2);
                    if(mpz_perfect_square_p(f))printf("%u %u %u\n",id,t,v);
                }
            }
        }
    }
    mpz_clears(A,B,C,f,g,NULL);
    return 0;
}
