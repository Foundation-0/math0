/* Oracle B. Independent split at sqrt(X-1), descending Wilson tails,
   lists of small cofactors, and a compiled sequence of integer products.
   Use -fopenmp. The bound 10^12 keeps all arithmetic in uint64_t. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t nat;
typedef struct item { nat value; struct item *next; } item;
typedef struct { nat modulus, index; } answer;
typedef struct { nat multiplier, index; } instruction;
typedef struct { nat low, high; } interval;
static nat R, ceiling;
static item **ppow, **products;
static nat *least;
static answer *rows;
static size_t count, capacity;

static void *allocate(size_t size, size_t howmany) {
    void *mem=calloc(howmany,size);
    if(!mem) { perror("calloc"); exit(4); }
    return mem;
}
static void push(item **where,nat value) {
    item *entry=allocate(sizeof(item),1);
    entry->value=value;
    entry->next=*where;
    *where=entry;
}
static void save(nat u,nat n) {
    #pragma omp critical(record)
    {
        if(count==capacity) {
            capacity=2*capacity+64;
            answer *bigger=realloc(rows,capacity*sizeof(answer));
            if(!bigger) { perror("realloc"); exit(4); }
            rows=bigger;
        }
        rows[count++]=(answer){u,n};
    }
}
static void free_chain(item *head) {
    while(head) {
        item *a=head;
        head=head->next;
        free(a);
    }
}
static int order(const void *a,const void *b) {
    const answer *s=a,*t=b;
    return s->modulus!=t->modulus ? ((s->modulus>t->modulus)?1:-1) :
          (s->index>t->index)-(s->index<t->index);
}
static int divides(nat index, nat m) {
    nat residue=1;
    while(index>1) residue=(residue*index--)%m;
    return residue+1==m;
}
static void small_prime(nat p) {
    nat tail=1;
    for(nat j=p-1;j>=1;--j) {
        if(tail==1) {
            nat pk=p;
            while(pk*p<=ceiling && divides(j,pk*p)) pk*=p;
            #pragma omp critical(hits)
            {
                // Consecutive base and maximal power in list order.
                push(ppow+j,pk);
                push(ppow+j,p);
            }
        }
        tail=tail*j%p;
    }
}
static void make_cofactors(nat j) {
    least[j]=R+1;
    for(item *x=ppow[j];x;x=x->next->next) {
        nat p=x->value, power=x->next->value;
        if(p<least[j]) least[j]=p;
        item *old=products[j];
        for(nat d=p;d<=power;d*=p) {
            push(products+j,d);
            if(d!=p) save(d,j);
            for(item *v=old;v;v=v->next) if(v->value<=ceiling/d) {
                push(products+j,v->value*d);
                save(v->value*d,j);
            }
        }
    }
    free_chain(ppow[j]);
}
static void join_large(nat j,nat q) {
    for(item *l=products[j];l;l=l->next)
        if(l->value<=ceiling/q) save(l->value*q,j);
}
static void process_interval(interval I,const nat *primes,nat length,nat first) {
    nat stop=ceiling/I.low;
    if(stop>R) stop=R;
    if(stop<=first) return;
    unsigned char *is_multiple=allocate(1,I.high-I.low+1);
    for(nat a=0;a<length;++a) {
        nat p=primes[a];
        if(p*p>I.high) break;
        nat offset=(p-I.low%p)%p;
        for(nat b=offset;b<=I.high-I.low;b+=p) is_multiple[b]=1;
    }
    instruction *ops=allocate(sizeof(instruction),stop+1);
    nat boundary=UINT64_MAX/I.high, z=1,used=0,valid=0;
    for(nat i=2;i<=stop;i++) {
        if(z>boundary/i) {
            ops[used++]=(instruction){z,0}; z=1;
        }
        z*=i;
        if(i>=first && least[i]<=stop) {
            ops[used++]=(instruction){z,i}; z=1;
            valid=used;
        }
    }
    if(valid) for(nat q=I.low;q<=I.high;q++) if(!is_multiple[q-I.low]) {
        nat residue=1;
        for(nat a=0;a<valid;++a) {
            residue=(residue*ops[a].multiplier)%q;
            if(residue==q-1 && ops[a].index) join_large(ops[a].index,q);
        }
    }
    free(ops);
    free(is_multiple);
}
int main(int argc,char **argv) {
    if(argc!=2) return 1;
    char *end;
    errno=0;
    nat bound=strtoull(argv[1],&end,10);
    if(errno||*end||bound<4||bound>UINT64_C(1000000000000)) return 1;
    ceiling=bound-1;
    for(R=1; (R+1)*(R+1)<=ceiling; ++R) {}
    nat *sieve=allocate(sizeof(nat),R+1), *bases=allocate(sizeof(nat),R+1), many=0;
    for(nat a=2;a<=R;++a) {
        if(sieve[a]==0) {
            bases[many++]=a;
            sieve[a]=a;
        }
        for(nat i=0;i<many && bases[i]<=sieve[a] && a*bases[i]<=R;++i)
            sieve[a*bases[i]]=bases[i];
    }
    free(sieve);
    ppow=allocate(sizeof(item*),R+1);
    products=allocate(sizeof(item*),R+1);
    least=allocate(sizeof(nat),R+1);
    #pragma omp parallel for schedule(dynamic,32)
    for(nat i=0;i<many;++i) small_prime(bases[many-1-i]);
    for(nat j=1;j<=R;++j) make_cofactors(j);
    free(ppow);

    // If j!+1 <= ceiling, division by all known small factors leaves
    // either 1 or a single large prime. No sieve needed in this range.
    nat first=1,fac=1;
    for(;first<=R;first++) {
        fac*=first;
        if(fac>=ceiling) break;
        nat residual=fac+1;
        for(item *v=products[first];v;v=v->next)
            while(residual%v->value==0) residual/=v->value;
        if(residual>R) join_large(first,residual);
        else if(residual!=1) { fprintf(stderr,"unremoved small factor\n"); return 5; }
    }
    nat max_q=R;
    for(nat n=first;n<=R;n++)
        if(least[n]<=R && ceiling/least[n]>max_q) max_q=ceiling/least[n];
    size_t alloc=0, jobs=0;
    interval *work=NULL;
    for(nat low=R+1;low<=max_q;) {
        nat width=low/20+1;
        if(width>1048576) width=1048576;
        nat high=low+width-1;
        if(high>max_q) high=max_q;
        if(jobs==alloc) {
            alloc=2*alloc+128;
            work=realloc(work,alloc*sizeof(interval));
            if(!work) { perror("realloc"); return 4; }
        }
        work[jobs++]=(interval){low,high};
        low=high+1;
    }
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t s=0;s<jobs;++s) process_interval(work[s],bases,many,first);
    for(nat k=1;k<=R;++k) free_chain(products[k]);
    free(least);
    free(products);
    free(bases);
    free(work);
    if(count) qsort(rows,count,sizeof(answer),order);
    for(size_t k=0;k<count;++k)
        if(printf("%"PRIu64" %"PRIu64"\n", rows[k].modulus, rows[k].index)<0) return 3;
    free(rows);
    return fflush(stdout)==0 ? 0:3;
}
