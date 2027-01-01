/* Extended high-width pass. Intern equal blocks by exact comparison.
   Descriptor = (t-1)<<6 | exponent, in 64 bits. No files read.
   The block dictionary plus vector of dictionary indices is a lossless
   representation of every row in every table through width LAST. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

enum { LAST=32, LOG=9, WIDTH=1<<LOG, MAX_DICT=65536, HASH=2*MAX_DICT };
typedef uint64_t U;
typedef uint64_t W;
typedef struct {
    W data[WIDTH];
    U highest;
    W total;
} Block;
static uint16_t ids[(1ULL<<LAST)/WIDTH];
static uint32_t slots[HASH], size;
static Block *dict[MAX_DICT];
#define CHECK(e) do { if (!(e)) { fprintf(stderr,"check %s failed, line %d\n",#e,__LINE__); exit(1); } } while(0)
static inline W descriptor(U z) {
    return dict[ids[z>>LOG]]->data[z&(WIDTH-1)];
}
static inline int set(W desc,U b) {
    U rem=b&((1ULL<<(desc&63))-1);
    return rem-1 <= (desc>>6);
}
static inline U evaluate(U z,U b) {
    U v=0;
    while (z) {
        U h=1ULL<<(63-__builtin_clzll(z));
        if (set(descriptor(z),b)) v|=h;
        z-=h;
    }
    return v;
}
/* First high segment. Skip reconstruction of the lower value at a
   position whose projection is known to vanish. */
static inline W next(U h,U r) {
    U e=descriptor(r)&63,d=1ULL<<e,t=1,z=h+r,v=z;
    U low=(U)__builtin_ctzll(z+1);
    while (t<d) {
        /* For input congruent to 1, the next output is v-1.
           Skip a whole finished block only when ALL its periods divide z+1. */
        if (low>=LOG && t+WIDTH<=d && (v%WIDTH)==0 &&
                dict[ids[(v-1)>>LOG]]->highest<=low) {
            t+=WIDTH; v-=WIDTH;
            continue;
        }
        W code=descriptor(v-1);
        if ((code&63)<=low) { ++t; --v; continue; }
        if (!set(code,-z)) break;
        if (++t<d) v=h+evaluate(r,t);
    }
    return ((W)(t-1)<<6)|(e+(t==d));
}
static void intern(U block,Block *tmp) {
    W key=0;
    for (U j=0;j<WIDTH;j++) key=key*1000003+tmp->data[j];
    U ix=(U)((key^(key>>31))&(HASH-1));
    while (slots[ix]) {
        U k=slots[ix]-1;
        if (!memcmp(dict[k]->data,tmp->data,sizeof(tmp->data))) {
            ids[block]=k; return;
        }
        ix=(ix+1)&(HASH-1);
    }
    CHECK(size+1<MAX_DICT);
    Block *saved=calloc(1,sizeof(*saved)); CHECK(saved);
    memcpy(saved->data,tmp->data,sizeof(tmp->data));
    for (U j=0;j<WIDTH;j++) {
        U e=saved->data[j]&63; CHECK(e<=LAST);
        if (saved->highest<e) saved->highest=e;
        saved->total+=1ULL<<e;
    }
    ids[block]=size; dict[size++]=saved; slots[ix]=size;
}
static void emit(U m,FILE *out) {
    U n=1ULL<<m,z=n-2,p=1ULL<<(descriptor(z)&63),v=0;
    W total=0;
    for (U i=0;i<n/WIDTH;i++) total+=dict[ids[i]]->total;
    CHECK(p && p<=n);
    fprintf(out,"%" PRIu64 ",%u,%" PRIu64 ",%" PRIu64,m,size,total,p);
    for (U i=1;i<=p;i++) {
        U w=evaluate(z,i);
        CHECK(i==1?w==z:w<v && w==evaluate(v-1,-z));
        CHECK((w==0)==(i==p));
        fprintf(out,",%" PRIu64,(-w)&(n-1)); v=w;
    }
    fputc('\n',out); CHECK(!fflush(out));
    printf("m=%" PRIu64 " distinct_blocks=%u period=%" PRIu64 " total=%" PRIu64 " PASS\n",m,size,p,total); fflush(stdout);
}
int main(void) {
    U endian=1; CHECK(*(unsigned char*)&endian && sizeof(unsigned long long)==8);
    FILE *out=fopen("cert/tower.csv","wb"); CHECK(out);
    fprintf(out,"m,blocks,period_cells,period_1,ordinary_first_row\n");
    Block tmp={0};
    dict[0]=&tmp;
    for (U h=1;h<WIDTH;h*=2)
        for (U r=0;r<h;r++) tmp.data[h+r]=next(h,r);
    intern(0,&tmp); emit(LOG,out);
    for (U m=LOG+1;m<=LAST;m++) {
        U h=1ULL<<(m-1);
        for (U r=0;r<h;r+=WIDTH) {
            U block=(h+r)>>LOG;
            dict[size]=&tmp; ids[block]=size;
            for (U j=0;j<WIDTH;j++) tmp.data[j]=next(h,r+j);
            intern(block,&tmp);
        }
        emit(m,out);
    }
    CHECK(!fclose(out));
    out=fopen("cert/tower.blocks","wb"); CHECK(out);
    uint32_t header[3]={LAST,LOG,size};
    CHECK(fwrite(header,4,3,out)==3);
    for (U i=0;i<size;i++) {
        CHECK(fwrite(dict[i]->data,8,WIDTH,out)==WIDTH); free(dict[i]);
    }
    CHECK(fwrite(ids,1,sizeof(ids),out)==sizeof(ids) && !fclose(out));
    return 0;
}
