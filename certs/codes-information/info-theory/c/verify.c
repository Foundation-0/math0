#include "exact.h"
#include "sha256.h"
#include "channels.h"
#include "coding.h"
#include "cones.h"
#include "graphs.h"

enum { MAX_LINE=262144, MAX_VALUES=8192 };
static char line[MAX_LINE+1];
static Q values[MAX_VALUES];

static void read_line(FILE *src, Sha256 *s) {
    ++line_no;
    size_t n=0;
    for (;;) {
        int c=fgetc(src);
        CHECK(c!=EOF && n<MAX_LINE && (c=='\n' || (c>=32 && c<=126)));
        line[n++]=(char)c;
        if (c=='\n') break;
    }
    sha_update(s,(const unsigned char *)line,n);
    line[n-1]='\0';
}

static I decimal(const char *s) {
    CHECK(*s && (*s!='0' || !s[1]));
    I n=0;
    while (*s) {
        CHECK(*s>='0' && *s<='9');
        n=iadd(imul(n,10),*s++-'0');
    }
    return n;
}

static Q rational(char *s) {
    bool minus=(*s=='-');
    if (minus) ++s;
    char *slash=strchr(s,'/');
    I d=1;
    if (slash) {
        *slash='\0';
        d=decimal(slash+1);
        CHECK(d>1);
    }
    I n=decimal(s);
    CHECK((n || !minus) && gcdq(n,d)==1);
    return q(minus ? -n : n,d);
}

/* Return a label and advance past the required single space. */
static char *label(char **cursor) {
    char *s=*cursor, *end=strchr(s,' ');
    CHECK(end && end-s<64 && *s>='a' && *s<='z');
    for (char *p=s; p<end; p++)
        CHECK((*p>='a' && *p<='z') || (*p>='0' && *p<='9') || *p=='_');
    *end='\0';
    *cursor=end+1;
    return s;
}

static void record(void) {
    static char prev_kind[64], prev_name[64];
    char *p=line;
    const char *kind=label(&p);
    const char *name=label(&p);
    int order=strcmp(kind,prev_kind);
    CHECK(order>0 || (order==0 && strcmp(name,prev_name)>0));
    strcpy(prev_kind,kind);
    strcpy(prev_name,name);
    int n=0;
    for (;;) {
        char *end=strchr(p,' ');
        if (end) *end='\0';
        CHECK(n<MAX_VALUES);
        values[n++]=rational(p);
        if (!end) break;
        p=end+1;
    }
    CHECK(channels(kind,values,n) || coding(kind,name,values,n) ||
          cones(kind,name,values,n) || graphs(kind,name,values,n));
}

int main(int argc, char **argv) {
    if (argc!=2) {
        fputs("usage: verify FILE\n",stderr);
        return EXIT_FAILURE;
    }
    FILE *src=fopen(argv[1],"rb");
    CHECK(src);
    Sha256 s;
    sha_init(&s);
    read_line(src,&s);
    CHECK(strncmp(line,"ITC1 ",5)==0);
    I count=decimal(line+5);
    CHECK(count>0 && count<=99999);
    for (int i=0; i<count; i++) {
        read_line(src,&s);
        record();
    }
    CHECK(fgetc(src)==EOF && !ferror(src));
    CHECK(fclose(src)==0);
    unsigned char hash[32];
    sha_final(&s,hash);
    for (size_t i=0; i<sizeof(hash); ++i) printf("%02x",(unsigned)hash[i]);
    putchar('\n');
    return fflush(stdout)==0 ? 0 : EXIT_FAILURE;
}
