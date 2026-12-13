#ifndef CERT_VERIFY_H
#define CERT_VERIFY_H

typedef __int128 wide;

wide add(wide a, wide b);
wide sub(wide a, wide b);
wide mul(wide a, wide b);
wide exact(wide a, wide b);
void check(int condition, const char *message);

/* Each record starts with a tag, followed by decimal integers and LF. */
void begin(const char *tag);
wide number(void);
void expect(wide expected);
void end(void);

void groups(void);
void young(void);
void molien(void);

#endif
