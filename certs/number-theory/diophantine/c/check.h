#ifndef DIOPHANTINE_CHECK_H
#define DIOPHANTINE_CHECK_H

typedef __int128 Int;
typedef unsigned __int128 UInt;

void require(int ok);
Int take(void);
Int bounded(Int lo, Int hi);
Int add(Int a, Int b);
Int sub(Int a, Int b);
Int mul(Int a, Int b);
Int neg(Int a);
void pell_norm(Int x, Int y, Int D, Int sign);

void quadratic(void);
void lattice(void);
void abc(void);
void torsion(void);

#endif
