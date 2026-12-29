# The two schedules

Read a1 through a6 from A in the order 11, 12, 13, 22, 23, 33. Use the same order for b1 through b6 from B. The first 15 p values are products. All later p values are sums or differences. The two digits following C denote row and column.

In the second schedule, addition is exclusive or and multiplication is the product of two bits.

## Integer arithmetic

```text
a7 = a5 + a6
a8 = a4 + a5
a9 = a3 - a5
a10 = a2 - a4
a11 = a2 - a5
a12 = a2 + a3
a13 = a1 - a2
a14 = a3 - a7
a15 = a2 - a8
a16 = a3 + a15
a17 = a1 - a12
a18 = a7 + a16
a19 = a13 + a16

b7 = b5 - b6
b8 = b4 - b5
b9 = b3 + b5
b10 = b2 - b3
b11 = b2 - b5
b12 = b2 + b4
b13 = b1 + b2
b14 = b3 + b7
b15 = b8 + b10
b16 = b2 + b8
b17 = b1 + b10
b18 = b7 + b15
b19 = b13 - b15

p1 = a2 * b19
p2 = a13 * b10
p3 = a12 * b13
p4 = a17 * b17
p5 = a10 * b8
p6 = a5 * b18
p7 = a11 * b15
p8 = a9 * b7
p9 = a8 * b12
p10 = a15 * b16
p11 = a19 * b2
p12 = a16 * b11
p13 = a18 * b5
p14 = a7 * b9
p15 = a14 * b14

p16 = p10 - p5
p17 = p10 + p9
p18 = p13 + p12
p19 = p18 - p16
p20 = p11 - p12
p21 = p17 - p6
p22 = p21 - p7
p23 = p7 + p1
p24 = p15 + p14
p25 = p24 - p8
p26 = p14 + p3
p27 = p26 - p19
p28 = p27 - p23
p29 = p17 - p5
p30 = p23 - p16
p31 = p22 + p20
p32 = p31 - p2
p33 = p32 - p8
p34 = p20 + p17
p35 = p4 + p3
p36 = p35 - p2

C11 = p36
C12 = p34
C13 = p33
C21 = p30
C22 = p29
C23 = p22
C31 = p28
C32 = p19
C33 = p25
```

## Arithmetic modulo two

```text
a7 = a1 + a2
a8 = a2 + a3
a9 = a1 + a8
a10 = a2 + a4
a11 = a3 + a5
a12 = a4 + a5
a13 = a2 + a12
a14 = a9 + a13
a15 = a3 + a13
a16 = a5 + a6
a17 = a8 + a16
a18 = a12 + a17

b7 = b1 + b2
b8 = b1 + b3
b9 = b4 + b5
b10 = b2 + b4
b11 = b2 + b9
b12 = b2 + b5
b13 = b3 + b6
b14 = b3 + b5
b15 = b7 + b14
b16 = b3 + b11
b17 = b12 + b13
b18 = b8 + b17

p1 = a2 * b7
p2 = a7 * b8
p3 = a3 * b18
p4 = a8 * b15
p5 = a9 * b3
p6 = a10 * b9
p7 = a5 * b16
p8 = a11 * b17
p9 = a12 * b10
p10 = a13 * b11
p11 = a14 * b2
p12 = a15 * b12
p13 = a18 * b5
p14 = a16 * b13
p15 = a17 * b14

p16 = p7 + p1
p17 = p10 + p6
p18 = p17 + p16
p19 = p18 + p12
p20 = p19 + p13
p21 = p4 + p3
p22 = p20 + p15
p23 = p21 + p8
p24 = p5 + p1
p25 = p23 + p22
p26 = p25 + p14
p27 = p20 + p16
p28 = p22 + p4
p29 = p23 + p19
p30 = p17 + p9
p31 = p24 + p21
p32 = p12 + p11
p33 = p32 + p10
p34 = p33 + p9
p35 = p24 + p2

C11 = p35
C12 = p34
C13 = p31
C21 = p18
C22 = p30
C23 = p29
C31 = p28
C32 = p27
C33 = p26
```
