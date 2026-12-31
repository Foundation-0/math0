# Exact parity-vector and tensor certificates

These certificates accompany the verified circuits in this directory. All of
them are machine-checked by `verify_tcount.py` (function `bounds()`), which
prints: "cycles 19 23 27 31 OK | rank23 histogram 15 360 648 OK".

## Local parity-vector matrices (column-packed form)

```text
fan(a,b,z)
[-6,-5,7,1,2,4,-3]

duo(a,b,c,d,z)
[-18,-25,-21,29,19,9,5,-13,2,16,-3]

tri(a,b,c,d,e,f,z)
[-73,-69,77,-98,-82,114,67,9,5,-13,34,18,-50,64,-3]

rel(a,b,z)
[-6,-5,7,4]

pair(a,b,c,d,z)
[-18,-25,-21,29,19,16]

back(a,b,z)
[-4,6,5,-7]

undo(a,b,c,d,z)
[-16,18,25,21,-29,-19]
```

Block identities (all modulo eight):

```text
P_fan = 4zab
P_duo = 4z(ab XOR cd)
P_tri = 4z(ab XOR cd XOR ef)
P_rel = 4zab - 2ab
```

Unsigned fan parity matrix M_fan (rows = wires a,b,z; columns = parity vectors):

```text
0 1 1 1 0 0 1
1 0 1 0 1 0 1
1 1 1 0 0 1 0
```

Coefficient vector: (-1,-1,1,1,1,1,-1) mod 8.

## Exact expansion rule

For every parity mask v:

```text
l_v(x) = sum_i v_i x_i
       - 2 sum_{i<j} v_i v_j x_i x_j
       + 4 sum_{i<j<k} v_i v_j v_k x_i x_j x_k   (mod 8)
```

Higher-order terms vanish modulo eight.

## Rank-23 ten-variable tensor: 23 nonzero masks in F_2^10

```text
87 175 229 351 383 450 511 559 626 703 767 787
825 909 920 972 998 1015 1017 1019 1020 1022 1023
```

S = sum over v in V of v^(x3); claimed binary symmetric rank 23.

Partition into three independent batches (binary ranks 8, 8, 7; ancilla-free
T-depth 3):

```text
Layer 1
998 703 972 1015 450 767 1022 909

Layer 2
1023 87 1017 920 626 1020 351 1019

Layer 3
229 175 511 383 825 787 559
```

Contraction certificate (S_x = sum over v in V with x.v = 1 of v v^T):

```text
Contraction rank | Number of nonzero directions
4                | 15
6                | 360
8                | 648
Total            | 1023
```

Additionally the sum over v in V of v v^T is zero (checked by the verifier).

## Cycle construction certificate (m = 4, complete signed certificate)

```text
1 10 -11 -17 19 20 -22 48 -52 -58 62
-114 118 122 -126 130 -131 -138 139
```

Constructed T-counts for loose CCZ cycles F_m (4m+3 T gates):

```text
Blocks | Variables | Independent CCZ compilation | Constructed T-count
4      | 8         | 28                          | 19
5      | 10        | 35                          | 23
6      | 12        | 42                          | 27
7      | 14        | 49                          | 31
```
