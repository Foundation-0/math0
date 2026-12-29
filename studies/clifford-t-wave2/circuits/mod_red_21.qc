.v x0 x1 c1 x2 c2 x3 c3 x4 c4 d4 z
.i x0 x1 c1 x2 c2 x3 c3 x4 c4 d4 z
BEGIN
S x0
S c3
CNOT x0 c3
S* c3
CNOT x0 c3
S x1
S c1
S c2
CNOT c1 c2
S* c2
CNOT c1 c2
S x2
S c2
S* x3
S c3
Z x4
S c4
H d4
H c2
CNOT c2 x2
T c2
T* x2
CNOT c2 x2
CNOT c2 x1
CNOT x1 x2
T* x1
T x2
CNOT x1 x2
CNOT c2 x1
H c2
S c1
S c1
S c2
CNOT c1 c2
S* c2
CNOT c1 c2
X c2
X x3
X c3
H c3
CNOT c3 x3
T c3
T* x3
CNOT c3 x3
CNOT c3 c2
CNOT c2 x3
T* c2
T x3
CNOT c2 x3
CNOT c3 c2
H c3
Z c3
H c4
CNOT c4 c3
CNOT c3 d4
CNOT c3 x4
T c3
T* x4
T* d4
CNOT c3 x4
CNOT c3 d4
CNOT c4 c3
CNOT x4 c3
CNOT c4 c3
CNOT d4 c3
CNOT c4 x4
CNOT d4 c4
CNOT d4 z
CNOT c4 z
CNOT x4 d4
T x4
T c4
T* d4
T c3
T* z
CNOT x4 d4
CNOT c4 z
CNOT d4 z
CNOT d4 c4
CNOT c4 x4
CNOT d4 c3
CNOT c4 c3
CNOT x4 c3
H d4
CNOT d4 c4
CNOT c4 z
T* c4
T z
CNOT c4 z
CNOT d4 c4
H c4
Z c4
H c3
CNOT c3 c2
CNOT c2 x3
T* c2
T x3
CNOT c2 x3
CNOT c3 c2
S* x3
S x3
S c3
CNOT x3 c3
S* c3
CNOT x3 c3
CNOT c2 c3
CNOT x3 c3
CNOT c2 c3
CNOT x3 c3
X c2
X x0
X x1
H c1
CNOT c1 x1
T c1
T* x1
CNOT c1 x1
CNOT c1 x0
CNOT x0 x1
T* x0
T x1
CNOT x0 x1
CNOT c1 x0
H c1
Z c1
X x1
CNOT x1 c1
X c1
H c2
CNOT c2 x2
T c2
T* x2
CNOT c2 x2
CNOT c2 c1
CNOT c1 x2
T* c1
T x2
CNOT c1 x2
CNOT c2 c1
H c2
CNOT c3 c2
CNOT c2 x3
T c2
T* x3
CNOT c2 x3
CNOT c3 c2
Z c2
CNOT x1 c1
X c2
H x4
H c3
Z c3
H x3
CNOT x3 c2
CNOT x4 x3
CNOT c4 c3
CNOT x3 c3
CNOT c2 c4
T* c2
T x3
T c4
T c3
CNOT c2 c4
CNOT x3 c3
CNOT c4 c3
CNOT x4 x3
CNOT x3 c2
CNOT c3 x3
CNOT x4 c3
CNOT c4 c3
CNOT x3 c3
CNOT x3 c4
CNOT x3 x4
T x3
T* x4
T* c4
T* c3
CNOT x3 x4
CNOT x3 c4
CNOT x3 c3
CNOT c4 c3
CNOT x4 c3
CNOT c3 x3
H x4
Z x4
H x3
S* x3
CNOT c4 x3
H c3
CNOT c3 x3
T c3
T* x3
CNOT c3 x3
CNOT c3 c2
CNOT c2 x3
T* c2
T x3
CNOT c2 x3
CNOT c3 c2
H c3
CNOT c4 x3
X c3
X c2
H c2
CNOT c2 x2
T c2
T* x2
CNOT c2 x2
CNOT c2 c1
CNOT c1 x2
T* c1
T x2
CNOT c1 x2
CNOT c2 c1
H c2
S c2
S c2
S c4
CNOT c2 c4
S* c4
CNOT c2 c4
S* c4
H x2
CNOT x2 c4
T x2
T* c4
CNOT x2 c4
CNOT x2 c1
CNOT c1 c4
T* c1
T c4
CNOT c1 c4
CNOT x2 c1
H x2
S* x2
X c1
X x1
H c1
CNOT c1 x1
T c1
T* x1
CNOT c1 x1
CNOT c1 x0
CNOT x0 x1
T* x0
T x1
CNOT x0 x1
CNOT c1 x0
H c1
S c1
S c1
S c4
CNOT c1 c4
S* c4
CNOT c1 c4
S* c4
X x1
X x3
H x1
CNOT x1 c4
T x1
T* c4
CNOT x1 c4
CNOT x1 x0
CNOT x0 c4
T* x0
T c4
CNOT x0 c4
CNOT x1 x0
H x1
S* x1
X x0
CNOT c4 x0
H c4
CNOT c4 z
T c4
T* z
CNOT c4 z
CNOT d4 c4
CNOT c4 z
T* c4
T z
CNOT c4 z
CNOT d4 c4
S x0
S c3
CNOT x0 c3
S* c3
CNOT x0 c3
S* c3
H c4
S c4
END
