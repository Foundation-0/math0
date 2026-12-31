.v b0 a0 e b1 a1 b2 a2 b3 a3 b4 a4 b5 a5 z
.i b0 a0 e b1 a1 b2 a2 b3 a3 b4 a4 b5 a5 z
BEGIN
CNOT a1 b1
CNOT a2 b2
CNOT a3 b3
CNOT a4 b4
CNOT a5 b5
CNOT a1 e
H e
CNOT e a0
T e
T* a0
CNOT e a0
CNOT e b0
CNOT b0 a0
T* b0
T a0
CNOT b0 a0
CNOT e b0
H e
CNOT a2 a1
H a1
CNOT a1 b1
T a1
T* b1
CNOT a1 b1
CNOT a1 e
CNOT e b1
T* e
T b1
CNOT e b1
CNOT a1 e
H a1
CNOT a3 a2
H a2
CNOT a2 b2
T a2
T* b2
CNOT a2 b2
CNOT a2 a1
CNOT a1 b2
T* a1
T b2
CNOT a1 b2
CNOT a2 a1
H a2
CNOT a4 a3
H a3
CNOT a3 b3
T a3
T* b3
CNOT a3 b3
CNOT a3 a2
CNOT a2 b3
T* a2
T b3
CNOT a2 b3
CNOT a3 a2
H a3
CNOT a5 a4
H a4
CNOT a4 b4
T a4
T* b4
CNOT a4 b4
CNOT a4 a3
CNOT a3 b4
T* a3
T b4
CNOT a3 b4
CNOT a4 a3
H a4
CNOT a5 z
H z
CNOT z b5
T z
T* b5
CNOT z b5
CNOT z a4
CNOT a4 b5
T* a4
T b5
CNOT a4 b5
CNOT z a4
X b1
X b2
X b3
X b4
CNOT b5 a4
CNOT z a4
CNOT b5 a4
CNOT z a4
H z
T a4
T b5
CNOT e b1
CNOT a1 b2
CNOT a2 b3
CNOT a3 b4
CNOT a4 b5
H a4
CNOT a4 a3
CNOT a3 b4
T a3
T* b4
CNOT a3 b4
CNOT a4 a3
H a3
CNOT a4 b4
T* a4
T b4
CNOT a4 b4
H a4
CNOT a3 a2
CNOT a2 b3
T a2
T* b3
CNOT a2 b3
CNOT a3 a2
H a2
CNOT a3 b3
T* a3
T b3
CNOT a3 b3
H a3
CNOT a2 a1
CNOT a1 b2
T a1
T* b2
CNOT a1 b2
CNOT a2 a1
X b4
CNOT a5 a4
CNOT b2 a2
CNOT a1 a2
CNOT b2 a2
CNOT a1 a2
H a1
CNOT a2 b2
T* a2
T b2
CNOT a2 b2
H a2
CNOT a1 e
CNOT e b1
T e
T* b1
CNOT e b1
CNOT a1 e
X b3
CNOT a4 a3
CNOT e a1
CNOT b1 a1
CNOT e a1
H e
CNOT a1 b1
T a1
T* b1
CNOT a1 b1
CNOT b1 a1
H a1
CNOT e a0
T* e
T a0
CNOT e a0
CNOT e b0
CNOT b0 a0
T b0
T* a0
CNOT b0 a0
CNOT e b0
X b2
CNOT a3 a2
CNOT b0 e
CNOT a0 e
CNOT b0 e
CNOT a0 e
H e
T* b5
X b1
CNOT a2 a1
CNOT a1 e
CNOT a0 b0
CNOT a1 b1
CNOT a2 b2
CNOT a3 b3
CNOT a4 b4
CNOT a5 b5
END
