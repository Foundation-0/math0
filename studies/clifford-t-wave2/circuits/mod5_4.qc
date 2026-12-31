.v b c d e a
.i b c d e a
BEGIN
X a
CNOT b a
CNOT c a
CNOT d a
CNOT e a
H a
CNOT d b
CNOT e c
CNOT a c
CNOT b c
T b
T a
T c
CNOT b c
CNOT a c
CNOT e c
CNOT d b
CNOT d b
CNOT a b
CNOT e c
T c
T* b
CNOT e c
CNOT a b
CNOT d b
CNOT c b
CNOT d b
CNOT e b
CNOT e c
CNOT a c
T* b
T* c
CNOT a c
CNOT e c
CNOT e b
CNOT d b
CNOT c b
H a
END
