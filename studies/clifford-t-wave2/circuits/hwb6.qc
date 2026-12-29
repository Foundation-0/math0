.v a b c d e f 0
.i a b c d e f 0
BEGIN
S* a
S a
S f
CNOT a f
S* f
S* c
S d
S e
S 0
CNOT a f
X a
X b
X c
X d
X e
X f
X 0
CNOT c a
CNOT c b
CNOT c d
CNOT c f
H c
CNOT b a
CNOT c a
CNOT c b
T c
T* b
T a
CNOT c b
CNOT c a
CNOT b a
S* b
S d
S 0
CNOT d 0
S* 0
CNOT d 0
S f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
Z 0
H b
CNOT c a
CNOT f d
CNOT b d
T b
T* a
T* d
CNOT b d
CNOT c a
H c
CNOT c b
CNOT b d
T* b
T d
CNOT b d
CNOT f d
CNOT c b
Z c
CNOT 0 e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT 0 e
S* e
S e
S 0
CNOT e 0
S* 0
CNOT e 0
S* 0
H b
CNOT d b
CNOT d f
H d
CNOT d a
CNOT f a
T d
T a
CNOT f a
CNOT d a
CNOT c a
CNOT d a
CNOT f a
CNOT d c
T* c
T* a
CNOT d c
CNOT f a
CNOT d a
CNOT c a
Z b
S* f
H d
S d
S d
S 0
CNOT d 0
S* 0
CNOT d 0
S* 0
H 0
CNOT f b
CNOT 0 b
T 0
T* b
CNOT 0 b
CNOT f b
CNOT d b
CNOT e b
CNOT 0 b
CNOT e d
CNOT f d
CNOT 0 d
T b
T* d
CNOT 0 d
CNOT f d
CNOT e d
CNOT 0 b
CNOT e b
CNOT d b
H 0
S* c
S c
S 0
CNOT c 0
S* 0
CNOT c 0
S* 0
CNOT b d
CNOT b f
H b
CNOT d c
CNOT b c
T b
T* c
CNOT b c
CNOT b a
CNOT a c
T* a
T c
CNOT a c
CNOT d c
CNOT b a
H b
S b
S b
S f
CNOT b f
S* f
CNOT b f
S* f
CNOT 0 a
CNOT 0 e
H 0
CNOT c a
CNOT e a
CNOT f a
CNOT 0 a
T 0
T a
CNOT 0 a
CNOT f a
CNOT e a
CNOT d a
CNOT 0 a
CNOT e d
CNOT f d
CNOT 0 d
T* a
T* d
CNOT 0 d
CNOT f d
CNOT e d
CNOT 0 a
CNOT d a
CNOT c a
S* a
H 0
S* a
S a
S 0
CNOT a 0
S* 0
CNOT a 0
S* 0
CNOT d a
CNOT d b
CNOT d e
CNOT d 0
H d
CNOT c a
CNOT d a
CNOT f a
T d
T* a
CNOT f a
CNOT d a
CNOT d a
CNOT e a
CNOT f a
CNOT e d
T* d
T a
CNOT e d
CNOT f a
CNOT e a
CNOT d a
CNOT c a
S a
H d
CNOT c a
CNOT e a
CNOT f a
CNOT 0 a
T a
CNOT 0 a
CNOT f a
CNOT e a
CNOT c a
CNOT d a
CNOT d e
H d
CNOT f e
CNOT 0 e
CNOT d e
CNOT d f
T d
T* f
T* e
CNOT d f
CNOT d e
CNOT 0 e
CNOT f e
CNOT e d
CNOT 0 d
T e
T d
CNOT 0 d
CNOT e d
S a
S b
CNOT a b
S* b
CNOT a b
S* b
H d
S d
CNOT c d
CNOT c 0
H c
CNOT c a
CNOT f a
CNOT 0 a
T c
T a
CNOT 0 a
CNOT f a
CNOT c a
CNOT b a
CNOT c a
CNOT e a
CNOT f a
CNOT 0 a
CNOT c b
CNOT e b
T* b
T* a
CNOT e b
CNOT c b
CNOT 0 a
CNOT f a
CNOT e a
CNOT c a
CNOT b a
S* a
S a
S d
CNOT a d
S* d
CNOT a d
H c
CNOT f c
CNOT f d
CNOT f e
CNOT f 0
H f
CNOT b a
CNOT 0 a
CNOT f e
CNOT a e
T f
T* a
T e
CNOT a e
CNOT f e
CNOT 0 a
CNOT e a
CNOT f a
CNOT 0 f
T* a
T* f
CNOT 0 f
CNOT f a
CNOT e a
CNOT b a
S* a
S a
S c
CNOT a c
S* c
CNOT a c
Z c
H f
Z f
CNOT a e
H a
CNOT b a
CNOT f b
CNOT 0 c
CNOT a f
T* a
T* b
T f
T c
CNOT a f
CNOT 0 c
CNOT f b
CNOT b a
CNOT b a
CNOT b a
CNOT b e
H b
CNOT b 0
T b
T* 0
CNOT b 0
CNOT e b
CNOT b 0
T* b
T 0
CNOT b 0
CNOT e b
H b
CNOT a f
T a
T* f
CNOT a f
S b
H a
CNOT c a
CNOT c d
CNOT c 0
H c
CNOT e b
CNOT f b
CNOT c 0
CNOT b 0
T c
T b
T 0
CNOT b 0
CNOT c 0
CNOT f b
CNOT e b
CNOT c b
CNOT e b
CNOT f c
CNOT 0 c
T* b
T* c
CNOT 0 c
CNOT f c
CNOT e b
CNOT c b
H c
CNOT e b
CNOT 0 b
T* b
CNOT 0 b
CNOT e b
Z c
S c
S f
CNOT c f
S* f
CNOT c f
S* f
CNOT 0 e
CNOT 0 b
CNOT f 0
CNOT f d
CNOT 0 f
CNOT e c
CNOT e b
CNOT e a
CNOT d 0
CNOT 0 d
CNOT c f
CNOT c d
CNOT c a
CNOT b f
CNOT b d
CNOT b a
CNOT a f
CNOT a d
CNOT d a
X a
X b
X c
X d
X e
X f
X 0
END
