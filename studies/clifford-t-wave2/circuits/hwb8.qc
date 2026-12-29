.v a b c d e f g h 0 1 2 3
.i a b c d e f g h 0 1 2 3
BEGIN
Z a
CNOT g f
CNOT 0 f
S a
S f
CNOT a f
S* f
CNOT a f
CNOT 0 f
CNOT g f
S b
CNOT f c
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
CNOT f c
CNOT h g
S c
S g
CNOT c g
S* g
CNOT c g
CNOT h g
S* d
CNOT h f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT h f
S e
S e
S 1
CNOT e 1
S* 1
CNOT e 1
S* f
CNOT h g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT h g
CNOT 0 h
CNOT 1 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 1 h
CNOT 0 h
Z h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
Z 0
Z 1
S 2
S 3
CNOT g f
CNOT 0 f
CNOT 0 f
CNOT g f
CNOT f c
CNOT h c
CNOT h c
CNOT f c
CNOT h g
CNOT h g
CNOT h f
CNOT h f
CNOT 1 0
CNOT 1 0
X a
CNOT a c
CNOT c a
CNOT d e
CNOT e c
CNOT c d
CNOT e f
CNOT a f
CNOT f a
CNOT f c
CNOT f d
CNOT a h
CNOT h a
CNOT h c
CNOT h d
CNOT h e
CNOT d g
CNOT g d
CNOT b g
CNOT g e
CNOT d a
CNOT a d
CNOT a e
CNOT a f
CNOT a g
CNOT a h
H h
CNOT h b
CNOT b c
T* b
T c
CNOT b c
CNOT h b
S* c
Z e
S f
S g
H b
CNOT c b
CNOT h c
T* b
T h
T* c
CNOT h c
CNOT c b
H h
CNOT h c
CNOT b c
CNOT b h
T b
T* h
T c
CNOT b h
CNOT b c
CNOT h c
S* e
S e
S h
CNOT e h
S* h
CNOT e h
S* g
S g
S h
CNOT g h
S* h
CNOT g h
Z h
CNOT 1 0
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 1 0
CNOT 1 0
CNOT h f
CNOT c b
CNOT c b
H b
S* a
S a
S b
CNOT a b
S* b
CNOT a b
S b
S b
S d
CNOT b d
S* d
CNOT b d
CNOT 0 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 0 f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S 0
CNOT e g
CNOT b e
H b
CNOT e b
CNOT b h
T* b
T h
CNOT b h
CNOT e b
Z e
H e
CNOT b h
T b
T e
T* h
CNOT b h
H b
CNOT e b
CNOT h e
CNOT b h
T* b
T* e
T h
CNOT b h
CNOT h e
CNOT e b
S b
CNOT f d
CNOT 0 d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT 0 d
CNOT f d
S* d
CNOT 0 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 0 f
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S* 0
H e
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* d
S d
S e
CNOT d e
S* e
CNOT d e
S e
S f
CNOT e f
S* f
CNOT e f
S* f
H f
CNOT e g
H e
CNOT g c
CNOT h c
CNOT e g
T e
T* g
T* c
CNOT e g
CNOT h c
CNOT g c
CNOT f b
CNOT h e
CNOT e g
T* b
T* e
T g
CNOT e g
CNOT h e
H e
CNOT h b
CNOT f h
T f
T* h
T b
CNOT f h
CNOT h b
CNOT f b
S* a
S a
S e
CNOT a e
S* e
CNOT a e
CNOT 1 0
S e
S 0
CNOT e 0
S* 0
CNOT e 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
H f
S f
CNOT g f
CNOT a h
CNOT a g
CNOT f a
CNOT c b
CNOT b f
CNOT c g
H c
CNOT g e
CNOT c e
T c
T* e
CNOT c e
CNOT c b
CNOT b e
T* b
T e
CNOT b e
CNOT g e
CNOT c b
S d
CNOT 0 f
CNOT 1 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 1 f
CNOT 0 f
S f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
CNOT e h
CNOT e g
CNOT c b
CNOT c b
H c
T h
S* a
S a
S c
CNOT a c
S* c
CNOT a c
CNOT f d
CNOT 0 d
CNOT 1 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 1 d
CNOT 0 d
CNOT f d
S* d
CNOT 0 f
CNOT 1 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 1 f
CNOT 0 f
S* f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
Z g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
H 1
CNOT e b
H e
CNOT e b
CNOT f b
CNOT f e
T* e
T b
T 1
CNOT f e
CNOT f b
CNOT e b
CNOT b c
CNOT e b
CNOT f e
CNOT f e
H f
CNOT h f
T* b
T e
T* f
CNOT h f
CNOT e b
CNOT c b
CNOT h f
CNOT h f
CNOT c b
H e
CNOT f g
T f
T* g
CNOT f g
S e
CNOT 0 g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT 0 g
S* g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S* 0
H 0
CNOT c a
CNOT 1 a
CNOT g f
CNOT h f
T f
T* a
CNOT h f
CNOT g f
CNOT 1 a
CNOT c a
CNOT a b
CNOT a c
CNOT a e
X d
CNOT 1 b
H h
CNOT h a
CNOT c b
T b
T* a
CNOT c b
S c
CNOT h a
H f
CNOT a f
T* a
T* f
T* b
CNOT a f
CNOT 1 b
Z a
Z b
H 1
CNOT f a
CNOT h a
CNOT 0 d
CNOT 1 d
T a
T d
CNOT 1 d
CNOT h a
CNOT f a
H a
CNOT 0 1
CNOT a e
T a
T* e
T 0
T* d
T* 1
CNOT a e
CNOT 0 1
CNOT 0 d
H 0
CNOT 0 a
CNOT a e
T* a
T e
CNOT a e
CNOT 0 a
H a
CNOT f a
CNOT a h
T a
T* h
CNOT a h
CNOT f a
H f
CNOT h a
CNOT g f
T* f
T a
CNOT h a
H h
CNOT h f
CNOT g h
CNOT f g
T f
T* h
T* g
CNOT f g
CNOT g h
CNOT h f
S* b
S b
S h
CNOT b h
S* h
CNOT b h
S* d
S d
S h
CNOT d h
S* h
CNOT d h
Z h
CNOT h g
CNOT h g
CNOT g f
H g
T f
H f
CNOT f a
CNOT g f
CNOT a g
CNOT a f
T* a
T* f
T g
CNOT a f
CNOT a g
CNOT g f
CNOT f a
H a
CNOT 0 e
CNOT a e
CNOT a 0
T* a
T 0
T* e
CNOT a 0
CNOT a e
CNOT 0 e
CNOT e a
CNOT 0 e
CNOT a 0
CNOT a 0
CNOT 0 e
H 0
T a
CNOT e a
CNOT 0 d
H a
CNOT g a
CNOT 1 d
CNOT 0 1
T a
T* 0
T* d
T 1
CNOT 0 1
CNOT 1 d
CNOT g a
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
CNOT g a
CNOT 1 0
CNOT 1 0
H 1
CNOT f a
CNOT 1 b
T d
T* a
T* 1
T b
CNOT 1 b
CNOT f a
CNOT g a
CNOT 0 d
CNOT 1 b
CNOT 1 b
H g
CNOT c b
CNOT 1 b
CNOT 1 c
T c
T* b
CNOT 1 c
CNOT 1 b
CNOT c b
S* a
S a
S g
CNOT a g
S* g
CNOT a g
S* b
S b
S g
CNOT b g
S* g
CNOT b g
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S* d
S d
S g
CNOT d g
S* g
CNOT d g
Z h
H 0
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
Z 0
H 1
S* f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S* h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
X d
CNOT a e
H e
CNOT b a
CNOT e a
CNOT f a
T a
T h
CNOT f a
CNOT e a
CNOT b a
CNOT b c
H c
CNOT b a
CNOT e a
CNOT e f
CNOT c g
T c
T e
T* a
T* f
T* g
CNOT c g
CNOT e f
CNOT e a
CNOT b a
CNOT a b
CNOT e b
CNOT e b
H e
CNOT c b
CNOT e b
CNOT b g
T* b
T g
CNOT b g
CNOT e b
CNOT c b
S* a
S a
S e
CNOT a e
S* e
CNOT a e
Z e
CNOT h g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT h g
S g
CNOT 0 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 0 h
S h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT e b
CNOT c b
CNOT c b
H c
T* a
S a
CNOT g c
CNOT h c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT h c
CNOT g c
S* c
CNOT h g
CNOT 1 g
S c
S g
CNOT c g
S* g
CNOT c g
CNOT 1 g
CNOT h g
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
S 1
CNOT g c
CNOT h c
CNOT h c
CNOT g c
CNOT g e
CNOT h e
CNOT 0 e
CNOT 0 e
CNOT h e
CNOT g e
CNOT e g
CNOT e h
CNOT c g
CNOT b f
CNOT c b
CNOT f a
CNOT a g
CNOT g f
CNOT h f
H f
CNOT f a
CNOT h a
T f
T* a
CNOT h a
CNOT f a
CNOT b a
CNOT c a
CNOT f a
CNOT h a
CNOT c b
CNOT f b
T* b
T a
CNOT f b
CNOT c b
CNOT h a
CNOT f a
CNOT c a
CNOT b a
S a
S* b
CNOT a h
CNOT b c
CNOT f c
CNOT f c
H f
CNOT c a
T a
CNOT c a
S* d
S d
S f
CNOT d f
S* f
CNOT d f
Z e
CNOT g f
CNOT h f
CNOT 0 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 0 f
CNOT h f
CNOT g f
Z f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S* h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
Z 0
H e
CNOT e h
T e
T* h
CNOT e h
CNOT g e
CNOT e h
T* e
T h
CNOT e h
CNOT g e
CNOT b c
CNOT g e
CNOT g e
H e
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* d
S d
S e
CNOT d e
S* e
CNOT d e
S e
CNOT 1 0
S e
S 0
CNOT e 0
S* 0
CNOT e 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 1 0
CNOT 1 0
CNOT e g
CNOT b e
H b
CNOT b h
T b
T* h
CNOT b h
CNOT e b
CNOT b h
T* b
T h
CNOT b h
CNOT e b
S* e
H b
S b
CNOT 1 c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT 1 c
S* c
S c
S 1
CNOT c 1
S* 1
CNOT c 1
S* 1
H e
CNOT e h
T e
T* h
CNOT e h
CNOT e b
CNOT b h
T* b
T h
CNOT b h
CNOT e b
H e
S* d
S d
S e
CNOT d e
S* e
CNOT d e
S e
CNOT e g
CNOT b f
H b
CNOT h c
CNOT b c
CNOT b h
T b
T* h
T c
CNOT b h
CNOT b c
CNOT h c
S* f
CNOT c b
H h
T* b
T h
CNOT c b
H b
CNOT h b
CNOT c h
CNOT b c
T* b
T* h
T c
CNOT b c
CNOT c h
CNOT h b
S b
CNOT b g
CNOT b f
CNOT b e
CNOT h b
CNOT h b
H h
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S f
S h
CNOT f h
S* h
CNOT f h
S g
S h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S* 1
CNOT g e
CNOT a g
CNOT a h
CNOT a d
CNOT d a
CNOT g d
CNOT d g
CNOT e d
CNOT e c
CNOT h e
CNOT h a
CNOT a h
CNOT f d
CNOT f c
CNOT e f
CNOT e a
CNOT d e
CNOT e d
CNOT c e
X d
X b
CNOT c b
CNOT e c
CNOT f c
CNOT c g
CNOT e h
CNOT a f
CNOT f b
CNOT h d
CNOT h g
CNOT g b
CNOT g e
CNOT d g
CNOT g f
CNOT g h
CNOT a c
CNOT a e
CNOT d c
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d c
CNOT c h
T* c
T h
CNOT c h
CNOT d c
S a
S f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S* h
S 0
H d
S d
CNOT 1 0
S d
S 0
CNOT d 0
S* 0
CNOT d 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 1 0
CNOT 1 0
CNOT d b
CNOT d a
CNOT d e
CNOT d g
H d
CNOT d b
CNOT h b
CNOT h d
T* d
T b
CNOT h d
CNOT h b
CNOT d b
Z a
CNOT d b
H h
CNOT h e
CNOT d e
CNOT d h
CNOT b e
CNOT b h
T* b
T d
T* h
T e
CNOT b h
CNOT b e
CNOT d h
CNOT d e
CNOT d b
H d
T h
T* e
Z d
CNOT 0 f
CNOT 1 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 1 f
CNOT 0 f
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S* 0
S 1
CNOT 0 f
CNOT 0 f
CNOT h e
CNOT h b
CNOT h b
CNOT e a
H h
S* c
S c
S h
CNOT c h
S* h
CNOT c h
S* f
S f
S h
CNOT f h
S* h
CNOT f h
S h
CNOT e a
CNOT a b
CNOT a e
H a
CNOT a h
T a
T* h
CNOT a h
CNOT g a
CNOT a h
T* a
T h
CNOT a h
CNOT g a
S b
CNOT f d
CNOT 1 d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT 1 d
CNOT f d
S d
CNOT 1 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 1 f
S f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S 1
H a
Z a
CNOT d b
CNOT f b
CNOT 1 b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT 1 b
CNOT f b
CNOT d b
S* b
CNOT f d
CNOT 1 d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT 1 d
CNOT f d
S* d
CNOT 1 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 1 f
S* f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* 1
H f
CNOT f h
T f
T* h
CNOT f h
CNOT b a
CNOT c a
CNOT f a
CNOT a h
T* a
T h
CNOT a h
CNOT f a
CNOT c a
CNOT b a
CNOT a b
CNOT a e
CNOT c b
CNOT f b
CNOT f b
H f
S* a
S a
S f
CNOT a f
S* f
CNOT a f
S* e
S f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 1 0
CNOT 1 0
CNOT h f
CNOT g f
CNOT a h
CNOT a g
CNOT f a
CNOT b f
CNOT c g
H c
CNOT c b
CNOT g e
CNOT b e
T a
T* b
T e
CNOT b e
CNOT c b
CNOT c e
T c
T* e
CNOT c e
CNOT g e
Z a
CNOT e h
CNOT e g
CNOT c b
CNOT c b
H c
S* a
S a
S c
CNOT a c
S* c
CNOT a c
CNOT 1 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 1 d
S* d
S d
S 1
CNOT d 1
S* 1
CNOT d 1
Z g
CNOT 1 0
S g
S 0
CNOT g 0
S* 0
CNOT g 0
CNOT 1 0
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
CNOT 1 d
CNOT 1 d
CNOT e b
H e
CNOT e b
CNOT f e
CNOT b f
T* b
T* e
T f
CNOT b f
CNOT f e
CNOT e b
CNOT b c
CNOT e b
CNOT f e
CNOT f e
H f
CNOT g f
T e
T* f
CNOT g f
CNOT e b
CNOT h f
CNOT h f
H e
CNOT h g
CNOT f g
CNOT f h
T f
T* h
T g
CNOT f h
CNOT f g
CNOT h g
Z e
CNOT 0 g
CNOT 1 g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT 1 g
CNOT 0 g
S* g
CNOT 1 0
S g
S 0
CNOT g 0
S* 0
CNOT g 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
H 0
H 1
CNOT b a
CNOT 1 a
CNOT 0 d
CNOT h g
T h
T* g
T d
T* a
CNOT h g
CNOT 0 d
CNOT 1 a
CNOT b a
CNOT a b
CNOT a c
CNOT a e
X d
H h
CNOT h a
T* a
T 0
S b
Z c
S* e
CNOT 0 d
CNOT c b
CNOT 1 b
CNOT 1 c
H f
CNOT f a
CNOT h a
T b
T* c
T* a
T 1
CNOT h a
CNOT f a
CNOT 1 c
CNOT 1 b
CNOT c b
CNOT h a
CNOT f a
H 1
CNOT h a
CNOT 1 d
T a
T d
CNOT h a
CNOT 1 d
CNOT 0 d
CNOT f a
H a
CNOT e a
CNOT 1 0
T* a
T* 0
CNOT 1 0
CNOT e a
H 0
CNOT 0 e
CNOT a e
CNOT a 0
T a
T* 0
T e
CNOT a 0
CNOT a e
CNOT 0 e
H a
CNOT f a
CNOT h f
CNOT a h
CNOT a f
T a
T f
T* h
CNOT a f
CNOT a h
CNOT h f
CNOT f a
H f
T f
CNOT g f
H h
CNOT h g
CNOT f h
T* f
T h
T* g
CNOT f h
CNOT h g
S* c
S c
S h
CNOT c h
S* h
CNOT c h
S* h
CNOT h f
CNOT g h
CNOT g h
CNOT h f
CNOT g f
H g
CNOT g a
CNOT h f
T* a
T* f
CNOT h f
CNOT g a
H f
CNOT f a
CNOT a g
T* a
T g
CNOT a g
CNOT f a
S* d
S d
S f
CNOT d f
S* f
CNOT d f
Z f
H a
CNOT e a
CNOT 0 e
CNOT a 0
CNOT a e
T a
T e
T* 0
CNOT a e
CNOT a 0
CNOT 0 e
CNOT e a
H 0
CNOT 0 d
CNOT 1 d
CNOT 1 0
T* a
T 0
T* d
CNOT 1 0
CNOT 1 d
H a
CNOT g a
CNOT a f
T d
T a
T* f
T* 0
CNOT a f
CNOT g a
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
CNOT g a
H 1
CNOT 1 c
T c
CNOT 1 c
CNOT g a
CNOT 0 d
H g
CNOT c b
CNOT 1 b
T* b
CNOT 1 b
CNOT c b
S* c
S c
S g
CNOT c g
S* g
CNOT c g
Z f
S f
S h
CNOT f h
S* h
CNOT f h
S g
S h
CNOT g h
S* h
CNOT g h
S* h
H 0
T a
S* g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S* h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
Z 0
X d
CNOT a e
H e
CNOT 1 b
CNOT f e
T* e
T* 1
T b
CNOT f e
CNOT 1 b
CNOT b c
CNOT a b
CNOT e b
CNOT e b
H c
CNOT e b
CNOT g c
CNOT b f
T e
T* b
T f
T* c
CNOT b f
CNOT g c
CNOT e b
H e
CNOT c b
CNOT e b
CNOT b g
T c
T* b
T g
CNOT b g
CNOT e b
CNOT c b
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* d
S d
S e
CNOT d e
S* e
CNOT d e
S* e
CNOT g f
CNOT h f
CNOT 0 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 0 f
CNOT h f
CNOT g f
S f
CNOT h g
CNOT 0 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 0 g
CNOT h g
S g
CNOT 0 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 0 h
S h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S 0
H 1
T h
S* e
S e
S 1
CNOT e 1
S* 1
CNOT e 1
Z h
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
CNOT e b
CNOT c b
CNOT c b
H c
S* b
CNOT f c
CNOT g c
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
CNOT g c
CNOT f c
Z c
CNOT f e
CNOT g e
CNOT h e
CNOT 1 e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT 1 e
CNOT h e
CNOT g e
CNOT f e
S* e
CNOT g f
CNOT h f
CNOT 0 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 0 f
CNOT h f
CNOT g f
S* f
CNOT h g
CNOT 0 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 0 g
CNOT h g
S* g
CNOT 0 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 0 h
S* h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
CNOT f c
CNOT g c
CNOT h c
CNOT h c
CNOT g c
CNOT f c
CNOT f e
CNOT g e
CNOT h e
CNOT 0 e
CNOT 0 e
CNOT h e
CNOT g e
CNOT f e
CNOT h g
CNOT h g
CNOT e g
CNOT e h
CNOT c g
CNOT b f
CNOT f a
CNOT a g
CNOT a h
CNOT g f
CNOT h f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT f b
CNOT b h
T* b
T h
CNOT b h
CNOT f b
CNOT c b
S* a
S b
S* h
CNOT b c
CNOT f c
CNOT f c
H f
S* b
S b
S f
CNOT b f
S* f
CNOT b f
S* c
CNOT f e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT f e
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S f
CNOT f e
CNOT f e
CNOT 1 0
CNOT 1 0
CNOT b c
CNOT a e
CNOT a b
H a
CNOT g a
CNOT h g
CNOT a h
CNOT a g
T* a
T* g
T h
CNOT a g
CNOT a h
CNOT h g
CNOT g a
S b
S* e
CNOT g a
H h
CNOT g a
CNOT e b
CNOT h b
T a
T h
T b
CNOT h b
CNOT e b
H a
CNOT b a
CNOT h a
CNOT e b
CNOT a b
T* a
T* b
CNOT a b
CNOT e b
CNOT h a
CNOT b a
Z a
CNOT 0 c
CNOT 1 c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT 1 c
CNOT 0 c
S* c
CNOT 1 0
S c
S 0
CNOT c 0
S* 0
CNOT c 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 0 c
CNOT 1 c
CNOT 1 c
CNOT 0 c
CNOT a e
CNOT a b
CNOT h b
CNOT h b
H h
S* a
S a
S h
CNOT a h
S* h
CNOT a h
S* c
S c
S h
CNOT c h
S* h
CNOT c h
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S* 0
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d b
CNOT b h
T* b
T h
CNOT b h
CNOT d b
CNOT d b
CNOT d b
CNOT 0 e
H d
CNOT b a
CNOT c a
T a
CNOT c a
CNOT b a
S d
S e
CNOT d e
S* e
CNOT d e
CNOT 0 e
CNOT d g
CNOT a e
CNOT a b
CNOT d a
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d c
CNOT c h
T* c
T h
CNOT c h
CNOT d c
H d
S* b
S b
S d
CNOT b d
S* d
CNOT b d
S d
CNOT 0 f
CNOT 1 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 1 f
CNOT 0 f
S* f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
H 1
CNOT g f
CNOT d g
CNOT d c
CNOT d h
CNOT a f
CNOT f a
CNOT a c
CNOT g h
CNOT g e
CNOT h g
CNOT h b
CNOT h d
CNOT e h
X e
CNOT f g
CNOT a f
CNOT e c
CNOT c e
X a
CNOT c f
CNOT e a
CNOT e b
CNOT e c
CNOT g e
CNOT f g
CNOT h f
CNOT f d
CNOT h d
CNOT h b
CNOT h c
CNOT h e
CNOT g a
CNOT a c
CNOT a e
CNOT a f
CNOT a g
CNOT a h
CNOT b e
CNOT b g
H b
CNOT b h
T b
T* h
CNOT b h
CNOT c b
CNOT b h
T* b
T h
CNOT b h
CNOT c b
S a
S* f
H b
S* a
S a
S b
CNOT a b
S* b
CNOT a b
Z b
S b
S 0
CNOT b 0
S* 0
CNOT b 0
S* 0
CNOT d b
CNOT b e
CNOT b g
CNOT d h
CNOT d a
CNOT d c
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d b
CNOT b h
T* b
T h
CNOT b h
CNOT d b
S* b
Z e
CNOT d b
CNOT d b
CNOT 0 f
H d
S d
S f
CNOT d f
S* f
CNOT d f
S f
CNOT 0 f
CNOT d h
CNOT d a
H d
CNOT d h
T d
T* h
CNOT d h
CNOT g d
CNOT d h
T* d
T h
CNOT d h
CNOT g d
S* a
Z h
H d
Z d
CNOT f e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT f e
S e
S e
S 0
CNOT e 0
S* 0
CNOT e 0
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
H f
CNOT f h
T f
T* h
CNOT f h
CNOT c b
CNOT f b
CNOT b h
T* b
T h
CNOT b h
CNOT f b
CNOT e a
CNOT h a
CNOT f b
CNOT h a
CNOT e a
CNOT f b
H f
S* a
S a
S f
CNOT a f
S* f
CNOT a f
S* c
S c
S f
CNOT c f
S* f
CNOT c f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S f
CNOT h f
CNOT g f
CNOT a h
CNOT a g
CNOT f a
CNOT b f
CNOT c g
H c
CNOT g e
CNOT h g
CNOT c e
T c
T* e
T g
CNOT c e
CNOT h g
CNOT c b
CNOT b e
T* b
T e
CNOT b e
CNOT g e
CNOT c b
CNOT e h
CNOT e g
CNOT c b
CNOT c b
H c
CNOT b a
CNOT c a
CNOT e a
CNOT 1 a
T* a
CNOT 1 a
CNOT e a
CNOT c a
CNOT b a
S* a
S a
S c
CNOT a c
S* c
CNOT a c
S c
CNOT e d
CNOT 0 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 0 d
CNOT e d
S* d
CNOT 0 e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT 0 e
S* e
S e
S 0
CNOT e 0
S* 0
CNOT e 0
S g
S* 0
H 0
CNOT 1 c
T* a
T c
CNOT 1 c
Z a
CNOT e b
H e
CNOT e b
CNOT f b
CNOT e f
T e
T* f
T b
CNOT e f
CNOT f b
CNOT e b
CNOT b c
CNOT b a
CNOT 1 a
CNOT e b
CNOT f b
CNOT f b
H f
CNOT g f
CNOT h f
T* a
T* b
T f
T 0
CNOT h f
CNOT e b
CNOT 1 a
CNOT b a
CNOT g f
CNOT c a
CNOT h g
CNOT c a
H e
CNOT h f
CNOT f g
T h
T* f
T* g
T 1
CNOT f g
CNOT h f
S* d
S d
S e
CNOT d e
S* e
CNOT d e
S e
S e
S g
CNOT e g
S* g
CNOT e g
S* g
Z h
CNOT h g
CNOT a b
CNOT a c
CNOT a e
X d
H h
CNOT h a
CNOT 0 d
T f
T* a
T* d
CNOT h a
S b
S c
H f
CNOT f h
CNOT a h
CNOT a h
CNOT f h
CNOT h a
H 1
CNOT f a
CNOT 1 d
CNOT a h
T a
T* h
T d
CNOT a h
CNOT f a
CNOT 1 d
CNOT 0 d
CNOT h a
H a
CNOT 1 0
T a
T* 0
CNOT 1 0
H 0
CNOT e a
CNOT 0 e
CNOT a 0
CNOT a e
T* a
T* e
T 0
CNOT a e
CNOT a 0
CNOT 0 e
CNOT e a
CNOT 0 e
CNOT a e
CNOT a e
H a
CNOT f a
CNOT a h
T a
T* h
CNOT a h
CNOT f a
H f
CNOT h a
CNOT g f
T* f
T a
CNOT g f
CNOT h a
CNOT g f
H h
CNOT h f
CNOT h g
T f
T* g
CNOT h g
CNOT h f
S* b
S b
S h
CNOT b h
S* h
CNOT b h
S* h
CNOT h f
CNOT g h
CNOT g h
CNOT h f
CNOT g f
H g
CNOT f h
T f
T* h
CNOT f h
H f
CNOT f a
CNOT g f
CNOT a g
CNOT a f
T* a
T* f
T g
CNOT a f
CNOT a g
CNOT g f
CNOT f a
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S f
H a
CNOT a 0
CNOT a e
T* a
T* e
T 0
CNOT a e
CNOT a 0
CNOT a e
CNOT a e
CNOT 0 e
H 0
CNOT e a
T a
CNOT e a
CNOT 0 d
CNOT 1 d
H a
CNOT 1 0
T a
T* d
T 0
CNOT 1 0
CNOT 1 d
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
H 1
CNOT g a
CNOT c b
CNOT 1 b
CNOT 1 c
CNOT a f
T a
T* f
T* h
T c
T* b
CNOT a f
CNOT 1 c
CNOT 1 b
CNOT c b
CNOT g a
CNOT g a
CNOT 1 b
CNOT g a
CNOT 1 b
CNOT c b
CNOT c b
H g
CNOT 1 b
T d
T* 1
T b
CNOT 0 d
CNOT 1 b
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S* d
S d
S g
CNOT d g
S* g
CNOT d g
S* f
CNOT h g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT h g
Z h
H 1
T* 0
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S* h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
Z 1
X d
CNOT a e
H e
CNOT e f
T e
T* f
CNOT e f
CNOT b a
CNOT e a
CNOT a f
T* a
T f
CNOT a f
CNOT e a
CNOT b a
CNOT b c
CNOT a b
CNOT e b
CNOT e b
H e
CNOT f a
T* a
CNOT f a
S* c
S c
S e
CNOT c e
S* e
CNOT c e
CNOT g f
CNOT h f
CNOT 1 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 1 f
CNOT h f
CNOT h f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT h f
CNOT g f
S f
CNOT h g
CNOT 1 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 1 g
CNOT h g
S g
CNOT 1 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 1 h
S h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
H c
CNOT c b
CNOT e b
CNOT c g
T c
T* b
T* g
CNOT c g
CNOT e b
H 0
CNOT e b
CNOT g b
T b
CNOT g b
CNOT e b
CNOT c b
S* e
S e
S 0
CNOT e 0
S* 0
CNOT e 0
CNOT e b
CNOT c b
CNOT c b
H c
S* b
CNOT f c
CNOT g c
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
CNOT g c
CNOT f c
CNOT e d
CNOT f d
CNOT g d
CNOT h d
CNOT 1 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 1 d
CNOT h d
CNOT g d
CNOT f d
CNOT e d
S* d
CNOT f e
CNOT g e
CNOT h e
CNOT 1 e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT 1 e
CNOT h e
CNOT g e
CNOT f e
S* e
CNOT g f
CNOT h f
CNOT 1 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 1 f
CNOT h f
CNOT g f
S* f
CNOT h g
CNOT 1 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 1 g
CNOT h g
S* g
CNOT 1 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 1 h
S* h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S* 1
CNOT f c
CNOT g c
CNOT h c
CNOT h c
CNOT g c
CNOT f c
CNOT e d
CNOT f d
CNOT g d
CNOT h d
CNOT 1 d
CNOT 1 d
CNOT h d
CNOT g d
CNOT f d
CNOT e d
CNOT h g
CNOT h g
CNOT e g
CNOT e h
CNOT c g
CNOT b f
CNOT f a
CNOT a g
CNOT a h
CNOT g f
CNOT h f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT f b
CNOT b h
T* b
T h
CNOT b h
CNOT f b
CNOT c b
S a
Z b
CNOT b c
CNOT f c
CNOT f c
H f
S* b
S b
S f
CNOT b f
S* f
CNOT b f
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H d
CNOT d h
T d
T* h
CNOT d h
CNOT g d
CNOT d h
T* d
T h
CNOT d h
CNOT g d
CNOT b c
CNOT g d
CNOT g d
H d
S* b
S b
S d
CNOT b d
S* d
CNOT b d
S d
S d
S f
CNOT d f
S* f
CNOT d f
S* f
CNOT d a
CNOT d h
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d b
CNOT b h
T* b
T h
CNOT b h
CNOT d b
H d
S* b
S b
S d
CNOT b d
S* d
CNOT b d
S d
CNOT g f
CNOT 1 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 1 f
CNOT g f
S* f
CNOT 1 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 1 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S* 1
CNOT g f
CNOT 1 f
CNOT 1 f
CNOT g f
CNOT d g
CNOT d e
CNOT d c
CNOT d a
CNOT d b
CNOT d h
CNOT b g
CNOT b e
H b
CNOT b h
T b
T* h
CNOT b h
CNOT c b
CNOT b h
T* b
T h
CNOT b h
CNOT c b
S* a
CNOT f e
CNOT g e
CNOT 0 e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT 0 e
CNOT g e
CNOT f e
S e
S e
S 0
CNOT e 0
S* 0
CNOT e 0
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S* g
S 0
H b
S* a
CNOT c b
CNOT f b
CNOT g b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT g b
CNOT f b
CNOT c b
S b
CNOT c b
CNOT f b
CNOT g b
CNOT g b
CNOT f b
CNOT c b
CNOT e c
CNOT 0 c
CNOT 0 c
CNOT e c
CNOT g f
CNOT g f
CNOT b g
CNOT b e
CNOT a h
CNOT a g
CNOT f e
CNOT a f
CNOT a c
CNOT e b
CNOT g e
X b
CNOT g a
CNOT f g
CNOT h f
CNOT c b
CNOT h c
CNOT f d
CNOT f b
CNOT e g
X d
CNOT c d
CNOT c a
CNOT a c
CNOT c a
CNOT c f
CNOT e d
CNOT e f
CNOT f e
CNOT e h
CNOT f a
CNOT f c
CNOT f b
CNOT g f
CNOT h a
CNOT h b
CNOT h c
CNOT a e
CNOT a h
CNOT g a
CNOT a c
CNOT a d
H a
CNOT a h
T a
T* h
CNOT a h
CNOT c a
CNOT a h
T* a
T h
CNOT a h
CNOT c a
S* d
S* e
CNOT 0 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 0 f
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S* 0
CNOT c a
CNOT c a
CNOT e b
CNOT 0 b
H a
CNOT c a
CNOT g a
CNOT h a
T a
CNOT h a
CNOT g a
CNOT c a
S a
S b
CNOT a b
S* b
CNOT a b
CNOT 0 b
CNOT e b
H 0
CNOT a g
CNOT d b
CNOT d c
CNOT d e
CNOT g f
CNOT d g
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d b
CNOT b h
T* b
T h
CNOT b h
CNOT d b
S* c
H d
S d
S d
S f
CNOT d f
S* f
CNOT d f
S* f
CNOT a b
CNOT a d
CNOT a e
H a
CNOT a h
T a
T* h
CNOT a h
CNOT g a
CNOT a h
T* a
T h
CNOT a h
CNOT g a
S b
CNOT 1 c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT 1 c
S c
S c
S 1
CNOT c 1
S* 1
CNOT c 1
S d
S 1
H a
S* a
CNOT c b
CNOT 1 b
CNOT 1 b
CNOT c b
CNOT a b
CNOT a d
CNOT a e
CNOT a f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT c b
CNOT f b
CNOT b h
T* b
T h
CNOT b h
CNOT f b
S d
S d
S 1
CNOT d 1
S* 1
CNOT d 1
S* e
S 1
CNOT f b
CNOT f b
H f
S* a
S a
S f
CNOT a f
S* f
CNOT a f
S* b
S b
S 1
CNOT b 1
S* 1
CNOT b 1
S f
S* 1
CNOT h f
CNOT a h
CNOT a g
CNOT f a
CNOT b f
CNOT c g
H c
CNOT g e
CNOT c e
T c
T* e
CNOT c e
CNOT c b
CNOT b e
T* b
T e
CNOT b e
CNOT g e
CNOT c b
CNOT e h
CNOT e g
CNOT c b
CNOT c b
H c
S* a
S a
S c
CNOT a c
S* c
CNOT a c
CNOT 1 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 1 d
S* d
S d
S 1
CNOT d 1
S* 1
CNOT d 1
S g
S* 1
H 1
T 0
CNOT e b
H e
CNOT b a
CNOT 1 a
CNOT e b
CNOT f b
CNOT e f
T e
T* f
T b
T* a
CNOT e f
CNOT f b
CNOT e b
CNOT 1 a
CNOT b a
CNOT b c
CNOT 1 b
CNOT f e
CNOT e 1
CNOT b 1
CNOT b 1
CNOT e 1
CNOT f e
H f
CNOT e b
CNOT 1 b
CNOT 0 d
CNOT g f
CNOT h g
CNOT f g
T* f
T* g
T d
T* b
CNOT f g
CNOT h g
CNOT g f
CNOT 0 d
CNOT 1 b
CNOT e b
CNOT 1 b
CNOT g f
CNOT h f
CNOT h f
CNOT g f
H e
CNOT h g
CNOT f g
T f
T h
T g
CNOT f g
Z e
S e
S g
CNOT e g
S* g
CNOT e g
CNOT h g
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
CNOT h g
CNOT h g
CNOT a b
CNOT a c
CNOT a e
X d
H h
CNOT c b
CNOT 1 b
T a
T b
CNOT 1 b
CNOT c b
Z a
Z b
Z c
S* e
H f
CNOT f a
CNOT 1 c
T* a
T 1
T* c
CNOT 1 c
CNOT f a
CNOT h a
CNOT 0 d
H 1
CNOT 1 d
CNOT a f
T* a
T f
T d
CNOT a f
CNOT 1 d
CNOT 0 d
CNOT h a
H a
CNOT 1 0
T a
T* 0
CNOT 1 0
CNOT e a
H 0
CNOT 0 e
CNOT a e
CNOT a 0
T* a
T 0
T* e
CNOT a 0
CNOT a e
CNOT a 0
CNOT a 0
CNOT 0 e
CNOT e a
H a
CNOT f a
CNOT a h
T a
T* h
CNOT a h
CNOT f a
H f
CNOT h a
CNOT f g
T f
T* g
T a
CNOT f g
CNOT h a
CNOT g f
H h
CNOT h f
CNOT h g
T f
T* g
CNOT h g
CNOT h f
S* b
S b
S h
CNOT b h
S* h
CNOT b h
S* c
S c
S h
CNOT c h
S* h
CNOT c h
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S h
CNOT h g
CNOT h g
CNOT g f
H g
CNOT h f
T* f
CNOT h f
H f
CNOT f a
CNOT g f
CNOT a g
CNOT a f
T* a
T* f
T g
CNOT a f
CNOT a g
CNOT g f
CNOT f a
Z f
S f
S h
CNOT f h
S* h
CNOT f h
S* h
H a
CNOT 0 e
CNOT a e
CNOT a 0
T* a
T 0
T* e
CNOT a 0
CNOT a e
CNOT 0 e
H 0
CNOT e a
T a
CNOT e a
CNOT 0 d
H a
CNOT g a
CNOT 1 d
CNOT 1 0
CNOT a f
T a
T* f
T* d
T 0
CNOT a f
CNOT 1 0
CNOT 1 d
CNOT g a
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
H 1
CNOT c b
CNOT 1 b
CNOT 1 c
T* h
T c
T* b
CNOT 1 c
CNOT 1 b
CNOT g a
CNOT c b
CNOT g a
H g
CNOT f a
CNOT 1 b
T* a
T* 0
T d
T* 1
T b
CNOT 0 d
CNOT 1 b
CNOT f a
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S g
H 0
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
H 1
S* g
S g
S 1
CNOT g 1
S* 1
Z 0
CNOT g 1
X d
CNOT a e
H e
CNOT b a
CNOT e a
T* a
CNOT e a
CNOT b a
CNOT b c
H c
CNOT b a
CNOT e a
CNOT f a
CNOT g c
CNOT e f
T e
T* f
T a
T* c
CNOT e f
CNOT g c
CNOT f a
CNOT e a
CNOT b a
CNOT a b
CNOT f a
CNOT e b
CNOT f a
CNOT e b
H e
CNOT c b
CNOT e b
CNOT b g
T c
T* b
T g
CNOT b g
CNOT e b
CNOT c b
S* d
S d
S e
CNOT d e
S* e
CNOT d e
S* e
CNOT 0 g
CNOT 1 g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT 1 g
CNOT 0 g
S g
CNOT 1 0
S g
S 0
CNOT g 0
S* 0
CNOT g 0
CNOT 1 0
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
CNOT e b
CNOT c b
CNOT c b
H c
T a
S* a
CNOT g c
CNOT h c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT h c
CNOT g c
S* c
CNOT h g
S c
S g
CNOT c g
S* g
CNOT c g
CNOT h g
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
CNOT g c
CNOT h c
CNOT h c
CNOT g c
CNOT g e
CNOT 0 e
CNOT 1 e
CNOT 1 e
CNOT 0 e
CNOT g e
CNOT e g
CNOT e h
CNOT c g
CNOT b f
CNOT f a
CNOT g f
CNOT a g
CNOT a h
CNOT h f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT f b
CNOT b h
T* b
T h
CNOT b h
CNOT f b
CNOT c b
Z a
CNOT 0 g
CNOT 1 g
S a
S g
CNOT a g
S* g
CNOT a g
CNOT 1 g
CNOT 0 g
S b
CNOT 0 h
CNOT 1 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 1 h
CNOT 0 h
S* h
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT b c
CNOT f c
CNOT f c
H f
S* b
S b
S f
CNOT b f
S* f
CNOT b f
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S* f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 1 0
CNOT 1 0
CNOT b c
CNOT a e
CNOT a d
CNOT a b
H a
CNOT a h
T a
T* h
CNOT a h
CNOT g a
CNOT a h
T* a
T h
CNOT a h
CNOT g a
S* c
CNOT h f
S c
S f
CNOT c f
S* f
CNOT c f
CNOT h f
S* d
S* e
S* f
S f
S h
CNOT f h
S* h
CNOT f h
S* h
H a
CNOT g c
CNOT 1 c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT 1 c
CNOT g c
S* c
S g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S 1
CNOT a e
CNOT a d
H d
CNOT d h
T d
T* h
CNOT d h
CNOT b a
CNOT d a
CNOT a h
T* a
T h
CNOT a h
CNOT d a
CNOT b a
S e
CNOT a b
CNOT d b
CNOT d b
H d
S d
S d
S e
CNOT d e
S* e
CNOT d e
S* e
CNOT d g
CNOT f e
CNOT d f
CNOT d c
CNOT d b
CNOT a g
H a
CNOT a h
T a
T* h
CNOT a h
CNOT c a
CNOT a h
T* a
T h
CNOT a h
CNOT c a
H a
S a
CNOT g d
CNOT 1 d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT 1 d
CNOT g d
S* d
CNOT 1 g
S d
S g
CNOT d g
S* g
CNOT d g
CNOT 1 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S* 1
CNOT g d
CNOT 1 d
CNOT 1 d
CNOT g d
CNOT a h
CNOT e d
CNOT a e
CNOT e a
CNOT a c
CNOT g h
CNOT f a
CNOT g f
CNOT f g
CNOT h g
CNOT c b
CNOT h c
X c
CNOT h a
CNOT f c
CNOT a f
CNOT a h
CNOT e h
CNOT e g
CNOT e b
CNOT a e
CNOT c e
CNOT e a
H a
CNOT h b
CNOT a b
T a
T* b
CNOT a b
CNOT h b
CNOT b a
CNOT f a
CNOT h b
CNOT a b
T a
T* b
CNOT a b
CNOT h b
CNOT f a
CNOT b a
X e
CNOT c d
CNOT f c
CNOT c g
CNOT e b
CNOT e d
CNOT e h
CNOT h f
CNOT f e
CNOT h b
CNOT h c
CNOT d g
CNOT g c
CNOT g d
CNOT g f
CNOT b a
CNOT b a
CNOT d c
CNOT f c
CNOT 1 c
H a
S a
S c
CNOT a c
S* c
S d
CNOT 0 g
CNOT 1 g
S d
S g
CNOT d g
S* g
CNOT d g
CNOT 1 g
CNOT 0 g
S f
S g
CNOT 1 0
S g
S 0
CNOT g 0
S* 0
CNOT g 0
CNOT 1 0
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
CNOT a c
CNOT 1 c
CNOT f c
CNOT d c
H c
CNOT c a
CNOT h a
T c
T* a
CNOT h a
CNOT e a
CNOT e c
CNOT h c
T* a
T c
CNOT h c
CNOT e c
CNOT e a
CNOT c a
CNOT a b
CNOT a e
CNOT a h
CNOT e c
CNOT e c
H c
S b
CNOT 0 c
CNOT 1 c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT 1 c
CNOT 0 c
S c
CNOT g d
CNOT 0 d
CNOT 1 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 1 d
CNOT 0 d
CNOT g d
S* d
CNOT 0 g
CNOT 1 g
S d
S g
CNOT d g
S* g
CNOT d g
CNOT 1 g
CNOT 0 g
S* g
CNOT 1 0
S g
S 0
CNOT g 0
S* 0
CNOT g 0
CNOT 1 0
S* h
CNOT g d
CNOT 0 d
CNOT 1 d
CNOT 1 d
CNOT 0 d
CNOT g d
CNOT a e
CNOT a g
H a
CNOT c a
CNOT h c
CNOT a h
CNOT a c
T* a
T* c
T h
CNOT a c
CNOT a h
CNOT h c
CNOT c a
S g
CNOT c a
H h
CNOT c a
CNOT h b
T a
T h
T* b
CNOT h b
H a
CNOT c b
CNOT h b
CNOT h c
T* c
T b
CNOT h c
CNOT h b
CNOT c b
S* a
CNOT 0 b
CNOT 1 b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT 1 b
CNOT 0 b
S* b
CNOT 1 0
S b
S 0
CNOT b 0
S* 0
CNOT b 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 0 b
CNOT 1 b
CNOT 1 b
CNOT 0 b
CNOT a e
CNOT a g
CNOT h b
CNOT h b
H h
S* a
S a
S h
CNOT a h
S* h
CNOT a h
S e
S h
CNOT e h
S* h
CNOT e h
S* g
Z h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S* 1
CNOT c e
CNOT c f
H c
CNOT c h
T c
T* h
CNOT c h
CNOT c b
CNOT b h
T* b
T h
CNOT b h
CNOT c b
S* f
H c
S c
CNOT c e
CNOT c f
CNOT d h
CNOT d c
H d
CNOT g h
CNOT d h
CNOT d g
T d
T* g
T h
CNOT d g
CNOT d h
CNOT g h
S* c
S e
S* f
S h
H f
CNOT c b
CNOT f b
CNOT h b
CNOT h d
CNOT h f
T* d
T* f
T b
CNOT h f
CNOT h d
CNOT h b
CNOT f b
H d
CNOT f b
T f
T* b
CNOT f b
S* a
S a
S d
CNOT a d
S* d
CNOT a d
S d
S d
S 1
CNOT d 1
S* 1
CNOT d 1
S* 1
CNOT f b
CNOT f b
H f
S* a
S a
S f
CNOT a f
S* f
CNOT a f
S f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 1 0
CNOT 1 0
CNOT h f
CNOT g f
CNOT a h
CNOT a g
CNOT f a
CNOT b f
CNOT c g
H c
CNOT g e
CNOT c e
T c
T* e
CNOT c e
CNOT c b
CNOT b e
T* b
T e
CNOT b e
CNOT g e
CNOT c b
S d
CNOT 0 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 0 f
S f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S g
CNOT 0 h
CNOT 1 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 1 h
CNOT 0 h
S h
CNOT 1 0
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT 1 0
Z 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
CNOT e h
CNOT e g
CNOT c b
CNOT c b
H c
T a
S a
S a
S c
CNOT a c
S* c
CNOT a c
S c
CNOT f d
CNOT 0 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 0 d
CNOT f d
S* d
CNOT 0 f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT 0 f
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S g
S* 0
CNOT f d
CNOT 0 d
CNOT 0 d
CNOT f d
CNOT e b
H e
CNOT e b
CNOT f b
CNOT f e
T* e
T b
CNOT f e
CNOT f b
CNOT e b
CNOT b c
CNOT e b
CNOT f b
CNOT f b
H f
CNOT g f
CNOT h f
T* b
T e
T f
CNOT h f
S c
CNOT h g
CNOT h g
CNOT g f
CNOT e b
H e
CNOT h g
CNOT f h
T f
T* h
T* g
CNOT f h
S* c
S c
S e
CNOT c e
S* e
CNOT c e
S* d
S d
S e
CNOT d e
S* e
CNOT d e
Z e
CNOT 0 g
CNOT 1 g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT 1 g
CNOT 0 g
CNOT h g
S* g
CNOT 0 h
CNOT 1 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 1 h
CNOT 0 h
S* h
CNOT 1 0
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
H 0
T h
Z h
H 1
T 1
CNOT g f
CNOT g f
CNOT b a
CNOT b a
CNOT a b
CNOT a c
CNOT a e
X d
H h
CNOT 1 c
CNOT 0 d
CNOT g f
T* f
T 0
T* d
T* c
CNOT g f
CNOT 1 c
S* b
Z c
S* e
H f
CNOT f a
CNOT 1 b
CNOT h f
CNOT b c
CNOT a f
T* a
T* f
T* b
T c
CNOT a f
CNOT b c
CNOT h f
CNOT 1 b
CNOT c b
CNOT 1 b
CNOT 1 b
CNOT c b
CNOT h f
H 1
CNOT h a
CNOT 1 d
T a
T d
CNOT 1 d
CNOT 0 d
CNOT h a
CNOT h f
CNOT f a
H a
CNOT 1 0
T a
T* 0
CNOT 1 0
H 0
CNOT e a
CNOT 0 e
CNOT a 0
CNOT a e
T* a
T* e
T 0
CNOT a e
CNOT a 0
CNOT 0 e
CNOT e a
CNOT 0 e
CNOT a e
CNOT a e
H a
CNOT f a
CNOT h f
CNOT a h
CNOT a f
T a
T f
T* h
CNOT a f
CNOT a h
CNOT h f
CNOT f a
H f
T f
CNOT g f
H h
CNOT h g
CNOT f h
T* f
T h
T* g
CNOT f h
CNOT h g
S* b
S b
S h
CNOT b h
S* h
CNOT b h
S* c
S c
S h
CNOT c h
S* h
CNOT c h
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S h
CNOT h f
CNOT g h
CNOT g h
CNOT h f
CNOT g f
H g
CNOT g a
CNOT h f
T* a
T* f
CNOT h f
CNOT g a
H f
CNOT f a
CNOT a g
T* a
T g
CNOT a g
CNOT f a
S* b
S b
S f
CNOT b f
S* f
H a
CNOT a 0
CNOT a e
T* a
T* e
T 0
CNOT a e
CNOT a 0
CNOT b f
CNOT a e
CNOT a e
CNOT 0 e
H 0
CNOT e a
T a
CNOT e a
CNOT 0 d
CNOT 1 d
H a
CNOT f a
CNOT g a
CNOT 1 0
T* a
T* d
T 0
CNOT 1 0
CNOT 1 d
CNOT g a
CNOT f a
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
H 1
CNOT g a
CNOT 1 b
T d
T a
T* 1
T b
CNOT 1 b
CNOT g a
H g
CNOT c b
CNOT 1 b
CNOT 1 c
T c
T* b
CNOT 1 c
CNOT 1 b
CNOT c b
S* b
S b
S g
CNOT b g
S* g
CNOT b g
S* c
S c
S g
CNOT c g
S* g
CNOT c g
Z f
S f
S h
CNOT f h
S* h
CNOT f h
S g
S h
CNOT g h
S* h
CNOT g h
S* h
CNOT 0 d
H 1
T* 0
S* d
CNOT g f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT g f
Z f
CNOT 1 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 1 g
S* g
Z 1
H 0
S* g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S* h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
X d
CNOT a e
H e
CNOT e f
T e
T* f
CNOT e f
CNOT b a
CNOT e a
CNOT a f
T* a
T f
CNOT a f
CNOT e a
CNOT b a
CNOT b c
CNOT a b
CNOT e b
CNOT e b
H e
T h
S* c
S c
S e
CNOT c e
S* e
CNOT c e
S e
S e
S 1
CNOT e 1
S* 1
CNOT e 1
S* 1
H c
CNOT c g
T c
T* g
CNOT c g
CNOT c b
CNOT e b
CNOT b g
T* b
T g
CNOT b g
CNOT e b
CNOT c b
CNOT e b
CNOT c b
CNOT c b
H c
T* a
S* b
CNOT f c
CNOT g c
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
CNOT g c
CNOT f c
CNOT f d
CNOT g d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT g d
CNOT f d
S* d
CNOT g f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S* g
CNOT f c
CNOT g c
CNOT h c
CNOT h c
CNOT g c
CNOT f c
CNOT f d
CNOT g d
CNOT g d
CNOT f d
CNOT h g
CNOT h g
CNOT e g
CNOT e h
CNOT c g
CNOT b f
CNOT f a
CNOT a g
CNOT a h
CNOT g f
CNOT h f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT f b
CNOT b h
T* b
T h
CNOT b h
CNOT f b
CNOT c b
S b
CNOT b c
CNOT f c
CNOT f c
H f
CNOT c a
T a
CNOT c a
S* b
S b
S f
CNOT b f
S* f
CNOT b f
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S e
CNOT 0 f
CNOT 1 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 1 f
CNOT 0 f
Z f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
H d
CNOT d h
T d
T* h
CNOT d h
CNOT g d
CNOT d h
T* d
T h
CNOT d h
CNOT g d
CNOT b c
CNOT g d
CNOT g d
H d
S* a
S a
S d
CNOT a d
S* d
CNOT a d
S* c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
CNOT f e
CNOT g e
CNOT 1 e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT 1 e
CNOT g e
CNOT f e
S* e
CNOT 0 f
CNOT 1 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 1 f
CNOT 0 f
S* f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S 1
CNOT f e
CNOT 0 e
CNOT 1 e
CNOT 1 e
CNOT 0 e
CNOT f e
CNOT d c
CNOT d h
CNOT c f
CNOT c e
H c
CNOT c h
T c
T* h
CNOT c h
CNOT c b
CNOT b h
T* b
T h
CNOT b h
CNOT c b
S e
S* h
H c
S c
CNOT g d
CNOT 1 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 1 d
CNOT g d
S* d
CNOT 1 g
S d
S g
CNOT d g
S* g
CNOT d g
CNOT 1 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S* 1
H h
CNOT h c
T h
T* c
CNOT h c
CNOT h b
CNOT b c
T* b
T c
CNOT b c
CNOT h b
CNOT g d
CNOT 1 d
CNOT 1 d
CNOT g d
CNOT c f
CNOT c e
CNOT h b
CNOT h b
H h
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* e
S h
CNOT 1 0
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 1 0
CNOT 1 0
CNOT a g
CNOT a e
H a
CNOT c a
CNOT a h
T* a
T h
CNOT a h
CNOT c a
H c
CNOT a h
T a
T c
T* h
CNOT a h
CNOT 1 f
H a
CNOT c a
CNOT e a
CNOT h c
CNOT a h
T* a
T* c
T h
CNOT a h
CNOT h c
CNOT e a
CNOT c a
S a
S f
CNOT a f
S* f
CNOT a f
CNOT 1 f
CNOT a g
CNOT a e
CNOT e c
CNOT e c
H c
Z c
CNOT 0 d
CNOT 1 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 1 d
CNOT 0 d
S* d
CNOT 1 0
S d
S 0
CNOT d 0
S* 0
CNOT d 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 0 d
CNOT 1 d
CNOT 1 d
CNOT 0 d
CNOT a h
CNOT a e
CNOT a b
H a
CNOT a e
T a
T* e
CNOT a e
CNOT b a
CNOT a e
T* a
T e
CNOT a e
CNOT b a
CNOT b a
CNOT b a
CNOT h c
H a
S a
S c
CNOT a c
S* c
CNOT a c
CNOT h c
CNOT g f
CNOT h f
CNOT h f
CNOT g f
CNOT h g
CNOT h g
CNOT g f
CNOT g d
CNOT g c
CNOT d g
CNOT f e
CNOT f c
CNOT h f
CNOT h b
CNOT f h
CNOT c f
CNOT f g
CNOT e h
CNOT e d
X c
CNOT c b
X a
CNOT e b
CNOT c g
CNOT e c
CNOT d f
CNOT f d
CNOT e d
CNOT h a
CNOT h b
CNOT g f
CNOT h g
CNOT g h
CNOT g a
H a
CNOT a f
T a
T* f
CNOT a f
CNOT e a
CNOT a f
T* a
T f
CNOT a f
CNOT e a
S c
S c
S 0
CNOT c 0
S* 0
CNOT c 0
S h
S 0
CNOT d b
CNOT g d
CNOT e a
CNOT e a
H a
Z a
CNOT 0 c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT 0 c
S* c
S c
S 0
CNOT c 0
S* 0
CNOT c 0
S* 0
CNOT 0 c
CNOT 0 c
CNOT a e
CNOT g f
CNOT a g
CNOT d a
CNOT h f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT f d
CNOT d h
T* d
T h
CNOT d h
CNOT f d
S* e
H f
S* a
S a
S f
CNOT a f
S* f
CNOT a f
S f
CNOT d c
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d b
CNOT g b
CNOT b h
T* b
T h
CNOT b h
CNOT g b
CNOT d b
CNOT b g
CNOT h g
CNOT d g
CNOT d g
CNOT h g
CNOT c b
CNOT g b
CNOT g b
CNOT c b
H d
S* c
S c
S d
CNOT c d
S* d
CNOT c d
S d
S d
S 1
CNOT d 1
S* 1
CNOT d 1
S* 1
CNOT b g
CNOT d f
CNOT a h
CNOT a g
CNOT f a
CNOT c b
CNOT b f
CNOT c g
H c
CNOT g e
CNOT c e
T c
T* e
CNOT c e
CNOT c b
CNOT b e
T* b
T e
CNOT b e
CNOT g e
CNOT c b
CNOT e h
CNOT e g
CNOT c b
CNOT c b
CNOT e d
CNOT 1 d
H c
T h
S c
S d
CNOT c d
S* d
S g
CNOT c d
CNOT 1 d
CNOT e d
H 1
CNOT e b
H e
CNOT e b
CNOT f b
CNOT 1 c
CNOT e f
T e
T* f
T b
T c
CNOT e f
CNOT 1 c
CNOT f b
CNOT e b
CNOT b c
CNOT e b
CNOT f b
CNOT f b
H f
T* b
S c
CNOT e b
CNOT c a
CNOT 1 a
CNOT c b
CNOT h g
CNOT c b
CNOT 1 a
H e
CNOT 1 a
T f
T* g
T 1
T* a
CNOT 1 a
CNOT c a
S* c
S c
S e
CNOT c e
S* e
CNOT c e
S* d
S d
S e
CNOT d e
S* e
CNOT d e
Z e
CNOT 0 g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT 0 g
CNOT h g
H 0
CNOT g f
CNOT h g
CNOT f h
CNOT f g
T* a
T* f
T* g
T h
CNOT f g
CNOT f h
CNOT h g
Z a
CNOT h g
CNOT h g
CNOT g f
CNOT a b
CNOT a c
CNOT a e
X d
H h
T 0
S c
S* e
H f
CNOT f a
CNOT 0 d
CNOT h f
CNOT a h
CNOT a f
T* a
T* f
T h
T* d
CNOT a f
CNOT a h
CNOT h f
CNOT f a
S b
H a
CNOT 1 b
T* b
CNOT 1 b
H 1
CNOT 1 d
CNOT 1 0
T a
T d
T* 0
CNOT 1 0
CNOT 1 d
CNOT 0 d
CNOT e a
H 0
CNOT 0 e
CNOT a e
CNOT a 0
T* a
T 0
T* e
CNOT a 0
CNOT a e
CNOT a 0
CNOT a 0
CNOT 0 e
CNOT e a
H a
CNOT f a
CNOT a h
T a
T* h
CNOT a h
CNOT f a
H f
CNOT h a
CNOT g f
T* f
T a
CNOT h a
H h
CNOT h f
CNOT h g
T f
T* g
CNOT h g
CNOT h f
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT h g
CNOT h g
CNOT g f
H g
CNOT g a
CNOT f h
T f
T* a
T* h
CNOT f h
CNOT g a
H f
CNOT f a
CNOT a g
T* a
T g
CNOT a g
CNOT f a
S* c
S c
S f
CNOT c f
S* f
CNOT c f
S* f
S f
S h
CNOT f h
S* h
CNOT f h
S* h
H a
CNOT 0 a
CNOT a e
T a
T* e
CNOT a e
CNOT 0 a
H 0
CNOT 1 0
CNOT a e
T* a
T e
T 0
CNOT a e
CNOT 1 0
CNOT 0 d
H a
CNOT g a
CNOT d 1
T d
T a
T* 1
CNOT d 1
CNOT g a
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
CNOT f a
CNOT g a
H 1
T* a
CNOT g a
CNOT f a
CNOT c b
CNOT 1 b
CNOT 1 b
CNOT c b
CNOT 0 d
H g
CNOT 1 c
T* h
T* 0
T c
CNOT 1 c
S* b
S b
S g
CNOT b g
S* g
CNOT b g
S* d
S d
S g
CNOT d g
S* g
CNOT d g
Z f
S f
S h
CNOT f h
S* h
CNOT f h
Z h
H 0
CNOT 1 b
CNOT b c
T* 1
T b
T* c
CNOT b c
CNOT 1 b
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S* g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S 0
H 1
S* f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* 1
X d
CNOT a e
H e
CNOT b a
CNOT e a
CNOT e f
T e
T* a
T* f
CNOT e f
CNOT e a
CNOT b a
CNOT b c
H c
CNOT e b
CNOT f b
CNOT g c
CNOT a b
T a
T b
T* c
CNOT a b
CNOT g c
CNOT f b
CNOT e b
CNOT a b
CNOT e b
CNOT e b
H e
CNOT f a
CNOT c b
CNOT e b
CNOT b g
T c
T* b
T a
T g
CNOT b g
CNOT e b
CNOT c b
CNOT f a
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* d
S d
S e
CNOT d e
S* e
CNOT d e
CNOT g f
CNOT h f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT h f
CNOT g f
S f
CNOT h g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT h g
S g
S g
S h
CNOT g h
S* h
CNOT g h
S h
CNOT e b
CNOT c b
CNOT c b
H c
S* b
CNOT f c
CNOT g c
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
CNOT g c
CNOT f c
CNOT f e
CNOT g e
CNOT h e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT h e
CNOT g e
CNOT f e
S* e
CNOT g f
CNOT h f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT h f
CNOT g f
S* f
CNOT h g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT h g
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
CNOT f c
CNOT g c
CNOT h c
CNOT h c
CNOT g c
CNOT f c
CNOT f e
CNOT g e
CNOT h e
CNOT h e
CNOT g e
CNOT f e
CNOT h g
CNOT h g
CNOT e g
CNOT e h
CNOT c g
CNOT b f
CNOT f a
CNOT a g
CNOT a h
CNOT g f
CNOT h f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT f b
CNOT b h
T* b
T h
CNOT b h
CNOT f b
CNOT c b
S b
CNOT b c
CNOT f c
CNOT f c
H f
S* b
S b
S f
CNOT b f
S* f
CNOT b f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
Z f
CNOT b c
CNOT d f
H d
CNOT d h
T d
T* h
CNOT d h
CNOT g d
CNOT d h
T* d
T h
CNOT d h
CNOT g d
S* f
H d
S d
S 1
CNOT d 1
S* 1
CNOT d 1
S* 1
CNOT d f
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d b
CNOT b h
T* b
T h
CNOT b h
CNOT d b
S* f
H d
S d
CNOT 0 h
S d
S h
CNOT d h
S* h
CNOT d h
CNOT 0 h
S h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S 0
CNOT d f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT d c
CNOT f c
CNOT c h
T* c
T h
CNOT c h
CNOT f c
CNOT d a
CNOT d b
CNOT f c
CNOT f c
H f
S* a
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* 1
CNOT a g
CNOT a f
CNOT a e
H a
CNOT a f
T a
T* f
CNOT a f
CNOT e a
CNOT a f
T* a
T f
CNOT a f
CNOT e a
S* c
S c
S e
CNOT c e
S* e
CNOT c e
S* e
H a
CNOT g d
CNOT 0 d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT 0 d
CNOT g d
S* d
CNOT 0 h
S d
S h
CNOT d h
S* h
CNOT d h
CNOT 0 h
S* g
S g
S h
CNOT g h
S* h
CNOT g h
Z h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S* 0
CNOT h d
CNOT 0 d
CNOT 0 d
CNOT h d
CNOT h f
CNOT h a
CNOT g h
X g
CNOT g d
CNOT h g
CNOT g b
CNOT f d
CNOT e d
CNOT d f
CNOT c a
CNOT e c
CNOT c e
CNOT c g
CNOT c d
CNOT e c
CNOT c b
CNOT c e
CNOT g f
CNOT c g
CNOT c h
CNOT d e
CNOT e d
CNOT f h
CNOT e f
CNOT f c
CNOT f g
CNOT h g
CNOT g b
CNOT g c
CNOT g e
CNOT g h
CNOT a b
CNOT a e
CNOT d h
CNOT d c
CNOT d b
CNOT d e
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d c
CNOT c h
T* c
T h
CNOT c h
CNOT d c
S* a
S b
Z g
S* h
H d
S d
S d
S g
CNOT d g
S* g
CNOT d g
S* g
CNOT d b
CNOT c f
CNOT d c
H d
CNOT d b
CNOT h b
CNOT h d
T* d
T b
CNOT h d
CNOT h b
CNOT d b
S* b
S* c
S f
CNOT d b
H h
CNOT h c
CNOT h e
T* b
T d
T h
T* c
T* e
CNOT h e
CNOT h c
CNOT d b
H d
CNOT e c
CNOT h c
T c
CNOT h c
CNOT e c
S* a
S a
S d
CNOT a d
S* d
CNOT a d
S* d
CNOT f e
CNOT g e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT g e
CNOT f e
S* e
CNOT g f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S* g
H h
S* a
S a
S h
CNOT a h
S* h
CNOT a h
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* f
CNOT 1 h
S f
S h
CNOT f h
S* h
CNOT f h
CNOT 1 h
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S h
CNOT 1 0
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT 1 0
S* 0
S 1
H 0
CNOT c e
H c
CNOT c h
T c
T* h
CNOT c h
CNOT g c
CNOT c h
T* c
T h
CNOT c h
CNOT g c
H c
S* a
S a
S c
CNOT a c
S* c
CNOT a c
S* c
CNOT h f
CNOT 1 f
S c
S f
CNOT c f
S* f
CNOT c f
CNOT 1 f
CNOT h f
S* f
CNOT 1 h
S f
S h
CNOT f h
S* h
CNOT f h
CNOT 1 h
S* h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S* 1
CNOT h f
CNOT 1 f
CNOT 1 f
CNOT h f
CNOT e g
CNOT c e
CNOT c f
CNOT h f
H f
CNOT c b
CNOT f b
CNOT g e
CNOT h e
CNOT f h
T f
T* b
T* h
T* e
CNOT f h
CNOT h e
CNOT g e
CNOT f b
H c
CNOT b a
CNOT c a
CNOT g a
CNOT c b
CNOT f c
CNOT h c
CNOT 0 d
CNOT b c
T* b
T a
T c
T d
CNOT b c
CNOT 0 d
CNOT h c
CNOT f c
CNOT c b
CNOT g a
CNOT c a
CNOT b a
H f
CNOT f a
CNOT g f
CNOT c f
CNOT a f
T c
T a
T* f
CNOT a f
CNOT c f
CNOT g f
CNOT f a
Z a
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S* f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* 1
CNOT a h
CNOT a g
CNOT f a
CNOT b f
CNOT e h
CNOT c b
CNOT c b
H c
S* a
S a
S c
CNOT a c
S* c
CNOT a c
CNOT f d
S c
S d
CNOT c d
S* d
CNOT c d
S g
S h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S 1
CNOT f d
CNOT e b
H e
CNOT e b
CNOT f b
CNOT e f
T e
T* f
T b
CNOT e f
CNOT f b
CNOT e b
CNOT b c
CNOT e b
CNOT f e
CNOT f e
H f
CNOT h g
CNOT f g
T* b
T f
T g
CNOT f g
CNOT h g
CNOT g f
CNOT g f
CNOT e b
H e
CNOT g f
CNOT h g
CNOT f g
T* f
T* g
CNOT f g
CNOT h g
CNOT g f
Z e
CNOT 1 h
S e
S h
CNOT e h
S* h
CNOT e h
CNOT 1 h
S* h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S* 1
H 1
CNOT b a
CNOT 1 a
T h
T 1
T* a
CNOT 1 a
CNOT b a
CNOT a b
CNOT a c
CNOT a e
X d
H h
CNOT c b
CNOT 1 b
CNOT 1 c
T* c
T b
CNOT 1 c
CNOT 1 b
CNOT c b
S b
Z c
Z e
H 1
CNOT 0 1
T 0
T* 1
CNOT 0 1
H f
CNOT f a
CNOT h f
CNOT a h
CNOT a f
T* a
T* f
T h
CNOT a f
CNOT a h
CNOT h f
CNOT f a
CNOT f h
CNOT a h
CNOT a h
CNOT f h
H a
CNOT 0 d
CNOT 1 d
CNOT a e
T a
T* e
T d
CNOT a e
CNOT 1 d
CNOT 0 d
CNOT e a
H 0
CNOT 0 a
CNOT a e
T a
T* e
CNOT a e
CNOT 0 a
CNOT 0 e
CNOT a 0
CNOT a 0
CNOT 0 e
CNOT e a
H a
CNOT f a
CNOT h f
CNOT a h
CNOT a f
T a
T f
T* h
CNOT a f
CNOT a h
CNOT h f
CNOT f a
H f
CNOT g f
T* f
CNOT g f
CNOT g f
H h
CNOT h f
CNOT h g
T f
T* g
CNOT h g
CNOT h f
S e
S e
S h
CNOT e h
S* h
CNOT e h
S h
CNOT h f
CNOT h f
CNOT g f
H g
CNOT f h
T f
T* h
CNOT f h
H f
CNOT f a
CNOT g f
CNOT a g
CNOT a f
T* a
T* f
T g
T h
CNOT a f
CNOT a g
CNOT g f
CNOT f a
S* b
S b
S f
CNOT b f
S* f
CNOT b f
S* c
S c
S f
CNOT c f
S* f
CNOT c f
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S f
S f
S h
CNOT f h
S* h
CNOT f h
S* h
H a
CNOT 0 e
CNOT a e
CNOT a 0
T* a
T 0
T* e
CNOT a 0
CNOT a e
CNOT 0 e
H 0
CNOT e a
T a
CNOT 0 d
CNOT e a
CNOT 1 d
H a
CNOT 1 0
T* d
T 0
CNOT 1 0
CNOT 1 d
Z a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
S e
S h
CNOT e h
S* h
CNOT e h
Z h
H 1
CNOT f a
CNOT g a
CNOT c b
CNOT 1 b
T d
T* a
T* 0
T* b
CNOT 1 b
CNOT c b
CNOT g a
CNOT f a
CNOT h e
CNOT h e
CNOT g a
CNOT g a
CNOT 0 d
H 0
CNOT g a
CNOT 1 b
CNOT 1 c
T a
T* 1
T b
T c
CNOT 1 c
CNOT 1 b
CNOT g a
S* d
S d
S 0
CNOT d 0
S* 0
CNOT d 0
S* f
S f
S 0
CNOT f 0
S* 0
CNOT f 0
S* h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
H g
CNOT f a
T a
CNOT f a
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S g
H 1
T* a
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
X d
CNOT a e
H e
CNOT b a
CNOT e a
T e
T* a
CNOT e a
CNOT b a
CNOT b c
H c
CNOT b a
CNOT e a
CNOT f a
CNOT f e
T c
T* e
T a
CNOT f e
CNOT f a
CNOT e a
CNOT b a
CNOT a b
CNOT e b
CNOT e b
H e
CNOT c b
CNOT e b
CNOT g c
CNOT b g
T* b
T* c
T g
CNOT b g
CNOT g c
CNOT e b
CNOT c b
S e
CNOT 1 h
S e
S h
CNOT e h
S* h
CNOT e h
CNOT 1 h
S* h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S* 1
CNOT 1 h
CNOT 1 h
CNOT e b
CNOT c b
CNOT c b
H c
S c
S h
CNOT c h
S* h
CNOT c h
S* h
CNOT e g
CNOT e h
CNOT c g
CNOT b f
CNOT f a
CNOT a g
CNOT a h
CNOT h f
H f
CNOT f h
T f
T* h
CNOT f h
CNOT f b
CNOT b h
T* b
T h
CNOT b h
CNOT f b
CNOT c b
S a
S g
S* h
CNOT b c
CNOT f c
CNOT f c
H f
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 1 0
CNOT 1 0
CNOT b c
CNOT c f
CNOT c e
H c
CNOT h g
CNOT c g
CNOT c h
T c
T* h
T g
CNOT c h
CNOT c g
CNOT h g
S e
CNOT g c
H h
T* c
T h
CNOT g c
H c
CNOT h c
CNOT e h
CNOT c e
T* c
T h
T* e
CNOT c e
CNOT e h
CNOT h c
Z c
CNOT 0 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 0 d
S* d
S d
S 0
CNOT d 0
S* 0
CNOT d 0
S* 0
CNOT 0 d
CNOT 0 d
CNOT c f
CNOT c e
CNOT h c
CNOT h c
H h
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* e
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d b
CNOT b h
T* b
T h
CNOT b h
CNOT d b
CNOT d b
CNOT d b
CNOT 0 e
H d
S d
S e
CNOT d e
S* e
CNOT d e
CNOT 0 e
CNOT d f
CNOT d c
CNOT d b
H d
CNOT d h
T d
T* h
CNOT d h
CNOT d c
CNOT c h
T* c
T h
CNOT c h
CNOT d c
Z b
H d
S* a
S a
S d
CNOT a d
S* d
CNOT a d
S* b
CNOT h d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT h d
CNOT 0 h
CNOT 1 h
S d
S h
CNOT d h
S* h
CNOT d h
CNOT 1 h
CNOT 0 h
S* h
CNOT 1 0
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT h d
CNOT h d
CNOT 0 h
CNOT 1 h
CNOT 1 h
CNOT 0 h
CNOT d e
CNOT d b
CNOT d c
CNOT d h
CNOT a e
CNOT a b
CNOT g h
CNOT g e
CNOT g c
CNOT g b
CNOT f h
CNOT h g
CNOT f c
CNOT c g
CNOT g f
X g
CNOT e h
CNOT e f
CNOT e d
CNOT d e
CNOT c h
CNOT c e
X c
CNOT c b
CNOT e c
CNOT b a
CNOT b d
CNOT b g
CNOT b h
CNOT a c
CNOT g b
CNOT a g
CNOT c a
CNOT a h
CNOT h g
CNOT g f
H f
CNOT f b
CNOT h b
T f
T* b
CNOT h b
CNOT f b
CNOT d b
CNOT f b
CNOT h b
CNOT f d
T* d
T b
CNOT f d
CNOT h b
CNOT f b
CNOT d b
S* e
CNOT 0 h
CNOT 1 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 1 h
CNOT 0 h
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
CNOT h b
CNOT h c
CNOT f b
CNOT f b
H f
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 0 g
CNOT 1 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 1 g
CNOT 0 g
S* g
CNOT 1 0
S g
S 0
CNOT g 0
S* 0
CNOT g 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT 0 g
CNOT 1 g
CNOT 1 g
CNOT 0 g
CNOT f b
CNOT f d
H d
CNOT d g
T d
T* g
CNOT d g
CNOT d c
CNOT c g
T* c
T g
CNOT c g
CNOT d c
S* b
CNOT f h
CNOT d c
CNOT d c
H d
S* a
S a
S d
CNOT a d
S* d
CNOT a d
S d
CNOT h f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT h f
S e
CNOT h g
CNOT 0 g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT 0 g
CNOT h g
S* f
S f
S h
CNOT f h
S* h
CNOT f h
S g
CNOT 0 h
S g
S h
CNOT g h
S* h
CNOT g h
CNOT 0 h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S 0
CNOT h f
CNOT h f
CNOT b g
CNOT b h
H b
CNOT b d
T b
T* d
CNOT b d
CNOT c b
CNOT b d
T* b
T d
CNOT b d
CNOT c b
H b
S* a
S a
S b
CNOT a b
S* b
CNOT a b
Z b
CNOT g e
CNOT h e
CNOT 0 e
CNOT 0 e
CNOT h e
CNOT g e
CNOT b g
CNOT b h
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S a
CNOT 0 e
S b
S e
CNOT b e
S* e
CNOT b e
CNOT 0 e
S c
S d
S* e
S e
S 0
CNOT e 0
S* 0
CNOT e 0
S* f
S* 0
H f
CNOT f b
T* b
T g
H g
CNOT g b
CNOT g f
T* f
T b
CNOT g f
CNOT g b
CNOT f b
S* b
S b
S g
CNOT b g
S* g
CNOT b g
S g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S* 1
H 1
T f
H b
CNOT e c
T* c
CNOT e c
H f
S* a
S a
S f
CNOT a f
S* f
CNOT a f
S* c
S c
S f
CNOT c f
S* f
CNOT c f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
Z f
CNOT h g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT h g
S g
S* h
H h
CNOT f d
CNOT 1 d
CNOT h g
T h
T* g
T* d
CNOT h g
CNOT 1 d
CNOT f d
CNOT h c
CNOT c g
T* c
T g
CNOT c g
CNOT h c
H h
CNOT e d
CNOT f d
CNOT 1 d
CNOT 1 e
T 1
T* e
T d
CNOT 1 e
CNOT 1 d
CNOT f d
CNOT e d
S* e
S e
S h
CNOT e h
S* h
CNOT e h
Z h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S* 0
H 0
T 0
CNOT e d
CNOT f d
CNOT f d
CNOT e d
CNOT d h
CNOT d g
CNOT d f
CNOT a d
CNOT 0 g
H 1
CNOT 1 0
CNOT g 1
T* g
T 1
T* 0
CNOT g 1
CNOT 1 0
S* h
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
CNOT d a
CNOT 0 g
CNOT d a
H 0
CNOT c b
T b
CNOT c b
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
S c
S f
CNOT c f
S* f
CNOT c f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
H 0
CNOT h a
CNOT 0 g
CNOT 1 g
CNOT 1 0
T a
T 0
T* g
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
S a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
H e
CNOT c b
CNOT e b
T* b
CNOT e b
CNOT c b
CNOT e b
H 1
CNOT 1 f
CNOT 0 g
T b
T g
T f
CNOT 0 g
CNOT 1 f
CNOT e b
CNOT 1 e
CNOT 1 e
CNOT f e
CNOT f e
H b
CNOT 1 e
CNOT e f
T* 1
T e
T* f
CNOT e f
CNOT 1 e
S* a
S a
S b
CNOT a b
S* b
CNOT a b
CNOT g c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT g c
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S* g
H 1
T* 0
S* b
S b
S 1
CNOT b 1
S* 1
CNOT b 1
Z 1
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT h g
T h
T* g
CNOT h g
CNOT h c
CNOT c g
T* c
T g
CNOT c g
CNOT h c
S* g
H h
S* f
S f
S h
CNOT f h
S* h
CNOT f h
S h
H f
CNOT f b
CNOT g b
CNOT f g
T f
T* g
T b
CNOT f g
CNOT g b
H g
CNOT e c
CNOT g h
T c
T* b
T g
T* h
CNOT g h
CNOT e c
CNOT f b
H f
CNOT g f
CNOT f h
T* f
T h
CNOT f h
CNOT g f
S* a
CNOT f b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT f b
S* b
S b
S f
CNOT b f
S* f
CNOT b f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* 1
H g
S* b
S b
S g
CNOT b g
S* g
CNOT b g
S* e
S e
S g
CNOT e g
S* g
CNOT e g
S* g
H 0
S* g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
Z 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S 1
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g b
CNOT c d
CNOT b d
CNOT b h
CNOT b g
H b
CNOT d b
CNOT b c
T* b
T c
CNOT b c
CNOT d b
S* a
S* c
S c
S h
CNOT c h
S* h
CNOT c h
S* d
S* h
H d
CNOT b c
T b
T* c
T d
CNOT b c
H b
CNOT d b
CNOT g b
CNOT c d
CNOT b c
T* d
T e
T* b
T c
CNOT b c
CNOT c d
CNOT g b
CNOT d b
Z b
Z e
CNOT b h
CNOT b g
CNOT d c
CNOT d c
H d
S d
S d
S 0
CNOT d 0
S* 0
CNOT d 0
S g
S 0
CNOT g 0
S* 0
CNOT g 0
Z 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
CNOT f h
CNOT f d
CNOT f b
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f b
CNOT b d
T* b
T d
CNOT b d
CNOT f b
S* b
H f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
S f
CNOT 1 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 1 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S* 1
CNOT 1 g
CNOT 1 g
CNOT g f
CNOT h g
CNOT c b
CNOT h c
CNOT a g
CNOT g b
CNOT a h
CNOT g a
CNOT c g
X c
CNOT c h
CNOT c e
CNOT c f
CNOT b c
CNOT c b
CNOT c a
CNOT a c
CNOT a d
CNOT a g
CNOT a h
CNOT f g
CNOT g a
CNOT g d
CNOT g f
CNOT f h
CNOT h a
CNOT h f
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
Z e
S e
S g
CNOT e g
S* g
CNOT e g
S* g
CNOT e h
CNOT f c
CNOT f c
CNOT h g
H f
S f
CNOT 1 g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT 1 g
CNOT f c
CNOT f d
CNOT f h
CNOT e c
CNOT e a
CNOT e b
CNOT e f
H e
CNOT e d
T e
T* d
CNOT e d
CNOT e c
CNOT c d
T* c
T d
CNOT c d
CNOT e c
S a
H e
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
CNOT h f
CNOT 0 f
CNOT 1 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 1 f
CNOT 0 f
CNOT h f
S* f
CNOT 0 h
CNOT 1 h
S f
S h
CNOT f h
S* h
CNOT f h
CNOT 1 h
CNOT 0 h
S* h
CNOT 1 0
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT h f
CNOT 0 f
CNOT 1 f
CNOT 1 f
CNOT 0 f
CNOT h f
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S a
S c
Z d
S* f
S* h
H f
T f
T g
H h
CNOT h c
T h
T* c
CNOT h c
H g
CNOT f b
CNOT g f
CNOT g h
CNOT b g
T* b
T* f
T g
T* h
CNOT b g
CNOT g h
CNOT g f
CNOT f b
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S* e
S e
S g
CNOT e g
S* g
CNOT e g
Z g
H b
CNOT g c
CNOT h c
T c
CNOT h c
CNOT g c
H f
S* a
S a
S f
CNOT a f
S* f
CNOT a f
S* e
S e
S f
CNOT e f
S* f
CNOT e f
Z f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* 1
H h
CNOT e c
T c
CNOT e c
S* a
S a
S h
CNOT a h
S* h
CNOT a h
S* f
S f
S h
CNOT f h
S* h
CNOT f h
S h
CNOT 1 0
S h
S 0
CNOT h 0
S* 0
CNOT h 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
H 0
H 1
CNOT e d
CNOT f d
CNOT 1 d
CNOT 1 e
T 0
T e
T* d
CNOT 1 e
CNOT 1 d
CNOT f d
CNOT e d
CNOT f d
CNOT 1 d
T 1
T* d
CNOT 1 d
CNOT f d
CNOT g d
CNOT 0 d
CNOT 1 e
CNOT g f
CNOT 0 f
CNOT e f
CNOT e f
CNOT 0 f
CNOT g f
CNOT 1 e
CNOT 0 d
CNOT g d
CNOT f d
CNOT f d
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
CNOT 0 g
H 1
CNOT 1 g
T g
Z d
S* h
CNOT 1 g
CNOT e c
H e
CNOT e a
CNOT c b
CNOT 1 0
T b
T* a
T* g
T* 0
CNOT 1 0
CNOT 0 g
CNOT c b
CNOT e a
H 0
CNOT d a
CNOT e a
T a
CNOT e a
CNOT d a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
CNOT g d
CNOT h d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT h d
CNOT g d
S d
S d
S h
CNOT d h
S* h
CNOT d h
S* g
S h
H a
CNOT h a
CNOT 0 h
CNOT a 0
CNOT a h
T a
T h
T* 0
CNOT a h
CNOT a 0
CNOT 0 h
CNOT h a
H 0
CNOT 0 g
CNOT 1 0
CNOT g 1
T* a
T g
T 0
T* 1
CNOT g 1
CNOT 1 0
CNOT h a
CNOT 1 g
CNOT 1 g
H 1
CNOT 1 f
T* 1
T f
CNOT 1 f
CNOT 0 g
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
T* 0
CNOT a d
CNOT e a
S a
CNOT d c
CNOT h c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT h c
CNOT d c
S* c
CNOT h d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT e a
CNOT d c
CNOT h c
CNOT h c
CNOT d c
CNOT c b
H e
CNOT e b
CNOT b c
T* b
T c
CNOT b c
CNOT e b
CNOT c b
CNOT e b
CNOT f e
CNOT f e
CNOT e b
CNOT e c
H b
CNOT 1 f
CNOT e f
CNOT e 1
T e
T 1
T* f
CNOT e 1
CNOT e f
CNOT 1 f
S* a
S a
S b
CNOT a b
S* b
CNOT a b
S b
CNOT f c
S b
S c
CNOT b c
S* c
CNOT b c
Z e
CNOT f c
CNOT e c
H 0
S* b
S b
S 0
CNOT b 0
S* 0
CNOT b 0
S* c
S c
S 0
CNOT c 0
S* 0
CNOT c 0
Z 0
H 1
S* b
S b
S 1
CNOT b 1
S* 1
CNOT b 1
S* c
S c
S 1
CNOT c 1
S* 1
CNOT c 1
S 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT h c
CNOT g h
CNOT c g
T* c
T* h
T g
CNOT c g
CNOT g h
CNOT h c
S* f
S* g
H f
CNOT f b
CNOT e c
CNOT g f
T* c
T* b
T* f
T h
CNOT g f
CNOT e c
H h
CNOT g b
T b
CNOT g b
CNOT f b
S* b
S b
S h
CNOT b h
S* h
CNOT b h
S* e
S e
S h
CNOT e h
S* h
CNOT e h
S h
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S* 0
CNOT f b
H g
T f
T g
CNOT f b
H f
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* 1
H g
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S* e
S e
S g
CNOT e g
S* g
CNOT e g
Z g
H e
CNOT c a
CNOT e a
CNOT h a
T e
T* a
CNOT h a
CNOT e a
CNOT c a
CNOT b a
CNOT d a
CNOT e a
CNOT f a
CNOT c b
CNOT d b
CNOT e b
CNOT f b
CNOT h b
T a
T* b
CNOT h b
CNOT f b
CNOT e b
CNOT d b
CNOT c b
CNOT f a
CNOT e a
CNOT d a
CNOT b a
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g b
CNOT c d
CNOT b d
CNOT e c
CNOT e c
H e
Z e
CNOT 1 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 1 f
S* f
CNOT 1 f
CNOT 1 f
CNOT e h
CNOT e g
CNOT e f
CNOT e b
CNOT e a
CNOT e c
CNOT f h
CNOT f d
CNOT f c
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
Z c
S* e
S e
S h
CNOT e h
S* h
CNOT e h
S* h
H f
S* a
S a
S f
CNOT a f
S* f
CNOT a f
S* c
CNOT f e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT f e
Z f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
CNOT f e
CNOT f e
CNOT 1 0
CNOT 1 0
CNOT h g
CNOT h f
CNOT h a
CNOT f h
CNOT g f
CNOT g a
CNOT a g
CNOT g d
X d
CNOT f g
CNOT c h
CNOT a c
CNOT c a
CNOT g a
CNOT c f
CNOT c e
CNOT c b
X c
CNOT c g
CNOT b c
CNOT b d
CNOT b h
CNOT a h
CNOT c a
CNOT a b
CNOT a d
CNOT g a
CNOT a e
CNOT a f
CNOT g c
CNOT h d
CNOT g h
CNOT e g
CNOT h e
CNOT h a
CNOT h b
CNOT h c
CNOT f b
CNOT f h
CNOT e c
CNOT e b
H e
CNOT e d
T e
T* d
CNOT e d
CNOT e c
CNOT c d
T* c
T d
CNOT c d
CNOT e c
S a
S g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S 0
H e
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
CNOT 0 g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT 0 g
S* g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S* 0
CNOT 0 g
CNOT 0 g
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT f h
T* f
T h
CNOT f h
CNOT g f
Z a
S b
S c
S* f
S* h
H f
CNOT f b
CNOT h g
T* b
T* g
CNOT h g
CNOT f b
H h
CNOT h c
T g
T* c
CNOT h c
H g
T f
S* a
S a
S g
CNOT a g
S* g
CNOT a g
S* b
S b
S g
CNOT b g
S* g
CNOT b g
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S* e
S e
S g
CNOT e g
S* g
CNOT e g
S g
S g
S 0
CNOT g 0
S* 0
CNOT g 0
S* 0
H 0
CNOT f b
CNOT g b
T b
CNOT g b
CNOT f b
H b
CNOT g f
T* f
CNOT g f
H f
CNOT g c
CNOT h c
CNOT h g
T h
T* g
T c
CNOT h g
CNOT h c
CNOT g c
S* a
S a
S f
CNOT a f
S* f
CNOT a f
Z f
S f
S 1
CNOT f 1
S* 1
CNOT f 1
S* 1
H h
CNOT c b
CNOT e b
T* b
CNOT e b
CNOT c b
S* e
S e
S h
CNOT e h
S* h
CNOT e h
Z h
S h
S 1
CNOT h 1
S* 1
CNOT h 1
S* 1
H 1
CNOT g d
CNOT 0 d
CNOT 1 e
CNOT g f
CNOT 0 f
CNOT e f
CNOT d f
T* d
T e
T* f
CNOT d f
CNOT e f
CNOT 0 f
CNOT g f
CNOT 1 e
CNOT 0 d
CNOT g d
CNOT f d
CNOT 1 d
T 1
T* d
CNOT 1 d
CNOT f d
CNOT e d
CNOT f d
CNOT 1 d
CNOT 1 d
CNOT f d
CNOT e d
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
CNOT 0 g
H 1
CNOT e c
CNOT 1 g
CNOT 1 0
T* c
T g
T* 0
CNOT 1 0
CNOT 1 g
S* h
H e
CNOT d a
CNOT e a
T a
T 0
CNOT e a
CNOT d a
CNOT e a
CNOT 0 g
H 0
T* a
CNOT e a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
CNOT g f
S c
S f
CNOT c f
S* f
CNOT c f
CNOT g f
S* f
S g
H a
CNOT 0 a
CNOT a h
T a
T* h
CNOT a h
CNOT 0 a
H 0
CNOT a h
T* a
T h
CNOT a h
H a
CNOT e a
CNOT 0 g
CNOT 1 g
CNOT 0 1
CNOT a d
T a
T* d
T* 0
T 1
T* g
CNOT a d
CNOT 0 1
CNOT 1 g
CNOT e a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
H e
CNOT e b
CNOT b c
T b
T* c
CNOT b c
CNOT e c
H 1
CNOT 1 e
CNOT f 1
CNOT e f
T g
T e
T 1
T* f
CNOT e f
CNOT f 1
CNOT 1 e
CNOT e c
CNOT e b
CNOT c b
CNOT e b
CNOT f e
CNOT 1 e
CNOT 0 g
CNOT 1 e
CNOT f e
CNOT e b
CNOT c b
H b
S* b
CNOT g c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT g c
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S* g
H 0
T* 1
S* b
S b
S 0
CNOT b 0
S* 0
CNOT b 0
S* c
S c
S 0
CNOT c 0
S* 0
CNOT c 0
H 1
S* c
S c
S 1
CNOT c 1
S* 1
Z 0
CNOT c 1
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT h c
CNOT h g
T h
T* c
T* g
CNOT h g
CNOT h c
S* f
S* g
H f
CNOT g c
CNOT h c
CNOT g f
T* f
T c
CNOT g f
CNOT h c
CNOT g c
H h
CNOT f b
CNOT g b
CNOT e c
T c
T f
T b
CNOT e c
CNOT g b
CNOT f b
S* a
S a
S h
CNOT a h
S* h
CNOT a h
S* b
S b
S h
CNOT b h
S* h
CNOT b h
CNOT f b
H g
CNOT g h
T* b
T g
T* h
CNOT g h
CNOT f b
H f
CNOT g f
CNOT f h
T* e
T* f
T h
CNOT f h
CNOT g f
S f
CNOT 1 0
S f
S 0
CNOT f 0
S* 0
CNOT f 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
H g
S* b
S b
S g
CNOT b g
S* g
CNOT b g
S* e
S e
S g
CNOT e g
S* g
CNOT e g
S g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
S* 1
H e
CNOT c a
CNOT e a
CNOT h a
T e
T* a
CNOT h a
CNOT e a
CNOT c a
CNOT b a
CNOT d a
CNOT e a
CNOT f a
CNOT c b
CNOT d b
CNOT e b
CNOT f b
CNOT h b
T a
T* b
CNOT h b
CNOT f b
CNOT e b
CNOT d b
CNOT c b
CNOT f a
CNOT e a
CNOT d a
CNOT b a
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g b
CNOT c d
CNOT b d
CNOT e c
CNOT e c
H e
S a
S e
CNOT a e
S* e
CNOT a e
S e
CNOT 1 0
S e
S 0
CNOT e 0
S* 0
CNOT e 0
CNOT 1 0
S* 0
S 0
S 1
CNOT 0 1
S* 1
CNOT 0 1
S* 1
H 0
CNOT e g
CNOT e b
CNOT g e
CNOT e c
CNOT h b
CNOT f h
CNOT g d
CNOT h g
CNOT h a
CNOT a h
CNOT a f
H f
CNOT b a
CNOT c a
CNOT d a
CNOT f a
CNOT h a
T f
T* a
CNOT h a
CNOT f a
CNOT d a
CNOT c a
CNOT d a
CNOT f a
CNOT g a
CNOT h a
CNOT f c
CNOT g c
T* c
T a
CNOT g c
CNOT f c
CNOT h a
CNOT g a
CNOT f a
CNOT d a
CNOT b a
CNOT g a
CNOT a e
CNOT a d
CNOT a b
CNOT c h
CNOT c g
CNOT c a
CNOT a c
CNOT c a
CNOT b c
X c
CNOT b e
CNOT b g
CNOT c h
CNOT a d
CNOT h g
CNOT g a
CNOT g h
CNOT h g
CNOT g d
CNOT h b
CNOT h c
CNOT h e
CNOT f b
CNOT f b
H f
S* a
S c
S f
CNOT c f
S* f
CNOT c f
S* d
S d
S f
CNOT d f
S* f
CNOT d f
S e
S f
CNOT e f
S* f
CNOT e f
S* f
CNOT h g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT h g
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
CNOT h g
CNOT h g
CNOT f a
CNOT f b
CNOT f d
H d
CNOT d g
T d
T* g
CNOT d g
CNOT d c
CNOT c g
T* c
T g
CNOT c g
CNOT d c
S a
S* b
H d
S d
S d
S 1
CNOT d 1
S* 1
CNOT d 1
S* 1
H 1
CNOT b g
CNOT b h
H b
CNOT b d
T b
T* d
CNOT b d
CNOT c b
CNOT b d
T* b
T d
CNOT b d
CNOT c b
S g
H b
CNOT 1 e
T e
CNOT 1 e
S* a
S a
S b
CNOT a b
S* b
CNOT a b
S b
S b
S g
CNOT b g
S* g
CNOT b g
S* g
CNOT b g
CNOT b h
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT f h
T g
T* f
T h
CNOT f h
CNOT g f
S* h
H f
CNOT h g
T* g
T 0
CNOT h g
H g
CNOT f b
CNOT g f
T* b
T* f
CNOT g f
S g
H h
CNOT g b
CNOT g c
CNOT h c
T f
T b
T h
T c
CNOT h c
CNOT g c
CNOT g b
CNOT f b
H b
CNOT h g
T* g
T 1
CNOT h g
CNOT e c
H f
CNOT g d
CNOT 0 d
CNOT h e
CNOT g f
CNOT h f
CNOT 0 f
CNOT 1 f
CNOT e f
CNOT d f
CNOT c e
T c
T* e
T* d
T* f
CNOT c e
CNOT d f
CNOT e f
CNOT 1 f
CNOT 0 f
CNOT h f
CNOT g f
CNOT h e
CNOT 0 d
CNOT g d
S f
CNOT f d
CNOT f d
CNOT e c
CNOT h c
CNOT h c
CNOT c b
CNOT e b
CNOT e d
CNOT f d
CNOT f d
CNOT e d
CNOT e b
CNOT c b
H h
CNOT f d
CNOT 1 d
T* d
CNOT 1 d
CNOT f d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
H 1
CNOT 0 g
CNOT e c
H e
CNOT 1 g
CNOT 1 0
T g
T* 0
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT e a
H 0
CNOT c b
CNOT a d
T b
T* a
T d
CNOT a d
CNOT c b
CNOT e a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT 0 a
CNOT a h
T a
T* h
CNOT a h
CNOT 0 a
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
CNOT a h
T* a
T h
T 0
T* g
CNOT a h
CNOT 1 0
CNOT 1 g
CNOT 0 g
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT e a
CNOT h d
CNOT h d
CNOT 0 g
H e
H 1
CNOT c b
CNOT e b
CNOT f e
CNOT 1 e
T* b
T* e
CNOT 1 e
CNOT f e
CNOT e b
CNOT 0 g
CNOT c b
CNOT e b
CNOT f e
CNOT 1 e
CNOT 1 e
CNOT f e
CNOT e b
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT g c
CNOT h c
CNOT f d
CNOT 1 d
T c
T d
CNOT 1 d
CNOT f d
CNOT h c
CNOT g c
S* f
S* g
H f
CNOT h c
CNOT g d
CNOT 0 d
CNOT g f
CNOT h g
T* f
T h
T* c
T* g
T d
CNOT h g
CNOT g f
CNOT 0 d
CNOT g d
CNOT h c
H h
CNOT e b
T b
CNOT e b
S h
H b
CNOT f b
CNOT g b
CNOT e c
T c
T f
T b
CNOT e c
CNOT g b
H g
CNOT h g
T* b
T* g
CNOT h g
CNOT f b
H f
CNOT g f
CNOT f h
T g
T* f
T h
CNOT f h
CNOT g f
S* a
CNOT f b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT f b
S* b
S b
S f
CNOT b f
S* f
CNOT b f
H g
S g
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g b
CNOT c d
CNOT b d
CNOT b h
CNOT b g
H b
CNOT d b
CNOT b c
T* b
T c
CNOT b c
CNOT d b
S c
S* d
S* f
H d
CNOT b c
T b
T* c
T d
CNOT b c
H b
CNOT d b
CNOT g b
CNOT c d
CNOT b c
T* d
T* b
T c
CNOT b c
CNOT c d
CNOT g b
CNOT d b
S b
CNOT b h
CNOT b g
CNOT d c
CNOT d c
H d
T* e
S d
CNOT f d
CNOT f b
CNOT f a
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f b
CNOT b d
T* b
T d
CNOT b d
CNOT f b
H f
CNOT 1 e
T e
CNOT 1 e
Z f
CNOT h g
CNOT h e
CNOT c d
CNOT h c
CNOT h b
CNOT g h
X a
CNOT a d
CNOT g a
CNOT h g
CNOT c h
CNOT c a
CNOT a c
CNOT b h
CNOT b g
CNOT b f
CNOT a e
CNOT a b
X b
CNOT b a
CNOT c b
CNOT b g
H g
CNOT g d
T g
T* d
CNOT g d
CNOT g b
CNOT b d
T* b
T d
CNOT b d
CNOT g b
CNOT a c
CNOT c h
CNOT g b
CNOT g b
H g
S g
S* h
CNOT g b
CNOT g d
CNOT f h
CNOT f d
CNOT h f
CNOT f b
CNOT f a
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
S* a
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
H f
S f
CNOT f a
CNOT f h
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h f
CNOT g h
T g
T* h
T f
CNOT g h
CNOT h f
CNOT g f
CNOT g f
H h
CNOT 1 e
T* f
T e
CNOT 1 e
CNOT g f
H g
S g
H f
CNOT g h
CNOT f g
T f
T* g
T* h
CNOT f g
CNOT g h
CNOT f b
CNOT g d
CNOT 0 d
CNOT b g
T* b
T g
T* d
CNOT b g
CNOT 0 d
CNOT g d
CNOT f b
H f
CNOT e c
T c
T h
CNOT e c
S f
H b
CNOT c b
CNOT e b
CNOT h c
CNOT f d
CNOT 1 d
CNOT c g
T* b
T* c
T g
T* d
CNOT c g
CNOT 1 d
CNOT f d
CNOT h c
CNOT e b
CNOT c b
H h
CNOT e d
CNOT f d
CNOT 1 d
T* d
CNOT 1 d
CNOT f d
CNOT e d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
H 1
CNOT 0 g
CNOT 1 g
T g
CNOT 1 g
CNOT 0 g
CNOT 0 g
CNOT e c
H e
CNOT d a
CNOT e a
CNOT 1 0
T a
T* 0
CNOT 1 0
CNOT e a
CNOT 0 g
CNOT d a
H 0
CNOT e a
T* a
CNOT e a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT h a
CNOT 0 h
CNOT a 0
CNOT a h
T a
T h
T* 0
CNOT a h
CNOT a 0
CNOT 0 h
CNOT 0 h
CNOT a 0
CNOT a 0
CNOT 0 h
H 0
CNOT 0 g
CNOT 1 g
CNOT 0 1
T* 0
T 1
T* g
CNOT 0 1
CNOT 1 g
CNOT h a
CNOT 1 0
CNOT 1 0
H 1
T* a
T g
CNOT 0 g
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT e a
CNOT h d
CNOT h d
CNOT c b
H e
CNOT e b
CNOT f e
CNOT 1 e
CNOT b c
T* b
T c
T* e
CNOT b c
CNOT 1 e
CNOT f e
CNOT e b
CNOT c b
CNOT e b
CNOT 1 e
CNOT 1 e
CNOT e b
CNOT f e
CNOT f e
H b
S b
H 0
CNOT e c
T c
CNOT e c
S* b
S b
S 0
CNOT b 0
S* 0
CNOT b 0
S 0
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT h c
CNOT f d
CNOT 1 d
CNOT h g
T h
T* c
T* g
T d
CNOT h g
CNOT 1 d
CNOT f d
CNOT h c
S* f
S* g
H f
CNOT g c
CNOT h c
CNOT g f
T* f
T c
CNOT g f
CNOT h c
CNOT g c
H h
CNOT f b
CNOT g b
T b
CNOT g b
S h
S 0
CNOT h 0
S* 0
CNOT h 0
S* 0
H 0
CNOT h e
T f
T* b
T* e
CNOT h e
CNOT f b
CNOT f b
H g
CNOT 1 e
CNOT h g
T* g
T e
CNOT h g
CNOT 1 e
CNOT f b
H f
CNOT g f
CNOT f h
T g
T* f
T h
CNOT f h
CNOT g f
S f
H g
S* a
CNOT g f
S a
S f
CNOT a f
S* f
CNOT a f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
CNOT g f
CNOT g f
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g d
CNOT b d
CNOT c d
CNOT f h
CNOT f a
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
S* g
H f
S f
CNOT f a
CNOT f d
CNOT f b
CNOT h f
CNOT h d
CNOT f h
CNOT g d
H g
CNOT g b
CNOT b d
T* e
T* b
T d
CNOT b d
CNOT g b
CNOT g d
T g
T* d
CNOT g d
CNOT g b
CNOT g b
CNOT e c
CNOT f c
H g
S* b
CNOT g c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT g c
S* c
S c
S g
CNOT c g
S* g
CNOT c g
CNOT g c
CNOT g c
CNOT f c
CNOT e c
CNOT f e
CNOT g e
CNOT g e
CNOT f e
CNOT g f
CNOT g f
CNOT a h
CNOT a e
CNOT a c
CNOT c d
CNOT c h
CNOT b g
CNOT c b
X c
CNOT b c
CNOT b e
CNOT b a
CNOT a b
X e
CNOT c b
CNOT b c
CNOT b d
CNOT b g
CNOT e c
CNOT c d
CNOT c e
CNOT c g
CNOT a b
CNOT a c
CNOT a e
CNOT e g
CNOT g a
CNOT g c
CNOT g e
CNOT e h
CNOT h a
CNOT h b
CNOT h d
CNOT e f
CNOT h e
CNOT f h
CNOT h g
CNOT f b
H f
CNOT f d
T f
T* d
T 0
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
S* a
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
H f
S f
CNOT f a
CNOT f b
CNOT f e
CNOT f h
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h f
CNOT h g
T* g
T f
CNOT h g
CNOT h f
CNOT g f
CNOT g f
H h
CNOT h c
T* f
T g
T* c
CNOT h c
CNOT g f
H g
CNOT 1 e
T h
T e
CNOT 1 e
S g
H f
CNOT f b
CNOT g h
CNOT b g
T* b
T g
T* h
CNOT b g
CNOT g h
CNOT f b
H b
CNOT f g
T f
T* g
CNOT f g
H f
CNOT g c
CNOT h c
CNOT e d
CNOT f d
CNOT 1 d
T c
T* d
CNOT 1 d
CNOT f d
CNOT e d
CNOT h c
CNOT g c
S f
H h
CNOT g d
CNOT 0 d
CNOT g f
CNOT 0 f
CNOT 1 f
CNOT d f
T* d
T* f
CNOT d f
CNOT 1 f
CNOT 0 f
CNOT g f
CNOT 0 d
CNOT g d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
CNOT 0 g
H 1
CNOT 1 g
CNOT 1 0
T g
T* 0
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT e c
H e
H 0
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT c b
CNOT a d
T b
T a
T* d
CNOT a d
CNOT e a
H e
CNOT c b
CNOT e b
T e
T* b
CNOT e b
CNOT c b
CNOT e c
CNOT e c
CNOT c b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
H 0
CNOT h a
T a
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
H e
CNOT 0 g
CNOT 1 g
CNOT 1 0
T 0
T* g
CNOT 1 0
CNOT 1 g
CNOT e b
CNOT e c
H 1
CNOT f e
CNOT 1 e
T* e
CNOT 1 e
CNOT f e
CNOT 0 g
CNOT e c
CNOT e b
CNOT 1 e
CNOT 1 e
CNOT c b
CNOT e b
CNOT f e
CNOT f e
CNOT e b
CNOT c b
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT e b
CNOT f d
CNOT 1 d
CNOT h g
CNOT b c
T* b
T c
T* g
T d
CNOT b c
CNOT h g
CNOT 1 d
CNOT f d
CNOT e b
S* f
S* g
H f
CNOT h c
CNOT g f
CNOT c g
T* f
T h
T* c
T g
CNOT c g
CNOT g f
CNOT h c
H h
CNOT g d
CNOT 0 d
T d
CNOT 0 d
CNOT g d
S h
H b
CNOT f b
CNOT g b
T e
T f
T b
CNOT g b
H g
CNOT 1 e
CNOT h g
T* b
T* g
T* e
CNOT h g
CNOT 1 e
CNOT f b
H f
CNOT e c
CNOT g f
CNOT f h
T* c
T g
T* f
T h
CNOT f h
CNOT g f
CNOT e c
S* f
H g
S* a
CNOT g f
S a
S f
CNOT a f
S* f
CNOT a f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
CNOT g f
CNOT g f
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g b
CNOT c d
CNOT b d
CNOT f h
CNOT f e
CNOT f b
CNOT f a
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
S* a
CNOT e c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT e c
S c
S c
S e
CNOT c e
S* e
CNOT c e
S e
H f
S f
CNOT h b
CNOT f h
CNOT h f
CNOT f g
CNOT e f
CNOT h e
CNOT h d
CNOT h a
CNOT e h
CNOT g e
CNOT a c
CNOT g a
CNOT c e
CNOT e g
CNOT a e
CNOT b d
CNOT a b
CNOT c d
CNOT e c
X g
CNOT b c
X b
CNOT b a
CNOT c b
CNOT c d
CNOT e f
CNOT c e
CNOT c h
CNOT e a
CNOT a b
CNOT a c
CNOT a d
CNOT f e
CNOT a e
CNOT a h
CNOT h g
CNOT g a
CNOT g c
CNOT g h
H h
CNOT h d
T h
T* d
CNOT h d
CNOT h c
CNOT c d
T* c
T d
CNOT c d
CNOT h c
S* f
S* g
H h
CNOT 1 e
T e
CNOT 1 e
S* c
CNOT h f
S c
S f
CNOT c f
S* f
CNOT c f
CNOT h f
S* f
S f
S h
CNOT f h
S* h
CNOT f h
CNOT h f
CNOT h f
CNOT h c
CNOT h d
CNOT h g
CNOT f a
CNOT f c
CNOT f d
CNOT f g
CNOT c d
H c
CNOT c h
T c
T* h
CNOT c h
CNOT c b
CNOT b h
T* b
T h
CNOT b h
CNOT c b
H c
S c
CNOT c d
CNOT f h
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
H f
S f
CNOT f h
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT f h
T g
T* f
T h
CNOT f h
CNOT g f
S* f
S* h
H f
CNOT h g
T f
T* g
CNOT h g
H g
CNOT f b
T* b
S g
H h
CNOT g b
CNOT h c
CNOT h g
T b
T h
T* c
T* g
CNOT h g
CNOT h c
CNOT g b
CNOT f b
H b
CNOT g c
CNOT h c
CNOT g f
T* f
T c
CNOT g f
CNOT h c
CNOT g c
CNOT e c
CNOT e d
H f
T c
S f
CNOT f d
CNOT 1 d
CNOT 1 d
CNOT f d
CNOT e d
CNOT e c
CNOT f d
CNOT f d
CNOT h c
CNOT h c
CNOT g d
H h
CNOT 0 d
CNOT f e
CNOT g e
CNOT 0 e
CNOT 1 e
CNOT g f
CNOT 0 f
CNOT 1 f
CNOT d e
CNOT d f
T* d
T* f
T* e
CNOT d f
CNOT d e
CNOT 1 f
CNOT 0 f
CNOT g f
CNOT 1 e
CNOT 0 e
CNOT g e
CNOT f e
CNOT 0 d
CNOT g d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
H 1
CNOT 0 g
CNOT 1 g
T g
CNOT 1 g
CNOT 0 g
CNOT 0 g
CNOT e c
H e
CNOT e a
CNOT 1 0
CNOT a d
T* a
T d
T* 0
CNOT a d
CNOT 1 0
CNOT 0 g
CNOT e a
CNOT d a
CNOT d a
H 0
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT c b
CNOT e c
CNOT b c
T b
T e
T* c
CNOT b c
CNOT e c
CNOT c b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT 0 a
CNOT a h
T a
T* h
CNOT a h
CNOT 0 a
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
CNOT a h
T* a
T h
T 0
T* g
CNOT a h
CNOT 1 0
CNOT 1 g
CNOT 1 g
CNOT 1 g
H 1
T g
CNOT 0 g
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
H e
CNOT c b
CNOT e b
T* b
CNOT e b
CNOT 1 e
CNOT f 1
CNOT f 1
CNOT 1 e
CNOT c b
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT f d
CNOT 1 d
CNOT d e
T h
T d
T e
CNOT d e
CNOT 1 d
CNOT f d
S* f
S* g
H f
CNOT h c
CNOT g h
CNOT c g
T* c
T* h
T g
CNOT c g
CNOT g h
CNOT h c
H h
CNOT e b
CNOT f g
T e
T* b
T f
T* g
CNOT f g
CNOT e b
S h
H b
CNOT f b
CNOT g b
T b
CNOT g b
H g
T* b
T g
CNOT f b
H f
CNOT e c
CNOT g f
CNOT h g
CNOT f h
T* c
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
CNOT e c
S f
H g
CNOT 1 e
T* e
CNOT 1 e
S* a
CNOT g f
S a
S f
CNOT a f
S* f
CNOT a f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
CNOT g f
CNOT g f
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g b
CNOT c d
CNOT b d
CNOT f h
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
H f
S* c
CNOT h f
S c
S f
CNOT c f
S* f
CNOT c f
CNOT h f
S f
S h
CNOT f h
S* h
CNOT f h
S* h
CNOT h f
CNOT h f
CNOT h g
CNOT f h
CNOT c d
CNOT h c
H c
CNOT c h
T c
T* h
CNOT c h
CNOT c b
CNOT b h
T* b
T h
CNOT b h
CNOT c b
S* b
CNOT f d
CNOT g d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT g d
CNOT f d
S* d
CNOT g f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S* g
S* h
H c
S c
H h
CNOT f c
CNOT h c
T h
T* c
CNOT h c
CNOT f c
CNOT d c
CNOT f c
CNOT h c
CNOT h d
T d
T* c
CNOT h d
CNOT h c
CNOT f c
CNOT d c
CNOT c d
CNOT f e
CNOT f d
CNOT f c
CNOT f a
CNOT e f
CNOT h c
CNOT h c
H h
S c
S h
CNOT g h
CNOT a c
CNOT g a
CNOT c h
CNOT h g
CNOT a h
CNOT a f
CNOT a e
CNOT a b
CNOT c d
CNOT c e
CNOT e d
CNOT e a
X a
CNOT c f
CNOT b g
X c
CNOT b e
CNOT b f
CNOT b h
CNOT c e
CNOT c h
CNOT e g
CNOT g b
CNOT g c
CNOT g d
CNOT g e
CNOT g f
CNOT g h
CNOT e h
CNOT h a
CNOT h b
CNOT h c
CNOT h e
CNOT f c
CNOT f d
H d
CNOT d g
T d
T* g
CNOT d g
CNOT d c
CNOT c g
T* c
T g
CNOT c g
CNOT d c
S* f
CNOT f h
CNOT d c
CNOT d c
H d
S d
CNOT f g
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
H f
S f
CNOT f b
CNOT f g
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S* f
S* h
H f
T g
H h
CNOT f b
T* b
H g
CNOT g b
CNOT h c
CNOT h g
T b
T* c
T* g
CNOT h g
CNOT h c
CNOT g b
CNOT f b
S g
H b
CNOT g c
CNOT h c
CNOT f g
T f
T* g
T h
T c
CNOT f g
CNOT h c
CNOT g c
CNOT g d
CNOT 0 d
CNOT 1 e
H f
S f
CNOT g f
CNOT 0 f
CNOT e f
CNOT e f
CNOT 0 f
CNOT g f
CNOT 1 e
CNOT 0 d
CNOT g d
CNOT f d
CNOT f d
CNOT e c
CNOT h e
CNOT e g
CNOT c g
CNOT c g
CNOT e g
CNOT h e
CNOT e c
H h
CNOT g d
CNOT 0 d
CNOT 1 e
CNOT g f
CNOT 0 f
CNOT f 1
CNOT e f
CNOT d f
CNOT d 1
T* d
T e
T* 1
T* f
CNOT d 1
CNOT d f
CNOT e f
CNOT f 1
CNOT 0 f
CNOT g f
CNOT 1 e
CNOT 0 d
CNOT g d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
H 1
CNOT 0 g
CNOT e c
H e
CNOT e a
CNOT c b
CNOT 1 g
CNOT 1 0
CNOT a d
T b
T* a
T d
T g
T* 0
CNOT a d
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT e a
H 0
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT c b
CNOT e b
T* c
T e
T* b
CNOT e b
CNOT c b
CNOT e c
CNOT e c
CNOT c b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
H 0
CNOT h a
CNOT 0 g
CNOT 1 0
T a
T g
T 0
CNOT 1 0
CNOT h a
H a
CNOT 1 g
T* g
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT 1 g
H 1
CNOT 1 f
CNOT a d
T a
T* d
T f
CNOT a d
CNOT 1 f
CNOT 0 g
CNOT e a
CNOT h d
CNOT h d
H e
CNOT c b
CNOT 1 e
CNOT f 1
CNOT f 1
CNOT 1 e
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT e b
CNOT e d
CNOT f d
CNOT 1 d
T b
T h
T d
CNOT 1 d
CNOT f d
CNOT e d
CNOT e b
CNOT c b
S* f
S* g
H f
CNOT e b
CNOT h c
CNOT g h
CNOT c g
T* b
T* c
T* h
T g
CNOT c g
CNOT g h
CNOT h c
CNOT e b
H h
CNOT e c
T* c
T f
CNOT e c
S h
S h
S 3
CNOT h 3
S* 3
CNOT h 3
S* 3
H b
CNOT f b
CNOT g b
CNOT g f
T* f
T b
CNOT g f
CNOT g b
H g
CNOT 1 e
CNOT h g
T* b
T* g
T* e
CNOT h g
CNOT 1 e
CNOT f b
H f
CNOT g f
CNOT f h
T g
T* f
T h
CNOT f h
CNOT g f
S f
H g
S* a
CNOT g f
S a
S f
CNOT a f
S* f
CNOT a f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S g
S 3
CNOT g 3
S* 3
CNOT g 3
S* 3
CNOT g f
CNOT g f
CNOT g a
CNOT a f
CNOT a h
CNOT g b
CNOT h g
CNOT g c
CNOT f d
H f
CNOT d b
CNOT f b
CNOT b c
T b
T* c
CNOT b c
CNOT f b
CNOT d b
S* b
CNOT d c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT d c
S* c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
CNOT b d
CNOT c d
CNOT f c
CNOT f c
H d
CNOT f c
T d
T f
T* c
CNOT f c
H f
CNOT d c
CNOT f d
CNOT g d
CNOT g f
CNOT c f
T c
T e
T* d
T* f
CNOT c f
CNOT g f
CNOT g d
CNOT f d
CNOT d c
S* b
CNOT f c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT f c
S* c
S c
S f
CNOT c f
S* f
CNOT c f
CNOT f c
CNOT f c
CNOT f g
CNOT g c
CNOT d c
CNOT d c
H d
S d
S d
S 3
CNOT d 3
S* 3
CNOT d 3
S* 3
CNOT f h
CNOT f d
CNOT f c
CNOT h e
CNOT h c
CNOT h b
CNOT h a
CNOT g e
CNOT e h
CNOT b f
CNOT g b
CNOT e g
CNOT a d
X e
X h
X c
CNOT b h
CNOT b e
CNOT b a
CNOT a b
X a
CNOT b a
CNOT b f
CNOT b g
CNOT g b
CNOT c g
CNOT c a
CNOT h a
CNOT a c
CNOT a h
H h
CNOT g c
CNOT h c
T h
T* c
CNOT h c
CNOT g c
CNOT d c
CNOT h c
CNOT g d
CNOT h d
T c
T* d
CNOT h d
CNOT g d
CNOT h c
CNOT d c
S* g
CNOT g a
CNOT g c
CNOT g d
CNOT e f
CNOT f g
CNOT g e
CNOT h c
CNOT h c
H h
S* f
S h
CNOT h c
CNOT h d
CNOT h g
CNOT f b
CNOT f d
CNOT f h
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
H f
S f
CNOT f g
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S* f
S* h
H f
CNOT f b
T* b
T g
H g
CNOT 1 e
T e
CNOT 1 e
S g
H h
CNOT g b
CNOT h c
CNOT f g
T f
T* g
T b
T* c
CNOT f g
CNOT h c
CNOT g b
CNOT f b
H f
CNOT g c
CNOT h c
T h
T c
CNOT h c
CNOT g c
S f
H b
CNOT h g
T* g
CNOT h g
H h
CNOT f d
CNOT 1 d
CNOT d e
T* d
T* e
CNOT d e
CNOT 1 d
CNOT f d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
CNOT 0 g
CNOT e c
H 1
CNOT c b
T b
CNOT c b
H e
CNOT 1 0
CNOT g 1
T* g
T 1
T* 0
CNOT g 1
CNOT 1 0
CNOT 1 g
CNOT 1 g
CNOT 0 g
CNOT e a
H 0
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT e b
T* c
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
CNOT h a
CNOT 0 h
CNOT a 0
CNOT a 0
CNOT 0 h
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T a
T 0
T* g
CNOT 1 0
CNOT 1 g
CNOT h a
H a
T g
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
H 1
CNOT 1 f
CNOT a d
T a
T* d
T f
CNOT a d
CNOT 0 g
CNOT e a
CNOT h d
CNOT h d
CNOT c b
H e
CNOT e b
CNOT b c
T* b
T c
CNOT b c
CNOT e b
CNOT c b
CNOT 1 f
CNOT 1 e
CNOT 1 e
H b
CNOT e c
CNOT 1 e
CNOT e f
T c
T* 1
T e
T* f
CNOT e f
CNOT 1 e
CNOT e c
S b
H 1
S* b
S b
S 1
CNOT b 1
S* 1
CNOT b 1
H 1
T* e
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT g c
CNOT h c
CNOT h g
T h
T* g
T c
CNOT h g
CNOT h c
CNOT g c
S* f
S* g
H f
CNOT f b
CNOT h c
CNOT g f
CNOT b g
T* b
T* f
T g
T* c
CNOT b g
CNOT g f
CNOT h c
CNOT f b
H h
T f
S h
CNOT f b
H g
T g
CNOT f b
H f
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S f
H g
S* a
CNOT g f
S a
S f
CNOT a f
S* f
CNOT a f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
CNOT g f
CNOT g f
CNOT g a
CNOT a f
CNOT a h
CNOT g b
CNOT h c
CNOT g c
CNOT f b
H f
CNOT d b
CNOT f b
T f
T b
CNOT f b
CNOT d b
CNOT c b
CNOT d b
CNOT f b
CNOT f c
T* c
T* b
CNOT f c
CNOT f b
CNOT d b
CNOT c b
S* h
CNOT c d
CNOT b d
CNOT f c
CNOT f c
CNOT 3 h
H f
S f
S h
CNOT f h
S* h
CNOT f h
CNOT 3 h
CNOT f h
CNOT f e
CNOT f d
CNOT f b
CNOT g e
CNOT e f
CNOT h d
CNOT h c
H h
CNOT h d
T h
T* d
T 1
CNOT h d
CNOT h c
CNOT c d
T* c
T d
CNOT c d
CNOT h c
CNOT h c
CNOT h c
CNOT g b
H h
S* a
CNOT h b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT h b
S* b
S b
S h
CNOT b h
S* h
CNOT b h
S h
S 3
CNOT h 3
S* 3
CNOT h 3
S* 3
CNOT h b
CNOT h b
CNOT g b
CNOT h g
CNOT h g
CNOT g d
CNOT g c
CNOT g b
CNOT g a
CNOT c h
CNOT a c
CNOT h a
CNOT c e
CNOT b g
CNOT c b
X e
X f
CNOT a b
CNOT b a
CNOT b f
CNOT a b
X d
CNOT b c
CNOT b d
CNOT b e
CNOT b g
CNOT c f
CNOT c g
CNOT e a
CNOT a b
CNOT a c
CNOT a e
CNOT g c
CNOT g e
CNOT g h
CNOT f h
CNOT h a
CNOT h c
CNOT h f
CNOT e f
CNOT f e
CNOT f g
CNOT e c
CNOT e b
H e
CNOT e d
T e
T* d
CNOT e d
CNOT e c
CNOT c d
T* c
T d
CNOT c d
CNOT e c
S* f
CNOT h g
S f
S g
CNOT f g
S* g
CNOT f g
CNOT h g
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
H e
S e
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S* f
S* h
H f
T g
H g
CNOT f b
CNOT g f
CNOT b g
T* b
T* f
T g
CNOT b g
CNOT g f
CNOT f b
S g
H h
CNOT h c
CNOT 1 e
CNOT c g
T* c
T g
T e
CNOT c g
CNOT 1 e
CNOT h c
H b
CNOT h g
T f
T h
T* g
CNOT h g
CNOT e d
H f
CNOT c b
CNOT e b
CNOT f d
CNOT 1 d
CNOT d e
T* b
T* d
T* e
CNOT d e
CNOT 1 d
CNOT f d
CNOT e b
CNOT c b
S f
CNOT f d
CNOT f d
CNOT e d
CNOT g d
CNOT 0 d
CNOT g f
CNOT 0 f
CNOT 1 f
CNOT 1 f
CNOT 0 f
CNOT g f
CNOT 0 d
CNOT g d
CNOT h c
CNOT h c
CNOT e c
CNOT e c
H h
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
CNOT 0 g
H 1
CNOT 1 0
T* g
T* 0
CNOT 1 0
CNOT e c
H e
CNOT e a
CNOT 1 g
T* a
T g
CNOT 1 g
CNOT 0 g
CNOT e a
H 0
CNOT d a
CNOT e a
T a
CNOT e a
CNOT d a
H a
CNOT h 0
CNOT a 0
CNOT a h
T a
T* h
T 0
CNOT a h
CNOT a 0
CNOT h 0
CNOT 0 a
T* c
T* a
CNOT 0 a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT c b
CNOT e c
CNOT e c
CNOT c b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
S c
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
H 0
CNOT h a
CNOT 0 g
CNOT 1 g
T a
T* g
CNOT 1 g
CNOT 0 g
CNOT h a
H a
CNOT e a
CNOT 1 0
CNOT a d
T a
T* d
T 0
CNOT a d
CNOT 1 0
CNOT e a
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT 0 g
CNOT e a
CNOT h d
CNOT h d
H 1
T g
CNOT 0 g
CNOT c b
H e
CNOT e b
CNOT 1 f
T* b
T f
CNOT 1 f
CNOT 1 e
CNOT 1 e
CNOT e b
CNOT c b
CNOT f e
CNOT f e
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT e b
CNOT g c
CNOT h c
CNOT e d
CNOT f d
CNOT 1 d
CNOT h g
T* b
T* g
T c
T d
CNOT h g
CNOT 1 d
CNOT f d
CNOT e d
CNOT h c
CNOT g c
CNOT e b
S* f
S* g
H f
CNOT h c
CNOT 1 e
CNOT g f
T* f
T h
T* c
T* e
CNOT g f
CNOT 1 e
CNOT h c
H h
S h
H b
CNOT f b
CNOT g b
T* e
T f
T b
CNOT g b
CNOT e c
H g
CNOT h g
T* c
T* g
CNOT h g
CNOT e c
H e
T* b
CNOT f b
H f
CNOT c a
CNOT e a
CNOT h a
CNOT c b
CNOT d b
CNOT f b
CNOT h b
CNOT g f
CNOT f h
CNOT a b
T e
T b
T g
T* f
T* a
T h
CNOT a b
CNOT f h
CNOT g f
CNOT h b
CNOT f b
CNOT d b
CNOT c b
CNOT h a
CNOT e a
CNOT c a
S f
S h
S 3
CNOT h 3
S* 3
CNOT h 3
H g
CNOT c b
CNOT d b
CNOT e b
CNOT f b
CNOT h b
T* b
CNOT h b
CNOT f b
CNOT e b
CNOT d b
CNOT c b
S g
CNOT g a
CNOT a f
CNOT a h
CNOT g b
CNOT h g
CNOT g c
CNOT f b
CNOT c d
CNOT b d
CNOT e c
CNOT e c
H e
S* a
CNOT e b
CNOT f b
CNOT h b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT h b
CNOT f b
CNOT e b
S* b
CNOT f e
CNOT h e
S b
S e
CNOT b e
S* e
CNOT b e
CNOT h e
CNOT f e
CNOT h f
CNOT 3 f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT 3 f
CNOT h f
S* f
CNOT 3 h
S f
S h
CNOT f h
S* h
CNOT f h
CNOT 3 h
S* h
S h
S 3
CNOT h 3
S* 3
CNOT h 3
S* 3
CNOT e b
CNOT f b
CNOT h b
CNOT h b
CNOT f b
CNOT e b
CNOT f e
CNOT h e
CNOT h e
CNOT f e
CNOT h f
CNOT 3 f
CNOT 3 f
CNOT h f
CNOT e b
CNOT e c
CNOT f e
CNOT e f
CNOT h f
CNOT a c
CNOT h a
CNOT f h
CNOT g h
CNOT g e
CNOT g c
CNOT b e
CNOT a b
CNOT e a
CNOT b c
CNOT c g
CNOT c f
CNOT b d
X b
CNOT b a
CNOT b e
CNOT a b
CNOT b f
CNOT b h
H h
CNOT c b
CNOT e b
CNOT h b
T h
T* b
CNOT h b
CNOT e b
CNOT c b
CNOT d b
CNOT h b
CNOT d c
CNOT e c
CNOT h c
T b
T* c
CNOT h c
CNOT e c
CNOT d c
CNOT h b
CNOT d b
CNOT e c
CNOT c b
CNOT c d
CNOT c e
CNOT c f
CNOT c g
CNOT a e
CNOT g c
CNOT h b
CNOT h b
H h
Z e
CNOT h g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT h g
S* g
S g
S h
CNOT g h
S* h
CNOT g h
CNOT h g
CNOT h g
CNOT h a
CNOT h b
CNOT h d
CNOT f b
CNOT f c
CNOT f h
CNOT e d
CNOT e a
CNOT e b
CNOT e f
H e
CNOT e d
T e
T* d
CNOT e d
CNOT e c
CNOT c d
T* c
T d
CNOT c d
CNOT e c
H e
S e
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S* f
CNOT g f
H h
CNOT g f
H f
CNOT f b
T* b
T g
H g
CNOT g b
CNOT g h
CNOT f g
T f
T* g
T b
T* h
CNOT f g
CNOT g h
CNOT g b
CNOT f b
S g
H f
CNOT h c
CNOT e d
CNOT f d
CNOT 1 d
CNOT c g
T h
T* c
T g
T* d
CNOT c g
CNOT 1 d
CNOT f d
CNOT e d
CNOT h c
S f
H b
H h
CNOT f d
CNOT 1 d
CNOT 1 e
T e
T* d
CNOT 1 e
CNOT 1 d
CNOT f d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
H 1
CNOT e c
CNOT 1 0
T* c
T* 0
CNOT 1 0
CNOT 0 g
H e
CNOT e a
CNOT g 1
T* a
T* g
T 1
CNOT g 1
CNOT 0 g
CNOT e a
CNOT d a
H 0
CNOT e a
T a
CNOT e a
CNOT d a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT c b
CNOT a d
T b
T a
T* d
CNOT a d
CNOT c b
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
S c
H a
CNOT h a
CNOT 0 h
CNOT a 0
CNOT a h
T a
T h
T* 0
CNOT a h
CNOT a 0
CNOT 0 h
CNOT h a
H 0
T* a
H a
CNOT e a
CNOT 0 g
CNOT 1 g
CNOT 1 0
CNOT a d
T a
T* d
T 0
T* g
CNOT a d
CNOT 1 0
CNOT 1 g
CNOT e a
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT e a
CNOT h d
CNOT h d
CNOT 1 0
CNOT 1 0
H 1
T g
CNOT 0 g
CNOT c b
H e
CNOT e 1
T e
T 1
CNOT e 1
CNOT e b
CNOT f e
CNOT f e
CNOT e b
CNOT c b
CNOT 1 e
CNOT 1 e
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT h c
CNOT f d
CNOT 1 d
CNOT g h
CNOT d e
CNOT c g
T* c
T* h
T g
T d
T e
CNOT c g
CNOT d e
CNOT g h
CNOT 1 d
CNOT f d
CNOT h c
S* f
S* g
H f
T h
H h
CNOT e b
CNOT g f
CNOT c e
CNOT b c
T* b
T* e
T c
T* f
CNOT b c
CNOT c e
CNOT g f
CNOT e b
S h
H b
T f
CNOT f b
CNOT g f
CNOT b g
H e
T e
T g
CNOT b g
CNOT g f
H g
CNOT h g
T* b
T* g
CNOT h g
CNOT f b
H f
CNOT b a
CNOT d a
CNOT e a
CNOT f a
CNOT g f
CNOT f h
T a
T g
T* f
T h
CNOT f h
CNOT g f
CNOT f a
CNOT e a
CNOT d a
CNOT b a
CNOT 3 h
S f
S h
CNOT f h
S* h
CNOT f h
CNOT 3 h
S* h
S* 3
H g
CNOT c a
CNOT e a
CNOT h a
CNOT c b
CNOT d b
CNOT e b
CNOT f b
CNOT h b
T* a
T* b
CNOT h b
CNOT f b
CNOT e b
CNOT d b
CNOT c b
CNOT h a
CNOT e a
CNOT c a
S g
S g
S 3
CNOT g 3
S* 3
CNOT g 3
S* 3
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g b
CNOT c d
CNOT b d
CNOT e c
CNOT e c
CNOT h f
CNOT 3 f
H e
S e
S f
CNOT e f
S* f
Z g
CNOT e f
CNOT 3 f
CNOT h f
CNOT f b
CNOT e f
CNOT e a
CNOT e d
CNOT f h
CNOT f c
CNOT h d
CNOT h b
CNOT h a
H h
CNOT h d
T h
T* d
CNOT h d
CNOT h b
CNOT b d
T* b
T d
CNOT b d
CNOT h b
S a
S a
S e
CNOT a e
S* e
CNOT a e
S b
CNOT e c
CNOT g c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT g c
CNOT e c
S c
CNOT g e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT g e
Z e
S e
S g
CNOT e g
S* g
CNOT e g
S* g
H h
S h
S h
S 3
CNOT h 3
S* 3
CNOT h 3
S* 3
CNOT g c
CNOT a h
CNOT a f
CNOT a e
CNOT a b
CNOT c g
CNOT c e
CNOT b f
CNOT c b
X c
CNOT c d
CNOT e c
CNOT b h
CNOT b e
CNOT b a
X a
CNOT h b
CNOT b h
CNOT f c
CNOT c b
CNOT c d
CNOT c f
CNOT e g
CNOT g a
CNOT a d
CNOT e f
CNOT g e
CNOT g h
CNOT h b
CNOT f c
CNOT h f
CNOT e d
CNOT e g
CNOT f e
CNOT e f
CNOT e c
CNOT e h
H e
CNOT e d
T e
T* d
CNOT e d
CNOT e c
CNOT c d
T* c
T d
CNOT c d
CNOT e c
H e
S e
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT f h
T g
T* f
T h
CNOT f h
CNOT g f
S* h
H f
CNOT h g
T f
T* g
CNOT h g
H g
CNOT f b
CNOT g b
CNOT e c
T c
T b
CNOT e c
CNOT g b
S g
H h
CNOT h c
CNOT g f
CNOT h g
T* b
T* f
T* c
T* g
CNOT h g
CNOT g f
CNOT h c
CNOT f b
H f
CNOT g c
CNOT h c
CNOT f d
CNOT 1 d
CNOT 1 e
T c
T e
T* d
CNOT 1 e
CNOT 1 d
CNOT f d
CNOT h c
CNOT g c
S f
H b
CNOT g d
CNOT 0 d
T h
T* d
CNOT 0 d
CNOT g d
H h
CNOT e d
CNOT f d
CNOT 1 d
T* d
CNOT 1 d
CNOT f d
CNOT e d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
H 1
CNOT 0 g
CNOT e c
H e
CNOT 1 g
CNOT 1 0
T g
T* 0
CNOT 1 0
CNOT d a
CNOT 1 g
CNOT 0 g
CNOT d a
H 0
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT c b
CNOT e c
CNOT b c
T b
T e
T* c
CNOT b c
CNOT e c
CNOT c b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
S* c
S c
S 3
CNOT c 3
S* 3
CNOT c 3
S* 3
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
H 0
CNOT h a
CNOT 1 0
T a
T 0
CNOT 1 0
CNOT h a
H a
CNOT 0 g
CNOT 1 g
T* g
CNOT 1 g
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
H 1
CNOT a d
T a
T* d
CNOT a d
CNOT 0 g
CNOT e a
CNOT h d
CNOT h d
H e
CNOT 1 f
T e
T f
CNOT 1 f
CNOT e b
CNOT 1 e
CNOT 1 e
CNOT e b
CNOT c b
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT e b
CNOT g c
CNOT h c
CNOT e d
CNOT f d
CNOT 1 d
T b
T h
T c
T d
CNOT 1 d
CNOT f d
CNOT e d
CNOT h c
CNOT g c
CNOT e b
CNOT c b
S* f
S* g
H f
CNOT e c
CNOT g d
CNOT 0 d
CNOT h e
CNOT h g
CNOT c e
T* c
T* e
T* g
T d
CNOT c e
CNOT h g
CNOT h e
CNOT 0 d
CNOT g d
CNOT e c
H h
CNOT e b
CNOT 1 e
T* b
T* e
CNOT 1 e
CNOT e b
S h
H b
CNOT f b
CNOT g b
CNOT g f
T* f
T b
CNOT g f
CNOT g b
H g
T* b
T f
T g
H e
CNOT f b
H f
CNOT c a
CNOT e a
CNOT h a
CNOT c b
CNOT d b
CNOT e b
CNOT f b
CNOT h b
CNOT g f
CNOT h g
CNOT f h
T* f
T* a
T* b
T* g
T h
CNOT f h
CNOT h g
CNOT g f
CNOT h b
CNOT f b
CNOT e b
CNOT d b
CNOT c b
CNOT h a
CNOT e a
CNOT c a
S f
H g
CNOT b a
CNOT d a
CNOT e a
CNOT f a
T e
T a
CNOT f a
CNOT e a
CNOT d a
CNOT b a
S g
CNOT g a
CNOT a f
CNOT a h
CNOT g b
CNOT h g
CNOT g c
CNOT f b
CNOT c d
CNOT b d
CNOT e c
CNOT e c
H e
S e
CNOT e h
CNOT f d
CNOT e f
CNOT f e
CNOT c f
CNOT e c
CNOT c b
CNOT h c
CNOT b h
X b
CNOT g h
CNOT g f
CNOT g e
CNOT a d
X a
CNOT g a
CNOT e g
CNOT c d
CNOT f c
CNOT h b
X c
CNOT a b
CNOT b a
CNOT b e
CNOT b h
CNOT h c
CNOT c h
CNOT a b
CNOT a h
CNOT e g
CNOT g d
CNOT g e
CNOT g f
CNOT g h
CNOT e h
CNOT h b
CNOT h d
CNOT h e
CNOT h f
H f
CNOT f g
T f
T* g
CNOT f g
CNOT f a
CNOT a g
T* a
T g
CNOT a g
CNOT f a
H f
CNOT f a
CNOT f g
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
H f
S f
CNOT f h
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT f h
T g
T* f
T h
CNOT f h
CNOT g f
S* f
S* h
H f
CNOT h g
T f
T* g
CNOT h g
H g
CNOT f b
CNOT 1 e
T* b
T e
CNOT 1 e
S g
H h
CNOT g b
CNOT h c
CNOT g f
T* f
T b
T* c
CNOT g f
CNOT h c
CNOT g b
CNOT f b
H f
CNOT g c
CNOT h c
CNOT g d
CNOT 0 d
CNOT f e
CNOT g e
CNOT 0 e
CNOT 1 e
CNOT g f
CNOT 0 f
CNOT 1 f
CNOT h g
CNOT d e
CNOT d f
T h
T* g
T c
T* d
T* f
T* e
CNOT d f
CNOT d e
CNOT h g
CNOT 1 f
CNOT 0 f
CNOT g f
CNOT 1 e
CNOT 0 e
CNOT g e
CNOT f e
CNOT 0 d
CNOT g d
CNOT h c
CNOT g c
S f
H b
H h
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
CNOT 0 g
H 1
CNOT 1 0
T* 0
CNOT 1 0
CNOT 1 g
CNOT 1 g
CNOT e c
H e
CNOT d a
CNOT e a
CNOT 1 g
T a
T g
CNOT 1 g
CNOT 0 g
CNOT e a
CNOT d a
H 0
CNOT e a
T* a
CNOT e a
H a
CNOT h 0
CNOT a 0
CNOT a h
T a
T* h
T 0
CNOT a h
CNOT a 0
CNOT h 0
CNOT 0 a
CNOT c b
T b
T* a
CNOT c b
CNOT 0 a
H a
CNOT e a
CNOT a d
T* c
T a
T* d
CNOT a d
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
S c
S 3
CNOT c 3
S* 3
CNOT c 3
S* 3
H a
CNOT 0 a
CNOT a h
T a
T* h
CNOT a h
CNOT 0 a
H 0
CNOT 0 g
CNOT 1 g
CNOT a h
T* a
T h
T* g
CNOT a h
CNOT 1 g
CNOT 0 g
H a
CNOT 1 0
T 0
CNOT 1 0
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT 0 g
H 1
CNOT a d
T a
T* d
CNOT a d
CNOT e a
CNOT h d
CNOT h d
H e
CNOT e b
CNOT 1 f
CNOT b c
T b
T* c
T g
T f
CNOT b c
CNOT 0 g
CNOT 1 f
CNOT e b
S e
S e
S 1
CNOT e 1
S* 1
CNOT e 1
S 1
H b
CNOT f e
CNOT 1 e
T* e
CNOT 1 e
CNOT f e
S b
S 3
CNOT b 3
S* 3
CNOT b 3
S* 3
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
T h
S* f
S* g
H f
CNOT h c
CNOT g f
CNOT g h
CNOT c g
T* f
T* c
T* h
T g
CNOT c g
CNOT g h
CNOT g f
CNOT h c
H h
CNOT f b
CNOT g b
T f
T b
CNOT g b
CNOT f b
S h
CNOT f b
H g
CNOT h g
T* b
T* g
CNOT h g
CNOT f b
H f
CNOT e c
CNOT g f
CNOT f h
T* c
T g
T* f
T h
CNOT f h
CNOT g f
CNOT e c
S f
H g
S* a
CNOT g f
S a
S f
CNOT a f
S* f
CNOT a f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S g
S 3
CNOT g 3
S* 3
CNOT g 3
S* 3
CNOT g f
CNOT g f
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h b
CNOT g c
CNOT f g
CNOT g b
CNOT c d
CNOT b d
CNOT f h
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
S a
S a
S g
CNOT a g
S* g
CNOT a g
Z c
S g
H f
S f
S 3
CNOT f 3
S* 3
CNOT f 3
S* 3
CNOT f g
CNOT f a
H f
CNOT f g
T f
T* g
CNOT f g
CNOT f a
CNOT a g
T* a
T g
CNOT a g
CNOT f a
S* c
S c
S g
CNOT c g
S* g
CNOT c g
S g
H f
S f
CNOT h f
CNOT h e
CNOT h d
CNOT a h
CNOT h b
CNOT g e
CNOT e h
CNOT g f
CNOT g d
CNOT b e
CNOT e g
X e
CNOT c h
CNOT h c
X d
CNOT b d
CNOT b f
CNOT a c
CNOT c a
CNOT c d
CNOT c e
CNOT c h
CNOT e a
CNOT a b
CNOT a c
CNOT a e
CNOT f g
CNOT g a
CNOT a f
CNOT g b
CNOT g d
CNOT g h
CNOT h b
CNOT h c
CNOT f e
CNOT f g
CNOT f b
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
S* a
H f
S f
S f
S 3
CNOT f 3
S* 3
CNOT f 3
S* 3
CNOT f a
CNOT f b
CNOT f h
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h g
CNOT f h
T* e
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S* h
H f
T g
H g
CNOT f b
CNOT g b
CNOT g f
T* f
T b
CNOT g f
CNOT g b
S g
H h
T f
T* b
CNOT f b
H f
CNOT g c
CNOT h c
CNOT f d
CNOT 1 d
CNOT d e
T c
T* d
T* e
CNOT d e
CNOT 1 d
CNOT f d
CNOT h c
CNOT g c
S f
H b
CNOT h c
CNOT h g
T h
T* c
T* g
CNOT h g
CNOT h c
H h
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
CNOT c b
CNOT c b
CNOT 0 g
CNOT e c
H 1
CNOT 1 0
CNOT g 1
T* c
T* g
T 1
T* 0
CNOT g 1
CNOT 1 0
H e
CNOT e a
T* a
CNOT 1 g
CNOT 1 g
CNOT 0 g
CNOT e a
H 0
CNOT d a
CNOT e a
T a
CNOT e a
CNOT d a
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT c b
CNOT a d
T b
T a
T* d
CNOT a d
CNOT c b
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
S c
S 3
CNOT c 3
S* 3
CNOT c 3
S* 3
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
CNOT h a
CNOT 0 h
CNOT a 0
CNOT a 0
CNOT 0 h
H 0
CNOT 0 g
CNOT 1 g
T a
T* g
CNOT 1 g
CNOT h a
H a
CNOT 1 0
T 0
CNOT 1 0
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT 1 g
CNOT 1 g
H 1
CNOT a d
T a
T* d
CNOT a d
CNOT 0 g
CNOT e a
CNOT h d
CNOT h d
CNOT c b
H e
CNOT 1 f
T f
CNOT 1 f
CNOT c b
CNOT 1 e
CNOT f 1
CNOT f 1
CNOT 1 e
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT g c
CNOT h c
CNOT e d
CNOT f d
CNOT 1 d
CNOT h g
T h
T* g
T c
T d
CNOT h g
CNOT 1 d
CNOT f d
CNOT e d
CNOT h c
CNOT g c
S* f
S* g
H f
CNOT e b
CNOT e c
CNOT h e
CNOT 1 h
CNOT e h
CNOT c e
T* b
T* c
T* e
T* h
CNOT c e
CNOT e h
CNOT 1 h
CNOT h e
CNOT e c
CNOT e b
H h
CNOT c b
CNOT e b
CNOT g d
CNOT 0 d
T b
T d
CNOT 0 d
CNOT g d
CNOT e b
CNOT c b
S h
S h
S 3
CNOT h 3
S* 3
CNOT h 3
S* 3
H b
CNOT f b
CNOT g f
CNOT b g
T e
T* b
T* f
T g
CNOT b g
CNOT g f
Z e
H g
CNOT g h
T f
T g
T* h
CNOT g h
CNOT f b
H f
CNOT g f
CNOT f h
T* f
T h
CNOT f h
CNOT g f
S* f
S f
S 3
CNOT f 3
S* 3
CNOT f 3
S* 3
H g
S* a
CNOT g f
S a
S f
CNOT a f
S* f
CNOT a f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S g
S 3
CNOT g 3
S* 3
CNOT g 3
S* 3
CNOT g f
CNOT g f
CNOT g a
CNOT a f
CNOT a h
CNOT h g
CNOT h d
CNOT b d
CNOT g c
CNOT f g
CNOT g d
CNOT c d
CNOT f h
CNOT f a
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
S* a
CNOT e c
CNOT g c
CNOT h c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT h c
CNOT g c
CNOT e c
S c
CNOT g e
CNOT h e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT h e
CNOT g e
S* e
CNOT h g
S e
S g
CNOT e g
S* g
CNOT e g
CNOT h g
S g
S g
S h
CNOT g h
S* h
CNOT g h
S h
H f
S f
CNOT f g
CNOT f e
CNOT h c
CNOT g h
CNOT g f
CNOT g d
CNOT g a
CNOT a f
X d
X f
CNOT f g
CNOT c e
CNOT a c
CNOT a b
CNOT e a
CNOT c h
CNOT a d
CNOT a c
CNOT b h
CNOT b g
CNOT b f
CNOT b d
CNOT b a
CNOT a b
X b
CNOT h b
CNOT b h
CNOT c a
CNOT c b
CNOT c f
CNOT e a
CNOT a d
CNOT a e
CNOT a f
CNOT e g
CNOT e a
CNOT g e
CNOT f h
CNOT h f
H f
CNOT f c
CNOT g c
CNOT h c
T f
T* c
CNOT h c
CNOT g c
CNOT f c
CNOT d c
CNOT f c
CNOT f d
CNOT g d
CNOT h d
T c
T* d
CNOT h d
CNOT g d
CNOT f d
CNOT f c
CNOT d c
S* e
S* g
CNOT h b
CNOT g h
CNOT h g
CNOT h c
CNOT h d
CNOT f c
CNOT f c
H f
S f
CNOT f c
CNOT f d
CNOT f g
CNOT e c
CNOT e d
H e
CNOT e d
T e
T* d
CNOT e d
CNOT e c
CNOT c d
T* c
T d
CNOT c d
CNOT e c
H e
S e
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h g
CNOT f h
T* f
T* g
T h
CNOT f h
CNOT h g
CNOT g f
S* f
S* h
H f
CNOT f b
T* b
T g
H g
CNOT g b
CNOT e c
CNOT g f
T c
T* f
T b
CNOT g f
CNOT e c
CNOT g b
CNOT f b
S g
H h
CNOT h c
T f
T* c
CNOT h c
H f
CNOT g c
CNOT h c
CNOT e d
CNOT f d
CNOT 1 d
CNOT h g
T* g
T c
T* d
CNOT h g
CNOT 1 d
CNOT f d
CNOT e d
CNOT h c
CNOT g c
S f
H b
T h
H h
CNOT f d
CNOT 1 d
CNOT 1 e
T e
T* d
CNOT 1 e
CNOT 1 d
CNOT f d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
X e
H 1
CNOT 1 0
T* 0
CNOT 1 0
CNOT 0 g
CNOT e c
H e
CNOT e a
CNOT g 1
CNOT a d
T* a
T d
T* g
T 1
CNOT a d
CNOT g 1
CNOT e a
CNOT d a
CNOT 0 g
CNOT d a
H 0
H a
CNOT a 0
T a
T* 0
CNOT a 0
CNOT h a
CNOT a 0
T* a
T 0
CNOT a 0
CNOT h a
H a
CNOT e a
CNOT c b
CNOT a d
T b
T a
T* d
CNOT a d
CNOT c b
CNOT e a
H e
CNOT e b
T e
T* b
CNOT e b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
CNOT 3 2
S c
S 2
CNOT c 2
S* 2
CNOT c 2
CNOT 3 2
S* 2
S 2
S 3
CNOT 2 3
S* 3
CNOT 2 3
S* 3
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
H 0
CNOT h a
CNOT 0 g
CNOT 1 g
CNOT 1 0
T a
T 0
T* g
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT h a
H a
CNOT e a
T a
CNOT e a
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT e a
CNOT h d
CNOT h d
CNOT 0 g
H 1
CNOT d a
CNOT e a
CNOT 1 f
T* a
T g
T f
CNOT 1 f
CNOT e a
CNOT d a
CNOT 0 g
H e
CNOT e b
CNOT b c
T b
T* c
CNOT b c
CNOT e b
CNOT e c
CNOT f e
CNOT 1 e
CNOT 1 e
CNOT f e
CNOT e c
X e
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT h c
CNOT e d
CNOT f d
CNOT 1 d
T* c
T d
CNOT 1 d
CNOT f d
CNOT e d
CNOT h c
S* f
S* g
H f
CNOT g c
CNOT h c
CNOT h g
T f
T h
T* g
T c
CNOT h g
CNOT h c
CNOT g c
H h
CNOT 1 e
T* e
CNOT 1 e
S h
H b
CNOT e c
T* e
T* c
CNOT e c
H e
CNOT c a
CNOT e a
CNOT h a
CNOT f b
CNOT g b
CNOT g f
T e
T* f
T b
T* a
CNOT g f
CNOT g b
CNOT h a
CNOT e a
CNOT c a
CNOT g f
CNOT g f
H g
T* b
T g
CNOT f b
H f
CNOT c b
CNOT d b
CNOT e b
CNOT f b
CNOT h b
CNOT g f
CNOT h g
CNOT f h
T* f
T* b
T* g
T h
CNOT f h
CNOT h g
CNOT g f
CNOT h b
CNOT f b
CNOT e b
CNOT d b
CNOT c b
S* a
CNOT f c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT f c
S* c
S c
S f
CNOT c f
S* f
CNOT c f
CNOT 3 2
S f
S 2
CNOT f 2
S* 2
CNOT f 2
CNOT 3 2
S* 2
S 2
S 3
CNOT 2 3
S* 3
CNOT 2 3
S* 3
H g
CNOT b a
CNOT d a
CNOT e a
CNOT f a
T a
CNOT f a
CNOT e a
CNOT d a
CNOT b a
S g
CNOT g a
CNOT a f
CNOT a h
CNOT g b
CNOT h c
CNOT g c
CNOT f b
CNOT c d
CNOT b d
CNOT e c
CNOT e c
H e
S e
S* f
CNOT e a
CNOT e d
CNOT e c
CNOT f d
CNOT f c
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f c
CNOT c d
T* c
T d
CNOT c d
CNOT f c
H f
S f
S f
S 3
CNOT f 3
S* 3
CNOT f 3
S* 3
CNOT h f
CNOT c d
CNOT c b
CNOT h c
CNOT f h
CNOT g f
CNOT g e
CNOT g b
CNOT g a
CNOT e g
CNOT a f
CNOT a e
CNOT a d
CNOT e a
CNOT c f
X c
CNOT c a
CNOT b h
CNOT h b
X g
CNOT a d
CNOT a b
X b
CNOT d a
CNOT a c
CNOT b a
CNOT c e
CNOT c f
CNOT d c
CNOT d g
CNOT b e
CNOT b g
CNOT b h
CNOT c a
CNOT c h
CNOT a e
CNOT f g
CNOT g a
CNOT a f
H f
CNOT f d
CNOT g d
CNOT h d
T f
T* d
CNOT h d
CNOT g d
CNOT f d
CNOT f b
CNOT g d
CNOT h d
CNOT b d
T* b
T d
CNOT b d
CNOT h d
CNOT g d
CNOT f b
CNOT g h
CNOT h d
CNOT f b
CNOT f b
H f
S* d
S d
S f
CNOT d f
S* f
CNOT d f
CNOT f a
CNOT f b
CNOT f d
H d
CNOT d c
T d
T* c
CNOT d c
CNOT d b
CNOT b c
T* b
T c
CNOT b c
CNOT d b
S* a
CNOT f g
CNOT f h
CNOT d b
CNOT d b
H d
S d
CNOT a h
H a
CNOT a d
T a
T* d
CNOT a d
CNOT c a
CNOT a d
T* a
T d
CNOT a d
CNOT c a
S* h
CNOT c a
CNOT c a
CNOT g f
CNOT h f
H a
CNOT 1 e
T* e
S a
S f
CNOT a f
S* f
CNOT a f
S* f
CNOT h f
CNOT g f
CNOT h g
CNOT h g
CNOT a h
CNOT b d
CNOT c d
CNOT g b
CNOT f g
CNOT g c
CNOT h b
CNOT h g
CNOT a h
CNOT a f
CNOT g a
H g
CNOT g f
CNOT h f
CNOT h g
T* g
T f
CNOT h g
CNOT h f
CNOT g f
S* f
CNOT g f
H h
CNOT h c
T* f
T g
T* c
CNOT h c
CNOT g f
H g
CNOT h g
T h
T* g
CNOT h g
S g
H f
CNOT f b
CNOT b g
T f
T* b
T g
CNOT b g
CNOT f b
H b
CNOT g c
CNOT h c
CNOT g f
T* f
T c
CNOT g f
CNOT h c
CNOT g c
CNOT g d
CNOT 0 d
H f
T* d
S f
CNOT g f
CNOT 0 f
CNOT 1 f
CNOT 1 f
CNOT 0 f
CNOT g f
CNOT 1 e
CNOT 0 d
CNOT g d
CNOT e d
CNOT f d
CNOT f d
CNOT e d
CNOT h c
CNOT h c
H h
CNOT f d
CNOT 1 d
CNOT d e
T* d
T e
CNOT d e
CNOT 1 d
CNOT f d
S h
CNOT d h
CNOT d g
CNOT d f
CNOT a d
H 1
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT 0 g
CNOT e c
H e
CNOT e a
CNOT 0 g
H 0
CNOT a d
T* c
T* a
T d
CNOT a d
CNOT e a
H a
CNOT h 0
CNOT a 0
CNOT a h
T a
T* h
T 0
CNOT a h
CNOT a 0
CNOT h 0
CNOT 0 a
CNOT c b
T b
T* a
CNOT 0 a
H a
CNOT e a
CNOT a d
T a
T* d
CNOT a d
CNOT e a
H e
CNOT c b
CNOT e b
T e
T* b
CNOT e b
CNOT c b
CNOT e c
CNOT e c
CNOT c b
CNOT e c
H e
CNOT e a
CNOT a d
T* a
T d
CNOT a d
CNOT e a
S c
H a
CNOT 0 h
CNOT a h
CNOT a 0
T* a
T 0
T* h
CNOT a 0
CNOT a h
CNOT 0 h
H 0
CNOT h a
CNOT 1 0
T a
T 0
CNOT 1 0
CNOT h a
H a
CNOT e a
CNOT 0 g
CNOT g 1
CNOT a d
T a
T* d
T* 0
T g
T* 1
CNOT a d
CNOT g 1
CNOT e a
S* a
CNOT h d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT h d
S* d
S d
S h
CNOT d h
S* h
CNOT d h
S* h
CNOT e a
CNOT e a
CNOT h d
CNOT h d
CNOT c b
H e
CNOT e b
H 1
CNOT 1 f
CNOT b c
T* b
T c
T f
CNOT b c
CNOT 1 f
CNOT 0 g
CNOT e b
CNOT c b
CNOT e b
CNOT f e
CNOT 1 e
CNOT 1 e
CNOT f e
CNOT e b
CNOT 3 2
H b
S b
S 2
CNOT b 2
S* 2
CNOT b 2
S* c
S c
S 2
CNOT c 2
S* 2
CNOT c 2
CNOT 3 2
CNOT a d
CNOT d f
CNOT d g
CNOT d h
H h
CNOT h c
CNOT e d
CNOT f d
CNOT 1 d
T* c
T* d
CNOT 1 d
CNOT f d
CNOT e d
CNOT h c
S* f
S* g
H f
CNOT f b
CNOT g b
CNOT g c
CNOT h c
CNOT h g
T b
T h
T* g
T c
CNOT h g
CNOT h c
CNOT g c
CNOT g b
H h
CNOT e c
CNOT g f
T c
T* b
T* f
CNOT g f
CNOT e c
CNOT f b
S h
S h
S 3
CNOT h 3
S* 3
CNOT h 3
S* 3
CNOT f b
H g
CNOT h g
T f
T* g
CNOT h g
CNOT f b
H f
CNOT g f
CNOT f h
T g
T* f
T h
CNOT f h
CNOT g f
S* b
CNOT d c
CNOT f c
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
CNOT f c
CNOT d c
S* c
CNOT f d
CNOT h d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT h d
CNOT f d
S* d
CNOT h f
S d
S f
CNOT d f
S* f
CNOT d f
CNOT h f
CNOT 2 h
CNOT 3 h
S f
S h
CNOT f h
S* h
CNOT f h
CNOT 3 h
CNOT 2 h
S* h
S* 2
S 2
S 3
CNOT 2 3
S* 3
CNOT 2 3
S* 3
H g
S* a
S a
S g
CNOT a g
S* g
CNOT a g
CNOT g a
CNOT a f
CNOT g b
CNOT a g
H a
CNOT b a
CNOT d a
CNOT f a
CNOT g c
CNOT h c
CNOT e 1
CNOT a c
T* e
T a
T* c
T 1
CNOT a c
CNOT e 1
CNOT h c
CNOT g c
CNOT f a
CNOT d a
CNOT b a
S* f
CNOT h g
CNOT g c
CNOT f b
CNOT c d
CNOT b d
CNOT c a
CNOT c a
H d
CNOT a c
T a
T* c
T d
CNOT a c
Z b
Z c
H a
CNOT c b
CNOT d b
T b
CNOT d b
CNOT c b
S a
CNOT 3 2
S a
S 2
CNOT a 2
S* 2
CNOT a 2
CNOT 3 2
S* 2
S 2
S 3
CNOT 2 3
S* 3
CNOT 2 3
S* 3
H 2
CNOT d b
CNOT d c
CNOT 2 h
T* b
T* c
T h
CNOT 2 h
CNOT d c
CNOT d b
CNOT f a
CNOT a h
CNOT d b
CNOT d b
CNOT c b
H d
S a
CNOT d b
CNOT h b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT h b
CNOT d b
S* b
CNOT h d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT h d
Z d
S d
S h
CNOT d h
S* h
CNOT d h
S h
CNOT d b
CNOT h b
CNOT h b
CNOT d b
CNOT c b
CNOT d c
CNOT h c
CNOT h c
CNOT d c
CNOT h d
CNOT h d
CNOT f d
CNOT f b
H f
CNOT f d
T f
T* d
CNOT f d
CNOT f b
CNOT b d
T* b
T d
CNOT b d
CNOT f b
H f
T 2
S f
CNOT h d
CNOT g h
CNOT a f
CNOT g a
CNOT f g
CNOT c a
CNOT b a
CNOT a e
CNOT c h
CNOT c f
CNOT d a
CNOT a c
CNOT b g
X b
CNOT b h
CNOT a b
CNOT d g
CNOT e f
CNOT d e
X f
CNOT a d
X a
CNOT g a
CNOT a g
CNOT g b
CNOT b c
CNOT b g
CNOT e g
CNOT g b
CNOT g e
CNOT f e
CNOT f c
CNOT e h
CNOT h e
CNOT h f
CNOT h g
CNOT a c
CNOT b c
CNOT c h
H c
CNOT c b
T c
T* b
T* h
CNOT c b
CNOT c a
CNOT a b
T* a
T b
T* 1
CNOT a b
CNOT c a
Z d
S d
S 3
CNOT d 3
S* 3
CNOT d 3
S* g
S 3
H c
S c
CNOT f a
CNOT g f
H g
CNOT g a
T* a
CNOT g a
S* b
S b
S f
CNOT b f
S* f
CNOT b f
S* f
CNOT f b
CNOT f c
CNOT g a
CNOT g a
H b
CNOT b a
CNOT f b
CNOT g b
CNOT g f
CNOT a b
T* a
T g
T* f
T b
CNOT a b
CNOT g f
CNOT g b
CNOT f b
CNOT b a
S b
S c
CNOT b c
S* c
CNOT b c
H g
CNOT b a
CNOT c a
T a
CNOT c a
CNOT b a
S g
CNOT h g
CNOT h f
X e
CNOT b a
CNOT b a
H a
CNOT 2 d
T* d
CNOT 2 d
S g
H 1
CNOT 2 e
T a
T* e
CNOT 2 e
S* 1
H 2
CNOT h a
T* a
H 1
CNOT 1 2
T 1
T* 2
CNOT 1 2
CNOT 1 f
CNOT f 2
T* f
T 2
CNOT f 2
CNOT 1 f
H 1
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
S* 0
H 0
CNOT 0 1
T 0
T* 1
CNOT 0 1
CNOT 0 g
CNOT g 1
T* g
T 1
CNOT g 1
CNOT 0 g
CNOT 0 g
CNOT 0 g
H 0
CNOT 0 a
CNOT a h
T a
T* h
CNOT a h
CNOT 0 a
S 0
CNOT 0 h
CNOT a 0
CNOT a 0
CNOT 0 h
CNOT h a
H a
CNOT b a
CNOT a c
T* a
T c
CNOT a c
CNOT b a
S a
S c
CNOT a c
S* c
CNOT a c
S* c
H a
CNOT 0 h
T* h
CNOT 0 h
CNOT 0 a
H h
CNOT h c
T h
T* c
CNOT 0 a
CNOT h c
H b
CNOT h b
CNOT b c
CNOT a 0
T a
T* b
T c
T* 0
CNOT a 0
CNOT b c
CNOT h b
S* b
H h
CNOT h a
CNOT 0 h
CNOT a 0
T* a
T* h
T 0
CNOT a 0
CNOT 0 h
CNOT h a
H a
S a
CNOT 3 d
S a
S d
CNOT a d
S* d
CNOT a d
CNOT 3 d
S* d
S d
S 3
CNOT d 3
S* 3
CNOT d 3
S* 3
H 0
CNOT 0 g
CNOT 1 g
T h
T g
CNOT 1 g
CNOT 0 g
S 0
H h
CNOT h b
CNOT 1 0
T h
T* b
T* 0
CNOT 1 0
CNOT h b
CNOT 3 d
CNOT 3 d
CNOT 0 g
H 1
CNOT c b
CNOT h b
CNOT 1 f
CNOT 2 1
CNOT f 2
T b
T* f
T* 1
T 2
CNOT f 2
CNOT 2 1
CNOT 1 f
CNOT h b
CNOT c b
S 1
CNOT 1 f
H 2
CNOT h c
CNOT 2 d
CNOT d e
T* c
T* d
T e
CNOT d e
CNOT 2 d
S 2
CNOT 1 f
CNOT 2 d
CNOT 2 d
CNOT h c
CNOT h b
CNOT h b
H h
T* g
CNOT 0 g
S* e
S e
S h
CNOT e h
S* h
CNOT e h
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S h
X e
CNOT h f
CNOT h g
H g
CNOT g f
T g
T* f
CNOT g f
CNOT g a
CNOT a f
T* a
T f
CNOT a f
CNOT g a
S* c
S c
S f
CNOT c f
S* f
CNOT c f
S* f
H g
S* d
S d
S g
CNOT d g
S* g
CNOT d g
S* e
S e
S g
CNOT e g
S* g
CNOT e g
S g
S g
S 3
CNOT g 3
S* 3
CNOT g 3
S* 3
CNOT f c
H c
CNOT b a
CNOT c a
CNOT g a
T c
T a
CNOT g a
CNOT c a
CNOT b a
CNOT c a
CNOT f a
CNOT g a
CNOT c b
CNOT f b
T* b
T* a
CNOT f b
CNOT c b
CNOT g a
CNOT f a
CNOT c a
CNOT f b
CNOT g f
CNOT f a
CNOT c a
CNOT c a
CNOT h b
CNOT h b
H c
CNOT 2 e
T e
CNOT 2 e
S a
CNOT h b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT h b
S b
S h
CNOT b h
S* h
CNOT b h
S c
CNOT e d
CNOT 3 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 3 d
CNOT e d
S* d
CNOT 3 e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT 3 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
S* h
S* 3
H 3
CNOT c h
CNOT b c
CNOT a c
CNOT h g
CNOT h f
CNOT h e
CNOT e h
CNOT f e
CNOT f c
CNOT g e
CNOT e f
CNOT g b
CNOT e g
CNOT a g
CNOT g a
CNOT a b
X g
CNOT b a
X h
CNOT a d
CNOT a f
CNOT a h
CNOT e b
CNOT b e
CNOT b f
CNOT e h
CNOT h c
CNOT h e
CNOT h f
CNOT c h
H c
CNOT c a
CNOT 3 d
CNOT a b
T c
T* a
T b
T* d
CNOT a b
CNOT 3 d
CNOT c a
S d
CNOT h g
S d
S g
CNOT d g
S* g
CNOT d g
CNOT h g
S* e
S f
S g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
H a
CNOT c b
T* b
T 3
CNOT c b
H c
CNOT 3 c
CNOT c d
T* c
T d
CNOT c d
CNOT 3 c
X e
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 1 f
CNOT 0 g
CNOT 3 2
CNOT e 3
T a
T* g
T* f
T* e
T* 2
T 3
CNOT e 3
CNOT 3 2
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT h a
CNOT 1 g
CNOT 1 0
T* a
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT h a
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 h
T* 0
T h
CNOT 0 h
CNOT 0 a
CNOT a h
T* a
T h
CNOT a h
CNOT 0 a
H 0
CNOT 1 0
T* 0
CNOT 1 0
S 0
CNOT d c
CNOT f c
CNOT 3 c
H a
CNOT 0 g
CNOT 1 g
T g
CNOT 1 g
CNOT 0 g
S a
S c
CNOT a c
S* c
CNOT a c
CNOT 3 c
CNOT f c
CNOT d c
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 1
CNOT f 2
T* f
T* 1
T 2
CNOT f 2
CNOT 2 1
CNOT 1 f
S 1
CNOT 0 g
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* h
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
Z h
S 2
CNOT 1 f
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T* e
T* c
T d
CNOT c d
CNOT 3 c
CNOT 3 d
T 3
T* d
CNOT 2 e
CNOT 3 d
CNOT 3 c
CNOT 3 c
H 3
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
S* 3
H c
CNOT c b
T c
T* b
CNOT c b
CNOT c a
CNOT a b
T* a
T b
CNOT a b
CNOT c a
X g
X e
CNOT c a
CNOT c a
H c
S c
CNOT 3 e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT 3 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
S* 3
H 3
CNOT 0 g
T g
T 3
CNOT 0 g
CNOT c h
CNOT a c
CNOT h f
CNOT h e
CNOT h c
CNOT e h
CNOT b f
CNOT b e
CNOT e b
CNOT a h
CNOT a g
CNOT a f
CNOT d b
CNOT a d
CNOT b d
CNOT d a
X d
CNOT g a
CNOT a g
CNOT h a
CNOT h b
CNOT a c
CNOT b c
CNOT c h
H c
CNOT c a
CNOT 1 f
CNOT a b
T* a
T b
T f
CNOT a b
CNOT 1 f
CNOT c a
S e
S* f
H a
CNOT c b
CNOT 3 d
CNOT 2 e
CNOT 0 g
T c
T* b
T g
T e
T* d
CNOT 0 g
CNOT 2 e
CNOT 3 d
CNOT c b
H c
CNOT 3 c
CNOT c d
T* c
T d
CNOT c d
CNOT 3 c
S* b
CNOT d c
CNOT g c
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
CNOT g c
CNOT d c
CNOT h d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT h d
S* d
CNOT h g
S d
S g
CNOT d g
S* g
CNOT d g
CNOT h g
Z g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
X e
X f
X g
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* b
S b
S 3
CNOT b 3
S* 3
CNOT b 3
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 1 f
CNOT 2 f
CNOT 2 1
CNOT a h
T a
T* h
T* 1
T f
CNOT a h
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 0 g
CNOT 1 g
CNOT 1 0
T b
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
Z b
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT a h
T 0
T* a
T h
CNOT a h
CNOT 0 a
H a
CNOT 0 h
T* h
CNOT 0 h
S* a
CNOT c b
CNOT d b
CNOT g b
CNOT h b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT h b
CNOT g b
CNOT d b
CNOT c b
S* b
CNOT d c
CNOT g c
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
CNOT g c
CNOT d c
S* c
CNOT g d
CNOT h d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT h d
CNOT g d
S* d
CNOT h g
S d
S g
CNOT d g
S* g
CNOT d g
CNOT h g
S* g
S g
S h
CNOT g h
S* h
CNOT g h
S* h
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
CNOT a b
T* a
T b
T* 0
T g
CNOT a b
CNOT 1 0
CNOT 1 g
CNOT 0 g
Z a
S 0
CNOT c b
CNOT d b
CNOT g b
CNOT h b
CNOT h b
CNOT g b
CNOT d b
CNOT c b
CNOT h e
CNOT h e
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* g
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S 1
CNOT 0 g
CNOT 1 f
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S 2
CNOT 2 e
H 3
CNOT 3 c
CNOT 1 f
CNOT c d
T* e
T* f
T* c
T d
CNOT c d
CNOT 1 f
CNOT 3 c
S 3
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT c b
T c
T* b
CNOT c b
CNOT c a
CNOT a b
T* a
T b
CNOT a b
CNOT c a
CNOT c a
X g
X d
CNOT c a
H c
CNOT 3 d
T h
T d
CNOT 3 d
CNOT e d
S* a
CNOT g c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT g c
S* c
CNOT g d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT g d
S* g
Z h
CNOT e d
CNOT c h
CNOT b c
CNOT a c
CNOT h b
CNOT h a
CNOT b d
CNOT d b
CNOT a g
CNOT b g
CNOT g a
CNOT a b
CNOT b g
X a
X e
CNOT a d
CNOT a f
CNOT a h
CNOT b c
CNOT e h
CNOT h b
CNOT h e
CNOT h f
CNOT a c
CNOT b c
CNOT c h
H c
CNOT c a
CNOT 0 g
CNOT b c
CNOT a b
T* a
T* c
T b
T* g
CNOT a b
CNOT b c
CNOT 0 g
CNOT c a
S d
S* e
S f
S g
H a
CNOT 3 d
CNOT 2 e
T c
T e
T* d
CNOT 2 e
CNOT 3 d
H c
CNOT h a
CNOT 3 c
CNOT 1 f
CNOT c d
T* a
T* f
T* c
T d
CNOT c d
CNOT 3 c
CNOT h a
CNOT e d
CNOT h d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT h d
CNOT e d
S* d
CNOT h e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT h e
S* e
S e
S h
CNOT e h
S* h
CNOT e h
S* h
CNOT e d
CNOT h d
CNOT h d
CNOT e d
X e
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 3 2
T h
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S b
CNOT d c
CNOT h c
CNOT 3 c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT 3 c
CNOT h c
CNOT d c
S c
CNOT h d
CNOT 3 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 3 d
CNOT h d
S d
CNOT 3 h
S d
S h
CNOT d h
S* h
CNOT d h
CNOT 3 h
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
S* h
S h
S 3
CNOT h 3
S* 3
CNOT h 3
S 3
H 2
CNOT 2 f
CNOT 2 1
T a
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT a h
T* a
T h
CNOT a h
CNOT 0 a
H a
CNOT 0 h
T* 0
T h
CNOT 0 h
CNOT c b
CNOT d b
CNOT h b
CNOT 3 b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT 3 b
CNOT h b
CNOT d b
CNOT c b
S* b
CNOT d c
CNOT h c
CNOT 3 c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT 3 c
CNOT h c
CNOT d c
S* c
CNOT h d
CNOT 3 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 3 d
CNOT h d
S* d
CNOT 3 h
S d
S h
CNOT d h
S* h
CNOT d h
CNOT 3 h
S* h
S h
S 3
CNOT h 3
S* 3
CNOT h 3
S* 3
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
CNOT c b
CNOT d b
CNOT h b
CNOT 3 b
CNOT 3 b
CNOT h b
CNOT d b
CNOT c b
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* g
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S 1
CNOT 0 g
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* f
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S 2
CNOT 1 f
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T* c
T d
CNOT c d
CNOT 3 c
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT b a
CNOT c a
CNOT 3 d
T c
T a
T 3
T* d
CNOT 3 d
CNOT c a
CNOT b a
H 3
CNOT c a
T* a
CNOT c a
S* a
S a
S 3
CNOT a 3
S* 3
CNOT a 3
H 3
CNOT c b
T* b
X e
CNOT c b
CNOT c a
CNOT c a
H c
CNOT 2 e
T e
T 3
CNOT 2 e
S c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
CNOT c h
CNOT h c
CNOT h b
CNOT a c
CNOT h f
CNOT h e
CNOT e h
CNOT g h
X g
CNOT a g
CNOT a f
X d
CNOT a b
CNOT b a
X b
CNOT a b
CNOT a d
CNOT a e
CNOT a f
CNOT a h
CNOT b e
CNOT h g
CNOT c h
H c
CNOT c a
CNOT 2 e
CNOT a b
T* a
T b
T* e
CNOT a b
CNOT 2 e
CNOT c a
S e
S* f
Z g
H a
CNOT c b
T a
T c
T* b
CNOT c b
H c
CNOT h a
CNOT 3 c
CNOT d 3
CNOT c d
T* a
T* c
T* 3
T d
CNOT c d
CNOT d 3
CNOT 3 c
CNOT h a
S c
S g
CNOT c g
S* g
CNOT c g
S* g
X f
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 1 f
CNOT 3 2
T h
T* f
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 0 g
CNOT 1 0
CNOT g 1
T* g
T* 0
T 1
CNOT g 1
CNOT 1 0
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 h
T 0
T* h
CNOT 0 h
CNOT 0 a
CNOT a h
T* a
T h
CNOT a h
CNOT 0 a
H 0
CNOT 0 g
CNOT 1 g
T g
CNOT 1 g
CNOT 0 g
S 0
CNOT c b
CNOT e b
H a
CNOT 1 0
T* 0
CNOT 1 0
S a
S b
CNOT a b
S* b
CNOT a b
CNOT e b
CNOT c b
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S 1
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* f
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S 2
CNOT 1 f
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T* c
T d
CNOT c d
CNOT 3 c
S 3
CNOT 3 c
CNOT 3 c
H c
CNOT 3 a
CNOT c b
T c
T* b
T* g
T a
CNOT 0 g
CNOT c b
CNOT 3 a
CNOT c a
CNOT 3 d
CNOT a b
T* a
T b
T* e
T* d
CNOT a b
CNOT 2 e
CNOT 3 d
CNOT c a
X g
CNOT c a
CNOT c a
H c
S* a
CNOT c b
CNOT d b
CNOT g b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT g b
CNOT d b
CNOT c b
S* b
CNOT d c
CNOT g c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT g c
CNOT d c
CNOT g d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT g d
S* d
S d
S g
CNOT d g
S* g
CNOT d g
S* g
CNOT c b
CNOT d b
CNOT g b
CNOT g b
CNOT d b
CNOT c b
CNOT d c
CNOT g c
CNOT g c
CNOT d c
CNOT g d
CNOT g d
CNOT c h
CNOT h g
CNOT g h
X e
CNOT a b
CNOT b e
CNOT b d
CNOT a h
CNOT b f
CNOT b a
CNOT a b
CNOT d b
CNOT b d
CNOT h b
CNOT h g
CNOT b c
CNOT c h
H c
CNOT c a
CNOT 2 e
CNOT 1 f
CNOT b c
CNOT a b
T* a
T* c
T b
T* h
T* f
T* e
CNOT a b
CNOT b c
CNOT 1 f
CNOT 2 e
CNOT c a
S e
S f
S* g
H a
T c
H c
CNOT 3 c
CNOT c d
T* c
T* d
CNOT c d
CNOT 3 c
X d
X g
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 1 f
CNOT 2 f
CNOT 0 g
CNOT 2 1
T* g
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 1 g
CNOT 1 0
CNOT a h
T a
T* h
T* 0
T g
CNOT a h
CNOT 1 0
CNOT 1 g
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT h 0
CNOT a h
T* a
T 0
T h
CNOT a h
CNOT h 0
CNOT 0 a
CNOT c b
H a
T* 0
S a
S b
CNOT a b
S* b
CNOT a b
CNOT c b
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S 1
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* g
T* 2
T e
CNOT 3 2
CNOT 0 g
CNOT 3 e
CNOT 2 e
S 2
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T* c
T d
CNOT c d
CNOT 3 c
S 3
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT c b
T c
T* b
CNOT c b
CNOT c a
CNOT a b
T* a
T b
CNOT a b
CNOT c a
X d
CNOT c a
CNOT c a
CNOT b a
H c
CNOT c a
CNOT d a
CNOT h a
CNOT e b
CNOT 3 d
CNOT 2 e
CNOT a b
T a
T* b
T* f
T* e
T d
CNOT a b
CNOT 1 f
CNOT 2 e
CNOT 3 d
CNOT e b
CNOT h a
CNOT d a
CNOT c a
S c
CNOT c a
CNOT d a
CNOT d a
CNOT c a
CNOT b a
CNOT c h
CNOT b c
CNOT h g
CNOT h b
CNOT b d
CNOT d b
CNOT a f
CNOT d a
CNOT a d
CNOT d b
X b
X h
CNOT b c
CNOT e h
CNOT a h
CNOT h b
CNOT h e
CNOT h f
CNOT b c
CNOT c h
H c
CNOT c a
CNOT b c
CNOT a b
T* a
T* c
T b
CNOT a b
CNOT b c
CNOT c a
S e
Z f
S g
H a
CNOT 2 e
T c
T* e
H c
CNOT h a
CNOT 3 c
CNOT 0 g
CNOT d 3
CNOT c d
T* a
T* g
T* c
T* 3
T d
CNOT c d
CNOT d 3
CNOT 3 c
CNOT h a
S* c
H 3
CNOT 3 e
CNOT 1 f
CNOT 3 2
T a
T* f
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S b
CNOT 3 d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT 3 d
S d
S d
S 3
CNOT d 3
S* 3
CNOT d 3
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
S 3
H 2
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 1 g
CNOT 1 0
T h
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT h 0
CNOT a h
T* a
T* 0
T h
CNOT a h
CNOT h 0
CNOT 0 a
H a
T 0
S a
CNOT d b
CNOT 3 b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT 3 b
CNOT d b
S* b
CNOT 3 d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT 3 d
S* d
S d
S 3
CNOT d 3
S* 3
CNOT d 3
S* 3
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
CNOT d b
CNOT 3 b
CNOT 3 b
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 1
CNOT f 2
T* f
T* 1
T 2
CNOT f 2
CNOT 2 1
CNOT 1 f
S 1
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S 2
CNOT 1 f
CNOT 2 e
H 3
CNOT e b
CNOT 3 c
CNOT c d
T* e
T* b
T 3
T* c
T d
CNOT c d
CNOT 3 c
CNOT e b
CNOT d b
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT b a
CNOT c a
CNOT 3 d
T a
T* g
T* d
CNOT 0 g
CNOT 3 d
CNOT c a
CNOT b a
H 3
CNOT c b
T c
T* b
CNOT c b
S* a
S a
S 3
CNOT a 3
S* 3
CNOT a 3
H 3
CNOT c a
T* a
CNOT c a
X e
X d
CNOT c a
CNOT c a
H c
CNOT f c
CNOT h c
CNOT 1 c
T c
CNOT 1 c
CNOT h c
CNOT f c
S* b
CNOT d c
CNOT e c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT e c
CNOT e c
CNOT e c
CNOT d c
CNOT c h
CNOT b c
CNOT a c
CNOT h f
CNOT h e
CNOT h b
CNOT e h
CNOT b h
CNOT a d
CNOT b a
X b
CNOT a h
CNOT a c
CNOT d a
X d
CNOT a e
CNOT d b
CNOT b d
CNOT h b
CNOT h g
CNOT b c
CNOT c h
H c
CNOT c a
CNOT 0 g
CNOT b c
CNOT a b
T* a
T* c
T b
T* g
T 3
CNOT a b
CNOT b c
CNOT 0 g
CNOT c a
S b
CNOT h e
S b
S e
CNOT b e
S* e
CNOT b e
CNOT h e
S* e
S e
S h
CNOT e h
S* h
CNOT e h
S* f
S g
S* h
H a
CNOT 3 d
T c
T d
CNOT 3 d
H c
CNOT 3 c
CNOT c d
T a
T* c
T* d
CNOT c d
CNOT 3 c
S b
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
S c
CNOT h d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT h d
S* d
S h
X d
X f
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT h a
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* a
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT h a
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT a h
T 0
T* a
T h
CNOT a h
CNOT 0 a
H a
CNOT 0 h
T* h
CNOT 0 h
S* a
CNOT c b
CNOT h b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT h b
CNOT c b
S* b
CNOT h c
S b
S c
CNOT b c
S* c
CNOT b c
CNOT h c
S* c
S c
S h
CNOT c h
S* h
CNOT c h
S* h
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
CNOT c b
CNOT h b
CNOT h b
CNOT c b
CNOT h e
CNOT h e
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S 1
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* g
T* 2
T e
CNOT 3 2
CNOT 0 g
CNOT 3 e
CNOT 2 e
S 2
CNOT 1 f
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T 3
T* c
T d
CNOT c d
CNOT 3 c
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT b a
CNOT c a
CNOT c b
CNOT 3 d
T* b
T a
T h
T* d
CNOT 3 d
CNOT c b
CNOT c a
CNOT b a
Z h
H 3
CNOT c a
T c
T* a
CNOT c a
S* a
S a
S 3
CNOT a 3
S* 3
CNOT a 3
X e
CNOT a d
X d
CNOT c a
CNOT c a
H c
CNOT e b
CNOT f b
CNOT 1 b
CNOT 2 e
CNOT 1 f
T* f
T* b
T e
CNOT 1 f
CNOT 2 e
CNOT 1 b
CNOT f b
CNOT e b
S c
CNOT 3 d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT 3 d
S d
H 3
CNOT c h
CNOT b c
CNOT h g
CNOT a b
CNOT h b
CNOT b h
CNOT a b
CNOT b c
CNOT a f
CNOT b a
CNOT b f
CNOT b e
CNOT e h
CNOT h b
CNOT h e
CNOT h f
CNOT b c
CNOT c h
H c
CNOT c a
CNOT 0 g
CNOT a b
T c
T* a
T b
T* g
CNOT a b
CNOT 0 g
CNOT c a
S* e
S g
H a
CNOT h a
CNOT c b
T* b
T* a
T 3
CNOT c b
CNOT h a
H c
CNOT 3 c
CNOT 2 e
CNOT d 3
CNOT c d
T e
T* c
T* 3
T d
CNOT c d
CNOT d 3
CNOT 2 e
CNOT 3 c
S c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
X e
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* h
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT d b
CNOT 1 f
CNOT 2 f
CNOT 2 1
T a
T b
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
CNOT d b
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT a h
T* a
T h
CNOT a h
CNOT 0 a
H a
CNOT 0 h
T* 0
T h
CNOT 0 h
S a
S c
CNOT a c
S* c
CNOT a c
S* c
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* g
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S 1
CNOT 0 g
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* f
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S 2
CNOT 1 f
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T* e
T* c
T d
CNOT c d
CNOT 3 c
S 3
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT c b
T c
T* b
CNOT c b
CNOT c a
CNOT a b
T* a
T b
CNOT a b
CNOT c a
X e
X d
CNOT c a
CNOT c a
H c
CNOT 3 a
CNOT 3 d
T a
T d
CNOT 3 d
CNOT 3 a
S c
S d
CNOT c d
S* d
CNOT c d
S* d
CNOT c h
CNOT b c
CNOT a c
CNOT h f
CNOT b e
CNOT h b
CNOT e h
X e
CNOT b f
CNOT a d
CNOT b a
CNOT d b
CNOT a h
CNOT a f
CNOT a e
X c
CNOT b a
CNOT a c
CNOT a b
CNOT a d
CNOT a f
CNOT a g
CNOT a h
CNOT e h
CNOT h b
CNOT h e
CNOT h f
CNOT b c
CNOT c h
H c
CNOT c a
CNOT a b
T c
T* a
T b
CNOT a b
CNOT c a
S* e
S f
S g
H a
CNOT c b
CNOT a h
T a
T* b
T* h
CNOT a h
CNOT c b
H c
CNOT 3 c
CNOT 2 e
CNOT 1 f
CNOT 0 g
CNOT c d
T* g
T* f
T e
T* c
T* d
CNOT c d
CNOT 2 e
CNOT 3 c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
X d
X e
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* b
S b
S 3
CNOT b 3
S* 3
CNOT b 3
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT a h
T b
T* 0
T* a
T h
CNOT a h
CNOT 0 a
H a
CNOT 0 h
T h
CNOT 0 h
S* a
CNOT d c
S a
S c
CNOT a c
S* c
CNOT a c
CNOT d c
S* c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
CNOT 0 g
H 1
CNOT b a
CNOT f a
CNOT 1 a
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* g
T a
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
CNOT 1 a
CNOT f a
S 1
CNOT 0 g
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T a
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
CNOT b a
S 2
CNOT 2 e
H 3
CNOT 3 c
CNOT d 3
CNOT c d
T* e
T* c
T* 3
T d
CNOT c d
CNOT d 3
CNOT 3 c
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT c a
CNOT c b
T* a
T* b
T* h
T 3
CNOT c b
CNOT c a
H 3
CNOT b a
CNOT c a
T c
T a
CNOT c a
CNOT b a
S* a
S a
S 3
CNOT a 3
S* 3
CNOT a 3
CNOT c a
X e
CNOT c a
CNOT 3 e
H c
CNOT c b
CNOT h b
T b
CNOT h b
CNOT c b
S c
S e
CNOT c e
S* e
CNOT c e
CNOT 3 e
H 3
CNOT b a
CNOT c a
CNOT d a
CNOT g a
CNOT h a
CNOT 0 a
T a
T* f
CNOT 1 f
CNOT 0 a
CNOT h a
CNOT g a
CNOT d a
CNOT c a
CNOT b a
CNOT c h
CNOT h b
X c
CNOT h c
CNOT a c
CNOT h f
CNOT h e
CNOT e h
CNOT a h
CNOT a g
CNOT a f
CNOT d b
CNOT d a
CNOT a d
CNOT d a
X b
CNOT b a
CNOT a c
CNOT a e
CNOT a f
CNOT a h
CNOT b g
CNOT h b
CNOT b a
CNOT a c
CNOT b c
CNOT c h
H c
CNOT c b
CNOT 3 d
T c
T* b
T* d
CNOT c b
CNOT c a
CNOT a b
T* a
T b
CNOT a b
CNOT c a
S b
S f
S g
CNOT b a
CNOT b a
CNOT c a
X e
CNOT 3 d
CNOT c a
H c
CNOT 3 c
CNOT c d
T 3
T* c
T d
CNOT c d
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
T* a
T e
CNOT 3 e
CNOT 2 e
S a
S a
S 3
CNOT a 3
S* 3
CNOT a 3
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H a
CNOT h a
CNOT 2 e
CNOT 3 2
T* h
T* a
T* e
T* 2
CNOT 3 2
CNOT 2 e
CNOT h a
H 2
CNOT 1 f
CNOT 2 f
CNOT 2 1
T a
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT h 0
CNOT a h
T* a
T 0
T h
CNOT a h
CNOT h 0
CNOT 0 a
H a
T* 0
S* a
S a
S e
CNOT a e
S* e
CNOT a e
S* e
CNOT f a
CNOT g a
H 0
CNOT 0 g
CNOT 1 0
CNOT g 1
T a
T* g
T* 0
T 1
CNOT g 1
CNOT 1 0
CNOT 0 g
S 0
CNOT g a
CNOT f a
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* a
T* d
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
Z a
Z d
S 1
CNOT 0 g
CNOT 1 f
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S 2
CNOT 2 e
H 3
CNOT b a
CNOT e a
CNOT 3 c
CNOT 1 e
CNOT 1 f
CNOT d 3
CNOT c d
CNOT a e
T* a
T* e
T* f
T* c
T* 3
T d
CNOT a e
CNOT c d
CNOT d 3
CNOT 1 f
CNOT 1 e
CNOT 3 c
CNOT e a
CNOT b a
S 3
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT d a
CNOT g a
CNOT c b
T c
T* b
T* a
CNOT c b
CNOT g a
CNOT d a
CNOT c a
CNOT a b
T* a
T b
CNOT a b
CNOT c a
CNOT c a
CNOT c a
CNOT e d
CNOT f d
H c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
CNOT f d
CNOT e d
CNOT c h
CNOT b a
CNOT a c
CNOT h b
X h
CNOT a h
CNOT b g
CNOT a d
CNOT b d
CNOT d b
CNOT a f
CNOT a e
CNOT b c
CNOT f b
CNOT f a
CNOT a f
X a
CNOT g h
CNOT a c
CNOT h a
CNOT h g
CNOT c h
H c
CNOT c b
CNOT 0 g
T c
T* b
T g
CNOT 0 g
CNOT c b
CNOT c a
CNOT 3 d
CNOT a b
T* a
T b
T* d
CNOT a b
CNOT 3 d
CNOT c a
Z d
S e
H c
CNOT d c
CNOT 3 c
T c
CNOT 3 c
CNOT d c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
H a
CNOT 3 c
CNOT f e
CNOT 2 e
T* e
T* c
CNOT 2 e
CNOT f e
CNOT 3 c
X g
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 3 2
T a
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* h
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
Z h
H 1
CNOT h a
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* a
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT h a
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 a
CNOT a h
T* 0
T* a
T h
CNOT a h
CNOT 0 a
H a
CNOT 0 h
T h
CNOT 0 h
CNOT d b
CNOT e b
CNOT g b
S a
S b
CNOT a b
S* b
CNOT a b
CNOT g b
CNOT e b
CNOT d b
S b
CNOT e d
S b
S d
CNOT b d
S* d
CNOT b d
CNOT e d
S d
S d
S e
CNOT d e
S* e
CNOT d e
S e
S* g
H 0
CNOT b a
CNOT 0 g
CNOT 1 g
CNOT 1 0
T a
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
CNOT 0 g
H 1
CNOT 1 f
CNOT 2 1
CNOT f 2
T* g
T* f
T* 1
T 2
CNOT f 2
CNOT 2 1
CNOT 1 f
S 1
CNOT 0 g
CNOT 1 f
CNOT 1 f
CNOT b a
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T a
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S 2
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T* e
T* c
T d
CNOT c d
CNOT 3 c
S* d
S d
S 3
CNOT d 3
S* 3
CNOT d 3
CNOT 2 e
CNOT 3 c
CNOT 3 c
H c
CNOT c b
CNOT g f
CNOT c f
CNOT b f
T c
T* b
T* f
CNOT b f
CNOT c f
CNOT g f
CNOT c b
CNOT c a
CNOT 1 g
CNOT a b
T* a
T b
T* g
CNOT a b
CNOT 1 g
CNOT c a
CNOT c a
X g
X f
CNOT c a
H c
S c
S g
CNOT c g
S* g
CNOT c g
S* g
CNOT c h
CNOT h a
CNOT b c
CNOT b a
X c
CNOT h g
CNOT g h
CNOT f a
CNOT a f
CNOT b f
X f
CNOT f b
CNOT b e
CNOT a e
X g
CNOT a g
CNOT f h
CNOT h a
CNOT h b
CNOT h f
CNOT a c
CNOT b c
CNOT c h
H c
CNOT c b
T c
T* b
CNOT c b
CNOT c a
CNOT a b
T* a
T b
CNOT a b
CNOT c a
S b
S* g
H c
CNOT 3 c
T* c
CNOT 3 c
S* c
CNOT e d
CNOT f d
CNOT g d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT g d
CNOT f d
CNOT e d
S* d
CNOT f e
CNOT g e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT g e
CNOT f e
S* e
CNOT g f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S* g
H a
CNOT d c
CNOT 3 c
T c
CNOT 3 c
CNOT d c
CNOT e d
CNOT f d
CNOT g d
CNOT g d
CNOT f d
CNOT e d
X f
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 2
CNOT e 3
T* e
T* 2
T 3
CNOT e 3
CNOT 3 2
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT h a
CNOT 1 f
CNOT 2 f
CNOT 0 g
CNOT 2 1
T* a
T* g
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
CNOT h a
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 h
T 0
T* h
CNOT 0 h
CNOT 0 a
CNOT a h
T* a
T h
CNOT a h
CNOT 0 a
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T a
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
H 1
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S 1
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 0 g
CNOT 3 2
T* g
T* 2
T e
CNOT 3 2
CNOT 0 g
CNOT 3 e
CNOT 2 e
S 2
CNOT 1 f
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T h
T* c
T d
CNOT c d
CNOT 3 c
S* d
S d
S 3
CNOT d 3
S* 3
CNOT d 3
Z h
CNOT 3 c
CNOT 3 c
H c
T c
T* e
CNOT 2 e
X g
X f
CNOT h a
CNOT h a
H a
CNOT c a
CNOT b c
CNOT a b
T* a
T* c
T b
CNOT a b
CNOT b c
CNOT c a
H c
S c
CNOT c a
CNOT f a
CNOT g a
CNOT g a
CNOT f a
CNOT c a
CNOT c h
X b
X c
CNOT b a
CNOT a c
CNOT h f
CNOT h b
CNOT f h
CNOT e g
CNOT e b
X f
CNOT b a
CNOT b e
CNOT b f
CNOT g h
CNOT a c
CNOT h a
CNOT h g
CNOT c h
H c
CNOT c b
CNOT 1 g
T c
T* b
T g
CNOT 1 g
CNOT c b
CNOT c a
CNOT 2 e
CNOT a b
T* a
T b
T* e
CNOT a b
CNOT 2 e
CNOT c a
S b
S e
H c
CNOT 3 c
CNOT a b
T a
T* b
T* c
CNOT a b
CNOT 3 c
S c
S d
CNOT c d
S* d
CNOT c d
S* d
H a
CNOT d c
CNOT 3 c
T c
CNOT 3 c
CNOT d c
X g
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 1 f
CNOT 3 2
T* f
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 2 f
CNOT 0 g
CNOT 2 1
T* g
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 h
T 0
T* h
CNOT 0 h
CNOT 0 a
CNOT a h
T* a
T h
CNOT a h
CNOT 0 a
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
S 0
H 1
CNOT h a
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* a
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S 1
CNOT 1 f
H 2
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S 2
CNOT 1 f
CNOT 2 e
H 3
CNOT 3 c
CNOT c d
T* c
T d
CNOT c d
CNOT 3 c
S* d
S d
S 3
CNOT d 3
S* 3
CNOT d 3
CNOT h a
CNOT 3 c
CNOT 3 c
H c
CNOT c b
T a
T* b
T* e
CNOT 2 e
X g
X e
H a
CNOT b a
CNOT c b
CNOT 0 g
CNOT a b
T a
T c
T* b
T g
CNOT a b
CNOT 0 g
CNOT c b
CNOT b a
CNOT a b
CNOT a b
CNOT c b
H c
T a
T h
S* c
CNOT f e
CNOT g e
S c
S e
CNOT c e
S* e
CNOT c e
CNOT g e
CNOT f e
S* e
CNOT g f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S* g
CNOT f e
CNOT g e
CNOT g e
CNOT f e
CNOT g f
CNOT g f
CNOT c h
CNOT h a
CNOT a c
CNOT h g
CNOT g h
CNOT b g
CNOT b f
CNOT b e
CNOT e a
X e
CNOT e b
CNOT f h
CNOT h a
CNOT h b
CNOT h f
CNOT h g
CNOT a c
CNOT c h
H c
CNOT c a
CNOT f e
CNOT g e
CNOT 1 g
CNOT e g
CNOT c e
CNOT b g
CNOT a e
CNOT a b
T c
T* a
T b
T e
T* g
CNOT a b
CNOT a e
CNOT b g
CNOT c e
CNOT e g
CNOT 1 g
CNOT g e
CNOT c a
S d
CNOT g e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT g e
CNOT f e
S e
CNOT g f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT g f
S f
S f
S g
CNOT f g
S* g
CNOT f g
Z g
H a
CNOT c b
CNOT 1 f
T* b
T f
CNOT 1 f
CNOT c b
H c
CNOT 3 c
CNOT 2 e
CNOT c d
T* e
T* c
T d
CNOT c d
CNOT 2 e
CNOT 3 c
S c
CNOT e d
CNOT f d
CNOT g d
S c
S d
CNOT c d
S* d
CNOT c d
CNOT g d
CNOT f d
CNOT e d
S* d
CNOT f e
CNOT g e
S d
S e
CNOT d e
S* e
CNOT d e
CNOT g e
CNOT f e
S* e
CNOT g f
S e
S f
CNOT e f
S* f
CNOT e f
CNOT g f
S* f
S f
S g
CNOT f g
S* g
CNOT f g
S* g
CNOT e d
CNOT f d
CNOT g d
CNOT g d
CNOT f d
CNOT e d
X f
CNOT 3 c
CNOT 3 c
H 3
CNOT 2 e
CNOT 3 e
CNOT 3 2
T* 2
T e
CNOT 3 2
CNOT 3 e
CNOT 2 e
S* e
S e
S 3
CNOT e 3
S* 3
CNOT e 3
H 2
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT 1 f
S* f
S f
S 2
CNOT f 2
S* 2
CNOT f 2
H 1
CNOT 0 g
CNOT 1 0
CNOT g 1
T* g
T* 0
T 1
CNOT g 1
CNOT 1 0
CNOT 0 g
S* g
S g
S 1
CNOT g 1
S* 1
CNOT g 1
H 0
CNOT 0 h
T 0
T* h
CNOT 0 h
CNOT 0 a
CNOT a h
T* a
T h
CNOT a h
CNOT 0 a
H 0
CNOT 0 g
CNOT 1 g
CNOT 1 0
T* 0
T g
CNOT 1 0
CNOT 1 g
CNOT 0 g
CNOT 0 g
H 1
CNOT h a
CNOT 1 f
CNOT 2 f
CNOT 2 1
T* g
T* a
T 0
T* 1
T f
CNOT 2 1
CNOT 2 f
CNOT h a
CNOT 0 g
H 0
T 1
T* f
CNOT 1 f
S 0
CNOT 1 f
H 2
CNOT 2 e
CNOT e 3
T a
T h
T* e
T 3
CNOT e 3
CNOT 2 e
CNOT 1 f
H 1
CNOT 2 3
T 2
T* 3
CNOT 2 3
S 1
H 2
S 2
H 3
CNOT 3 d
T 3
T* d
CNOT 3 d
CNOT 3 c
CNOT c d
T* c
T d
CNOT c d
CNOT 3 c
H 3
S 3
H c
CNOT c b
T* b
CNOT c b
X g
H a
CNOT c a
CNOT a b
T c
T* a
T b
CNOT a b
CNOT c a
H c
CNOT a b
T a
T* b
CNOT a b
CNOT c h
CNOT h b
CNOT a c
CNOT h g
CNOT h f
CNOT h a
CNOT f h
CNOT b a
CNOT a g
CNOT a f
CNOT a e
CNOT a b
CNOT h a
CNOT h b
CNOT h c
CNOT h d
CNOT h e
CNOT h f
CNOT h g
CNOT g h
CNOT h g
CNOT f g
CNOT g f
CNOT e f
CNOT f e
CNOT d e
CNOT e d
CNOT c d
CNOT d c
CNOT b c
CNOT c b
CNOT a b
CNOT b a
END
