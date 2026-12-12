# Disable implicit vectorization for a comparable scalar baseline.
STENCIL_FLAGS = -O3 -std=c11 -Wall -Wextra -Werror -fno-tree-vectorize -fPIC

.PHONY: native bench
native: build/libstencil.so

build/libstencil.so: csrc/stencil.c csrc/stencil.h native.mk
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STENCIL_FLAGS) -shared csrc/stencil.c -o $@ $(LDFLAGS)

bench: native
	OMP_NUM_THREADS=1 python3 -I -B tools/benchmark.py --measure
