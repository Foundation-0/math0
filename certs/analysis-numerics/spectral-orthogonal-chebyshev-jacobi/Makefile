export OMP_NUM_THREADS := 1

PYTHON := python3
CSTD := -std=c11 -Wall -Wextra -Werror -Wpedantic
SOURCES := native/verify.c native/backends.h native/kernels.h
SANITIZE := -DCHECK_RANGES -O1 -g -fno-omit-frame-pointer -no-pie \
            -fsanitize=address,undefined -fno-sanitize-recover=all

.PHONY: check python native sanitize bench regenerate clean
.NOTPARALLEL:

check: python native sanitize

build:
	mkdir -p $@

build/verify: $(SOURCES) Makefile | build
	$(CC) $(CSTD) -O3 -fno-tree-vectorize $< -o $@

build/sanitize: $(SOURCES) Makefile | build
	$(CC) $(CSTD) $(SANITIZE) $< -o $@

python: | build
	sha256sum --check --strict SHA256SUMS
	$(PYTHON) -I -B verify.py > build/plain
	$(PYTHON) -I -O -B verify.py > build/optimized
	$(PYTHON) -I -B -W error verify.py > build/strict
	cmp build/plain build/optimized
	cmp build/plain build/strict
	cat build/plain

native: build/verify
	./build/verify

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize

bench: build/verify
	./build/verify --bench

regenerate:
	$(PYTHON) -I -B -W error verify.py --write

clean:
	rm -rf build
