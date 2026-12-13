export OMP_NUM_THREADS := 1
.NOTPARALLEL:
.PHONY: check exact native sanitize bench regenerate clean

STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SOURCES := native/verify.c native/kernels.h Makefile
SAN := -O1 -g -fno-omit-frame-pointer -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
VERIFY := verify.py --native build/verify

check: exact native sanitize

build:
	mkdir -p build

build/verify: $(SOURCES) | build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize $< -o $@

build/sanitize: $(SOURCES) | build
	$(CC) $(STRICT) $(SAN) $< -o $@

exact: build/verify
	python3 -I -B $(VERIFY) > build/plain.txt
	python3 -I -O -B $(VERIFY) > build/optimized.txt
	python3 -I -B -W error $(VERIFY) > build/strict.txt
	cmp build/plain.txt build/optimized.txt
	cmp build/plain.txt build/strict.txt
	cat build/plain.txt
	sha256sum --strict --check SHA256SUMS

native: build/verify
	./build/verify

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize

bench: build/verify
	./build/verify --bench

regenerate:
	python3 -I -B -W error verify.py --write

clean:
	rm -rf build
