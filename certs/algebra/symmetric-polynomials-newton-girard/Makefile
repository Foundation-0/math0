export OMP_NUM_THREADS := 1
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
OPT := -O3 -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SRC := native/verify.c
DEPS := $(SRC) native/packed.h Makefile
VERIFY := verify.py --native build/native.txt

.PHONY: check native sanitize python generate bench clean
.NOTPARALLEL:
check: python
	sha256sum --check SHA256SUMS

build:
	mkdir -p $@

build/verify: $(DEPS) | build
	$(CC) $(STRICT) $(OPT) $(SRC) -o $@

build/sanitize: $(DEPS) | build
	$(CC) $(STRICT) $(SAN) $(SRC) -o $@

native: build/verify
	./build/verify
	./build/verify --dump > build/native.txt

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize
	./build/sanitize --dump > build/sanitized.txt

python: native sanitize
	cmp build/native.txt build/sanitized.txt
	python3 -I -B $(VERIFY)
	python3 -I -O -B $(VERIFY)
	python3 -I -B -W error $(VERIFY)

generate:
	python3 -I -B -W error verify.py --generate

bench: build/verify
	./build/verify --bench

clean:
	rm -rf build
