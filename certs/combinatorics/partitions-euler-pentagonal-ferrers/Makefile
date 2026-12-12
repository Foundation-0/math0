export OMP_NUM_THREADS := 1
PYTHON := python3 -I -B
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
OPT := -O3 -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all
SRC := native/main.c native/series.c native/ferrers.c
DEPS := $(SRC) native/engine.h Makefile

.PHONY: check native sanitize python generate bench clean
check: python

build:
	mkdir -p $@

build/verify: $(DEPS) | build
	$(CC) $(STRICT) $(OPT) $(SRC) -o $@

build/sanitize: $(DEPS) | build
	$(CC) $(STRICT) $(SAN) $(SRC) -o $@

native: build/verify
	./build/verify --report build/native.txt

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize --report build/sanitize.txt

python: native sanitize
	cmp build/native.txt build/sanitize.txt
	$(PYTHON) verify.py --native build/native.txt
	python3 -I -O -B verify.py --native build/native.txt
	$(PYTHON) -W error verify.py --native build/native.txt
	sha256sum --check SHA256SUMS

generate:
	$(PYTHON) -W error verify.py --generate

bench: build/verify
	./build/verify --bench

clean:
	rm -rf build
