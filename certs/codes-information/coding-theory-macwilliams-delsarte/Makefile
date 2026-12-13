export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT = -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN = -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SOURCES = native/engine.c native/simd.h native/fixtures.h

.NOTPARALLEL:
.PHONY: check python native sanitize mutants bench generate clean

check: python native sanitize mutants

python:
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py
	sha256sum -c SHA256SUMS

generate:
	$(PYTHON) -I -B -W error verify.py --write

native: build/engine
	./build/engine

sanitize: build/engine-san
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/engine-san

mutants:
	$(PYTHON) -I -B -W error mutants.py "$(CC)"

bench: build/engine
	./build/engine --bench

build/engine: $(SOURCES) Makefile | build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize native/engine.c -o $@

build/engine-san: $(SOURCES) Makefile | build
	$(CC) $(STRICT) $(SAN) native/engine.c -o $@

build:
	mkdir -p $@

clean:
	rm -rf build
