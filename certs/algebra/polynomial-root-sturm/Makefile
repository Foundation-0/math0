export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SOURCES := native/kernels.c native/verify.c

.PHONY: check python-check sanitize bench generate clean

check: python-check sanitize bench

python-check:
	sha256sum -c data/SHA256SUMS
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py

build:
	mkdir -p $@

build/native: $(SOURCES) native/kernels.h Makefile | build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize $(SOURCES) -o $@

build/sanitized: $(SOURCES) native/kernels.h Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

bench: build/native
	./build/native data/native.jsonl --bench

sanitize: build/sanitized
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitized data/native.jsonl

generate:
	$(PYTHON) -I -B -W error verify.py --generate

clean:
	rm -f build/native build/sanitized
