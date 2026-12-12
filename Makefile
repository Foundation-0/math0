export OMP_NUM_THREADS := 1
PYTHON := python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all
SOURCES := native/engine.c native/kernels.inc

.PHONY: check verify sanitize bench regenerate clean
.NOTPARALLEL:
check: verify sanitize bench

verify: build/engine
	sha256sum --check --strict SHA256SUMS
	$(PYTHON) -I -B -W error generate.py
	$(PYTHON) -I -B verify.py --native
	$(PYTHON) -I -O -B verify.py --native
	$(PYTHON) -I -B -W error verify.py --native

sanitize: build/sanitize
	ASAN_OPTIONS=halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize

bench: build/engine
	./build/engine --bench

regenerate:
	$(PYTHON) -I -B -W error generate.py --write

build/engine: $(SOURCES) Makefile | build
	$(CC) $(STRICT) -O3 native/engine.c -o $@

build/sanitize: $(SOURCES) Makefile | build
	$(CC) $(STRICT) $(SAN) -no-pie native/engine.c -o $@

build:
	mkdir -p $@

clean:
	rm -rf build
