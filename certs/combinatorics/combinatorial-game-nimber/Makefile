export OMP_NUM_THREADS := 1
CC ?= cc
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SOURCES := native/engine.c native/main.c
HEADERS := native/engine.h
PY := python3 -I -B

.PHONY: check python native sanitize bench regenerate clean

check: python native sanitize bench

python: | build
	sha256sum --check SHA256SUMS
	$(PY) generate.py --check
	$(PY) verify.py --export build/vectors.txt
	python3 -I -O -B verify.py
	$(PY) -W error verify.py

native: build/nimbers build/rounding python
	build/nimbers --verify build/vectors.txt
	build/nimbers --check build/vectors.txt
	build/rounding

sanitize: build/sanitize build/rounding-san python
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 build/sanitize --check build/vectors.txt
	build/rounding-san

bench: build/nimbers
	build/nimbers --bench

build/nimbers: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 $(SOURCES) -o $@

build/sanitize: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

build/rounding: tests/rounding.c Makefile | build
	$(CC) $(STRICT) -O3 $< -o $@

build/rounding-san: tests/rounding.c Makefile | build
	$(CC) $(STRICT) $(SAN) $< -o $@

build:
	mkdir -p build

regenerate:
	$(PY) generate.py

clean:
	$(RM) build/nimbers build/rounding build/sanitize build/rounding-san build/vectors.txt
