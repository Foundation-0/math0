export OMP_NUM_THREADS := 1
PYTHON := python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
OPT := $(STRICT) -O3
SAN := $(STRICT) -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
       -fno-sanitize-recover=all -no-pie
SOURCES := native/verify.c native/scalar.c native/simd.c
OBJECTS := $(patsubst native/%.c,build/%.o,$(SOURCES))
VECTORS := data/native.jsonl

.PHONY: check python native sanitize mutations bench generate clean
.NOTPARALLEL:
check: python sanitize mutations bench

python:
	sha256sum --check SHA256SUMS
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py

build:
	mkdir -p $@

build/%.o: native/%.c native/engine.h | build
	$(CC) $(OPT) -c $< -o $@

build/simd.o: native/lanes.inc

build/verify: $(OBJECTS)
	$(CC) $(OPT) $^ -o $@

build/sanitize: $(SOURCES) native/engine.h native/lanes.inc | build
	$(CC) $(SAN) $(SOURCES) -o $@

native: build/verify
	./build/verify $(VECTORS)

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize $(VECTORS)

mutations: build/verify
	$(PYTHON) -I -B -W error native/mutations.py $(CC) $(OPT)

bench: build/verify
	./build/verify $(VECTORS) --bench

generate:
	$(PYTHON) -I -B -W error verify.py --generate

clean:
	rm -rf build
