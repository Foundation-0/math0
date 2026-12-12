export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic -Ibuild
FAST := -O3 -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
       -fno-sanitize-recover=all -no-pie
NATIVE := native/engine.c native/kernels.c

.PHONY: check python generate native sanitize bench clean

check: python sanitize bench

# Always verify the checked-in bytes before exporting the native input.
python:
	mkdir -p build
	$(PYTHON) -I -B verify.py --header > build/normal.txt
	$(PYTHON) -I -O -B verify.py > build/optimized.txt
	$(PYTHON) -I -B -W error verify.py > build/warnings.txt
	cmp build/normal.txt build/optimized.txt
	cmp build/normal.txt build/warnings.txt
	cat build/normal.txt

generate:
	$(PYTHON) -I -B -W error verify.py --generate

build/engine: python
	$(CC) $(STRICT) $(FAST) $(NATIVE) -o $@

build/sanitized: python
	$(CC) $(STRICT) $(SAN) $(NATIVE) -o $@

native: build/engine
	./build/engine

sanitize: build/sanitized
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitized

bench: build/engine
	./build/engine --bench

clean:
	rm -rf build
