export OMP_NUM_THREADS := 1
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
NATIVE := native/verify.c native/kernels.h Makefile

.NOTPARALLEL:
.PHONY: check regenerate bench clean

check: build/verify build/sanitize
	sha256sum --check SHA256SUMS
	$(PYTHON) -I -B verify.py --export build/input.txt --test-binary build/verify
	$(PYTHON) -I -O -B verify.py --export build/optimized.txt
	$(PYTHON) -I -B -W error verify.py --export build/warnings.txt --test-binary build/sanitize
	cmp build/input.txt build/optimized.txt
	cmp build/input.txt build/warnings.txt
	./build/sanitize build/input.txt
	./build/verify build/input.txt --bench

build:
	mkdir -p $@

build/verify: $(NATIVE) | build
	$(CC) $(STRICT) -O3 $< -o $@

build/sanitize: $(NATIVE) | build
	$(CC) $(STRICT) $(SAN) $< -o $@

regenerate:
	$(PYTHON) -I -B -W error verify.py --write

bench: build/verify
	$(PYTHON) -I -B verify.py --export build/input.txt
	./build/verify build/input.txt --bench

clean:
	rm -rf build
