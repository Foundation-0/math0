export OMP_NUM_THREADS := 1
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SOURCES := native/verify.c native/lanes.inc

.NOTPARALLEL:
.PHONY: check regenerate bench clean

check: build/verify build/sanitize
	sha256sum -c SHA256SUMS
	$(PYTHON) -I -B generate.py
	$(PYTHON) -I -B verify.py --export build/input.txt --test-binary build/verify
	$(PYTHON) -I -O -B generate.py
	$(PYTHON) -I -O -B verify.py --export build/optimized.txt
	cmp build/input.txt build/optimized.txt
	$(PYTHON) -I -B -W error generate.py
	$(PYTHON) -I -B -W error verify.py --export build/warnings.txt --test-binary build/sanitize
	cmp build/input.txt build/warnings.txt
	./build/sanitize build/input.txt
	./build/verify build/input.txt --bench

build:
	mkdir -p $@

build/verify: $(SOURCES) Makefile | build
	$(CC) $(STRICT) -O3 $< -o $@

build/sanitize: $(SOURCES) Makefile | build
	$(CC) $(STRICT) $(SAN) $< -o $@

regenerate:
	$(PYTHON) -I -B -W error generate.py --write

bench: build/verify
	$(PYTHON) -I -B verify.py --export build/input.txt
	./build/verify build/input.txt --bench

clean:
	rm -rf build
