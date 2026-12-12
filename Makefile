PYTHON ?= python3
export OMP_NUM_THREADS = 1
export ASAN_OPTIONS = detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS = halt_on_error=1:print_stacktrace=1
STRICT = -std=c11 -Wall -Wextra -Werror -Wpedantic -fno-tree-vectorize
FAST = $(STRICT) -O3
SAN = $(STRICT) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SOURCES = native/check.c native/algebra.c native/theorems.c native/counts.c native/kernels.c native/batch.c
HEADERS = native/check.h native/batch.h
INPUTS = certificates build/batch.bin

.PHONY: all check reproduce native sanitise bench mutations clean
all: check

.DELETE_ON_ERROR:

build:
	mkdir -p $@

build/verify: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(FAST) $(SOURCES) -o $@

build/sanitised: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(SAN) $(SOURCES) -o $@

build/batch.bin: oracle.py | build
	mkdir -p build/generated
	$(PYTHON) -I -B oracle.py --write build/generated $@
	diff -r certificates build/generated

reproduce: build/batch.bin
	$(PYTHON) -I -B tests/reproduce.py

native: build/verify build/batch.bin
	build/verify $(INPUTS)

sanitise: build/sanitised build/batch.bin
	build/sanitised $(INPUTS)

bench: build/verify build/batch.bin
	build/verify $(INPUTS) --bench

mutations: build/verify build/sanitised build/batch.bin
	$(PYTHON) -I -B tests/mutations.py "$(CC)" "$(FAST)" "$(SAN)"

check: reproduce native sanitise mutations
	build/verify $(INPUTS) --bench

clean:
	rm -rf build
