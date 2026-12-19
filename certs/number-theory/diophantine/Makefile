export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export LC_ALL := C
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1:quarantine_size_mb=8
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

CC := gcc
PY := python3 -I -B
FLAGS := -std=c11 -Wall -Wextra -Werror
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
C := $(sort $(wildcard c/*.c))
HEADERS := $(wildcard c/*.h)

.NOTPARALLEL:
.PHONY: all check verify generate replay hashes test mutations bench clean

all: build/check

build:
	mkdir -p build

build/check: $(C) $(HEADERS) | build
	$(CC) $(FLAGS) -O3 $(C) -o $@

build/check-san: $(C) $(HEADERS) | build
	$(CC) $(FLAGS) $(SAN) $(C) -o $@

build/edits.stamp: tests/source_mutants.py $(wildcard tests/*_edits.py) $(C) $(HEADERS) | build
	$(PY) tests/source_mutants.py --instrument
	touch $@

build/mutants: build/edits.stamp
	$(CC) $(FLAGS) -O3 -Ic build/edits/*.c c/natural.c -o $@

build/mutants-san: build/edits.stamp
	$(CC) $(FLAGS) $(SAN) -Ic build/edits/*.c c/natural.c -o $@

generate:
	$(PY) run.py generate --out certs

verify: build/check
	$(PY) run.py verify certs/*.cert
	build/check certs/*.cert

replay:
	$(PY) run.py replay

hashes:
	sha256sum -c SHA256SUMS

test: build/check build/check-san
	$(PY) tests/conformance.py

mutations: build/mutants build/mutants-san
	$(PY) tests/source_mutants.py

check: hashes test mutations

bench: build/check build/check-san
	$(PY) tests/bench.py

clean:
	rm -rf build
