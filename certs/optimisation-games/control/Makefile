export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
PYTHON := python3 -I -B
COMMON := -std=c11 -Wall -Wextra -Werror
SOURCES := csrc/control_cert.c csrc/poly.h csrc/state.h

.PHONY: all check bench manifest
all: build/release

build/release: $(SOURCES)
	mkdir -p build
	$(CC) $(COMMON) -O3 $< -o $@

build/san: $(SOURCES)
	mkdir -p build
	$(CC) $(COMMON) -O1 -g1 -no-pie -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all $< -o $@

check: manifest
	$(PYTHON) tests/check.py

manifest:
	sha256sum -c SHA256SUMS

bench: build/release build/san
	$(PYTHON) tests/bench.py
