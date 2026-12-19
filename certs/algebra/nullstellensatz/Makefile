CC ?= cc
WARN = -std=c11 -Wall -Wextra -Werror
FAST = $(WARN) -O3
SAN = $(WARN) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -fno-pie -no-pie
SOURCES = $(wildcard c/*.c)
PY = python3 -I -B -W error
export TMPDIR := $(CURDIR)/build
export OMP_NUM_THREADS := 1
export CUDA_VISIBLE_DEVICES :=
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1
export CC FAST SAN

.PHONY: all check audit benchmark test demo regenerate manifest clean
all: build/verify build/verify-san

build:
	mkdir -p $@

build/verify: $(SOURCES) c/core.h Makefile | build
	$(CC) $(FAST) $(SOURCES) -o $@

build/verify-san: $(SOURCES) c/core.h Makefile | build
	$(CC) $(SAN) $(SOURCES) -o $@

build/arithmetic: tests/arithmetic.c c/core.c c/core.h Makefile | build
	$(CC) $(FAST) tests/arithmetic.c c/core.c -o $@

build/arithmetic-san: tests/arithmetic.c c/core.c c/core.h Makefile | build
	$(CC) $(SAN) tests/arithmetic.c c/core.c -o $@

regenerate: | build
	$(PY) python/generate.py > build/certificates.tmp
	mv build/certificates.tmp corpus/certificates.txt

check: all build/arithmetic build/arithmetic-san
	$(PY) tests/check.py
	$(PY) tests/determinants.py build/verify build/verify-san

audit: all
	$(PY) tests/mutations.py

benchmark: build/verify
	$(PY) tests/benchmark.py

demo:
	$(PY) python/binary64.py

test: check audit demo

manifest:
	git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
	sha256sum -c SHA256SUMS

clean:
	rm -rf build
