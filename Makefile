CC ?= cc
WARN = -std=c11 -Wall -Wextra -Werror
SAN = -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
PY = python3 -I -B -W error
HEADERS = $(wildcard c/*.h)

export OMP_NUM_THREADS = 1
export CUDA_VISIBLE_DEVICES =
export TMPDIR = $(CURDIR)/build
export ASAN_OPTIONS = detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS = halt_on_error=1:print_stacktrace=1

.PHONY: all check audit test bench regenerate manifest clean
all: build/verify build/verify-san

build:
	mkdir -p $@

build/verify: c/verify.c $(HEADERS) Makefile | build
	$(CC) $(WARN) -O3 $< -o $@

build/verify-san: c/verify.c $(HEADERS) Makefile | build
	$(CC) $(WARN) $(SAN) $< -o $@

build/arithmetic: tests/arithmetic.c c/checked.h c/reader.h Makefile | build
	$(CC) $(WARN) $(SAN) $< -o $@

check: all
	$(PY) tests/run.py parity

test: audit
audit: check build/arithmetic
	CC="$(CC)" CFLAGS="$(WARN) $(SAN)" $(PY) tests/run.py audit

build/measure: tests/measure.c Makefile | build
	$(CC) $(WARN) -O3 $< -o $@

bench: all build/measure
	$(PY) tests/bench.py

regenerate: | build
	$(PY) python/generate.py > build/examples.cert
	mv build/examples.cert corpus/examples.cert

manifest:
	git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
	sha256sum -c SHA256SUMS

clean:
	rm -rf build
