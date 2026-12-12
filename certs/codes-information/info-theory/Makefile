PYTHON ?= python3
PY = $(PYTHON) -I -B
WARN = -std=c11 -Wall -Wextra -Werror
SAN = -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
export TMPDIR := $(CURDIR)/build
export OMP_NUM_THREADS := 1
export CUDA_VISIBLE_DEVICES :=
export PYTHONDONTWRITEBYTECODE := 1
HEADERS := $(wildcard c/*.h)

.PHONY: all verify generate test audit benchmark demo manifest clean
all: verify
build:
	mkdir -p build
build/verify: c/verify.c $(HEADERS) Makefile | build
	$(CC) $(WARN) -O3 $< -o $@
build/verify-san: c/verify.c $(HEADERS) Makefile | build
	$(CC) $(WARN) $(SAN) $< -o $@
build/arithmetic: tests/arithmetic.c c/exact.h Makefile | build
	$(CC) $(WARN) $(SAN) -Ic $< -o $@
build/logs: tests/logs.c c/bounds.h c/exact.h Makefile | build
	$(CC) $(WARN) $(SAN) -Ic $< -o $@
generate: | build
	$(PY) python/generate.py > build/new.itc
	mv build/new.itc data/certificates.itc
verify: build/verify build/verify-san
	$(PY) tests/parity.py
audit: verify build/arithmetic
	$(PYTHON) -I -O -B -W error tests/mutations.py
test: audit demo build/logs
	$(PY) tests/logs.py
	$(PY) tests/covers.py
benchmark: verify
	$(PY) tests/benchmark.py
demo:
	$(PY) demo/binary64.py
manifest:
	sha256sum -c SHA256SUMS
clean:
	rm -rf build
