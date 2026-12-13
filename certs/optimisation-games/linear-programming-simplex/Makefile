PYTHON ?= python3
CC ?= cc
export OMP_NUM_THREADS := 1
export WEIGHTS := 0

STRICT := -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic
NATIVE := csrc/lp.c csrc/lp.h
SELFTEST := $(NATIVE) csrc/selftest.c

.NOTPARALLEL:
.PHONY: all verify test check parity native sanitize portable bench hashes clean

all: build/liblp.so build/selftest

build:
	mkdir -p $@

build/liblp.so: $(NATIVE) | build
	$(CC) $(STRICT) -fPIC -shared csrc/lp.c -o $@

build/selftest: $(SELFTEST) | build
	$(CC) $(STRICT) csrc/lp.c csrc/selftest.c -o $@

build/portable: $(SELFTEST) | build
	$(CC) $(STRICT) -DLP_PORTABLE csrc/lp.c csrc/selftest.c -o $@

build/sanitize: $(SELFTEST) | build
	$(CC) $(STRICT) -g -fno-omit-frame-pointer -fsanitize=address,undefined \
		-fno-sanitize-recover=all -no-pie csrc/lp.c csrc/selftest.c -o $@

build/bench: $(NATIVE) csrc/bench.c | build
	$(CC) $(STRICT) csrc/lp.c csrc/bench.c -o $@

native: build/selftest
	./build/selftest

portable: build/portable
	./build/portable

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1 ./build/sanitize

bench: build/bench
	./build/bench

verify:
	$(PYTHON) -I -B src/verify.py

test: native build/liblp.so
	$(PYTHON) -I -B -m unittest discover -s tests -v

# Exercise every module as a script. Compare stdout, excluding the test timer on stderr.
parity: build/liblp.so
	@set -eu; for file in src/*.py tests/*.py; do \
		echo "Checking $$file"; \
		$(PYTHON) -I -B "$$file" > build/base.out; \
		$(PYTHON) -I -O -B "$$file" > build/optimized.out; \
		$(PYTHON) -I -B -W error "$$file" > build/strict.out; \
		cmp build/base.out build/optimized.out; \
		cmp build/base.out build/strict.out; \
		cat build/base.out; \
	done

hashes:
	sha256sum -c SHA256SUMS

check: hashes native portable sanitize parity

clean:
	rm -rf build
