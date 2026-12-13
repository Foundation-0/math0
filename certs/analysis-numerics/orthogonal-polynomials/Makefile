export OMP_NUM_THREADS := 1
PYTHON ?= python3
PY := $(PYTHON) -I -B
STRICT := -std=c11 -O3 -Wall -Wextra -Werror
SAN := -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all -no-pie
KERNEL := csrc/kernels.c csrc/kernels.h

.NOTPARALLEL:
.PHONY: all native test verify r4 sanitize bench check regenerate checksums manifest clean
all: native

build:
	mkdir -p build

build/libop.so: $(KERNEL) | build
	$(CC) $(STRICT) -fPIC -shared $< -o $@

build/check build/bench: build/%: csrc/%.c $(KERNEL) | build
	$(CC) $(STRICT) $< csrc/kernels.c -o $@

build/gram: csrc/gram.c | build
	$(CC) $(STRICT) $< -o $@

native: build/libop.so build/gram build/check

build/check-san: csrc/check.c $(KERNEL) | build
	$(CC) $(STRICT) $(SAN) $< csrc/kernels.c -o $@

build/gram-san: csrc/gram.c | build
	$(CC) $(STRICT) $(SAN) $< -o $@

sanitize: build/check-san build/gram-san native
	./build/check-san
	GRAM_SANITIZE=1 $(PY) tests/test_native.py NativeGramTests

bench: build/bench
	./build/bench

verify:
	$(PY) certify.py

regenerate:
	$(PY) certify.py --write

test: native
	./build/check
	$(PY) tests/run.py

r4: test
	$(PYTHON) -I -O -B tests/run.py
	$(PYTHON) -I -B -W error tests/run.py

check: r4 sanitize checksums

manifest:
	git ls-files -z -- . ':!SHA256SUMS' | xargs -0 sha256sum > SHA256SUMS

checksums:
	sha256sum --strict --check SHA256SUMS
	@if test -d .git; then \
	    git ls-files -z -- . ':!SHA256SUMS' | xargs -0 sha256sum | cmp - SHA256SUMS; \
	fi

clean:
	rm -rf build
