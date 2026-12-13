PYTHON ?= python3
PY = $(PYTHON) -I -B
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
CFLAGS ?= -O3
FLAGS = $(CFLAGS) -std=c11 -Wall -Wextra -Werror -fno-tree-vectorize
SOURCES = csrc/kernels.c csrc/kernels.h csrc/simd.inc
HASH_FILES = git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum
.DEFAULT_GOAL := check

.PHONY: native scalar standalone verify test parity drift bench check regen hashes check-hashes clean
native: build/libcerts.so

build:
	mkdir -p $@

build/libcerts.so: $(SOURCES) | build
	$(CC) $(CPPFLAGS) $(FLAGS) -fPIC -shared $< -o $@

build/scalar.so: $(SOURCES) | build
	$(CC) $(CPPFLAGS) $(FLAGS) -fPIC -shared -DAC_SCALAR_ONLY $< -o $@

build/verify: $(SOURCES) csrc/verify.c | build
	$(CC) $(CPPFLAGS) $(FLAGS) $< csrc/verify.c -o $@

scalar: build/scalar.so
	$(PY) -W error src/native.py --scalar-only

standalone: build/verify
	./build/verify

verify: native standalone
	$(PY) src/certificates.py
	$(PY) src/native.py

test: native
	$(PY) -m unittest discover -s tests -p 'test_*.py'

# Compare only stdout. The test runner reports elapsed time on stderr.
parity: native
	@set -eu; for script in src/*.py tests/test_*.py; do \
		echo "Checking $$script in three modes"; \
		$(PYTHON) -I -B "$$script" > build/base.out; \
		$(PYTHON) -I -O -B "$$script" > build/optimized.out; \
		$(PYTHON) -I -B -W error "$$script" > build/strict.out; \
		cmp build/base.out build/optimized.out; \
		cmp build/base.out build/strict.out; \
		cat build/base.out; \
	done

drift:
	$(PY) src/drift.py

bench: native
	$(PY) src/native.py --bench

regen:
	$(PY) src/certificates.py --write

hashes:
	$(HASH_FILES) > SHA256SUMS

check-hashes:
	sha256sum --strict -c SHA256SUMS
	@if test -e .git; then $(HASH_FILES) | cmp - SHA256SUMS; fi

check: check-hashes standalone scalar parity

clean:
	rm -rf build
