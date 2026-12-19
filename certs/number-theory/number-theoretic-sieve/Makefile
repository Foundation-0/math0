export OMP_NUM_THREADS := 1
export WEIGHTS := 0
.NOTPARALLEL:
.DELETE_ON_ERROR:

PYTHON ?= python3
PY := $(PYTHON) -I -B
STRICT := -std=c11 -O3 -Wall -Wextra -Werror
SANITIZE := -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SOURCES := csrc/kernels.c csrc/kernels.h csrc/vector.inc
LIB := build/libnt.so
HASH_FILES = git ls-files -z -- . ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum

.PHONY: all check verify test adversarial parity sanitize bench regen manifest checksums clean

all: $(LIB)

build:
	mkdir -p build

$(LIB): $(SOURCES) | build
	$(CC) $(STRICT) -fPIC -shared csrc/kernels.c -o $@

build/sanitize: $(SOURCES) csrc/selftest.c | build
	$(CC) $(STRICT) $(SANITIZE) csrc/kernels.c csrc/selftest.c -o $@

verify: $(LIB)
	$(PY) verify.py

test: $(LIB)
	$(PY) -m unittest discover -s tests

adversarial: $(LIB)
	$(PY) tests/mutations.py
	$(PY) tests/corruptions.py

parity: $(LIB)
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags verify.py; \
		$(PYTHON) $$flags -m unittest discover -s tests; \
		$(PYTHON) $$flags tests/mutations.py; \
		$(PYTHON) $$flags tests/corruptions.py; \
		$(PYTHON) $$flags benchmark.py; \
	done

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1 ./build/sanitize

bench: $(LIB)
	$(PY) benchmark.py

regen:
	$(PY) verify.py --write

manifest:
	$(HASH_FILES) > SHA256SUMS

checksums:
	sha256sum --strict -c SHA256SUMS
	@if test -e .git; then $(HASH_FILES) | cmp - SHA256SUMS; fi

check: checksums parity sanitize

clean:
	$(RM) $(LIB) build/sanitize
