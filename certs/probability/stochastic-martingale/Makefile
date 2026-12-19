export OMP_NUM_THREADS := 1
.NOTPARALLEL:
.DELETE_ON_ERROR:

PYTHON ?= python3
STRICT := -std=c11 -O3 -Wall -Wextra -Werror
SAN := -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
KERNEL := csrc/kernel.c csrc/kernel.h
LIB := build/libmartingale.so

.PHONY: all check test verify sanitize bench generate manifest checksums clean
all: $(LIB)

build:
	mkdir -p $@

$(LIB): $(KERNEL) | build
	$(CC) $(STRICT) -fPIC -shared csrc/kernel.c -o $@

build/check: $(KERNEL) csrc/check.c | build
	$(CC) $(STRICT) $(SAN) csrc/kernel.c csrc/check.c -o $@

sanitize: build/check
	./build/check

verify:
	$(PYTHON) -I -B verify.py

test: $(LIB)
	@set -e; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$mode"; \
		$(PYTHON) $$mode generate.py; \
		$(PYTHON) $$mode verify.py; \
		$(PYTHON) $$mode -m unittest discover -s tests; \
		$(PYTHON) $$mode tests/corrupt.py; \
		$(PYTHON) $$mode tests/mutations.py; \
		$(PYTHON) $$mode tests/bench_native.py; \
	done

check: checksums test sanitize

bench: $(LIB)
	$(PYTHON) -I -B tests/bench_native.py --timing

generate:
	$(PYTHON) -I -B generate.py --write

manifest: | build
	git ls-files -z -- . ':!SHA256SUMS' > build/tracked
	xargs -0 sha256sum < build/tracked > SHA256SUMS

checksums: | build
	sha256sum --strict --check SHA256SUMS
	@if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then \
		cut -c67- SHA256SUMS > build/listed && \
		git ls-files -- . ':!SHA256SUMS' | diff -u - build/listed; \
	fi

clean:
	rm -rf build
