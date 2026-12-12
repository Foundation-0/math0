.DEFAULT_GOAL := check
.NOTPARALLEL:

export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export PYTHONDONTWRITEBYTECODE := 1
PYTHON ?= python3
REQUIRED := -O3 -std=c11 -Wall -Wextra -Werror -fPIC -shared
LIBS := build/libkernels.so build/libpair.so
KERNELS := csrc/kernels.c csrc/kernels.h csrc/kernels.inc

.PHONY: all check test verify drift native parity scalar-only adversarial bench \
        scripts clean manifest checksums

all: check

build:
	mkdir -p $@

build/libpair.so: csrc/pair.c | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(REQUIRED) $< $(LDFLAGS) -o $@

build/libkernels.so: $(KERNELS) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(REQUIRED) $< $(LDFLAGS) -o $@

build/libscalar.so: $(KERNELS) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(REQUIRED) -DSDP_SCALAR_ONLY $< $(LDFLAGS) -o $@

native: $(LIBS)

verify:
	$(PYTHON) -I -B verify.py

drift:
	$(PYTHON) -I -B src/drift.py

adversarial: native
	$(PYTHON) -I -B tests/adversarial.py

parity: native
	$(PYTHON) -I -B src/native.py

scalar-only: build/libscalar.so
	$(PYTHON) -I -B src/native.py --scalar-only

bench: native
	$(PYTHON) -I -B src/native.py --bench

test: native
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
	    echo "$(PYTHON) $$flags"; \
	    $(PYTHON) $$flags verify.py --native; \
	    $(PYTHON) $$flags -m unittest discover -s tests -t .; \
	    $(PYTHON) $$flags tests/adversarial.py; \
	done

check: checksums test scalar-only drift

scripts: native
	@set -eu; for file in verify.py src/*.py tests/*.py; do \
	    echo "$$file"; \
	    $(PYTHON) -I -B "$$file" > build/base.out; \
	    $(PYTHON) -I -O -B "$$file" > build/optimized.out; \
	    $(PYTHON) -I -B -W error "$$file" > build/strict.out; \
	    cmp build/base.out build/optimized.out; \
	    cmp build/base.out build/strict.out; \
	done

manifest: | build
	git ls-files -z -- ':!SHA256SUMS' > build/tracked
	xargs -0 sha256sum < build/tracked > build/manifest
	mv build/manifest SHA256SUMS

checksums: | build
	sha256sum --strict --quiet -c SHA256SUMS
	@if test -e .git; then \
	    git ls-files -- ':!SHA256SUMS' > build/tracked.txt && \
	    cut -c 67- SHA256SUMS | cmp build/tracked.txt -; \
	fi

clean:
	rm -rf build
