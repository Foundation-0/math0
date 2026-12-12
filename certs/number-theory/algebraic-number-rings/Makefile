SHELL := /bin/sh
.NOTPARALLEL:
.DELETE_ON_ERROR:

export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export RINGS_UBSAN := 0
PYTHON ?= python3
RUN := $(PYTHON) -I -B
COMMON := -std=c11 -Wall -Wextra -Werror -fPIC -shared
SOURCES := csrc/rings.c csrc/witness.c csrc/exact.c
HEADERS := csrc/rings.h csrc/vector.inc csrc/witness.h csrc/exact.h
LIB := build/librings.so
SCALAR := build/libscalar.so
UBSAN := build/libubsan.so
TESTS := tests/check.py tests/mutations.py tests/corruptions.py tests/sweep.py

.PHONY: all check verify test parity scalar bench sanitize regenerate integrity manifest clean
all: $(LIB)

build:
	mkdir -p $@

$(LIB): $(SOURCES) $(HEADERS) Makefile | build
	$(CC) -O3 $(COMMON) $(SOURCES) -o $@

$(SCALAR): $(SOURCES) $(HEADERS) Makefile | build
	$(CC) -O3 $(COMMON) -DRINGS_SCALAR_ONLY $(SOURCES) -o $@

$(UBSAN): $(SOURCES) $(HEADERS) Makefile | build
	$(CC) -O2 -g $(COMMON) -fsanitize=undefined -fno-sanitize-recover=all $(SOURCES) -o $@

verify:
	$(RUN) certificates.py replay

regenerate: | build
	$(RUN) certificates.py generate > build/certificates.jsonl
	$(RUN) certificates.py verify --file build/certificates.jsonl
	mv build/certificates.jsonl data/certificates.jsonl

test: $(LIB) verify
	@set -e; for script in $(TESTS); do $(RUN) "$$script"; done

parity: $(LIB)
	@set -e; for flags in "-I -B" "-I -O -B" "-I -B -W error"; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags certificates.py replay; \
		for script in src/*.py $(TESTS); do $(PYTHON) $$flags "$$script"; done; \
	done

scalar: $(SCALAR)
	$(RUN) tests/sweep.py --scalar-only

bench: $(LIB)
	$(RUN) tests/sweep.py --rss
	$(RUN) tests/sweep.py --bench

sanitize: $(UBSAN)
	@set -e; for script in tests/check.py tests/corruptions.py tests/sweep.py; do \
		RINGS_UBSAN=1 $(RUN) -W error "$$script"; \
	done

integrity:
	sha256sum -c SHA256SUMS
	@if test -e .git; then \
		test "$$(git ls-files -- ':!SHA256SUMS')" = "$$(cut -c67- SHA256SUMS)" || { echo "Manifest coverage mismatch"; exit 1; }; \
	fi

manifest: | build
	git ls-files -z -- ':!SHA256SUMS' | xargs -0 sha256sum > build/manifest
	mv build/manifest SHA256SUMS

check: integrity parity scalar

clean:
	rm -rf build
