export OMP_NUM_THREADS := 1
PYTHON ?= python3
CC ?= cc
CFLAGS ?= -O3 -std=c11 -Wall -Wextra -Werror -fno-tree-vectorize
LIB := build/libmarkov.so
ORACLE := src/markovcert/suite.py
DATA := data/certificates.jsonl

.PHONY: all native verify regenerate test check parity benchmark manifest checksums clean

all: native verify

native: $(LIB)

$(LIB): csrc/markov.c csrc/markov.h csrc/graph.c csrc/graph.h | build
	$(CC) $(CPPFLAGS) $(CFLAGS) -fPIC -shared csrc/markov.c csrc/graph.c $(LDFLAGS) -o $@

build:
	mkdir -p $@

verify:
	$(PYTHON) -I -B $(ORACLE) $(DATA)

regenerate: | build
	$(PYTHON) -I -B $(ORACLE) --emit > build/new.jsonl
	mv build/new.jsonl $(DATA)

test: native
	$(PYTHON) -I -B tools/run_tests.py

check: native checksums
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags $(ORACLE); \
		$(PYTHON) $$flags tools/run_tests.py; \
	done

parity: native
	@set -eu; for file in src/markovcert/*.py tests/*.py tools/*.py; do \
		echo "Running $$file"; \
		$(PYTHON) -I -B "$$file" > build/reference.out; \
		$(PYTHON) -I -O -B "$$file" > build/optimized.out; \
		$(PYTHON) -I -B -W error "$$file" > build/warnings.out; \
		cmp build/reference.out build/optimized.out; \
		cmp build/reference.out build/warnings.out; \
	done

benchmark: native
	$(PYTHON) -I -B tools/benchmark.py

manifest: | build
	git ls-files -z -- . ':!SHA256SUMS' > build/files
	xargs -0 sha256sum < build/files > build/sums
	mv build/sums SHA256SUMS

checksums: | build
	sha256sum --strict --check SHA256SUMS
	@if test -d .git || test -f .git; then \
		git ls-files -- . ':!SHA256SUMS' > build/tracked && cut -c 67- SHA256SUMS | diff -u build/tracked -; \
	fi

clean:
	rm -rf build
