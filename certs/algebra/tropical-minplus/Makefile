.NOTPARALLEL:
.DELETE_ON_ERROR:

export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export PYTHONDONTWRITEBYTECODE := 1

PYTHON ?= python3
STRICT := -std=c11 -O3 -Wall -Wextra -Werror
SAN := -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
KERNEL := csrc/tropical.c csrc/tropical.h csrc/kernel.inc
CHECKERS := build/selftest build/portable build/proofcheck build/drift

.PHONY: all check test verify parity sanitize bench hashes manifest clean
all: build/libtropical.so $(CHECKERS)

build:
	mkdir -p $@

build/libtropical.so: $(KERNEL) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) -fPIC -shared $< -o $@

build/selftest: csrc/selftest.c $(KERNEL) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $< csrc/tropical.c -o $@

build/portable: csrc/selftest.c $(KERNEL) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) -DTROP_PORTABLE $< csrc/tropical.c -o $@

build/selftest-san: csrc/selftest.c $(KERNEL) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $(SAN) $< csrc/tropical.c -o $@

build/%-san: csrc/%.c | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $(SAN) $< -o $@

build/%: csrc/%.c | build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) $< -o $@

verify:
	$(PYTHON) -I -B src/certify.py

test: all verify
	./build/selftest
	./build/portable
	$(PYTHON) -I -B -m unittest discover -s tests

# Compare stdout as well as exit status. The test runner times itself on stderr.
parity: all
	./build/selftest
	./build/portable
	@set -eu; for mode in normal optimized warnings; do \
	    case $$mode in \
	        normal) flags='-I -B' ;; \
	        optimized) flags='-I -O -B' ;; \
	        warnings) flags='-I -B -W error' ;; \
	    esac; \
	    echo "$(PYTHON) $$flags"; \
	    { $(PYTHON) $$flags src/certify.py; \
	      $(PYTHON) $$flags -m unittest discover -s tests; \
	    } > build/$$mode.txt; \
	    cmp build/normal.txt build/$$mode.txt; \
	done
	cat build/normal.txt

sanitize: build/selftest-san build/proofcheck-san build/drift-san
	./build/selftest-san
	SANITIZE=1 $(PYTHON) -I -B -W error tests/test_proofs.py
	SANITIZE=1 $(PYTHON) -I -B -W error tests/test_drift.py

bench: build/libtropical.so
	$(PYTHON) -I -B -W error tests/test_kernels.py --bench

# Stage intended additions before refreshing the manifest.
manifest:
	git ls-files -z -- ':!SHA256SUMS' | xargs -0 sha256sum > SHA256SUMS

hashes:
	sha256sum --check --strict SHA256SUMS
	@if test -e .git; then \
	    files=$$(git ls-files -- ':!SHA256SUMS') && \
	    test "$$files" = "$$(cut -c67- SHA256SUMS)" || { echo "Incomplete manifest"; exit 1; }; \
	fi

check: hashes parity sanitize

clean:
	rm -rf build
