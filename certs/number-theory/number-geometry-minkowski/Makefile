.NOTPARALLEL:
.DELETE_ON_ERROR:
export OMP_NUM_THREADS := 1
export WEIGHTS := 0

PYTHON ?= python3
FLAGS := -O3 -std=c11 -Wall -Wextra -Werror -fPIC -shared
LIB := build/libgram.so
PORTABLE := build/libgram-portable.so

.PHONY: all verify regenerate test parity check bench portable hashes manifest clean
all: check

$(LIB) $(PORTABLE): csrc/gram.c csrc/gram.h Makefile
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(FLAGS) $(if $(findstring portable,$@),-DGRAM_PORTABLE) csrc/gram.c $(LDFLAGS) -o $@

verify:
	$(PYTHON) -I -B src/certify.py --reproduce

regenerate:
	$(PYTHON) -I -B src/certify.py --write

test: $(LIB) verify
	$(PYTHON) -I -B -m unittest discover -s tests -p 'test_*.py'
	$(PYTHON) -I -B tests/native.py
	$(PYTHON) -I -B tests/mutations.py
	$(PYTHON) -I -B tests/corrupt.py

parity: $(LIB)
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
	    echo "Testing $(PYTHON) $$flags"; \
	    for script in src/*.py tests/*.py; do \
	        echo "$$script"; \
	        $(PYTHON) $$flags "$$script"; \
	    done; \
	done

bench: $(LIB)
	$(PYTHON) -I -B tests/native.py --bench

portable: $(PORTABLE)
	$(PYTHON) -I -B -W error tests/native.py --portable

hashes:
	sha256sum -c SHA256SUMS
	@if test -e .git; then \
	    git ls-files -z -- ':!SHA256SUMS' | xargs -0 sha256sum | diff -u SHA256SUMS -; \
	fi

manifest:
	git ls-files -z -- ':!SHA256SUMS' | xargs -0 sha256sum > SHA256SUMS

check: hashes verify parity portable

clean:
	rm -f $(LIB) $(PORTABLE)
