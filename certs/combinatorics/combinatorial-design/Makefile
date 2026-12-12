export OMP_NUM_THREADS := 1
export WEIGHTS := 0
PYTHON ?= python3
CFLAGS ?= -O3 -std=c11 -Wall -Wextra -Werror -pedantic
LIBS := build/libcerts.so build/libscalar.so
SOURCES := csrc/kernels.c csrc/kernels.h

.PHONY: all check test verify bench data clean manifest hashes
all: $(LIBS)

build:
	mkdir -p $@

build/libcerts.so: $(SOURCES) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) -fPIC -shared $< $(LDFLAGS) -o $@

build/libscalar.so: $(SOURCES) | build
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCD_SCALAR_ONLY -fPIC -shared $< $(LDFLAGS) -o $@

verify: all
	$(PYTHON) -I -B certify.py --native --roundoff

test: all
	@set -eu; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$mode"; \
		$(PYTHON) $$mode certify.py --native --roundoff > build/results; \
		$(PYTHON) $$mode tests/run.py >> build/results; \
		cat build/results; \
		if test "$$mode" = '-I -B'; then cp build/results build/baseline; \
		else cmp build/baseline build/results; fi; \
	done

check: hashes test

bench: all
	$(PYTHON) -I -B benchmark.py

data:
	$(PYTHON) -I -B certify.py --write

manifest: | build
	git ls-files -z -- ':!SHA256SUMS' > build/tracked
	test -s build/tracked
	xargs -0 sha256sum < build/tracked > build/new-sums
	mv build/new-sums SHA256SUMS

hashes: | build
	sha256sum -c SHA256SUMS
	@if test -e .git; then \
		git ls-files -- ':!SHA256SUMS' > build/expected && \
		cut -c67- SHA256SUMS | diff -u build/expected -; \
	fi

clean:
	rm -rf build
