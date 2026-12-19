export OMP_NUM_THREADS := 1
export WEIGHTS := 0

PYTHON ?= python3
STRICT := -std=c11 -O3 -Wall -Wextra -Werror
SAN := -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
KERNEL := csrc/predicates.c csrc/predicates.h csrc/simd.inc
RUNNER := csrc/check.c csrc/predicates.c
SCRIPTS := verify.py tools/corpus.py $(sort $(wildcard tests/*.py))

.NOTPARALLEL:
.PHONY: all check test parity native sanitize verify bench clean manifest checksums measure
all: check
test: check
check: checksums native sanitize parity

build:
	mkdir -p $@

build/libpredicates.so: $(KERNEL) | build
	$(CC) $(STRICT) -fPIC -shared csrc/predicates.c -o $@

build/check-native: csrc/check.c $(KERNEL) | build
	$(CC) $(STRICT) $(RUNNER) -o $@

build/check-scalar: csrc/check.c $(KERNEL) | build
	$(CC) $(STRICT) -DDC_SCALAR_ONLY $(RUNNER) -o $@

build/check-sanitize: csrc/check.c $(KERNEL) | build
	$(CC) $(STRICT) $(SAN) $(RUNNER) -o $@

native: build/check-native build/check-scalar build/libpredicates.so
	build/check-native
	build/check-scalar

sanitize: build/check-sanitize
	build/check-sanitize

bench: build/check-native
	build/check-native --bench

verify:
	$(PYTHON) -I -B verify.py

parity: build/libpredicates.so
	@set -e; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		for script in $(SCRIPTS); do \
			echo "$(PYTHON) $$flags $$script"; \
			$(PYTHON) $$flags "$$script"; \
		done; \
	done

measure:
	$(PYTHON) -I -B -c 'import resource,subprocess; subprocess.run(["$(MAKE)","check"],check=True); print("Peak child RSS (KiB on Linux)",resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)'

manifest:
	@git ls-files -z -- ':!SHA256SUMS' | xargs -0 sha256sum > SHA256SUMS

checksums:
	sha256sum -c --strict SHA256SUMS
	@if test -e .git; then \
		test "$$(git ls-files -- ':!SHA256SUMS')" = "$$(cut -c67- SHA256SUMS)" || \
		{ echo "Manifest does not match tracked files" >&2; exit 1; }; \
	fi

clean:
	rm -rf build
