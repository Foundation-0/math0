export OMP_NUM_THREADS := 1
export WEIGHTS := 0

PYTHON ?= python3
PY := $(PYTHON) -I -B
CFLAGS := -O3 -std=c11 -Wall -Wextra -Werror -fPIC
LIB := build/libreduce.so

.PHONY: all verify test check parity bench generate clean hashes integrity
all: verify

CSOURCES := $(wildcard csrc/*.c)

$(LIB): $(CSOURCES) csrc/reduce.h
	mkdir -p build
	$(CC) $(CFLAGS) -shared -o $@ $(CSOURCES)

verify: $(LIB)
	$(PY) verify.py

generate:
	$(PY) verify.py --write

test: $(LIB)
	$(PY) tests/run.py

check: $(LIB) integrity
	@set -e; for mode in "" "-O" "-W error"; do \
		$(PY) $$mode verify.py; \
		$(PY) $$mode tests/run.py; \
	done

parity: $(LIB)
	@set -eu; out=$$(mktemp -d); trap 'rm -rf "$$out"' EXIT; \
	for script in *.py src/*.py tests/*.py; do \
		echo "Checking $$script"; \
		$(PY) "$$script" > "$$out/base" 2> "$$out/log" || { cat "$$out/log"; exit 1; }; \
		for mode in "-O" "-W error"; do \
			$(PY) $$mode "$$script" > "$$out/run" 2> "$$out/log" || { cat "$$out/log"; exit 1; }; \
			cmp "$$out/base" "$$out/run"; \
		done; \
	done

bench: $(LIB)
	@$(PY) bench.py --json

hashes:
	git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS

integrity:
	sha256sum --strict --check SHA256SUMS
	@if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then \
		git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum | cmp - SHA256SUMS; \
	fi

clean:
	rm -f $(LIB)
