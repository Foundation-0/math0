.DEFAULT_GOAL := test
.NOTPARALLEL:
export OMP_NUM_THREADS := 1
PYTHON ?= python3
PY := $(PYTHON) -I -B

include csrc/native.mk

.PHONY: verify test check parity bench clean data manifest checksums

verify:
	$(PY) src/verify.py
	$(PY) src/generate.py

test: native verify
	$(PY) -m unittest discover -s tests
	$(PY) tests/mutations.py
	$(PY) tests/corrupt.py
	$(PY) tests/native_suite.py

bench: native
	$(PY) tests/benchmark.py
	@cat .build/benchmark.txt

# Run each file directly, including the library import checks. Compare the
# deterministic reports and keep the timing samples out of that comparison.
parity: native
	@set -eu; \
	for mode in normal optimized warnings; do \
	    case "$$mode" in \
	        normal)    flags='-I -B' ;; \
	        optimized) flags='-I -O -B' ;; \
	        warnings)  flags='-I -B -W error' ;; \
	    esac; \
	    echo "$(PYTHON) $$flags"; \
	    log=".build/$$mode.log"; \
	    : > "$$log"; \
	    for file in src/*.py tests/*.py; do \
	        $(PYTHON) $$flags "$$file" >> "$$log"; \
	    done; \
	    cat "$$log"; \
	    cmp .build/normal.log "$$log"; \
	done

check: checksums sanitize parity

data:
	$(PY) src/generate.py --write

# File names in this repository use printable ASCII without newlines.
manifest:
	@git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS

checksums:
	@sha256sum -c SHA256SUMS
	@if test -d .git || test -f .git; then \
	    tracked="$$(git ls-files -- ':!SHA256SUMS' | LC_ALL=C sort)"; \
	    test "$$tracked" = "$$(cut -c 67- SHA256SUMS)" || { \
	        echo "Incomplete or unsorted manifest"; exit 1; \
	    }; \
	fi

clean:
	rm -rf .build
