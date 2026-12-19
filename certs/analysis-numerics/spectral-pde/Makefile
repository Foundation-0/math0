export OMP_NUM_THREADS := 1
export PYTHONDONTWRITEBYTECODE := 1
PYTHON := python3 -I -B

.PHONY: all check verify test parity regenerate checksums manifest clean

all: check

include native.mk

build/proof: csrc/proof.c Makefile
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) -std=c11 -O3 -Wall -Wextra -Werror -pedantic $< -o $@ $(LDFLAGS)

verify: build/proof
	$(PYTHON) tools/certify.py

test: native build/proof
	$(PYTHON) -m unittest discover -s tests

parity: native build/proof
	@set -eu; mode=0; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "python3 $$flags"; \
		out=build/mode-$$mode.txt; \
		for module in src/spectral/*.py; do python3 $$flags "$$module"; done > "$$out"; \
		python3 $$flags tools/certify.py >> "$$out"; \
		python3 $$flags -m unittest discover -s tests >> "$$out"; \
		python3 $$flags tools/benchmark.py >> "$$out"; \
		cat "$$out"; cmp build/mode-0.txt "$$out"; mode=$$((mode+1)); \
	done

check: checksums parity

regenerate: build/proof
	$(PYTHON) tools/certify.py --write

checksums:
	sha256sum --quiet -c SHA256SUMS

manifest:
	git ls-files -z -- . ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS

clean:
	rm -rf build
