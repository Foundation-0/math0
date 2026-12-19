override export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -pedantic-errors -Wall -Wextra -Werror -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fno-sanitize-recover=all -fsanitize=address,undefined -no-pie
SOURCES := native/kernels.c native/verify.c native/corpus.c native/bench.c
HEADERS := native/kernels.h native/kernels.inc native/engine.h
CORPUS := build/corpus.bin
RUN := $(PYTHON) -I -B -W error

.NOTPARALLEL:
.PHONY: check python generate native sanitize faults bench clean FORCE

check: python native sanitize faults bench
	$(MAKE) --no-print-directory clean

python:
	sha256sum --check SHA256SUMS
	@set -eu; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$mode"; \
		$(PYTHON) $$mode generate.py --check; \
		$(PYTHON) $$mode verify.py; \
		$(PYTHON) $$mode mutate.py; \
		$(PYTHON) $$mode replay.py; \
	done

generate:
	$(RUN) generate.py --write
	$(RUN) verify.py

build:
	mkdir -p $@

$(CORPUS): FORCE | build
	$(RUN) verify.py --native $@.tmp
	mv $@.tmp $@

build/verify: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 $(SOURCES) -o $@

build/sanitized: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

native: build/verify $(CORPUS)
	./build/verify < $(CORPUS)

sanitize: build/sanitized $(CORPUS)
	./build/sanitized < $(CORPUS)

faults: $(CORPUS)
	$(RUN) faults.py $(CORPUS) $(CC) $(STRICT) -O3

bench: build/verify $(CORPUS)
	./build/verify --bench < $(CORPUS)

clean:
	$(RUN) -c 'from pathlib import Path; [Path(f).unlink(missing_ok=True) for f in ("build/verify", "build/sanitized", "$(CORPUS)", "$(CORPUS).tmp")]'
	@if test -d build; then rmdir --ignore-fail-on-non-empty build; fi
