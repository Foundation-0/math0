override export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wpedantic -Wall -Wextra -Werror -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fno-sanitize-recover=all -fsanitize=address,undefined -no-pie
SOURCES := native/kernels.c native/verify.c native/bench.c
INPUT := build/corpus.txt
ORACLE := verify.py algebra.py verify_spaces.py verify_spectral.py corpus.py

.NOTPARALLEL:
.PHONY: FORCE check python generate native sanitize bench clean

check: python native sanitize bench
	$(MAKE) --no-print-directory clean

build:
	mkdir -p $@

build/verify: $(SOURCES) native/engine.h | build
	$(CC) $(STRICT) -O3 $(SOURCES) -o $@

build/sanitized: $(SOURCES) native/engine.h | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

generate:
	$(PYTHON) -I -B -W error generate.py

python:
	sha256sum --check SHA256SUMS
	@set -e; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags generate.py --check; \
		$(PYTHON) $$flags verify.py; \
		$(PYTHON) $$flags mutate.py; \
	done

$(INPUT): FORCE $(ORACLE) data/*.jsonl SHA256SUMS | build
	$(PYTHON) -I -B -W error verify.py --native $@.tmp
	mv $@.tmp $@

native: build/verify $(INPUT)
	./build/verify < $(INPUT)
	$(PYTHON) -I -B -W error reject.py ./build/verify

sanitize: build/sanitized $(INPUT)
	./build/sanitized < $(INPUT)
	$(PYTHON) -I -B -W error reject.py ./build/sanitized

bench: build/verify
	./build/verify --bench

clean:
	$(PYTHON) -I -B -c 'from pathlib import Path; [Path(p).unlink(missing_ok=True) for p in ("build/verify", "build/sanitized", "$(INPUT)", "$(INPUT).tmp")]'
