override export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fno-sanitize-recover=all -fsanitize=address,undefined -no-pie
SOURCES := native/verify.c native/kernels.c native/bench.c
INPUT := build/native.txt

.NOTPARALLEL:
.PHONY: check python native sanitize bench generate clean

check: python native sanitize bench

build:
	mkdir -p $@

build/verifier: $(SOURCES) native/kernels.h | build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize $(SOURCES) -o $@

build/sanitized: $(SOURCES) native/kernels.h | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

generate:
	$(PYTHON) -I -B -W error generate.py

# A fresh verified stream is also required when running a native target alone.
$(INPUT): verify.py verify_actions.py verify_groups.py export.py data/*.jsonl SHA256SUMS | build
	$(PYTHON) -I -B -W error verify.py --native $@

python: | build
	sha256sum --check SHA256SUMS
	@set -e; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags generate.py --check; \
		$(PYTHON) $$flags verify.py --native $(INPUT); \
		$(PYTHON) $$flags mutate.py; \
	done

native: build/verifier $(INPUT)
	./build/verifier < $(INPUT)
	$(PYTHON) -I -B -W error native/reject.py ./build/verifier $(INPUT)

sanitize: build/sanitized $(INPUT)
	./build/sanitized < $(INPUT)
	$(PYTHON) -I -B -W error native/reject.py ./build/sanitized $(INPUT)

bench: build/verifier $(INPUT)
	./build/verifier --bench < $(INPUT)

clean:
	$(PYTHON) -I -B -c 'from pathlib import Path; [Path(p).unlink(missing_ok=True) for p in ("build/verifier", "build/sanitized", "$(INPUT)")]'
