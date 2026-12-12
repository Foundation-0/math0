override export OMP_NUM_THREADS := 1
export LC_ALL := C
PYTHON := python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SOURCES := $(wildcard native/*.c)
HEADERS := $(wildcard native/*.h native/*.inc)
DATA := data/drift.jsonl data/families.jsonl data/invalid.jsonl data/orders.jsonl

.PHONY: check verify native-check sanitize bench generate clean build/input
.NOTPARALLEL:

check: verify native-check sanitize

build:
	mkdir -p $@

generate:
	mkdir -p data
	$(PYTHON) -I -B generate_orders.py data/orders.jsonl
	$(PYTHON) -I -B generate_families.py data
	sha256sum $(DATA) > SHA256SUMS

# Regenerate outside data/ so that a stale manifest or changed byte fails the run.
verify: build/input
	sha256sum data/*.jsonl > build/manifest
	cmp SHA256SUMS build/manifest
	sha256sum --strict --check SHA256SUMS
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
	    echo "$(PYTHON) $$flags"; \
	    rm -rf build/replay; mkdir build/replay; \
	    $(PYTHON) $$flags generate_orders.py build/replay/orders.jsonl; \
	    $(PYTHON) $$flags generate_families.py build/replay; \
	    for f in $(DATA); do cmp "$$f" "build/replay/$${f#data/}"; done; \
	    $(PYTHON) $$flags export.py > build/replay/input; \
	    cmp build/input build/replay/input; \
	    $(PYTHON) $$flags verify_orders.py > build/orders.log; \
	    $(PYTHON) $$flags verify_families.py > build/families.log; \
	    cat build/orders.log build/families.log > build/result; \
	    if [ "$$flags" = '-I -B' ]; then \
	        cp build/result build/reference; cat build/reference; \
	    else cmp build/reference build/result; fi; \
	done

build/input: $(DATA) export.py | build
	$(PYTHON) -I -B -W error export.py > $@.tmp
	mv $@.tmp $@

build/native: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 -fno-tree-vectorize $(SOURCES) -o $@

build/sanitize: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

native-check: build/native build/input
	./build/native build/input
	$(PYTHON) -I -B test_native.py build/native build/input
	$(PYTHON) -I -O -B test_native.py build/native build/input
	$(PYTHON) -I -B -W error test_native.py build/native build/input

sanitize: export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
sanitize: export UBSAN_OPTIONS := halt_on_error=1
sanitize: build/sanitize build/input
	./build/sanitize build/input
	$(PYTHON) -I -B -W error test_native.py build/sanitize build/input

bench: build/native build/input
	./build/native build/input --bench

clean:
	rm -rf build
