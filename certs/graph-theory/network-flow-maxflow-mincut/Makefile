export OMP_NUM_THREADS := 1
export LC_ALL := C
PYTHON := python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SOURCES := $(wildcard native/*.c)
HEADERS := $(wildcard native/*.h)
FAMILIES := flow matching menger
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

.PHONY: check regenerate clean

check: build/engine build/sanitized
	sha256sum --check --strict SHA256SUMS
	sha256sum data/*.jsonl | cmp - SHA256SUMS
	@set -eu; for mode in "-I -B" "-I -O -B" "-I -B -W error"; do \
	    echo "$(PYTHON) $$mode"; \
	    for family in $(FAMILIES); do \
	        $(PYTHON) $$mode generate_$$family.py > build/$$family.jsonl; \
	        cmp build/$$family.jsonl data/$$family.jsonl; \
	        $(PYTHON) $$mode verify_$$family.py; \
	    done; \
	    $(PYTHON) $$mode pack.py > build/instances.txt; \
	    $(PYTHON) $$mode test_native.py build/engine; \
	done
	build/sanitized < build/instances.txt
	$(PYTHON) -I -B -W error test_native.py build/sanitized
	build/engine --bench < build/instances.txt

build:
	mkdir -p build

build/engine: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 $(SOURCES) -o $@

build/sanitized: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

regenerate: | build
	@set -eu; for family in $(FAMILIES); do \
	    $(PYTHON) -I -B -W error generate_$$family.py > build/$$family.jsonl; \
	    mv build/$$family.jsonl data/$$family.jsonl; \
	done
	sha256sum data/*.jsonl > SHA256SUMS

clean:
	rm -rf build
