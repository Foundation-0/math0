export OMP_NUM_THREADS := 1
PYTHON := python3
WARN := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SOURCES := $(wildcard native/*.c)
HEADERS := $(wildcard native/*.h native/*.inc)
FILES := .gitignore LICENSE Makefile README.md $(wildcard *.py) $(SOURCES) $(HEADERS) $(wildcard data/*.jsonl)

.PHONY: check python native sanitize bench generate hashes integrity clean
.NOTPARALLEL:

check: integrity python bench sanitize

integrity:
	sha256sum --check --strict SHA256SUMS
	@sha256sum $(sort $(FILES)) | cmp - SHA256SUMS

python:
	@set -e; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$mode"; \
		$(PYTHON) $$mode generate.py --check; \
		$(PYTHON) $$mode verify.py; \
		$(PYTHON) $$mode drift.py; \
	done

native: build/verify
	./build/verify

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize

bench: build/verify
	./build/verify --bench

build:
	mkdir -p $@

build/verify: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(WARN) -O3 $(SOURCES) -o $@

build/sanitize: $(SOURCES) $(HEADERS) Makefile | build
	$(CC) $(WARN) $(SAN) $(SOURCES) -o $@

generate:
	$(PYTHON) -I -B -W error generate.py

hashes:
	sha256sum $(sort $(FILES)) > SHA256SUMS

clean:
	rm -f build/verify build/sanitize
	@if test -d build; then rmdir build; fi
