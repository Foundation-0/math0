.DEFAULT_GOAL := check
.DELETE_ON_ERROR:
.NOTPARALLEL:
override export OMP_NUM_THREADS := 1
export LC_ALL := C
export ASAN_OPTIONS := halt_on_error=1:detect_leaks=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1

PYTHON ?= python3
STRICT = -std=c11 -Wall -Wextra -Werror -Wpedantic -fno-tree-vectorize
SANITIZE = -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SRC = native/benchmark.c native/kernels.c native/verify.c
HEADERS = native/batch.h native/native.h
FILES = .gitignore LICENSE Makefile README.md $(wildcard *.py) data/SHA256SUMS $(wildcard data/*.jsonl) $(SRC) $(HEADERS)

.PHONY: check integrity regenerate python native sanitize bench seal clean

check: integrity python sanitize bench
	@echo 'PASS (OMP_NUM_THREADS=$(OMP_NUM_THREADS))'

integrity: | .build
	sha256sum --strict --check SHA256SUMS
	sha256sum $(sort $(FILES)) | cmp SHA256SUMS -
	sha256sum --strict --check data/SHA256SUMS
	$(PYTHON) -I -B -W error generate.py .build/regenerated
	diff -ru data .build/regenerated

python:
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py

.build:
	mkdir -p $@

.build/native.txt: export.py data/fields.jsonl data/factors.jsonl | .build
	$(PYTHON) -I -B -W error export.py > $@

.build/verifier: Makefile $(SRC) $(HEADERS) | .build
	$(CC) $(STRICT) -O3 $(SRC) -o $@

.build/sanitized: Makefile $(SRC) $(HEADERS) | .build
	$(CC) $(STRICT) $(SANITIZE) $(SRC) -o $@

native: .build/verifier .build/native.txt
	.build/verifier < .build/native.txt

sanitize: .build/sanitized .build/native.txt
	.build/sanitized < .build/native.txt
	$(PYTHON) -I -B -W error test_stream.py .build/sanitized .build/native.txt

bench: .build/verifier .build/native.txt
	.build/verifier --bench < .build/native.txt

regenerate:
	$(PYTHON) -I -B -W error generate.py data

seal: | .build
	sha256sum $(sort $(FILES)) > .build/SHA256SUMS
	mv .build/SHA256SUMS SHA256SUMS

clean:
	rm -rf .build
