export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export LC_ALL := C
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1
PY = python3 -I -B
FLAGS = -std=c11 -Wall -Wextra -Werror
SAN = -O1 -g -ffile-prefix-map=$(CURDIR)=. -fno-omit-frame-pointer -fno-sanitize-recover=all -fsanitize=address,undefined -no-pie
SRC = csrc/error_codes_cert.c csrc/quantum.h
BIN = build/error_codes_cert
CHECKED = build/sanitized
MUT = build/mutants

.PHONY: all binaries verify mutations test check clean manifest
.NOTPARALLEL:
all: $(BIN)

binaries: $(BIN) $(CHECKED) $(MUT)/fast $(MUT)/sanitized

$(BIN): $(SRC)
	mkdir -p build
	$(CC) $(FLAGS) -O3 $< -o $@

$(CHECKED): $(SRC)
	mkdir -p build
	$(CC) $(FLAGS) $(SAN) $< -o $@

$(MUT)/family.c: $(SRC) tests/mutations.py
	$(PY) tests/mutations.py --instrument $(MUT)

$(MUT)/fast: $(MUT)/family.c
	$(CC) $(FLAGS) -O3 $< -o $@

$(MUT)/sanitized: $(MUT)/family.c
	$(CC) $(FLAGS) $(SAN) $< -o $@

verify: $(BIN) $(CHECKED)
	$(PY) verify.py --generate > build/regenerated.txt
	cmp certs/catalog.txt build/regenerated.txt
	$(PY) verify.py > build/python.txt
	$(BIN) > build/c.txt
	$(CHECKED) > build/sanitized.txt
	cmp build/python.txt build/c.txt
	cmp build/python.txt build/sanitized.txt
	cat build/python.txt

mutations: binaries
	$(PY) tests/inputs.py $(BIN) $(CHECKED)
	$(PY) tests/mutations.py $(MUT)/fast $(MUT)/sanitized

test: verify mutations
	$(PY) tests/algebra.py
	$(PY) tests/pauli.py

manifest:
	sha256sum -c SHA256SUMS

check: manifest
	$(PY) tools/replay.py

clean:
	rm -rf build
