export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export LC_ALL := C
export ASAN_OPTIONS := halt_on_error=1:detect_leaks=1
export UBSAN_OPTIONS := halt_on_error=1:print_stacktrace=1
PY := python3 -I -B -W error
WARN := -std=c11 -Wall -Wextra -Werror
SRC := csrc/spectral_flow_cert.c
HEADERS := $(wildcard csrc/*.h)
BIN := build/spectral_flow_cert
SAN := build/spectral_flow_san

.NOTPARALLEL:
.PHONY: all exhaustive check parity replay mutations source-mutations bench clean
all: $(BIN)

build:
	mkdir -p $@

$(BIN): $(SRC) $(HEADERS) | build
	$(CC) $(WARN) -O3 $< -o $@

$(SAN): $(SRC) $(HEADERS) | build
	$(CC) $(WARN) -O1 -g1 -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all -no-pie $< -o $@

parity: $(BIN) $(SAN)
	$(PY) tests/replay.py --parity

replay: $(BIN) $(SAN)
	$(PY) tests/replay.py

mutations: $(BIN) $(SAN)
	$(PY) tests/mutations.py

source-mutations:
	$(PY) tests/source_mutation.py

bench: $(BIN)
	$(PY) tests/replay.py --bench

exhaustive: $(BIN) $(SAN)
	$(PY) tests/exhaustive.py

check: replay exhaustive mutations source-mutations
	sha256sum -c SHA256SUMS

clean:
	rm -rf build
