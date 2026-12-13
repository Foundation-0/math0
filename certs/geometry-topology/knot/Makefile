export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0
export LC_ALL := C
export ASAN_OPTIONS := detect_leaks=1:halt_on_error=1:exitcode=86:quarantine_size_mb=8
export UBSAN_OPTIONS := halt_on_error=1:exitcode=87
FLAGS = -std=c11 -Wall -Wextra -Werror
SAN = -O1 -g1 -fno-omit-frame-pointer -fno-inline -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
PY = python3 -I -B -W error
SOURCES = csrc/knot_cert.c csrc/moves.h csrc/mutation.h csrc/seifert.h

.PHONY: all verify check replay mutate census clean
all: build/knot_cert

build/knot_cert: $(SOURCES)
	mkdir -p build
	$(CC) $(FLAGS) -O3 $< -o $@

build/san: $(SOURCES) Makefile
	mkdir -p build
	$(CC) $(FLAGS) $(SAN) $< -o $@

verify: build/knot_cert build/san
	$(PY) run.py verify
	$(PY) run.py table > build/values.md
	cmp build/values.md RESULTS.md
	build/knot_cert data/certificates.txt
	build/san data/certificates.txt
	build/knot_cert --eleven tests/hard11.txt
	build/san --eleven tests/hard11.txt

replay: all
	$(PY) tests/replay.py

mutate: build/knot_cert build/san
	$(PY) tests/mutations.py

census: verify
	$(PY) tests/small.py
	$(PY) tests/coverage.py
	$(PY) tests/census.py --eleven

check: verify replay mutate
	$(PY) tests/check.py
	$(PY) tests/peak.py > build/peaks.txt
	$(PY) tests/small.py
	$(PY) tests/coverage.py
	$(PY) tests/census.py
	sha256sum -c SHA256SUMS

clean:
	rm -rf build
