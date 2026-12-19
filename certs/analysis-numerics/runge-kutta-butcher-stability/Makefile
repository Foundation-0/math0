export OMP_NUM_THREADS := 1
export LC_ALL := C
PYTHON := python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
SOURCE := native/verify.c native/kernel.h
BIN := build/verify

.PHONY: check python native sanitize bench data-check regenerate clean
check: data-check python native sanitize

data-check:
	sha256sum -c SHA256SUMS

python: $(BIN)
	@set -eu; for flags in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "$(PYTHON) $$flags"; \
		$(PYTHON) $$flags generate.py --check; \
		$(PYTHON) $$flags stiff.py --check; \
		$(PYTHON) $$flags barrier.py --check; \
		$(PYTHON) $$flags verify.py; \
		$(PYTHON) $$flags replay.py; \
		$(PYTHON) $$flags tests/producer.py; \
		$(PYTHON) $$flags tests/mutate.py; \
		$(PYTHON) $$flags tests/native.py; \
	done

native: $(BIN)
	./$(BIN) --check

sanitize: build/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./build/sanitize --check

bench: $(BIN)
	./$(BIN) --bench

$(BIN): $(SOURCE) Makefile | build
	$(CC) $(STRICT) -O3 $< -o $@

build/sanitize: $(SOURCE) Makefile | build
	$(CC) $(STRICT) $(SAN) $< -o $@

build:
	mkdir -p build

regenerate:
	$(PYTHON) -I -B generate.py
	$(PYTHON) -I -B stiff.py
	$(PYTHON) -I -B barrier.py --output data
	sha256sum data/*.jsonl > SHA256SUMS

clean:
	rm -rf build
