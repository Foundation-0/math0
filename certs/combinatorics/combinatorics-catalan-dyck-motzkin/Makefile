export OMP_NUM_THREADS := 1
PYTHON ?= python3
CC ?= cc
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
SAN := -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer
SRC := $(wildcard native/*.c)
HEADERS := $(wildcard native/*.h)
BIN := build/verify
SANBIN := build/verify-san

.PHONY: check python native sanitize mutate bench data clean
.NOTPARALLEL:

check: python native sanitize mutate bench

python:
	sha256sum -c SHA256SUMS
	$(PYTHON) -I -B verify.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error verify.py

data:
	$(PYTHON) -I -B -W error verify.py --write

native: $(BIN)
	./$(BIN) --reflection < data/reflection.jsonl

sanitize: $(SANBIN)
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 ./$(SANBIN) --reflection < data/reflection.jsonl

mutate: $(BIN)
	$(PYTHON) -I -B -W error native/mutate.py $(BIN) $(CC) $(STRICT) -O2

bench: $(BIN)
	./$(BIN) --bench

build:
	mkdir -p $@

$(BIN): $(SRC) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O3 $(SRC) -o $@

$(SANBIN): $(SRC) $(HEADERS) Makefile | build
	$(CC) $(STRICT) -O1 -g $(SAN) -no-pie $(SRC) -o $@

clean:
	rm -f $(BIN) $(SANBIN)
