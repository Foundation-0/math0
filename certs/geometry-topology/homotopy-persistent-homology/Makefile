export OMP_NUM_THREADS := 1
PYTHON ?= python3
STRICT := -std=c11 -Wall -Wextra -Werror -Wpedantic
OPT := -O3 -fno-tree-vectorize
SAN := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie
SOURCES := native/verify.c native/kernels.c
BUILD := .build

.NOTPARALLEL:
.PHONY: check python native sanitize bench regenerate clean

check: python native sanitize bench
	$(MAKE) --no-print-directory clean

python: | $(BUILD)
	sha256sum -c SHA256SUMS
	$(PYTHON) -I -B generate.py
	$(PYTHON) -I -B verify.py --native $(BUILD)/input.txt
	$(PYTHON) -I -O -B generate.py
	$(PYTHON) -I -O -B verify.py
	$(PYTHON) -I -B -W error generate.py
	$(PYTHON) -I -B -W error verify.py

native: python $(BUILD)/verify
	$(BUILD)/verify verify $(BUILD)/input.txt

sanitize: python $(BUILD)/sanitize
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 $(BUILD)/sanitize verify $(BUILD)/input.txt

bench: $(BUILD)/verify
	$(BUILD)/verify bench

$(BUILD):
	mkdir -p $@

$(BUILD)/verify: $(SOURCES) native/kernels.h Makefile | $(BUILD)
	$(CC) $(STRICT) $(OPT) $(SOURCES) -o $@

$(BUILD)/sanitize: $(SOURCES) native/kernels.h Makefile | $(BUILD)
	$(CC) $(STRICT) $(SAN) $(SOURCES) -o $@

regenerate:
	$(PYTHON) -I -B generate.py --write

clean:
	@for file in $(BUILD)/input.txt $(BUILD)/verify $(BUILD)/sanitize; do \
		if test -f "$$file"; then unlink "$$file" || exit 1; fi; \
	done
