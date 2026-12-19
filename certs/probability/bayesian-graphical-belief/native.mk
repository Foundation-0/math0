C11_FLAGS := -std=c11 -O3 -Wall -Wextra -Werror
SAN_FLAGS := -g -fno-omit-frame-pointer -fsanitize=address,undefined \
             -fno-sanitize-recover=all -no-pie
BINS := build/bp-check build/underflow build/enumerate
INSTRUMENTED := build/bp-sanitize build/underflow-sanitize build/enumerate-sanitize

.PHONY: native native-test sanitize bench native-clean
native: $(BINS)

build/bp-check build/bp-sanitize: csrc/bp.c csrc/bp.h csrc/check.c
build/bp-bench: csrc/bp.c csrc/bp.h csrc/bench.c
build/enumerate build/enumerate-sanitize: csrc/enumerate.c
build/underflow build/underflow-sanitize: csrc/underflow.c
build/underflow build/underflow-sanitize: EXTRA_FLAGS := -ffp-contract=off
$(INSTRUMENTED): EXTRA_FLAGS += $(SAN_FLAGS)

$(BINS) $(INSTRUMENTED) build/bp-bench: native.mk
	mkdir -p build
	$(CC) $(CPPFLAGS) $(CFLAGS) $(C11_FLAGS) $(EXTRA_FLAGS) $(filter %.c,$^) $(LDFLAGS) -o $@

native-test: native
	python3 -I -B tests/native.py
	python3 -I -B tests/crosscheck.py
	python3 -I -B tests/test_obstructions.py

sanitize: $(INSTRUMENTED) build/underflow
	build/underflow-sanitize > build/sanitized.txt
	build/underflow > build/optimized.txt
	cmp build/optimized.txt build/sanitized.txt
	python3 -I -B -W error tests/crosscheck.py build/enumerate-sanitize
	python3 -I -B -W error tests/native.py build/bp-sanitize

bench: build/bp-bench
	build/bp-bench

native-clean:
	$(RM) $(BINS) $(INSTRUMENTED) build/bp-bench build/sanitized.txt build/optimized.txt
