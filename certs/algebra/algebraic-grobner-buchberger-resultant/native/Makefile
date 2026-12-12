CC ?= cc
STRICT = -std=c11 -Wall -Wextra -Werror -Wpedantic
SANITIZE = -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -fno-pie -no-pie
SOURCES = kernels.c verify.c
DEPS = $(SOURCES) engine.h kernel.inc packed.inc Makefile
OUT = ../build
export OMP_NUM_THREADS := 1

.PHONY: all check bench clean
all: $(OUT)/engine

$(OUT):
	mkdir -p $@

$(OUT)/engine: $(DEPS) | $(OUT)
	$(CC) $(STRICT) -O3 $(SOURCES) -o $@

$(OUT)/engine-san: $(DEPS) | $(OUT)
	$(CC) $(STRICT) $(SANITIZE) $(SOURCES) -o $@

check: $(OUT)/engine $(OUT)/engine-san
	$(OUT)/engine
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 $(OUT)/engine-san

bench: $(OUT)/engine
	$(OUT)/engine --bench

clean:
	rm -f $(OUT)/engine $(OUT)/engine-san
