# Keep the driver and scalar translation units at the baseline ISA.
NATIVE_FLAGS := -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
	-march=x86-64 -fno-tree-vectorize
SAN_FLAGS := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
	-fno-sanitize-recover=all
KERNELS := scalar avx2 avx512f
OBJECTS := $(addprefix build/,$(addsuffix .o,$(KERNELS)))
SAN_OBJECTS := $(addprefix build/san-,$(addsuffix .o,$(KERNELS)))
HEADERS := native/kernels.h native/test.h native/native.mk

build/avx2.o build/san-avx2.o: ISA := -mavx2
build/avx512f.o build/san-avx512f.o: ISA := -mavx512f
$(OBJECTS): native/detect.c native/kernels.h native/native.mk | build
	$(CC) $(NATIVE_FLAGS) -O3 $(ISA) -c $< -o $@
$(SAN_OBJECTS): native/detect.c native/kernels.h native/native.mk | build
	$(CC) $(NATIVE_FLAGS) $(SAN_FLAGS) $(ISA) -c $< -o $@

build/verify.o build/bench.o: build/%.o: native/%.c $(HEADERS) | build
	$(CC) $(NATIVE_FLAGS) -O3 -c $< -o $@
build/verify build/bench: build/%: build/%.o $(OBJECTS)
	$(CC) $^ -o $@
build/sanitised: native/verify.c $(SAN_OBJECTS) $(HEADERS)
	$(CC) $(NATIVE_FLAGS) $(SAN_FLAGS) -no-pie $< $(SAN_OBJECTS) -o $@

.PHONY: native-check bench
native-check: build/verify build/sanitised build/fixtures.txt
	./build/verify < build/fixtures.txt
	./build/sanitised < build/fixtures.txt
	$(STRICT_PY) native/mutate.py $(CC) $(NATIVE_FLAGS) -O3

bench: build/bench
	./build/bench
