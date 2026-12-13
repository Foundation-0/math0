# Compile separate translation units so even the run-time feature check
# and the scalar reference remain free of the requested SIMD extensions.
native_strict := -std=c11 -pedantic-errors -Wall -Wextra -Werror -Wshadow \
                 -Wformat=2 -Wstrict-prototypes -Wmissing-prototypes -Wundef
native_sanitise := -g -fno-omit-frame-pointer -fno-pie -no-pie \
                   -fsanitize=address,undefined -fno-sanitize-recover=all
native_objects := check.o scalar.o avx2.o avx512f.o
build/native-opt/%: native_options := -O3
build/native-san/%: native_options := -O1 $(native_sanitise)

build/native-%/check.o: native/check.c native/kernels.h native/build.mk
	@mkdir -p $(@D)
	$(CC) $(native_strict) $(native_options) -c $< -o $@

build/native-%/scalar.o: native/scalar.c native/kernels.h native/build.mk
	@mkdir -p $(@D)
	$(CC) $(native_strict) $(native_options) -fno-tree-vectorize -c $< -o $@

build/native-%/avx2.o: native/simd.c native/lanes.h native/kernels.h native/build.mk
	@mkdir -p $(@D)
	$(CC) $(native_strict) $(native_options) -mavx2 -c $< -o $@

build/native-%/avx512f.o: native/simd.c native/lanes.h native/kernels.h native/build.mk
	@mkdir -p $(@D)
	$(CC) $(native_strict) $(native_options) -mavx512f -c $< -o $@

build/native-opt/check: $(addprefix build/native-opt/,$(native_objects))
	$(CC) $(native_options) $^ -o $@

build/native-san/check: $(addprefix build/native-san/,$(native_objects))
	$(CC) $(native_options) $^ -o $@

.PHONY: native-check
native-check: build/oracle.dat build/native-opt/check build/native-san/check
	OMP_NUM_THREADS=1 build/native-opt/check verify build/oracle.dat
	OMP_NUM_THREADS=1 build/native-san/check verify build/oracle.dat
	OMP_NUM_THREADS=1 build/native-opt/check benchmark build/oracle.dat
