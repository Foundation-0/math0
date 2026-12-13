NATIVE_FLAGS := -std=c11 -O3 -Wall -Wextra -Werror
NATIVE_LIB := .build/libnetwork.so
NATIVE_SOURCES := csrc/network.c csrc/network.h csrc/native.mk
NATIVE_SAN := -g -fno-omit-frame-pointer -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all

.PHONY: native sanitize
native: $(NATIVE_LIB)

$(NATIVE_LIB): $(NATIVE_SOURCES)
	mkdir -p .build
	$(CC) $(NATIVE_FLAGS) -fPIC -shared csrc/network.c -o $@

.build/sanitize: $(NATIVE_SOURCES) csrc/sanitize.c
	mkdir -p .build
	$(CC) $(NATIVE_FLAGS) $(NATIVE_SAN) csrc/network.c csrc/sanitize.c -o $@

.build/portable: $(NATIVE_SOURCES) csrc/sanitize.c
	mkdir -p .build
	$(CC) $(NATIVE_FLAGS) -DGF_PORTABLE csrc/network.c csrc/sanitize.c -o $@

sanitize: .build/sanitize .build/portable
	.build/sanitize
	.build/portable
