export CUDA_VISIBLE_DEVICES :=
export OMP_NUM_THREADS := 1
export WEIGHTS := 0

CC ?= cc
FLAGS := -std=c11 -Wall -Wextra -Werror
SAN := -O1 -g1 -fno-omit-frame-pointer -no-pie -fsanitize=address,undefined -fno-sanitize-recover=all
SRC := csrc/lattice_cert.c csrc/lattices.h csrc/four.h

.PHONY: all check clean
all: build/lattice_cert

build:
	mkdir -p $@

build/lattice_cert: $(SRC) | build
	$(CC) $(FLAGS) -O3 $< -o $@

build/checked: $(SRC) | build
	$(CC) $(FLAGS) $(SAN) $< -o $@

check: build/lattice_cert build/checked
	python3 -I -B -W error tools/replay.py $(REPLAY_FLAGS)

clean:
	rm -f build/lattice_cert build/checked
