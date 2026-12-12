override export OMP_NUM_THREADS := 1
.NOTPARALLEL:
.PHONY: check exact generate clean

check: exact native-check

exact:
	@set -e; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
		echo "python3 $$mode"; \
		python3 $$mode generate.py; \
		python3 $$mode verify.py; \
		python3 $$mode mutate.py; \
	done
	sha256sum --check SHA256SUMS

generate:
	python3 -I -B -W error generate.py --write

clean:
	rm -rf build

include native/native.mk
