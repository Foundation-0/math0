#!/bin/sh
# Optional floating search, isolated from the archived proof files.
set -eu
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
export RAYON_NUM_THREADS=1 UV_CONCURRENT_DOWNLOADS=1 UV_CONCURRENT_BUILDS=1 UV_CONCURRENT_INSTALLS=1
repo=$(cd "$(dirname "$0")"/.. && pwd)
work=$(mktemp -d)
printf 'Build directory %s\n' "$work"
cd "$work"
mkdir certificates witnesses
uv venv -p 3.12.16 env
uv pip install --python env/bin/python numpy==2.6.0 scipy==1.18.1 cvxopt==1.3.3
export PATH="$work/env/bin:$PATH"
curl -fLsS https://codeload.github.com/coin-or/Csdp/tar.gz/refs/tags/releases/6.2.0 -o csdp.tgz
echo '3d341974af1f8ed70e1a37cc896e7ae4a513375875e5b46db8e8f38b7680b32f  csdp.tgz' | sha256sum -c -
tar -xf csdp.tgz
(
    cd Csdp-releases-6.2.0
    export CFLAGS='-O3 -std=gnu89 -DBIT64 -DUSESIGTERM -DUSEGETTIME -I../include'
    blas="$work/env/lib/python3.12/site-packages/cvxopt.libs"
    export LIBS="-L../lib -lsdp $(echo "$blas"/libopenblas*.so*) -lm -Wl,--disable-new-dtags,-rpath,$blas"
    make -C lib -s
    make -C solver -s
    cp solver/csdp "$work/env/bin/"
)
for stem in m3_3 claw_4 f5_5 pentagon_5 tetra_5 minus_6 tetra_6 tight5_6 m4_7 m5_7 p4_7 c5_7 minus_7; do
    python -B "$repo/search/project.py" "${stem%_*}" "${stem#*_}"
done
python -B "$repo/search/ch.py"
python -B "$repo/search/k5.py"
for name in certificates/*.json witnesses/k5_512.json; do
    if cmp -s "$name" "$repo/$name"; then
        echo "Same bytes $name"
    else
        echo "Different candidate $name"
    fi
done
