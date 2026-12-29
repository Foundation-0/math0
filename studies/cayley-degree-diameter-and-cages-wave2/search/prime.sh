set -e
export TMPDIR="$PWD/.work"
g++ -Wall -Wextra -std=c++17 -O3 -march=native search/projective.cpp -o .work/projective
for row in '7 0 3 5 0' '11 0 2 10 0' '13 1 3 8 0' '23 0 3 9 0' '29 0 3 10 500000' '31 0 4 8 1600000'; do
  .work/projective $row 74 > search/p${row%% *}.txt &
done
wait
