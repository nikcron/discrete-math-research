#!/usr/bin/env bash
# Run in a separate directory if you wish to keep the archived log files.
set -euo pipefail
export OMP_DYNAMIC=false
cxx="${CXX:-g++}"
flags=(-O3 -march=native -std=gnu++20 -Wall -Wextra -fopenmp)
"$cxx" "${flags[@]}" moments.cpp -o moments
"$cxx" "${flags[@]}" lower.cpp -lquadmath -o lower
"$cxx" "${flags[@]}" upper.cpp -lquadmath -o upper
./moments T 13 1500 1123 4
./lower T 18 500 199685 3 128
./lower P 18 200000 127784 4 128
./upper T 40 40000 12009 4 9 .32
./upper T 55 40000 12029 4 8 .34
if [[ "${1:-}" = test ]]; then exit 0; fi
for k in 12 16 22 28 34 40; do
  ./moments U "$k" 25000000 "$((k+991011))" 4
done | tee series1.log
for k in 24 32 40 48 55; do
  ./lower L "$k" 3000000 "$((423311+k))" 4 128
done | tee lower-series.log
for k in {46660..46671}; do
  ./upper U 55 5000000 "$k" 5 6 .31
done | tee upper-series.log
python3 -I summarize.py | tee estimates.txt
