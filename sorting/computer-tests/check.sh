#!/bin/sh
# Quick check of the main claims (under a minute). Builds in a temporary directory.
set -e
here=$(cd "$(dirname "$0")" && pwd); tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
for p in exact_distances one_way_only line_features; do g++ -O3 -march=native -fopenmp -o $p "$here/$p.cpp"; done
python3 "$here/head_model.py"
for n in 4 5 6 7 8 9; do ./exact_distances $n 0 p$n.bin; done
for n in 3 4 5 6 7; do ./exact_distances $n 1 b$n.bin; done
for n in 4 5 6 7 8; do ./one_way_only $n 0; done
for n in 3 4 5 6; do ./one_way_only $n 1; done
./line_features 7
python3 "$here/sweep_orders.py" 4
python3 "$here/one_way_sweeps.py" 5 4 1
python3 "$here/carries_by_order.py" 4 2
python3 "$here/schubert_test.py" 4 1 1
python3 "$here/schubert_test.py" 5 2 1
