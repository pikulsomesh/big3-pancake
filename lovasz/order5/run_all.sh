#!/bin/bash
# Reproduces every computation used in ORDER5.md. About 4 minutes, one core. Needs g++ (C++17) and python3, no packages.
set -e; cd "$(dirname "$0")"; mkdir -p in out; B=$(mktemp -d); trap 'rm -rf $B' EXIT
g++ -O3 -o $B/rel relations.cpp; g++ -std=c++17 -O3 -o $B/chk check2.cpp; g++ -O3 -o $B/grp groups.cpp
pts(){ sed -E 's/order ([0-9]+)0$/\1 points/'; }   # order = 10 * number of points
one(){ $B/rel ONE 1000000 <in/$1.in >out/$1.tsv; $B/chk ONE 300000 <in/$1.in >out/$1.check2; echo "$1: first program $(tail -1 out/$1.tsv) | second $(tail -1 out/$1.check2)"; 
  # the two programs agree line by line on excluded / finite with order / open
  diff <(grep -v '^#' out/$1.tsv | cut -f1,3 | sed 's/excluded.*/excluded/' | pts) <(grep -v '^#' out/$1.check2 | pts) >/dev/null && echo "   same verdict for every line" || { echo "   VERDICTS DIFFER"; exit 1; }; }
prove(){ $B/rel PROVE $2 <in/$1.in >out/$1.tsv; $B/chk PROVE $3 <in/$1.in >out/$1.check2; echo "$1: $(grep -c '	proved' out/$1.tsv) and $(grep -c '	proved' out/$1.check2) of $(wc -l <out/$1.tsv) proved"; ! grep -q NOT out/$1.tsv out/$1.check2; }
for k in 2 3 4; do $B/rel T $k >in/T$k.words; done; $B/rel W >in/W.words 2>/dev/null; python3 check_lists.py | tee out/check_lists.txt
python3 make.py 1; for f in T2 T3 T4 W; do one $f; done
python3 make.py 2; one same; one cross
prove W12_prove 100000 100000; one W12_finite; prove W12_order 1600000 300000; one W12_collapse
prove W3_prove 400000 300000; one W3_points
python3 make.py 3
$B/grp out/cycles.txt 30 <in/finite.in >out/groups.log; tail -1 out/groups.log; python3 check_groups.py | tee out/check_groups.txt
python3 step3.py >out/step3.txt; grep -c "methods agree: True.*not contradicted: 0 (exact), 0 (linear" out/step3.txt; echo "of $(wc -l <in/sets.in) sets of T relations: no violating set"
echo ALL DONE
