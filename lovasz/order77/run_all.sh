#!/bin/bash
# bash run_all.sh : repeats the computations used in ORDER77.md, except two searches whose results are saved and checked here:
# the paths and normalisers (in/links.in, in/certs.in) and the Hamilton cycles (out/cycles.txt.gz).
# About 65 minutes, one core, up to 4 GB. Needs g++ (C++17) and python3, no packages.
set -e -o pipefail; cd "$(dirname "$0")"; B=$(mktemp -d); trap 'rm -rf $B' EXIT; mkdir -p out lists
for x in "rel relations" "chk check2" "grp check_groups"; do set -- $x; g++ -std=c++17 -O3 -o $B/$1 $2.cpp; done
one(){ $B/rel 7 7 ONE 1000000 <in/$1.in >out/$1.tsv; case $1 in WW|cross|norm_final) python3 retry.py $B/rel $1 tsv 5000000;; esac
  $B/chk 7 7 ONE 300000 <in/$1.in >out/$1.check2; for L in 3000000 12000000; do python3 retry.py $B/chk $1 check2 $L first; done; python3 compare.py $1; }
prove(){ $B/rel 7 7 PROVE 12000000 <in/$1.in >out/$1.tsv; $B/chk 7 7 PROVE ${2:-3000000} <in/$1.in >out/$1.check2; python3 prove2.py $B/chk $1
  echo "$1: $(grep -c '	proved' out/$1.tsv) and $(grep -c '	proved' out/$1.check2) of $(wc -l <out/$1.tsv) proved"; ! grep -q NOT out/$1.tsv out/$1.check2; }
for k in 2 3 4; do $B/rel 7 7 T $k >in/T$k.words; awk 'NF{print $1}' in/T$k.words >lists/T$k.txt; done; $B/rel 7 7 W >in/W.words 2>/dev/null; awk '{print $1}' in/W.words >lists/W.txt
python3 make.py 1; for f in T2 T3 T4 W; do one $f; done
for f in T3 T4 W; do awk -F'\t' '$1!~/^#/&&$3=="open"{sub(/^[^:]*:/,"",$1);print $1}' out/$f.tsv >lists/${f}_open.txt; done
python3 make.py 2; for f in overlap WW cross TT link_points norm_final; do one $f; done
prove E_prove; prove norm_prove; prove link_prove 1500000
python3 make.py 3; python3 check_states.py | tee out/check_states.txt
python3 step3.py 7 7 >out/step3.txt; head -1 out/step3.txt; echo "step3: $(grep -c 'methods agree: True.*not contradicted: 0 ' out/step3.txt) of $(wc -l <in/sets.in) sets of T relations: no violating set; least b(2): $(grep -o 'b(2)=[0-9]*' out/step3.txt | sort -t= -k2 -n | head -1)"
gzip -dc out/cycles.txt.gz >$B/cycles; $B/grp $B/cycles <in/finite.in | tee out/check_groups.txt
echo ALL DONE
