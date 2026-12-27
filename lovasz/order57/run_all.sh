#!/bin/bash
# Reproduces the computations used in ORDER57.md, except two searches whose results are saved and checked here:
# the paths in in/links.in and the Hamilton cycles in out/*/cycles.txt.gz (./run_all.sh search repeats the second one, up to an hour).
# About 15 minutes, one core. Needs g++ (C++17) and python3, no packages. 57 means |ac|=5, |bc|=7; 75 means |ac|=7, |bc|=5.
set -e -o pipefail; cd "$(dirname "$0")"; B=$(mktemp -d); trap 'rm -rf $B' EXIT; mkdir -p out/57 out/75
g++ -std=c++17 -O3 -o $B/rel relations.cpp; g++ -std=c++17 -O3 -o $B/chk check2.cpp; g++ -std=c++17 -O3 -o $B/grp groups.cpp
one(){ local l=${1:0:1} m=${1:1:1}; $B/rel $l $m ONE ${4:-1000000} <in/$1/$2.in >out/$1/$2.tsv; $B/chk $l $m ONE ${3:-300000} <in/$1/$2.in >out/$1/$2.check2; python3 retry.py $B/chk $l $m $2; python3 compare.py $l $m $2; }
prove(){ local l=${1:0:1} m=${1:1:1}; $B/rel $l $m PROVE 1500000 <in/$1/$2.in >out/$1/$2.tsv; $B/chk $l $m PROVE 1500000 <in/$1/$2.in >out/$1/$2.check2
  echo "$1 $2: $(grep -c '	proved' out/$1/$2.tsv) and $(grep -c '	proved' out/$1/$2.check2) of $(wc -l <out/$1/$2.tsv) proved"; ! grep -q NOT out/$1/$2.tsv out/$1/$2.check2; }
for K in 57 75; do for k in 2 3 4; do $B/rel ${K:0:1} ${K:1:1} T $k >in/$K/T$k.words; done; $B/rel ${K:0:1} ${K:1:1} W >in/$K/W.words 2>/dev/null; done
python3 make.py 1; for K in 57 75; do for f in T2 T3 W; do one $K $f; done; done; one 57 T4 1000000; one 75 T4
python3 make.py 2; for f in WW overlap; do one 57 $f; one 75 $f; done; one 57 TT 1000000; one 75 TT; one 57 link_points; one 75 link_points; one 57 cross 3000000 3000000; one 57 norm_finite
prove 57 norm_prove; prove 57 link_prove; prove 75 link_prove
python3 make.py 3; python3 check_connected.py | tee out/check_connected.txt
for K in 75 57; do python3 step3.py ${K:0:1} ${K:1:1} >out/$K/step3.txt; head -1 out/$K/step3.txt; echo "$K step3: $(grep -c 'methods agree: True.*not contradicted: 0 ' out/$K/step3.txt) of $(wc -l <in/$K/sets.in) sets of T relations: no violating set"; done
if [ "$1" = search ]; then for K in 75 57; do $B/grp ${K:0:1} ${K:1:1} $B/c 2400 <in/$K/finite.in; gzip -nc $B/c >out/$K/cycles.txt.gz; done; fi
for K in 75 57; do python3 check_groups.py ${K:0:1} ${K:1:1}; done | tee out/check_groups.txt
echo ALL DONE
