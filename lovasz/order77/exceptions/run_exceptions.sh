#!/bin/bash
# bash exceptions/run_exceptions.sh : repeats the computations of EXCEPTIONS.md. Searches (conq.cpp for the paths, loops.cpp and nloops.cpp for the loops,
# groups.cpp for the Hamilton cycles) are not repeated; their results are saved and checked. Needs the files of ORDER77.md. About 20 minutes, one core.
set -e -o pipefail; cd "$(dirname "$0")/.."; E=exceptions; B=$(mktemp -d); trap 'rm -rf $B' EXIT; export PYTHONDONTWRITEBYTECODE=1
for x in "rel relations" "chk check2" "grp check_groups"; do set -- $x; g++ -std=c++17 -O3 -o $B/$1 $2.cpp; done
g++ -std=c++17 -O2 -o $B/loopcheck $E/loopcheck.cpp; g++ -std=c++17 -O2 -I. -o $B/refl $E/reflection.cpp
python3 $E/make2.py
for f in prove link2_prove; do $B/rel 7 7 PROVE 6000000 <$E/in/$f.in >$E/out/$f.tsv; $B/chk 7 7 PROVE 6000000 <$E/in/$f.in >$E/out/$f.check2; echo "$f: $(grep -c '	proved' $E/out/$f.tsv) and $(grep -c '	proved' $E/out/$f.check2) of $(wc -l <$E/out/$f.tsv) proved"; done
$B/refl
for f in six_T triples link2_points; do $B/rel 7 7 ONE $([ $f = link2_points ] && echo 20000000 || echo 5000000) <$E/in/$f.in >$E/out/$f.tsv; $B/chk 7 7 ONE 300000 <$E/in/$f.in >$E/out/$f.check2; python3 $E/retry2.py $B/chk $f 3000000 >/dev/null; python3 $E/retry2.py $B/chk $f 12000000; done
$B/rel 7 7 SIZE 1000000 <$E/in/six_T2.in >$E/out/six_T2.size; echo "six_T2: $(grep -c ' 1$' $E/out/six_T2.size) of $(wc -l <$E/out/six_T2.size) give one point; others: $(grep -v ' 1$' $E/out/six_T2.size)"
{ awk -F'\t' '$3~/^finite/{print $1"|"$2}' $E/out/six_T.tsv; grep '^abcbcbabcbcb|' $E/in/six_T2.in; } >$E/in/six_finite.in
{ $B/loopcheck bccbcc q <$E/in/six_finite.in; $B/loopcheck bccbcc n <$E/in/six_large.in; } | tee $E/out/six_groups.txt
python3 $E/count_small.py 7 7 "abcabcbcbcbcbcbcabcabcbcbcbcbcbc & abcbcbcbcbabcbcbcbcbcbcbabcbcbcbcbabcbcbcbcbcbcb" 32 8 | tee $E/out/count_small.txt
{ for f in link2_points triples; do awk -F'\t' '$3~/^finite/{print $1"|"$2}' $E/out/$f.tsv; done; } >$E/in/finite2.in
gzip -dc $E/out/cycles2.txt.gz >$B/c; $B/grp $B/c <$E/in/finite2.in | tee $E/out/check_groups2.txt
python3 $E/check_states2.py | tee $E/out/check_states2.txt
echo ALL DONE
