#!/bin/bash
# bash run_all.sh PART    PART = lists | second1 | second2 | links | states | counts1 | counts2 | groups | all        (saved output: out/PART.log)
# Each part is independent (own temporary folder), one or two processes. Needs g++ (C++17), python3, about 6 GB memory for second1.
# File names: 5_9 or side 1 = |ac|=5, |bc|=9 ; 9_5 or side 2 = a and b exchanged.
set -e -o pipefail; H=$(cd "$(dirname "$0")"; pwd); P=${1:-all}
if [ $P = all ]; then for p in lists second1 second2 links states counts1 counts2 groups; do bash $0 $p | tee $H/out/$p.log; done; exit; fi
B=$(mktemp -d); trap 'rm -rf $B' EXIT; cp $H/prog/* $H/data/* $B; cd $B
cc(){ g++ -std=c++17 -O3 -o $1 $2.cpp; }; n(){ awk -F'\t' '{x=$'$1';sub(/[:,].*/,"",x);print x}' | sort | uniq -c | tr '\n' ';'; echo; }
case $P in
lists) cc so so
  for q in "5 9" "9 5"; do set -- $q; for r in 3 4; do ./so $1 $2 EXCL 1000000 < T_$1_$2_$r.in | grep -v '^#' > x; echo "T$r $q: $(n 3 < x)"; diff <(cut -f1,3 x | sort) <(grep -v '^#' T_$1_$2_$r.out | grep . | cut -f1,3 | sort) > d || true; echo "  lines that differ from the saved list: $(grep -c '^<' d || true)"; done
    cp W_$1_$2.v s.v; cp W_$1_$2.words s.w; python3 w.py $1 $2 5000000; cmp s.w W_$1_$2.words && cmp s.v W_$1_$2.v && echo "  W list and verdicts as saved"; done ;;
second1) cc check3g check3g; ./check3g 5 9 EXCL 1000000 < ck_5_9_1.in > o; echo "excluded relations of side 1, second program: $(n 2 < o)"; grep '	open' o | cut -f1 > op || true; grep -F -f op ck_5_9_1.in > r.in || true; ./check3g 5 9 EXCL 60000000 < r.in > o2; echo "the open ones with larger tables: $(n 2 < o2)";;
second2) cc check3g check3g; for x in "9 5 ck_5_9_2" "5 9 ckM" "5 9 ckX" "9 5 ckY" "9 5 ovlck"; do set -- $x; ./check3g $1 $2 EXCL 20000000 < $3.in > o; echo "$3: $(n 2 < o)"; done;;
links) cc check3g check3g; for s in "1 5 9" "2 9 5"; do set -- $s; f=pr_5_9_$1.in; ./check3g $2 $3 PROVE 3000000 < $f > o || true; grep '	proved' o | cut -f1 | sort -u > a; grep -v -F -f a $f > r || true; ./check3g $2 $3 PROVE 20000000 < r | grep '	proved' | cut -f1 | sort -u >> a || true; echo "side $1: $(sort -u a | wc -l) of $(cut -d'|' -f1 $f | sort -u | wc -l) links proved"; done;;
states) cc so so; G=abcbcacbca,abcbcbcbcacbcbcbca,bcbcacbcbc,abcbcbcacbcbca,bcbcbcabacbcbcbc,abcbcbcbcabacbcbcbca,abcbcabacbca,abcbcbcabacbcbca; python3 fail2.py 5 9 $G; python3 finalstates.py 5 9 $G; python3 dropstates.py 5 9; python3 ovl.py; python3 m1ovl.py;;
counts1) cc count count; python3 cb5.py; python3 cb9.py; ./count 9 5 < s95f; mkdir -p in/95; for k in 3 4; do cut -d'|' -f1 T_9_5_$k.in > in/95/T$k.words; done; cp s95f in/95/sets.in; python3 step3_95.py 9 5 > o; echo "step3 (second program, m=5): $(grep -c 'methods agree: True.*not contradicted: 0 ' o) of $(wc -l < s95f) sets contradicted in all cases";;
counts2) cc count count; split -n l/2 SF_5_9.txt q_; ./count 5 9 < q_aa > a & ./count 5 9 < q_ab > b; wait; tail -n 1 a; tail -n 1 b;;
groups) cc chkg check_groups; gzip -dc cycles.txt.gz > c; ./chkg c < fin_final.in; sed 's/const int l=5,m=9;/const int l=9,m=5;/' check_groups.cpp > cg2.cpp; g++ -std=c++17 -O3 -o chkg2 cg2.cpp; cp ovl_all.in oi; gzip -dc cycles_overlap.txt.gz > c2; ./chkg2 c2 < oi;;
esac
