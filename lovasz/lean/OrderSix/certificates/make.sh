#!/bin/bash
# Writes the certificate files OrderSix/Data/*.lean. Needs g++ and python3. Takes about 10 seconds.
set -e; H="$(cd "$(dirname "$0")" && pwd)"; O="$H/../Data"; mkdir -p "$O"; T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
g++ -O2 -std=c++17 -o "$T/gen" "$H/gen.cpp"
emit(){ # name comment < lines of gen
  python3 "$H/emit.py" "$1" "$2" > "$O/$1.lean"; }
for x in "J 6 5" "J 8 5" "J 8 7" "J 10 7" "J3 6 7" "J3 6 8" "J2 6 6" "BL 6 5" "BL 8 5" "BL 8 7" "BL 10 7" "TRI 8 5" "TRI 10 7" "OV 5 6" "OV 5 8" "OV 7 6" "OV 7 8"; do
  n="${x// /_}"; python3 "$H/words.py" $x | "$T/gen" 20000 x | emit "$n" "list $x"; done
T1=abcbcabcbcbcbabcbcbcbcbc; T2=abcbabcbcbcbcabcbcbc
(for R in abcbabcbabcb abcbcbabcbcbabcbcb abcbcbcbabcbcbcbabcbcbcb abcbcbcbcbabcbcbcbcbabcbcbcbcb abcbcbcbcbcbabcbcbcbcbcbabcbcbcbcbcb; do
  for t in $T1 $T2; do echo 10 7 $R , $t; done; done; echo 10 7 $T1 , $T2) | "$T/gen" 100000 x | emit PAIRS_10_7 "pairs of relations for 10 7"
(echo 7 6 bacacacacabacacacaca; echo 7 8 bacacacacabacacacaca) | "$T/gen" 200000 x abacabacabac | emit SHORT "(abac)^3 = 1"
# the three small groups for which the Hamilton cycle is written down
g++ -O2 -std=c++17 -o "$T/table" "$H/table.cpp"
special(){ # name l m relation
  "$T/table" $2 $3 $4 > "$T/t"; python3 "$H/special.py" $1 "$H/../../../order6/out/cycle_$1.txt" < "$T/t" > "$O/T_$1.lean"
  python3 "$H/special.py" words < "$T/t" | sed "s/^/$2 $3 $4 , /" | "$T/gen" 200000 x | emit R_$1 "representatives of the classes in the group with ${1:0:3} elements"; }
special 240 6 5 acacbcbcbabcbcbc
special 672a 8 7 acacacbcbcbcbcbcbabcbcbcbcbcbc
special 672b 8 7 acacacbcbcbcbcbabcbcbcbcbc
