#!/bin/bash
# Reproduces every computation the proof in ORDER6.md depends on. Needs g++ (C++17) and python3, no network.
# Usage: bash run_all.sh [OUTDIR]      default OUTDIR: ./out. At most 2 processes, about 2 minutes. Exit code 0 = everything agrees.
set -e -o pipefail
H="$(cd "$(dirname "$0")" && pwd)"; O="${1:-$H/out}"; mkdir -p "$O"; T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
g++ -O2 -std=c++17 -o "$T/enumerate" "$H/enumerate.cpp"; g++ -O2 -std=c++17 -o "$T/survivors" "$H/survivors.cpp"; cd "$O"
echo "== enumerations (last line of each table, and the survivors)"
run(){ for x in "$@"; do f="$(echo $x | tr ' ' _).tsv"; "$T/enumerate" $x > "$f"; done; }
A=("J 6 5" "J 8 5" "J 8 7" "J 6 6" "J 6 7" "J 6 8" "BL 6 5" "BL 8 5" "BL 8 7" "BL 10 7" "TRI 8 5" "PAIRS 10 7" "OV 5 6" "OV 5 8" "J 10 7")
B=("OV 7 6" "OV 7 8" "TRI 10 7")
run "${A[@]}" & p=$!; run "${B[@]}"; wait $p
for x in "${A[@]}" "${B[@]}"; do f="$(echo $x | tr ' ' _).tsv"; tail -1 $f; grep -v '^#' $f | grep SURVIVES | sed 's/^/   /' || true; done
echo "== survivors: quotients and Hamilton cycles"
"$T/survivors" 6 5 acacbcbcbacbcb cycle_240.txt
"$T/survivors" 8 7 acacacbcbcbcbcbcbacb cycle_672a.txt
"$T/survivors" 8 7 acacacbcbcbcbcbacbcb cycle_672b.txt
"$T/survivors" 7 6 bacacacacabacacacaca cycle_2184.txt
"$T/survivors" 7 8 bacacacacabacacacaca cycle_21504.txt
echo "== second check in Python, no shared code"
python3 "$H/verify.py" ineq
python3 "$H/verify.py" cycle cycle_*.txt
python3 "$H/verify.py" table J_*.tsv BL_*.tsv TRI_8_5.tsv PAIRS_10_7.tsv OV_5_*.tsv > "$T/v1" & p=$!
python3 "$H/verify.py" table TRI_10_7.tsv OV_7_*.tsv; wait $p; cat "$T/v1"
echo "DONE"
