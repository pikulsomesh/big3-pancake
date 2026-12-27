#!/bin/bash
# Repeats the computations of LAST_PAIRS.md. Run anywhere; about 10 minutes, up to 2 GB. The slow Felsch program check2.cpp is not run again: its output is in out/*.check2.
H=$(cd "$(dirname "$0")" && pwd); cd "$H/.."; export BIN=$(mktemp -d) PYTHONDONTWRITEBYTECODE=1
g++ -O2 -std=c++17 -I. -o $BIN/R relations.cpp; g++ -O3 -std=c++17 -o $BIN/check3 $H/check3.cpp
s(){ cut -f2- | grep -o 'excluded\|finite[^(]*\|open\|NOT PROVED\|proved' | sort | uniq -c; }
echo "== Theorem M, blocks"; python3 $H/check_blocks77.py
echo "== counts for M2, M3"; python3 $H/count_T.py
echo "== links"; $BIN/R 7 7 PROVE 20000000 < $H/in/link3_prove.in | s; $BIN/check3 PROVE 20000000 < $H/in/link3_prove.in | s
echo "== points of the links"; $BIN/R 7 7 ONE 40000000 < $H/in/link3_points.in | grep -v '^#' | cut -f1,3 | s; $BIN/check3 EXCL 60000000 < $H/in/link3_points.in | s
echo "== partner points"; $BIN/R 7 7 ONE 3000000 < $H/in/partner.in | grep -v '^#' | cut -f1,3 | s; $BIN/check3 EXCL 5000000 < $H/in/partner.in | s
echo "== states"; python3 $H/check_states3.py
echo "== two older computations"; $BIN/check3 INDEX 60000000 < $H/in/confirm_cross.in; $BIN/check3 PROVE 60000000 < $H/in/confirm_line49.in
echo "== groups modulo 13"; python3 $H/real_test.py 13 | grep -c 'forest exists'
rm -r "$BIN"
