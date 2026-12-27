#!/bin/bash
# Writes all files in Checked/ and Data/ again. Needs g++, python3 and numpy. About one minute on 4 cores.
set -e
cd "$(dirname "$0")"
OUT=$(cd .. && pwd); BIN=$(mktemp -d)
g++ -O2 -o $BIN/gen gen.cpp
g++ -O2 -o $BIN/table table.cpp
for f in place short both links group; do echo $f; python3 $f.py $BIN $OUT; done
rm -r $BIN
