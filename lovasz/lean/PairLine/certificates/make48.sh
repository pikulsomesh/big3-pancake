#!/bin/bash
# Writes PairLine/Tables.lean. Needs g++ and python3. Takes a few seconds.
set -e; H="$(cd "$(dirname "$0")" && pwd)"; T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
g++ -O2 -std=c++17 -o "$T/table" "$H/../../OrderSix/certificates/table.cpp"
R="abababab bcbcbcbc abacabac"
"$T/table" words $R acacac > "$T/A.txt"; "$T/table" words $R acacacabacbcb > "$T/B.txt"
python3 "$H/table48.py" "$T" > "$H/../Tables.lean"
