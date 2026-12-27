#!/bin/bash
# Writes OrderFive/Data/*.lean and OrderFive/Checked/*.lean, or the same files in the folder $1.
# Needs g++ and python3. Takes one to two minutes on 4 cores.
set -e; H="$(cd "$(dirname "$0")" && pwd)"; O="${1:-$H/..}"; mkdir -p "$O/Data" "$O/Checked"; T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
g++ -O2 -std=c++17 -o "$T/gen" "$H/gen.cpp"
g++ -O2 -std=c++17 -o "$T/table" "$H/table.cpp"
for x in groups short colour place power swap; do
  echo "$x"; if [ $x = colour ]; then python3 "$H/colour.py" "$O"; else python3 "$H/$x.py" "$T" "$O"; fi
done
