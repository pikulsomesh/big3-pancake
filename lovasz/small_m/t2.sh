# needs ../sparse/sparse.cpp compiled to ../sparse/sparse
for x in "0 43 7 51 400 8" "1 41 7 52 400 8" "0 41 8 53 400 8" "1 47 8 54 400 8" "1 53 9 55 600 4"; do timeout 250 ../sparse/sparse $x | grep -v example| cut -c1-700; done > out/trees2.txt
