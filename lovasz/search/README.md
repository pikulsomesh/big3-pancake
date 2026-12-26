# Running the searches

GAP 4 with the packages transgrp, primgrp and atlasrep is needed (`gap-defaults` on conda-forge).

```
g++ -O2 -march=native -o all_small all_small.cpp
g++ -O2 -march=native -o cubic_solve cubic_solve.cpp
g++ -O2 -march=native -o count count.cpp

# all vertex-transitive graphs of order 28: groups 1 to 1854
echo 'Read("dump.g"); dump(28,1,1854); QUIT;' > d.g
gap -q d.g | grep -v '#I' | ./all_small > out28.txt
python3 small.py > small.txt
python3 check_exceptions.py < out28.txt      # second, complete search on what had no cycle

./count < small.txt                          # exact numbers of Hamilton cycles

# the arc-transitive graph of PSL(2,79), 60 s limit, cycle written to cyc.txt
echo 'Read("prim.g"); one(79); QUIT;' > p.g
gap -q p.g | grep '^E' > prim_79.txt
./cubic_solve 60 cyc.txt < prim_79.txt
python3 check_cycle.py prim_79.txt cyc.txt

# random cubic Cayley graphs of PSL(2,13), 12 of each kind
echo 'Read("gen.g"); fam("PSL2(13)",PSL(2,13),12); QUIT;' > g.g
gap -q g.g | grep '^C' | ./cubic_solve 20
```

Run `all_small` on a large order in ranges of about 4,000 groups. `TIMEOUT` from `cubic_solve` proves nothing.
