# Searches for SHIFTS.md

Need GAP with `transgrp`, Python with `pynauty`, and a C++ compiler.

**Section 4, graphs that are not Cayley graphs.** For each degree n:

    echo 'run(20,3000); QUIT;' > d20.g        # degree, largest group order
    gap -q graphs.g d20.g                     # writes /tmp/sh/out_20
    cd /tmp/sh && python3 automorphisms.py 20 > t20.g; echo 'QUIT;' >> t20.g
    gap -q regular.g t20.g                    # prints the graphs without a regular subgroup

`automorphisms.py` keeps one graph of each isomorphism type and drops those with more than 4,000 automorphisms.
The folder `/tmp/sh` is written into `graphs.g`.

**Section 5, elements with fixed points.**

    echo 'Read("fixing.g"); run(12,12,20000,"g_12.txt"); QUIT;' > r.g; gap -q r.g
    g++ -O2 -o ham ham.cpp && ./ham < g_12.txt   # every edge at vertex 0 on a Hamilton cycle?

**Section 5, the stuck situation.** For each degree, and then for each of the four cases left:

    echo 'run(15,3000,250); QUIT;' > b.g; gap -q stuck.g b.g          # degree, group order, class size
    echo 'one(15,28,15,2); QUIT;' > e.g; gap -q two_orbits.g e.g      # degree, group number, class size, order

**Section 5, good subgroups** (conditions of Theorem 6). For each degree:

    echo 'LoadPackage("transgrp");; Read("good.g"); runp(15,3000,250); QUIT;' > p.g; gap -q p.g   # degree, group order, class size

It prints a line `MISS` for a case with an edge that no subgroup covers. `good_max.g` is the same for maximal subgroups only.

**Theorem 14** (SHIFTS_REFLECTIONS.md), steps of the proof in 88 actions, about 15 seconds:

    gap -q symplectic_type.g
