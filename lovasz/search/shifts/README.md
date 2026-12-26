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
