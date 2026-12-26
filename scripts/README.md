# Experiment scripts

Run these from a working folder that contains the cycle files they read. Copy `cycles/big3_nN_bracelet.txt` to `gham_N.txt` (bracelet-gluing cycles) and `cycles/big3_nN.txt` to `ham_N.txt` (general-merging cycles).

| Script | What it does | Report section |
|---|---|---|
| `explore.py` | Size, connectivity, diameter, girth for n = 4–8 | 3 |
| `altrel.py` | Shortest relators alternating A with B or C | A.2 |
| `merge.py` | Union-find greedy merging (does not reach one cycle) | A.1 |
| `rule.py` | Bracelet helpers, cycle counting for a set S, n = 4 exhaustive search | 7.2, A.6 |
| `rule2.py` | Naive induction with four lift rules (fails) | A.6 |
| `rule3.py`, `lift2.py` | All single, paired and tripled lifts at n = 5 (all fail) | A.6 |
| `predsearch.py` | Simple adjacency predicates for S (all fail at n = 5) | A.7 |
| `extract.py` | Recovers the set S from a cycle file: `python3 extract.py 8 gham` | A.5 |
| `tmodel.py` | Checks the carrier reformulation (T-cycles = 2 × graph cycles) | 7.4, A.9 |
| `words_N.txt` | Relator words for Method 1 (`../genwords.py N 2N+2`) | 4 |
| `shift_invariant.py` | All gluing sets invariant under v → v+1, n = 4–6: none gives one cycle | NOTES.md, 8 |
