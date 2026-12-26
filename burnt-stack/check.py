#!/usr/bin/env python3
"""Independent checker for the burnt-stack result. Standard library only.

    python3 check.py solutions.txt [MAX_N]

For each line "n: k1 k2 ..." it
  1. replays the flips on -I_n = [-1, -2, ..., -n] and checks that the result is [1, 2, ..., n];
  2. checks that the number of flips equals Cibulka's lower bound floor(3(n+1)/2);
  3. looks for a witness (v, t1, t2, t3) of the property (*) defined in README.md;
  4. from every witness, applies the insertion step (4 more pancakes, 6 more flips) again and
     again up to MAX_N, replaying every sequence in full and checking that (v+2) is again a witness.
"""
import sys


def flip(s, k):
    return [-x for x in reversed(s[:k])] + s[k:]


def start(n):
    return [-i for i in range(1, n + 1)]


def solves(n, flips):
    s = start(n)
    for k in flips:
        if not 1 <= k <= n:
            return False
        s = flip(s, k)
    return s == list(range(1, n + 1))


def lower_bound(n):
    return 3 * (n + 1) // 2


def is_pair(x, y, a, b):
    """Do neighbours x, y (top to bottom) read as a, b, or as b, a turned over?"""
    return (x, y) in ((a, b), (-b, -a))


def witnesses(n, flips):
    """All (v, t1, t2, t3) satisfying (*). Times are 0-based flip numbers."""
    states = [start(n)]
    for k in flips:
        states.append(flip(states[-1], k))

    def cuts(a, b, lo, hi):
        """Flip numbers t with lo <= t < hi that separate the neighbours a, b."""
        return [t for t in range(lo, hi) if flips[t] < n
                and is_pair(states[t][flips[t] - 1], states[t][flips[t]], a, b)]

    found, end = [], len(flips)
    for t1, k in enumerate(flips):
        s = states[t1]
        if k == n or s[k] >= 0 or s[k - 1] != s[k] + 1 or s[k - 1] >= 0:
            continue
        v, p = -s[k - 1], s[0]                       # (T1): [p ... -v | -(v+1) ...]
        if v + 2 > n or cuts(-v, -(v + 1), 0, t1):   # first cut of the pair v, v+1
            continue
        later = cuts(-p, -(v + 1), t1 + 1, end)      # cuts of the junction J
        if not later:
            continue
        t3 = later[0]
        s, k = states[t3], flips[t3]
        if not (s[0] == v + 2 and s[k - 1] == -p     # (T3): [v+2 ... -p | -(v+1) -v ...]
                and s[k:k + 2] == [-(v + 1), -v]):
            continue
        for t2 in range(t1 + 1, t3):                 # (T2): [-v ... | v+1 p ...]
            s, k = states[t2], flips[t2]
            if s[0] == -v and s[k:k + 2] == [v + 1, p] and not cuts(v, v + 1, t2 + 1, end):
                found.append((v, t1, t2, t3))
    return found


def insert(n, flips, witness):
    """The insertion step: a sequence for n + 4 with 6 more flips, and its new witness."""
    v, t1, t2, t3 = witness
    s, out = start(n + 4), []
    for t, k in enumerate(flips):
        old = [i for i, x in enumerate(s) if not v < abs(x) <= v + 4]
        # cut directly below the k-th old pancake (a full flip stays a full flip)
        q = n + 4 if k == n else old[k - 1] + 1
        for m in ([q + 2, q + 4, q + 2] if t in (t1, t2, t3) else [q]):
            s = flip(s, m)
            out.append(m)
    return out, (v + 2, t1, t2 + 3, t3 + 6)


def read(path):
    for line in open(path):
        line = line.split("#")[0].strip()
        if line:
            head, body = line.split(":")
            yield int(head), [int(x) for x in body.split()]


def main():
    path = sys.argv[1]
    max_n = int(sys.argv[2]) if len(sys.argv) > 2 else 120
    good, covered = True, {}
    for n, flips in read(path):
        ok = solves(n, flips) and len(flips) == lower_bound(n)
        ws = witnesses(n, flips) if ok else []
        print(f"n={n} flips={len(flips)} bound={lower_bound(n)} "
              f"{'OK' if ok else 'FAIL'} witnesses of (*): {ws}")
        good &= ok
        for w in ws:
            m, f, x = n, flips, w
            covered.setdefault(n % 4, []).append(n)
            while m + 4 <= max_n:
                f, x = insert(m, f, x)
                m += 4
                if not (solves(m, f) and len(f) == lower_bound(m) and x in witnesses(m, f)):
                    print(f"   insertion from {w} FAILED at n={m}")
                    good = False
                    break
            else:
                print(f"   insertion from {w} checked up to n={m}")
    for r in sorted(covered):
        print(f"n = {r} mod 4: covered for all n >= {min(covered[r])}")
    print("ALL CHECKS PASSED" if good else "SOME CHECK FAILED")
    sys.exit(not good)


if __name__ == "__main__":
    main()
