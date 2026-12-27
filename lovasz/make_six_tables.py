#!/usr/bin/env python3
"""Write lean/ShortRel/SixData.lean: tables of the points for 4, 6 and 7 neighbours (SIX_POINTS.md, section 4).

Points are cosets of <b,c>, and a, b, c = 0, 1, 2 act from the left. Coset enumeration gives the table. The
other lists are certificates: Lean checks them, so nothing here has to be trusted.
    python3 make_six_tables.py > lean/ShortRel/SixData.lean
"""
S = [2, 0, 1, 0, 2]            # s = c(aba)c
R = [1, 2, 1, 2, 1]            # r = bcbcb


def relations(d):              # same order as `ShortRel.Table.rel`
    return [[0, 1] * 3, S + [0] + S + [0], S + [1] + S + [1], R + [0] + R + [0], [1, 2] * d]


def cosets(d, limit=5000):
    """Todd-Coxeter for <b,c>; returns the table and a shortest word for each point."""
    tab, parent = [[None] * 3], [0]

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    def edge(g, i, j):
        todo = [(g, i, j)]
        while todo:
            g, i, j = todo.pop()
            i, j = find(i), find(j)
            for x, y in ((i, j), (j, i)):
                old = tab[x][g]
                if old is None:
                    tab[x][g] = y
                elif find(old) != find(y):
                    p, q = sorted((find(old), find(y)))
                    parent[q] = p
                    todo += [(h, p, tab[q][h]) for h in range(3) if tab[q][h] is not None]

    def go(g, i):
        if tab[i][g] is None:
            tab.append([None] * 3)
            parent.append(len(parent))
            edge(g, i, len(parent) - 1)
        return find(tab[i][g])

    edge(1, 0, 0)
    edge(2, 0, 0)
    i = 0
    while i < len(tab):
        assert len(tab) < limit
        for w in relations(d):
            if find(i) != i:
                break
            x = i
            for g in reversed(w[1:]):
                x = go(g, x)
            edge(w[0], x, i)
        i += 1
    order, word = [0], {0: []}
    for x in order:
        for g in range(3):
            y = find(tab[x][g])
            if y not in word:
                word[y] = [g] + word[x]
                order.append(y)
    number = {x: k for k, x in enumerate(order)}
    return [[number[find(tab[x][g])] for x in order] for g in range(3)], [word[x] for x in order]


def data(d):
    A, W = cosets(d)
    n = len(W)

    def act(w, i):
        for g in reversed(w):
            i = A[g][i]
        return i

    tree = [(w[0], W.index(w[1:]), i) for i, w in enumerate(W) if w]
    known = {(1, 0): 0, (2, 0): 0}
    for g, i, j in tree:
        known[g, i], known[g, j] = j, i
    steps, before = [], -1
    while len(steps) > before:             # deduce the other entries one at a time
        before = len(steps)
        for q, rel in enumerate(relations(d)):
            for k in range(len(rel)):
                w = rel[k:] + rel[:k]
                for v in range(n):
                    x = v
                    for g in reversed(w[1:]):
                        x = known.get((g, x))
                    if x is not None and (w[0], x) not in known:
                        known[w[0], x], known[w[0], v] = v, x
                        steps.append((q, k, v))
    assert len(known) == 3 * n
    near = [[act(W[i] + [1, 2] * e + [0], 0) for e in range(d)] for i in range(n)]

    def forest():
        walk, start = [], set()
        for g in (2, 1, 2, 2, 1, 2):
            start.add(act(walk, 0))
            walk = walk + [g, 0]
        triples = [(g, act(g, 0), act(g + [0], 0), act(g + [1, 0], 0))
                   for w in W for e in range(d) for f in ([], [2]) for g in [w + [1, 2] * e + f]]
        triples.sort(key=lambda t: len(t[0]))

        def grow(have, chosen):
            if len(have) == n:
                return chosen
            for g, x, y, z in triples:
                if x not in have and (y in have) != (z in have):
                    found = grow(have | {x, y, z}, chosen + [g])
                    if found:
                        return found
        return grow(start, [])

    return dict(W=W, A=A, nb=near, tr=tree, st=steps), n, forest() if n % 2 == 0 else None


def show(x):
    lines, line = [], "   "
    for part in str(x).split(", "):
        if len(line) + len(part) > 100:
            lines.append(line)
            line = "    "
        line += (" " if line.strip() or not lines else " ") + part + ","
    return "\n".join(lines + [line[:-1]])


print("""import ShortRel.SixTable

/-! The tables for four, six and seven neighbours, written by `lovasz/make_six_tables.py` and checked here by
the kernel. The words for the points, the table and the forest are in the letters `0, 1, 2` for `a, b, c`. -/

namespace ShortRel.Table
""")
for d, name in ((4, "Four"), (6, "Six"), (7, "Seven")):
    fields, n, trees = data(d)
    print(f"/-- {name} neighbours: {n} points. -/\ndef data{d} : Data where\n  d := {d}\n  n := {n}")
    for key, value in fields.items():
        print(f"  {key} :=\n{show(value)}")
    print(f"\ntheorem ok{d} : data{d}.Ok := by constructor <;> decide +kernel\n")
    if trees:
        print(f"theorem forest{d} : Forest data{d}\n{show(trees)} := by\n  constructor <;> decide +kernel\n")
print("end ShortRel.Table")
