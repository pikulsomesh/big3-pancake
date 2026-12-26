"""Checks for SHORTEST_LOOP.md, section 3 (parity form), on random bipartite groups with (ab)^3 = 1.

For C in the cycle space of X (a disjoint union of simple cycles, X being cubic) let
    q(C) = sum over the cycles of (half the length + 1 + number of a-edges leaving to the left).
Tested: q does not depend on the direction of the cycles; q(C + face) = q(C) for every face;
q(C + C') = q(C) + q(C') + C.C'; q(L) = length + number for loops L; q = 1 for (abac)^k.
With an even order, q(C + face) should differ from q(C) exactly when the face has 2j edges with j even.

usage: check_parity_form.py degree maxorder seconds seed
"""
import random
import sys
import time


def involution(n):
    p = random.sample(range(n), n)
    r = list(range(n))
    for j in range(random.randint(1, n // 2)):
        r[p[2 * j]], r[p[2 * j + 1]] = p[2 * j + 1], p[2 * j]
    return tuple(r)


def group(n, limit):
    """Right multiplication tables of a, b, c; element 0 is the identity."""
    gens = [involution(n) for _ in range(3)]
    e = tuple(range(n))
    ab = tuple(gens[1][x] for x in gens[0])
    if ab == e or tuple(ab[ab[x]] for x in ab) != e:
        return None
    index, elements, R = {e: 0}, [e], [[], [], []]
    for g in elements:
        for j in range(3):
            h = tuple(gens[j][x] for x in g)
            if h not in index:
                index[h] = len(elements)
                elements.append(h)
                if len(elements) > limit:
                    return None
            R[j].append(index[h])
    return R


def colouring(R):
    colour = {0: 0}
    todo = [0]
    for g in todo:
        for r in R:
            if r[g] not in colour:
                colour[r[g]] = 1 - colour[g]
                todo.append(r[g])
            elif colour[r[g]] == colour[g]:
                return None
    return colour


def order(R, word):
    g, k = 0, 0
    while True:
        for s in word:
            g = R[s][g]
        k += 1
        if g == 0:
            return k


class Surface:
    def __init__(self, R, colour):
        self.R, self.colour = R, colour
        self.edge = [[min(g, R[j][g]) * 3 + j for j in range(3)] for g in range(len(R[0]))]
        self.faces = []
        for i, j in ((0, 1), (1, 2), (0, 2)):
            seen = set()
            for g in range(len(R[0])):
                if g in seen:
                    continue
                face, u = set(), g
                while u not in seen:
                    seen.add(u)
                    face.add(self.edge[u][i])
                    u = R[i][u]
                    seen.add(u)
                    face.add(self.edge[u][j])
                    u = R[j][u]
                self.faces.append(frozenset(face))

    def cycles(self, C):
        """The simple cycles of C as lists of (vertex, colour in, colour out)."""
        used, out = set(), []
        for e in C:
            g = e // 3
            if g in used:
                continue
            cycle, u, came = [], g, None
            while u not in used:
                used.add(u)
                here = [j for j in range(3) if self.edge[u][j] in C]
                came = here[0] if came is None else came
                go = here[1] if here[0] == came else here[0]
                cycle.append((u, came, go))
                u, came = self.R[go][u], go
            out.append(cycle)
        return out

    def left(self, u, i, j):
        """Is the third edge at u to the left when u is entered by colour i and left by colour j?"""
        # a, b, c are in anticlockwise order at even elements and clockwise at odd ones
        return ((j - i) % 3 == 1) == (self.colour[u] == 0)

    def q(self, C, flip=False):
        total = 0
        for cycle in self.cycles(C):
            total += len(cycle) // 2 + 1
            total += sum(3 - i - j == 0 and self.left(u, i, j) != flip for u, i, j in cycle)
        return total % 2

    def dot(self, C, D):
        """Push C to its left and count the edges of D that it crosses."""
        return sum(self.left(u, i, j) and self.edge[u][3 - i - j] in D
                   for cycle in self.cycles(C) for u, i, j in cycle) % 2

    def random_cycle(self, loop):
        """A random simple cycle; with loop=True its steps are an a-edge, then b or c, from an even element."""
        R, at, path, g, last = self.R, {}, [], 0, None
        while g not in at:
            at[g] = len(path)
            if loop:
                j = 0 if self.colour[g] == 0 else random.choice((1, 2))
            else:
                j = random.choice([j for j in range(3) if j != last])
            path.append(self.edge[g][j])
            g, last = R[j][g], j
        return frozenset(path[at[g]:])


def main():
    n, limit, seconds, seed = map(int, sys.argv[1:5])
    random.seed(seed)
    seen, count, bad = set(), dict.fromkeys(("side", "face", "sum", "loop", "abac"), 0), {}
    bad = dict.fromkeys(count, 0)
    even_faces = even_changed = even_bad = 0
    end = time.time() + seconds
    while time.time() < end:
        R = group(n, limit)
        colour = R and colouring(R)
        if not colour:
            continue
        m, l, k = order(R, (1, 2)), order(R, (0, 2)), order(R, (0, 1, 0, 2))
        key = (len(R[0]), m, l, k)
        if min(m, l) < 3 or key in seen:
            continue
        seen.add(key)
        S = Surface(R, colour)
        odd = m % 2 == 1 and l % 2 == 1
        if odd:
            print("|G|=%d |bc|=%d |ac|=%d k=%d" % key, flush=True)
        for _ in range(150):
            C, D = S.random_cycle(False), S.random_cycle(False)
            for _ in range(random.randrange(3)):
                C ^= S.random_cycle(False)
            f = random.choice(S.faces)
            if not odd:
                even_faces += 1
                changed = S.q(C ^ f) != S.q(C)
                even_changed += changed
                even_bad += changed != (len(f) % 4 == 0)
                continue
            L = S.random_cycle(True)
            tests = {"side": S.q(C) == S.q(C, True), "face": S.q(C ^ f) == S.q(C),
                     "sum": S.q(C ^ D) == (S.q(C) + S.q(D) + S.dot(C, D)) % 2,
                     "loop": S.q(L) == (len(L) // 2 + 1) % 2}
            for name, ok in tests.items():
                count[name] += 1
                bad[name] += not ok
        if odd:
            W, g = set(), 0
            for j in (0, 1, 0, 2) * k:
                W ^= {S.edge[g][j]}
                g = R[j][g]
            if len(W) == 4 * k:
                count["abac"] += 1
                bad["abac"] += S.q(frozenset(W)) != 1
    for name in count:
        print("%-5s %7d tests, %d failures" % (name, count[name], bad[name]))
    print("an order even: %d tests, parity changed in %d, %d failures" % (even_faces, even_changed, even_bad))


main()
