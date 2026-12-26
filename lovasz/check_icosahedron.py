# Two finite facts used in NONBIPARTITE.md, section 5, for the icosahedron.
from itertools import combinations
E = {(0, i) for i in range(1, 6)} | {(11, i) for i in range(6, 11)}
for i in range(5):
    E |= {(1 + i, 1 + (i + 1) % 5), (6 + i, 6 + (i + 1) % 5), (1 + i, 6 + i), (1 + i, 6 + (i + 1) % 5)}
E = {tuple(sorted(e)) for e in E}
adj = lambda x, y: tuple(sorted((x, y))) in E
faces = [t for t in combinations(range(12), 3) if all(adj(*p) for p in combinations(t, 2))]
assert len(E) == 30 and len(faces) == 20 and all(sum(x in e for e in E) == 5 for x in range(12))

# (a) fewest edges leaving a set of k points
for k in range(3, 10):
    print("size", k, "fewest edges leaving:", min(sum((x in A) != (y in A) for x, y in E)
          for A in map(set, combinations(range(12), k))))

# (b) five faces that avoid point 11 and form a forest (a tree on the other 11 points)
def forest(fs):
    p = list(range(12))
    def find(x):
        while p[x] != x: x = p[x]
        return x
    for t in fs:
        r = {find(x) for x in t}
        if len(r) < 3: return False
        r = list(r); p[r[1]] = p[r[2]] = r[0]
    return True
print("forest avoiding 11:", next(fs for fs in combinations([f for f in faces if 11 not in f], 5) if forest(fs)))
