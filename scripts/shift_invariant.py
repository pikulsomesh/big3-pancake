# Exhaustive check for n = 4, 5, 6: over every gluing set S that is invariant under the value
# shift v -> v+1 (mod n), count the cycles left after switching on S. See NOTES.md, section 8.
import itertools

def run(n):
    stacks = list(itertools.permutations(range(n)))
    index = {p: i for i, p in enumerate(stacks)}
    nb = [[index[p[:k][::-1] + p[k:]] for k in (n, n - 1, n - 2)] for p in stacks]

    def shape(p):  # the bracelet K of the top n-1 values, read relative to the bottom value x
        q = [(v - p[-1]) % n for v in p[:-1]]
        i = q.index(1)
        a = q[i:] + q[:i]
        return min(tuple(a), tuple(a[:1] + a[:0:-1]))

    shapes = {s: i for i, s in enumerate(sorted(set(map(shape, stacks))))}
    cls = [shapes[shape(p)] for p in stacks]
    counts = {}
    for S in range(1 << len(shapes)):
        seen = bytearray(len(stacks))
        cycles = 0
        for s in range(len(stacks)):
            if seen[s]:
                continue
            cycles += 1
            u = s
            while not seen[u]:
                seen[u] = 1
                u = nb[u][0]
                seen[u] = 1
                u = nb[u][2 if S >> cls[u] & 1 else 1]
        counts[cycles] = counts.get(cycles, 0) + 1
    print(f"n={n}: {1 << len(shapes)} shift-invariant sets, fewest cycles {min(counts)}, Hamiltonian sets {counts.get(1, 0)}")

for n in (4, 5, 6):
    run(n)
