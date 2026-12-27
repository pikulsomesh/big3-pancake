"""The words of Data/Places57.lean and Data/Places75.lean and the relations of Both.lean."""
import os, re
D = os.path.dirname(os.path.abspath(__file__)) + '/../Data/Places'
def load(n):
    s = open(f'{D}{n}.lean').read(); s = s[s.index(f'def words{n}'):s.index(f'def tags{n}')]
    return [''.join('abc'[int(x)] for x in w.split(',')) for w in re.findall(r'\[([\d,]+)\]', s)]
W57, W75 = load('57'), load('75')
BAD75 = [[k] for k in range(8)] + [[9, 10]]
LEFT = ((0, 2), (0, 7), (1, 5), (2, 0), (2, 4))      # the pairs of bad words that are possible
PAIRS57 = [(i, j) for i in range(7, 12) for j in range(i + 1, 12)]
PAIRS75 = [(8, 9), (8, 10)]
swap = lambda w: w.translate(str.maketrans('ab', 'ba'))
comm = lambda p, q: p + q + p[::-1] + q[::-1]
inv = lambda w: ['c' + w + 'c' + w, 'aba' + w + 'aba' + w]          # invRel
rel = lambda w: inv(w) + [comm(w, 'abac')]                          # tRel
def allw(js, ks): return [W57[j] for j in js] + [swap(W75[k]) for k in ks]
def rels(Q): return [r for w in Q for r in rel(w)] + [comm(Q[i], Q[j]) for i in range(len(Q)) for j in range(i + 1, len(Q))]
def cross(js, ks): return rels(allw(js, ks))                        # crossR
