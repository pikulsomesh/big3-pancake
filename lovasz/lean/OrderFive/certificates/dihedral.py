"""Numbers of the elements of ⟨b, c⟩ and normal forms of the words a y1 a y2 ..., as in OrderFive/Words.lean."""
import itertools
mul = lambda x, y: 2 * ((x // 2 + (y // 2 if x % 2 == 0 else 5 - y // 2)) % 5) + (x + y) % 2
inv = lambda x: x if x % 2 else 2 * ((5 - x // 2) % 5)
word = lambda l: ''.join('a' + 'bc' * (y // 2) + 'b' * (y % 2) for y in l)
num = lambda l: int(''.join(map(str, l)))
def canon(l):
    r = [inv(y) for y in reversed(l)]
    return min(tuple(z[i:] + z[:i]) for z in (list(l), r) for i in range(len(l)))
def classes(r):
    return sorted({canon(l) for l in itertools.product(range(2, 10), repeat=r) if (sum(l) + r) % 2 == 0})
T3, T4 = classes(3), classes(4)
def red(l):
    l = list(l)
    while 1:
        n = len(l)
        if 0 in l:
            i = l.index(0); l = l[i:] + l[:i]
            if n == 1: return True, l
            if n == 2: return False, [l[1]]
            l = l[2:-1] + [mul(l[-1], l[1])]
        elif 1 in l and n >= 2:
            i = l.index(1); l = l[i:] + l[:i]
            l = [mul(1, mul(l[1], 1))] if n == 2 else [mul(1, l[1])] + l[2:-1] + [mul(l[-1], 1)]
        else: return True, l
# the relations that are neither excluded nor finite, section 8 of ORDER5.md
OPEN = [(3,3,3), (5,5,5), (7,7,7), (2,2,2,2), (3,3,3,3), (4,4,4,4), (3,5,3,5), (5,5,5,5), (4,6,4,6), (3,7,3,7), (5,7,5,7), (7,7,7,7), (3,9,3,9)]
# pairs of them that need no certificate, because the count works for them
OPAIR = [(4,7), (4,11), (7,11), (4,10), (11,12), (6,11), (7,9)]
