#!/usr/bin/env python3
"""The words of the lists in lovasz/order6/ORDER6.md, in the order in which Lists.lean goes through them.
Usage: python3 words.py LIST l m        one line "l m word" for each relation"""
import sys
def dw(x, p='bc'): return p * (x // 2) + p[0] * (x % 2)
def words(name, l, m):
    if name == 'J':
        for i in range(2, l // 2 + 1):
            for x in range(2 * m):
                for y in range(2 * m):
                    if (x + y) % 2 == 1: yield 'ac' * i + dw(x) + 'a' + dw(y)
    elif name in ('J2', 'J3'):
        for x in range(2 * m):
            for y in range(2 * m):
                if (x + y) % 2 == 1: yield 'ac' * int(name[1]) + dw(x) + 'a' + dw(y)
    elif name == 'BL':
        for i in range(1, l):
            for k in range(m): yield 'ab' + 'ac' * i + 'ba' + dw(2 * k)
    elif name == 'TRI':
        for y in range(1, 2 * m):
            for z in range(y, 2 * m):
                for w in range(y, 2 * m):
                    if (y + z + w) % 2 == 1: yield 'a' + dw(y) + 'a' + dw(z) + 'a' + dw(w)
    elif name == 'OV':
        for x in range(1, 2 * l):
            for y in range(1, 2 * l):
                if (x + y) % 2 == 0: yield 'b' + dw(x, 'ac') + 'b' + dw(y, 'ac')
if __name__ == '__main__':
    name, l, m = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for w in words(name, l, m): print(l, m, w)
