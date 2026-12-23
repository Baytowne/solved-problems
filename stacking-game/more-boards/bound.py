"""Checks that every a by b chessboard with a, b >= 224 needs at most ab/66 + 16 stacks.

8 and 33 have no common factor, so every a >= 224 is 8i + 33j. Copies of the 8 by 33 board
then fill every a by 264 board with stacks of 66. Cutting off strips of width 264 leaves both
sides between 224 and 487, and this table cuts those boards into ones replayed by check.py.
"""
import glob, os
from fractions import Fraction
from operator import add
from check import HERE, replay

N = 487
base = {}
for path in glob.glob(HERE + '/boards/K*.json') + glob.glob(HERE + '/small/K*.json'):
    if os.path.basename(path).startswith('KT'):
        continue
    name, k, _ = replay(path)
    a, b = map(int, name.split(' by '))
    base[a, b] = base[b, a] = k

assert all(any((a - 33 * j) % 8 == 0 for j in range(a // 33 + 1)) for a in range(224, 488))
f = [[0] * (N + 1) for _ in range(N + 1)]
for a in range(1, N + 1):
    for b in range(1, a + 1):
        v = base.get((a, b), a * b)
        if b > 1:
            v = min(v, min(map(add, f[a][1:b // 2 + 1], f[a][b - 1:b - b // 2 - 1:-1])))
        if a > 1:
            v = min(v, min(map(add, f[b][1:a // 2 + 1], f[b][a - 1:a - a // 2 - 1:-1])))
        f[a][b] = f[b][a] = v
extra = max(Fraction(66 * f[a][b] - a * b, 66) for a in range(224, N + 1) for b in range(224, N + 1))
print(f'most stacks over ab/66: {float(extra):.2f}')
assert extra <= 16
