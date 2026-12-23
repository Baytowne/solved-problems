"""Checks patterns.json and builds large king boards from it.

python3 check.py            check the three patterns and the waste limit
python3 check.py 283 379    also build that board and replay every move on it

A cell is (row, column). A stack is a list of moves [from, to], in playing order."""
import json, sys

data = json.load(open('patterns.json'))
load = lambda name: [[(tuple(a), tuple(b)) for a, b in s] for s in data[name]]
BAND8, SIDE, BAND33 = load('band_8_rows_period_33'), load('side_8_rows'), load('band_33_rows_period_8')

def cells(stack):
    return {c for move in stack for c in move}

def play(stack):
    height = dict.fromkeys(cells(stack), 1)
    for a, b in stack:
        assert max(abs(a[0] - b[0]), abs(a[1] - b[1])) == 1, 'not neighbors'
        assert 0 < height[a] <= height[b], 'illegal move'
        height[b] += height[a]
        height[a] = 0
    assert sorted(height.values())[-2:] == [0, 66], 'not one stack of 66'

def move(stack, f):
    return [(f(*a), f(*b)) for a, b in stack]

def shift(stack, dr, dc):
    return move(stack, lambda r, c: (r + dr, c + dc))

def inside(stack, rows, cols):
    return all(0 <= r < rows and 0 <= c < cols for r, c in cells(stack))

def strip(band, height, period, length):
    """Whole stacks of a band that fit in a strip, using the best starting point."""
    best = []
    for s in range(period):
        kept = [t for q in band for j in range(-10, length // period + 10)
                for t in [shift(q, 0, s + period * j)] if inside(t, height, length)]
        best = max(best, kept, key=len)
    return best

def main_block(rows, cols):
    """rows a multiple of 8 (at least 32), cols a multiple of 33 (at least 99)."""
    turn = lambda s: move(s, lambda r, c: (7 - r, cols - 1 - c))
    copies = {frozenset(cells(t)): t for q in BAND8 for j in range(cols // 33 + 3) for t in [shift(q, 0, 33 * j)]}
    other = {frozenset(cells(turn(t))) for t in copies.values()}
    one_period = [t for k, t in copies.items() if k in other] + SIDE + [turn(s) for s in SIDE]
    return [t for q in one_period for i in range(-3, rows // 8 + 3) for t in [shift(q, 8 * i, 0)] if inside(t, rows, cols)]

def split(a, b):
    h = a % 8
    t = next(t for t in range(33) if (8 * t - b) % 33 == 0)
    return a - 33 * h, b - 8 * t, h, t

def build(a, b):
    rows, cols, h, t = split(a, b)
    assert rows >= 32 and cols >= 99, 'board too small'
    out = main_block(rows, cols)
    v, w = strip(BAND8, 8, 33, rows), strip(BAND33, 33, 8, b)
    out += [move(s, lambda r, c: (c, cols + 8 * k + r)) for k in range(t) for s in v]
    out += [shift(s, rows + 33 * k, 0) for k in range(h) for s in w]
    return out

def check_patterns():
    for s in BAND8 + SIDE + BAND33:
        play(s)
        rs, cs = [r for r, _ in cells(s)], [c for _, c in cells(s)]
        assert max(rs) - min(rs) < 32 and max(cs) - min(cs) < 32
    for band, height, period in ((BAND8, 8, 33), (BAND33, 33, 8)):
        c = [(r, k % period) for s in band for r, k in cells(s)]
        assert len(c) == len(set(c)) == height * period and all(0 <= r < height for r, _ in c), 'band'
    # the side pattern and the band copies to its right cover rows 0 to 7 of every column exactly once
    seen = {}
    for s in SIDE:
        for r, c in cells(s):
            assert c >= 0
            seen[r % 8, c] = seen.get((r % 8, c), 0) + 1
    for s in BAND8:
        for j in range(6):
            for r, c in cells(s):
                assert c >= 0
                seen[r, c + 33 * j] = seen.get((r, c + 33 * j), 0) + 1
    assert all(seen.get((r, c)) == 1 for r in range(8) for c in range(150)), 'side pattern'
    # a half-turn sends the band to itself
    mod = lambda f: {frozenset((r, c % 33) for r, c in map(lambda x: f(*x), cells(s))) for s in BAND8}
    assert mod(lambda r, c: (r, c)) == mod(lambda r, c: (7 - r, 32 - c)), 'half-turn'

def waste_limit():
    m = {8 * i * 33 * j - 66 * len(main_block(8 * i, 33 * j)) for i in range(4, 8) for j in range(3, 6)}
    v = {n % 33: 8 * n - 66 * len(strip(BAND8, 8, 33, n)) for n in range(32, 32 + 264, 8)}
    w = {n % 8: 33 * n - 66 * len(strip(BAND33, 33, 8, n)) for n in range(355, 363)}
    assert len(m) == 1 and len(v) == 33 and len(w) == 8
    total = max(max(m) + split(a, b)[3] * v[split(a, b)[0] % 33] + (a % 8) * w[b % 8]
                for a in range(263, 527) for b in range(355, 619))
    return max(m), max(v.values()), max(w.values()), total

if __name__ == '__main__':
    check_patterns()
    print('patterns OK')
    m, v, w, total = waste_limit()
    print(f'cells left over: main block {m}, at most {v} per 8-wide strip and {w} per 33-high strip, at most {total} in all')
    if len(sys.argv) == 3:
        a, b = int(sys.argv[1]), int(sys.argv[2])
        used = set()
        stacks = build(a, b)
        for s in stacks:
            play(s)
            assert inside(s, a, b) and not used & cells(s), 'overlap'
            used |= cells(s)
        left = a * b - len(used)
        print(f'{a} by {b}: {len(stacks)} stacks of 66 and {left} single tokens, {len(stacks) + left} stacks in all; {a * b / 66:.1f} is the lower limit')
