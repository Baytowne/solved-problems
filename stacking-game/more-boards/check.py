"""Replays every move in boards/ and small/.

A move takes a whole stack onto a neighboring stack that is at least as tall.
Chessboard cells are [row, column]. Triangle cells are [row, position in row].
"""
import glob, json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))


def board(path):
    name = os.path.basename(path)[:-5]
    p = name.split('_')
    if name.startswith('KT_'):
        a, b = int(p[1]), int(p[2])
        near = lambda x, y, n: (x - y) % n in (0, 1, n - 1)
        return f'{a} by {b} wraparound', a * b, {(r, c) for r in range(a) for c in range(b)}, \
            lambda u, v: u != v and near(u[0], v[0], a) and near(u[1], v[1], b), -(-a * b // 66)
    if name.startswith('T'):
        n = int(p[0][1:])
        return f'triangle {n}', n * n, {(r, c) for r in range(n) for c in range(2 * r + 1)}, \
            lambda u, v: abs(u[1] - v[1]) == 1 if u[0] == v[0] else \
            (v[0] - u[0], v[1] - u[1]) == ((1, 1) if u[1] % 2 == 0 else (-1, -1)), None
    a, b = (int(p[1]), int(p[2])) if p[0] == 'K' else (int(p[0][1:]),) * 2
    return f'{a} by {b}', a * b, {(r, c) for r in range(a) for c in range(b)}, \
        lambda u, v: max(abs(u[0] - v[0]), abs(u[1] - v[1])) == 1, -(-a * b // 66)


def replay(path):
    name, size, cells, near, least = board(path)
    data = json.load(open(path))
    moves = data['moves'] if 'moves' in data else [m for s in data['stacks'] for m in s['moves']]
    stack = dict.fromkeys(cells, 1)
    for a, b in moves:
        a, b = tuple(a), tuple(b)
        assert a in stack and b in stack and near(a, b) and stack[a] <= stack[b], (path, a, b)
        stack[b] += stack.pop(a)
    assert sum(stack.values()) == size
    return name, len(stack), least


if __name__ == '__main__':
    for path in sorted(glob.glob(HERE + '/boards/*.json') + glob.glob(HERE + '/small/*.json')):
        name, k, least = replay(path)
        if least is None:
            n = int(re.search(r'\d+', name)[0])
            print(f'{name}: {k} stacks (formula {-(-(n * n + 2 * n + 10) // 8)})')
        else:
            assert k == least, path
            print(f'{name}: {k} stacks, the fewest possible')
