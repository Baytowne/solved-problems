"""Replays the 4-stack solutions. Cells are [row, column] on a slanted hexagonal grid."""
import glob, json, os, re

STEPS = {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}
for path in sorted(glob.glob(os.path.dirname(os.path.abspath(__file__)) + '/HP_*.json')):
    a, b = map(int, re.findall(r'\d+', os.path.basename(path))[:2])
    stack = {(r, c): 1 for r in range(a) for c in range(b)}
    for u, v in json.load(open(path))['moves']:
        u, v = tuple(u), tuple(v)
        assert u in stack and v in stack and (v[0] - u[0], v[1] - u[1]) in STEPS and stack[u] <= stack[v]
        stack[v] += stack.pop(u)
    assert sum(stack.values()) == a * b
    print(f'{a} by {b}: {len(stack)} stacks')
