"""Replays every move of every board in boards/ and writes boards.txt: rows, columns, stacks."""
import glob, json, os

here = os.path.dirname(os.path.abspath(__file__))
rows = []
for path in glob.glob(here + '/boards/*.json'):
    d = json.load(open(path))
    R, C = d['rows'], d['cols']
    height = {(r, c): 1 for r in range(R) for c in range(C)}
    for stack in d['stacks']:
        for a, b in stack['moves']:
            a, b = tuple(a), tuple(b)
            assert max(abs(a[0] - b[0]), abs(a[1] - b[1])) == 1, path
            assert 0 < height[a] <= height[b], path
            height[b] += height[a]
            height[a] = 0
    final = sorted(h for h in height.values() if h)
    assert sum(final) == R * C and final[-1] <= 66, path
    rows.append((min(R, C), max(R, C), len(final)))
rows.sort()
open(here + '/boards.txt', 'w').write(''.join('%d %d %d\n' % r for r in rows))
print(len(rows), 'boards replayed')
