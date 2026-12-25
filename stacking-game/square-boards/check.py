"""Replays every move of every board in boards/ and checks that it ends with ceil(cells/66) stacks."""
import glob, json, os

here = os.path.dirname(os.path.abspath(__file__))
done = []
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
    final = [h for h in height.values() if h]
    assert sum(final) == R * C and max(final) <= 66, path
    assert len(final) == (R * C + 65) // 66, path
    done.append((R, C, len(final)))
for r in sorted(done):
    print('%d by %d in %d' % r)
print('PASS:', len(done), 'boards')
