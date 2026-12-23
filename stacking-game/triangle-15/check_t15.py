"""Replays T15_33.json. Cell (r, c) is row r from the top, position c from the left; even c points up."""
import json
n = 15
height = {(r, c): 1 for r in range(n) for c in range(2 * r + 1)}

def corners(r, c):
    k = c // 2
    return {(r, k), (r + 1, k), (r + 1, k + 1)} if c % 2 == 0 else {(r, k), (r, k + 1), (r + 1, k + 1)}

for a, b in json.load(open('T15_33.json'))['moves']:
    a, b = tuple(a), tuple(b)
    assert len(corners(*a) & corners(*b)) == 2, 'not neighbors'
    assert 0 < height[a] <= height[b], 'illegal move'
    height[b] += height[a]
    height[a] = 0
left = sorted((h for h in height.values() if h), reverse=True)
assert sum(left) == n * n
print(len(left), 'stacks:', left, '| formula gives', -(-(n * n + 2 * n + 10) // 8))
