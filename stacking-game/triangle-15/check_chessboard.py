#!/usr/bin/env python3
"""Checks boards.txt. Usage: python3 check.py boards.txt

Each block starts with: rows columns flat|wrap stacks
Then one symbol per square. An arrow is where that square's stack moves; O is where a stack ends.
A square first receives its incoming stacks, smallest first, and then moves."""
import sys

STEP = {'↖': (-1, -1), '↑': (-1, 0), '↗': (-1, 1), '←': (0, -1),
        '→': (0, 1), '↙': (1, -1), '↓': (1, 0), '↘': (1, 1)}

for block in open(sys.argv[1], encoding='utf-8').read().strip().split('\n\n'):
    head, *rows = block.split('\n')
    m, n, kind, k = head.split()
    m, n, k = int(m), int(n), int(k)
    grid = [r.split() for r in rows]
    if len(grid) != m or any(len(r) != n for r in grid):
        sys.exit(f'{head}: wrong shape')
    target, incoming = {}, {(r, c): 0 for r in range(m) for c in range(n)}
    for r in range(m):
        for c in range(n):
            if grid[r][c] == 'O':
                continue
            dr, dc = STEP[grid[r][c]]
            a, b = r + dr, c + dc
            if kind == 'wrap':
                a, b = a % m, b % n
            if (a, b) not in incoming:
                sys.exit(f'{head}: arrow leaves the board at {(r, c)}')
            target[r, c] = (a, b)
            incoming[a, b] += 1
    stacks = {s: 1 for s in incoming}
    arrived = {s: [] for s in incoming}
    ready = [s for s in incoming if incoming[s] == 0]
    done = 0
    while ready:
        s = ready.pop()
        done += 1
        for size in sorted(arrived[s]):
            if size > stacks[s]:
                sys.exit(f'{head}: a stack of {size} cannot move onto {stacks[s]} at {s}')
            stacks[s] += size
        if s in target:
            t = target[s]
            arrived[t].append(stacks[s])
            stacks[s] = 0
            incoming[t] -= 1
            if incoming[t] == 0:
                ready.append(t)
    final = sorted((x for x in stacks.values() if x), reverse=True)
    if done != m * n or sum(final) != m * n or len(final) != k:
        sys.exit(f'{head}: failed, final stacks {final}')
    print(f'{m} x {n} {kind}: OK, {k} stacks {final}, fewest possible with a 66 limit: {-(-m * n // 66)}')
