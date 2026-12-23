"""Shows that each network sorts, and that its listed worst input uses the claimed number of swaps."""
import os, sys


def read(path):
    for line in open(path):
        v = list(map(int, line.split()))
        n, claim, m = v[:3]
        pairs = [(v[3 + 2 * i], v[4 + 2 * i]) for i in range(m)]
        yield n, claim, pairs, v[3 + 2 * m:]


def problem(n, claim, pairs, worst):
    """Returns None if all is well, or the reason it is not."""
    if not all(0 <= a < b < n for a, b in pairs):
        return 'bad comparison'
    for bits in range(1 << n):
        x = bits
        for a, b in pairs:
            if x >> a & 1 and not x >> b & 1:
                x ^= 1 << a | 1 << b
        ones = bin(x).count('1')
        if x != (1 << n) - (1 << (n - ones)):
            return 'does not sort'
    if sorted(worst) != list(range(n)):
        return 'bad worst input'
    x, swaps = list(worst), 0
    for a, b in pairs:
        if x[a] > x[b]:
            x[a], x[b] = x[b], x[a]
            swaps += 1
    return None if swaps == claim else 'wrong swap count'


if __name__ == '__main__':
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'networks.txt')
    for n, claim, pairs, worst in read(path):
        why = problem(n, claim, pairs, worst)
        if why:
            sys.exit(f'{n} items: {why}')
        print(f'{n} items, {len(pairs)} comparisons: sorts, and one input uses {claim} swaps')
