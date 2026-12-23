"""Usage: python3 check_lists.py shape_lists.tar counts.csv
Compares every list with counts.csv and checks that its shapes are all different. For sizes up to 13, and for one
shape in 500 above that, it also checks that the shape is connected and in normal form.
Each shape is 2n bytes: x0 y0 x1 y1 ... Cell (x, y) touches (x+1,y), (x-1,y), (x,y+1), (x,y-1), (x+1,y-1) and (x-1,y+1).
Normal form: the smallest byte string over all 12 rotations and reflections, moved so the smallest x and y are 0."""
import csv, io, lzma, sys, tarfile

STEP = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]

def normal(cells):
    best = None
    for k in range(12):
        d = [(y, x) if k > 5 else (x, y) for x, y in cells]
        for _ in range(k % 6):
            d = [(-y, x + y) for x, y in d]
        a, b = min(x for x, _ in d), min(y for _, y in d)
        s = bytes(v for x, y in sorted((x - a, y - b) for x, y in d) for v in (x, y))
        best = s if best is None or s < best else best
    return best

def connected(cells):
    left = set(cells)
    todo = [left.pop()]
    while todo:
        x, y = todo.pop()
        for a, b in STEP:
            if (x + a, y + b) in left:
                left.remove((x + a, y + b))
                todo.append((x + a, y + b))
    return not left

want = {int(r['cells']): int(r['up_to_translation_rotation_reflection']) for r in csv.DictReader(open(sys.argv[2]))}
total = 0
with tarfile.open(sys.argv[1]) as tar:
    for n in sorted(want):
        data = lzma.open(io.BytesIO(tar.extractfile(f'hex_footprints_{n:02d}.bin.xz').read())).read()
        count = len(data) // (2 * n)
        assert len(data) == 2 * n * count == 2 * n * want[n], n
        previous = b''
        for i in range(count):
            s = data[2 * n * i:2 * n * (i + 1)]
            assert s > previous, (n, i)
            previous = s
            if n <= 13 or i % 500 == 0:
                cells = list(zip(s[::2], s[1::2]))
                assert connected(cells) and normal(cells) == s, (n, i)
        total += count
        print(n, count, 'OK', flush=True)
print('total', total)
