"""Can an m by n hexagonal board be done in 3 stacks?   python3 search.py a|b m n [processes]
Program a: roots_a.py picks the possible end cells, encode_a.py writes the formula.
Program b: roots_b.cpp and encode_b.py do the same jobs in a different way.
CaDiCaL then decides every case. The search stops early if it finds a solution."""
import sys, subprocess, time
from multiprocessing import Pool
from pysat.solvers import Solver

def cases(which, m, n):
    if which == 'a':
        subprocess.run([sys.executable, 'roots_a.py', str(m), str(n)], check=True)
        return [tuple(map(int, l.split())) for l in open(f'roots_{m}_{n}.txt') if l.strip()]
    out = subprocess.run(['./roots_b', 'HP', str(m), str(n), '3'], check=True, stdout=subprocess.PIPE, universal_newlines=True).stdout
    found = {tuple(map(int, l.split('|')[0].split())) for l in out.splitlines()}
    turns = [lambda r, c: (r, c), lambda r, c: (m - 1 - r, n - 1 - c)]
    if m == n:
        turns += [lambda r, c: (c, r), lambda r, c: (n - 1 - c, m - 1 - r)]
    def turned(t, f):
        return tuple(sorted(r * n + c for r, c in (f(*divmod(x, n)) for x in t)))
    for t in found:
        assert all(turned(t, f) in found for f in turns), 'list is not symmetric'
    return sorted({min(turned(t, f) for f in turns) for t in found})

def solve(job):
    which, m, n, roots = job
    t = time.time()
    if which == 'a':
        import encode_a as A
        cells, adj = A.HP(m, n)
        F, par, _ = A.encode(adj, list(roots))
        clauses = F.c
    else:
        import encode_b as B
        _, clauses, R, arcs = B.build(B.board(f'HP_{m}_{n}'), 3)
        clauses = clauses + [[R[x]] for x in roots]
    if any(not c for c in clauses):
        return roots, False, None, time.time() - t
    with Solver('cadical195', bootstrap_with=clauses) as s:
        answer = s.solve()
        stacks = None
        if answer:
            model = {x for x in s.get_model() if x > 0}
            import encode_a as A
            cells, adj = A.HP(m, n)
            if which == 'a':
                parent = A.decode(model, par)
            else:
                parent = [next((u for u, e in arcs[v].items() if e in model), -1) for v in range(m * n)]
            stacks = sorted(A.replay(adj, parent), reverse=True)
    return roots, answer, stacks, time.time() - t

if __name__ == '__main__':
    which, m, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    todo = cases(which, m, n)
    print(f'{m} by {n}, program {which}: {len(todo)} cases', flush=True)
    done = 0
    with Pool(procs) as pool:
        for roots, answer, stacks, sec in pool.imap_unordered(solve, [(which, m, n, r) for r in todo]):
            done += 1
            print(done, [divmod(x, n) for x in roots], {True: 'SOLVABLE', False: 'impossible'}[answer], f'{sec:.0f}s', flush=True)
            if answer:
                pool.terminate()
                sys.exit(f'3 stacks work: {stacks}')
    assert done == len(todo)
    print(f'{m} by {n}, program {which}: all {done} cases impossible, so 3 stacks are not enough')
