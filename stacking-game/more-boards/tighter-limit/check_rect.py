#!/usr/bin/env python3
"""check_rect.py CERT : independent checker. CERT={rows,cols,stacks:[{root,moves}]}. Plays every move on the full board from one token per cell; reports final stacks."""
import json,sys
def check(d):
    a,b=d['rows'],d['cols'];h={(r,c):1 for r in range(a) for c in range(b)};n=0
    for s in d['stacks']:
        for x,y in s['moves']:
            x,y=tuple(x),tuple(y);assert x in h and y in h,('empty or outside',x,y)
            assert max(abs(x[0]-y[0]),abs(x[1]-y[1]))==1,'not a king step';assert h[y]>=h[x],'onto a lower stack';h[y]+=h.pop(x);n+=1
    assert sum(h.values())==a*b;assert set(h)=={tuple(s['root']) for s in d['stacks']}
    return sorted(h.values(),reverse=True)
if __name__=='__main__':
    d=json.load(open(sys.argv[1]));z=check(d);print('VALID',d['rows'],'x',d['cols'],'in',len(z),'stacks, sizes',z)
    if '-v' in sys.argv:
        o={}
        for i,s in enumerate(d['stacks']):
            for x in [s['root']]+[m[0] for m in s['moves']]:o[tuple(x)]='ABCDEFGHIJKLMNOPQRSTUVWXYZ'[i%26]
        for r in range(d['rows']):print(''.join(o[r,c] for c in range(d['cols'])))
