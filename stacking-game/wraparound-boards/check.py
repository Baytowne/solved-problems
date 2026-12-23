"""Check W.cert.gz and columns.cert.gz from scratch. Run with normal Python 3 (no -O)."""
import gzip
from collections import Counter
if not __debug__: raise SystemExit('enable assertions')
pop = getattr(int, 'bit_count', lambda x:bin(x).count('1'))

# Forward, sorted children. Each entry counts shallow vertices INCLUDING the root.
# The next child size b either is not used or is the final child (ties allowed).
# For a child's contribution use unconstrained binary counts, here verified by
# testing every legal last fusion size in the unrestricted depth recurrence.
K={t:tuple(sum(pop(i)<=d for i in range(t)) for d in range(7)) for t in range(1,67)}
for t in range(2,67):
    for d in range(1,7):
        assert K[t][d]==min(K[t-s][d]+K[s][d-1] for s in range(1,t//2+1))
P={}
for k in range(9):
    for b in range(67):
        for t in range(1,67):
            v=(1,)*7 if t==1 else None
            if b and k:
                v=P[t,b-1,k]
                if 2*b<=t and P[t-b,b,k-1]:
                    q=P[t-b,b,k-1]
                    w=(1,)+tuple(q[d]+K[b][d-1] for d in range(1,7))
                    v=w if v is None else tuple(map(min,v,w))
            P[t,b,k]=v
for t in range(1,67):assert P[t,t,7]==K[t]

def problem(stream,w,roots,tor):
    # Each cell id is 7*column+row. In the torus case only, every root's
    # seven-column band has its own arbitrary origin in the row coordinate.
    def dc(x,y):
        d=abs(x//7-y//7)
        return min(d,w-d) if tor else d
    V=range(7*w)
    def bits(S):return sum(1<<i for i in S)
    A=[]
    for x in V:
        c,r=divmod(x,7)
        A.append(sorted({7*((c+i)%w)+(r+j)%7 for i in (-1,0,1)
            for j in (-1,0,1) if (i or j) and (tor or 0<=c+i<w)}))
    hood=[bits(ns) for ns in A]
    rootset={x for x,t in roots}
    bands=[{z for z in rootset if dc(z,x)<=3} for x in V]
    if tor: assert all(len(g)<=1 for g in bands)
    balls=[]
    for x in V:
        near={x}
        arr=[1<<x]
        for d in range(1,7):
            near=near.union(*(A[y] for y in near))
            reach=near if not tor else near|{y for y in V if bands[y]!=bands[x] and dc(x,y)<=d}
            arr.append(bits(reach))
        balls.append(arr)
    optional=0 if tor else bits(x for x in V if not 6<x//7<w-7)
    unused=len(V)-sum(t for x,t in roots)
    assert 0<=unused<=pop(optional)
    count=Counter()
    def visit(piles,free):
        op=next(stream)
        count[op]+=1
        if op==ord('B'):
            i=next(stream)
            x,t,b=piles[i]
            assert t>1
            if tor:assert any(dc(x,z)<=2 for z in rootset)
            for s in range(min(b,t//2),0,-1):
                if not P[t-s,s,7]:continue
                for y in A[x]:
                    if free>>y&1:
                        if tor:assert bands[x]==bands[y]
                        child=piles.copy()
                        child[i]=(x,t-s,s)
                        child.append((y,s,s))
                        visit(child,free^(1<<y))
            return
        if op==ord('D'):
            assert any(not P[t,b,pop(free&hood[x])] for x,t,b in piles)
            return
        assert op in (ord('C'),ord('U'))
        cells=required=0
        if op==ord('U'):
            assert not tor
            cells,required=optional,unused
        for x,t,b in piles:
            d=next(stream)
            if d:
                cells|=balls[x][d]
                required+=P[t,b,pop(free&hood[x])][d]-1
        assert required>pop(free&cells)
    visit([(x,t,t) for x,t in roots],bits(set(V)-rootset))
    return {chr(k):v for k,v in count.items()}

def check(name,cases):
    stream=iter(gzip.open(name+'.cert.gz','rb').read())
    n=nodes=0
    for w,roots,tor in cases:
        data=problem(stream,w,roots,tor)
        print(name,w,roots,data,flush=True)
        n+=1
        nodes+=sum(data.values())
    assert next(stream,None) is None
    print('PASS',name,n,'cases',nodes,'records')
check('W',((s+13,[(42,66),(7*(s+6)+r,66)],False) for s in range(8,13) for r in range(7)))
check('columns',((28,[(0,66),(7*a,65),(7*(28-b),65)],True)
      for a in range(8,12) for b in range(a,12) if 8<=28-a-b<=11))
