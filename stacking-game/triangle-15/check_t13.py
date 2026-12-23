#!/usr/bin/env python3
"""check.py proof_n_K.jsonl n K : exact integer check that T_n has no partition into <=K constructible sets. Standard library only.
At any node some pieces are forced; 'alive' = pieces still allowed, all disjoint from the forced ones. Two rules:
 filter w : every alive piece weighs <= D on the free cells. If the free cells are cut into j alive pieces with forced+j<=K, then
            sum over those pieces of (D-w(P)) = j*D-w(free) <= (K-forced)*D-w(free) =: slack, so any piece with D-w(P)>slack is dead; if slack<0 the node is closed.
 piece p  : force p, close the child, so p is dead here. At the root (alive set is symmetric) the whole symmetry orbit of p dies.
A node is also closed when some free cell lies in no alive piece."""
import sys,json
from tri import pieces,cells,syms
D=10**6;n,K=int(sys.argv[2]),int(sys.argv[3])
V=cells(n);ix={u:i for i,u in enumerate(V)};N=len(V)
P=sorted(tuple(sorted(ix[u] for u in p)) for p in pieces(n));MK=[sum(1<<i for i in p) for p in P];pid={p:i for i,p in enumerate(P)}
SY=[[ix[m[u]] for u in V] for m in syms(n)]
orbit=[{pid[tuple(sorted(s[i] for i in p))] for s in SY} for p in P]
f=open(sys.argv[1]);peek=None;stats=[0,0,0]
def nxt():
    global peek
    if peek is None:
        L=f.readline();peek=json.loads(L) if L else {'d':-1}
    return peek
def closed(free,alive):
    c=0
    for i in alive:c|=MK[i]
    return free&~c!=0
def node(d,forced,free,alive):
    """reads the steps of this node; returns True iff the node is proved impossible"""
    global peek
    done=free==0 and forced>K or closed(free,alive);stats[2]=max(stats[2],d)
    while nxt()['d']==d:
        s=peek;peek=None
        if 'f' in s:
            stats[0]+=1;w=s['f'];assert len(w)==N and all(type(x) is int for x in w)
            slack=(K-forced)*D-sum(w[i] for i in range(N) if free>>i&1);W={i:sum(w[j] for j in P[i]) for i in alive}
            assert all(x<=D for x in W.values()),'weight too big'
            if slack<0:done=True;alive=set()
            else:
                kill={i for i in alive if D-W[i]>slack}
                if d==0:kill={j for i in kill for j in orbit[i]}
                alive=alive-kill
        else:
            stats[1]+=1;p=pid[tuple(s['p'])]
            if p not in alive and d==0: p=p
            assert p in alive,'dead piece forced'
            assert node(d+1,forced+1,free&~MK[p],{i for i in alive if not MK[i]&MK[p]}),'child not closed'
            alive=alive-(orbit[p] if d==0 else {p})
        done=done or closed(free,alive)
    return done
ok=node(0,0,(1<<N)-1,set(range(len(P)))) and nxt()['d']==-1
print(f'T{n}: {len(P)} pieces, {stats[0]} weight vectors, {stats[1]} forced pieces, depth {stats[2]}:',f'PROVED at(T{n}) >= {K+1}' if ok else 'NOT PROVED')
sys.exit(not ok)
