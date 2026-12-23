"""SAT encoding A: can the graph be partitioned into ladder trees with the given roots, each of <=cap tokens?
Variables: parent edges, one-hot subtree sizes, explicit absorption sequence at every cell.
Pruning facts used (all proved in the paper, one line each):
 P1 a stack has <=32 tokens (Thm 6.1).
 P2 a cell at graph distance d>=1 from the root C of its stack has depth>=d, and each move at least doubles the stack
    holding a token, so its subtree has <= 32/2^d tokens (Lemma 2.4).
 P3 absorptions at a cell may be sorted by increasing size (Section 2.1); ties are broken by neighbour index.
Acyclicity is automatic: a parent's subtree size exceeds its child's."""
import itertools
from collections import deque
D6=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]
def graph(cells):
    C=sorted(cells);I={c:i for i,c in enumerate(C)}
    return C,[[I[(q+a,r+b)] for a,b in D6 if (q+a,r+b) in I] for q,r in C]
def HP(m,n):return graph([(q,r) for q in range(m) for r in range(n)])
def H(n):return graph([(x,y) for x in range(-n+1,n) for y in range(-n+1,n) if abs(x+y)<n])
def bfs(adj,s):
    d=[99]*len(adj);d[s]=0;Q=deque([s])
    while Q:
        v=Q.popleft()
        for u in adj[v]:
            if d[u]==99:d[u]=d[v]+1;Q.append(u)
    return d
class CNF:
    def __init__(s):s.n=0;s.c=[]
    def v(s):s.n+=1;return s.n
    def add(s,*l):s.c.append(list(l))
    def amo(s,L):
        L=list(L)
        if len(L)<=5:
            for a,b in itertools.combinations(L,2):s.add(-a,-b)
        else:
            t=s.v();s.amo(L[:4]+[t]);s.amo(L[4:]+[-t])
    def exo(s,L):s.add(*L);s.amo(L)
    def write(s,f):
        with open(f,'w') as o:
            o.write(f'p cnf {s.n} {len(s.c)}\n');o.writelines(' '.join(map(str,c))+' 0\n' for c in s.c)
def encode(adj,roots,sizes=None,cap=32):
    F=CNF();n=len(adj);k=len(roots);dist=[bfs(adj,r) for r in roots];rt={r:t for t,r in enumerate(roots)}
    lab=[[F.v() for _ in range(k)] for _ in range(n)];mx=[0]*n;S=[None]*n
    for v in range(n):
        F.exo(lab[v])
        if v in rt:F.add(lab[v][rt[v]]);mx[v]=cap if sizes is None else sizes[rt[v]]
        else:
            caps=[(cap if sizes is None else sizes[t])>>dist[t][v] if dist[t][v]<9 else 0 for t in range(k)];mx[v]=max(caps)
            if mx[v]==0:F.add();return F,None,None
        S[v]=[None]+[F.v() for _ in range(mx[v])];F.exo(S[v][1:])
        if v in rt:
            if sizes is not None:F.add(S[v][sizes[rt[v]]])
        else:
            for t in range(k):
                for b in range(caps[t]+1,mx[v]+1):F.add(-lab[v][t],-S[v][b])
                if caps[t]==0:F.add(-lab[v][t])
    par=[{u:F.v() for u in adj[v]} if v not in rt else {} for v in range(n)]
    for v in range(n):
        if v in rt:continue
        F.exo(par[v].values())
        for u,e in par[v].items():
            for t in range(k):F.add(-e,-lab[v][t],lab[u][t]);F.add(-e,lab[v][t],-lab[u][t])
    for u in range(n):
        N=[v for v in adj[u] if v not in rt];m=len(N) if u in rt else min(len(N),len(adj[u])-1)
        h=[None,F.v()];F.add(h[1])  # height 1 before any absorption
        x=[];prevc=None
        for j in range(m):
            X={v:F.v() for v in N};x.append(X);idle=F.v();F.exo(list(X.values())+[idle])
            if j:F.add(-x[j-1]['i'] if False else -idleprev,idle)
            H0=len(h)-1;top=min(mx[u],2*H0);cm=min(H0,16,max(1,mx[u]-1))
            c=[None]+[F.v() for _ in range(cm)];F.amo(c[1:])
            for b in range(1,cm+1):F.add(-idle,-c[b])
            for v,X1 in X.items():
                F.add(-X1,par[v][u])
                for b in range(1,mx[v]+1):
                    if b<=cm:F.add(-X1,-S[v][b],c[b])
                    else:F.add(-X1,-S[v][b])
            g=[None]+[F.v() for _ in range(top)];F.amo(g[1:]);F.add(*g[1:])
            for a in range(1,H0+1):
                F.add(-idle,-h[a],g[a])
                for b in range(1,cm+1):
                    if b<=a and a+b<=top:F.add(-h[a],-c[b],g[a+b])
                    else:F.add(-h[a],-c[b])
            if j: # sorted, ties by index
                for b in range(1,cm+1):
                    for b2 in range(b+1,len(prevc)):F.add(-c[b],-prevc[b2])
                    if b<len(prevc):
                        for v1 in N:
                            for v2 in N:
                                if v2<=v1:F.add(-c[b],-prevc[b],-x[j-1][v1],-X[v2])
            prevc=c;idleprev=idle;h=g
        for v in N:
            F.add(-par[v][u],*[x[j][v] for j in range(m)]);F.amo([x[j][v] for j in range(m)])
        for a in range(1,mx[u]+1):
            if a<len(h):F.add(-h[a],S[u][a])
            else:F.add(-S[u][a])
    return F,par,S
def decode(model,par):
    M=set(l for l in model if l>0);return [next((u for u,e in P.items() if e in M),-1) for P in par]
def replay(adj,p):
    ch=[[] for _ in p]
    for v,u in enumerate(p):
        if u>=0:assert u in adj[v];ch[u].append(v)
    def go(v):
        h=1
        for s in sorted(map(go,ch[v])):assert s<=h;h+=s
        return h
    r=[go(v) for v,u in enumerate(p) if u<0];assert sum(r)==len(p);return r
