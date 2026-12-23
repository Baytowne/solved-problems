"""Program b. Shares no code with encode_a.py. One formula per board; search.py adds the three end cells.
'cells split into at most k ladder trees of <=32 tokens'.  Siblings form a chain (predecessor pointers), not absorption steps.
Vars: R[c] c is a root; L[v,c] v ends on c; A[v,u] arc; s[v] tokens brought; a[v] target height just before v lands; f=a+s.
Pruning facts: Q1 a stack has <=32 tokens (paper Thm 6.1).  Q2 a token at lattice distance d from its final cell moved >=d times and
each move at least doubles its stack, so the subtree of v has <=32/2^d tokens; none if d>5 (Lemma 2.4)."""
import sys,itertools
def dist(p,q):x=p[0]-q[0];y=p[1]-q[1];return (abs(x)+abs(y)+abs(x+y))//2
def build(cells,k,cap=32):
    cells=list(cells);N=len(cells);cl=[];cnt=[0]
    def new():cnt[0]+=1;return cnt[0]
    def atmost1(L): # sequential
        L=list(L)
        if len(L)<2:return
        t=new();cl.append([-L[0],t])
        for x in L[1:]:cl.append([-x,-t]);t2=new();cl.append([-t,t2]);cl.append([-x,t2]);t=t2
    nb=[[j for j in range(N) if dist(cells[i],cells[j])==1] for i in range(N)]
    R=[new() for _ in range(N)]
    L=[{c:(R[v] if c==v else new()) for c in range(N) if cap>>dist(cells[v],cells[c])>0} for v in range(N)]
    A=[{u:new() for u in nb[v]} for v in range(N)]
    s=[{b:new() for b in range(1,cap+1)} for v in range(N)]
    a=[{b:new() for b in range(1,cap)} for v in range(N)]
    f=[{b:new() for b in range(2,cap+1)} for v in range(N)]
    # at most k roots (sequential counter)
    prev=[None]*k
    for v in range(N):
        cur=[new() for _ in range(k)]
        cl.append([-R[v],cur[0]])
        for j in range(k):
            if prev[j]:
                cl.append([-prev[j],cur[j]])
                cl.append([-R[v],-prev[j],cur[j+1]] if j+1<k else [-R[v],-prev[j]])
        prev=cur
    for v in range(N):
        cl.append(list(L[v].values()));atmost1(L[v].values())
        cl.append([R[v]]+list(A[v].values()));atmost1([R[v]]+list(A[v].values()))
        cl.append(list(s[v].values()));atmost1(s[v].values())
        atmost1(a[v].values());atmost1(f[v].values())
        for b in range(cap//2+1,cap+1):cl.append([R[v],-s[v][b]])
        for c,x in L[v].items():
            if c!=v:
                cl.append([-x,R[c]])
                for b in range((cap>>dist(cells[v],cells[c]))+1,cap//2+1):cl.append([-x,-s[v][b]])
        for u,e in A[v].items():
            for c in set(L[u])|set(L[v]):
                if c in L[u] and c in L[v]:cl.append([-e,-L[u][c],L[v][c]]);cl.append([-e,L[u][c],-L[v][c]])
                elif c in L[u]:cl.append([-e,-L[u][c]])
                else:cl.append([-e,-L[v][c]])
        cl.append([R[v]]+list(a[v].values()));cl.append([R[v]]+list(f[v].values()))
        for h in range(1,cap):
            for b in range(1,cap//2+1):
                if b<=h and h+b<=cap:cl.append([-a[v][h],-s[v][b],f[v][h+b]])
                else:cl.append([R[v],-a[v][h],-s[v][b]])
    for u in range(N):
        first={v:new() for v in nb[u]};succ={(w,v):new() for w in nb[u] for v in nb[u] if w!=v};last={v:new() for v in nb[u]}
        atmost1(first.values());atmost1(last.values())
        for v in nb[u]:
            e=A[v][u];P=[first[v]]+[succ[w,v] for w in nb[u] if w!=v];S=[last[v]]+[succ[v,w] for w in nb[u] if w!=v]
            for Z in(P,S):
                cl.append([-e]+Z);atmost1(Z)
                for z in Z:cl.append([-z,e])
            cl.append([-first[v],a[v][1]])
            for b in range(2,cap+1):cl.append([-last[v],-f[v][b],s[u][b]])
            for w in nb[u]:
                if w!=v:
                    for b in range(2,cap+1):cl.append([-succ[v,w],-f[v][b]]+([a[w][b]] if b<cap else []))
            cl.append([-e,-s[u][1]])
        cl.append([s[u][1]]+[A[v][u] for v in nb[u]])
    return cnt[0],cl,R,A
def board(name):
    t=name.split('_');p=list(map(int,t[1:]))
    if t[0]=='HP':return [(i,j) for i in range(p[0]) for j in range(p[1])]
    if t[0]=='H':r=p[0]-1;return [(i,j) for i in range(-r,r+1) for j in range(-r,r+1) if dist((i,j),(0,0))<=r]
def dump(path,n,cl):
    with open(path,'w') as o:
        o.write(f'p cnf {n} {len(cl)}\n')
        for c in cl:o.write(' '.join(map(str,c))+' 0\n')
if __name__=='__main__':
    n,cl,R,A=build(board(sys.argv[1]),int(sys.argv[2]));dump(sys.argv[3],n,cl);print(n,len(cl))
