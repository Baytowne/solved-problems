#!/usr/bin/env python3
"""Stacks on the triangular board T_n: a family of partitions with bounded loss.

  python3 check.py                      run every finite check used in PROOF.md (F0-F5)
  python3 check.py build N [N ...]      build the partition of T_N (any N >= 72) and check it from scratch
  python3 check.py moves N FILE.json    the same, and write the game as an explicit list of moves
  python3 check.py range A B            build and check every size A..B-1

Python 3 standard library only, integers only. Reads data.json next to this file.
Cells: (r,x), row r>=0 from the apex, |x|<=r (x = c-r in the paper's T_{r,c}); up iff r+x even.
p,q,s = line index from bottom, left, right side: up: p+q+s=n-1, down: p+q+s=n-2.  x=q-s."""
import json,sys,os
HERE=os.path.dirname(os.path.abspath(__file__))
w0,w=13,26
def up(c): return (c[0]+c[1])%2==0
def nbrs(c): r,x=c; return [(r,x-1),(r,x+1),(r+1,x) if up(c) else (r-1,x)]
def pqs(n,c):
    r,x=c; e=0 if up(c) else 1; return n-1-r,(r+x-e)//2,(r-x-e)//2
def cell(n,p,q,s): return (n-1-p,q-s)
def turn(n,c): p,q,s=pqs(n,c); return cell(n,s,p,q)      # rotation: bottom<-right, left<-bottom, right<-left ; order 3
def turnk(n,c,k):
    for _ in range(k%3): c=turn(n,c)
    return c
# ---------- footprints from the rule of the game ----------
_m={}
def stacks(u,s):
    """footprints of stacks of s tokens standing on the cell (0,0) if u else (0,1)"""
    if (u,s) in _m: return _m[u,s]
    t=(0,0) if u else (0,1)
    if s==1: res={frozenset([t])}
    else:
        res=set()
        for a in range(1,s//2+1):
            for v in nbrs(t):
                vu=up(v); b=(0,0) if vu else (0,1); d=(v[0]-b[0],v[1]-b[1])
                for B in stacks(vu,a):
                    BB=frozenset((r+d[0],x+d[1]) for r,x in B)
                    for A in stacks(u,s-a):
                        if not A&BB: res.add(A|BB)
    _m[u,s]=res; return res
def norm(T): m=min(T); return up(m),tuple(sorted((r-m[0],x-m[1]) for r,x in T))
FOOT={norm(T) for s in range(1,17) for u in (True,False) for T in stacks(u,s)}
# ---------- data ----------
D=json.load(open(os.path.join(HERE,'data.json')))
tup=lambda T: tuple(sorted(tuple(c) for c in T))
SEAM={}
for T in D['seam']:
    for r,x in T:
        k=r//8; assert (r%8,x) not in SEAM; SEAM[r%8,x]=tup((a-8*k,b) for a,b in T)
TIP={tuple(c):tup(T) for T in D['tip'] for c in T}
WALL={}; FT={}
for t in '13':
    WALL[t]={}; FT[t]={}
    for T in D['wall'][t]:          # wall rows: base line below row -1, period 8
        for r,x in T:
            k=r//8; assert (r%8,x) not in WALL[t]; WALL[t][r%8,x]=tup((a-8*k,b) for a,b in T)
    for T in D['foot'][t]:
        for c in T: FT[t][tuple(c)]=tup(T)
# ---------- the rule ----------
def seamplane(z):                   # the plane pattern S
    r,x=z
    if abs(x)<=w0:
        T=SEAM.get((r%8,x)); 
        if T: k=r//8; return tup((a+8*k,b) for a,b in T)
    e=0 if up(z) else 1; q,s=(r+x-e)//2,(r-x-e)//2       # may be negative in the plane
    if x<0:  # block parallel to the left side: lines 2j,2j+1; t=2s+q+e in [t0,t0+4), t0=1 mod 4
        t=2*s+q+e; t0=t-(t-1)%4; j=q//2
        return tup(lt(l,u,'L') for l in (2*j,2*j+1) for u in range(t0,t0+4))
    t=2*q+s+e; t0=t-(t-3)%4; j=s//2
    return tup(lt(l,u,'R') for l in (2*j,2*j+1) for u in range(t0,t0+4))
def lt(l,t,side):                   # cell on line l at coordinate t
    e=(t-l)%2; o=(t-l-e)//2; q,s=(l,o) if side=='L' else (o,l); return (q+s+e,q-s)
def wedge(z): return TIP[z] if z in TIP else seamplane(z)
def wc(n): c=(2-n)%4; return c-4 if c>1 else c
def wt(n): return '1' if n%2 else '3'
def bottomblock(n,z,left):
    r,x=z; p=n-1-r; j=p//2; ph=(2-n)%4 if left else (n+1)%4; x0=x-(x-ph)%4
    return tup((n-1-l,u) for l in (2*j,2*j+1) for u in range(x0,x0+4))
def bottom(n,z):
    t=wt(n); c=wc(n); r,x=z; a=(r-n,x-c)
    if a in FT[t]: return tup((u+n,v+c) for u,v in FT[t][a])
    T=WALL[t].get((a[0]%8,a[1]))
    if T: k=a[0]//8; return tup((u+8*k+n,v+c) for u,v in T)
    return bottomblock(n,z,x<0)
def central(n,z,b=w):
    p,q,s=pqs(n,z); return sum(abs(d)<=b for d in (q-s,s-p,p-q))>=2
def rule(n,z,w=w):
    """the piece prescribed at a non-central cell"""
    for k in range(3):
        y=turnk(n,z,k); p,q,s=pqs(n,y)
        if abs(q-s)<=w:
            T=wedge(y) if p>max(q,s) else bottom(n,y); return tup(turnk(n,c,3-k) for c in T)
    for k in range(3):
        y=turnk(n,z,k); p,q,s=pqs(n,y)
        if p<min(q,s): return tup(turnk(n,c,3-k) for c in bottomblock(n,y,q<s))
def keep(n):
    K=set(); C=set(); cells=[(r,x) for r in range(n) for x in range(-r,r+1)]
    for z in cells:
        if central(n,z): C.add(z)
    for z in cells:
        if z not in C:
            T=rule(n,z); assert z in T,(n,z,T)
            if not any(c in C for c in T): K.add(T)
    return K
def member(n):
    """n>=158: rule + translated patch, exactly as in PROOF.md.
    72<=n<158 (not used in the proof; the result is checked from scratch): patch core, then patch pieces meeting the central zone
    of width 18, then the pieces given by the rule with w=18."""
    m=str(n%24); k=n-D['patch_n'][m]; assert k%24==0
    A=[tup((r+2*k//3,x) for r,x in T) for T in D['patch'][m]]
    if k>=0: return list(keep(n))+A
    a=D['patch_core'][m]; P=A[:a]; cov={c for T in P for c in T}
    for T in A[a:]:
        if any(central(n,c,18) for c in T): P.append(T); cov.update(T)
    for z in [(r,x) for r in range(n) for x in range(-r,r+1)]:
        if z not in cov and not central(n,z,18):
            T=rule(n,z,18)
            if not any(c in cov for c in T): P.append(T); cov.update(T)
    for T in A[a:]:
        if not any(c in cov or not 0<=c[0]<n or abs(c[1])>c[0] for c in T): P.append(T); cov.update(T)
    return P
def full_check(n,P):
    seen=set()
    for T in P:
        assert norm(T) in FOOT
        for r,x in T: assert 0<=r<n and abs(x)<=r and (r,x) not in seen; seen.add((r,x))
    assert len(seen)==n*n,(n,'uncovered cells',n*n-len(seen)); d=sum(map(deficit,P)); assert 4*len(P)==n*(n+1)//2+d; return d
def conj(n): return -(-(n*n+2*n+10)//8)
def moves(T):
    """order the moves inside one footprint so that it ends as one stack"""
    seen=set()
    def go(h):
        if len(h)==1: return []
        k=frozenset(h.items())
        if k in seen: return None
        seen.add(k)
        for u in h:
            for v in nbrs(u):
                if v in h and h[v]>=h[u]:
                    g=dict(h); g[v]+=g.pop(u); m=go(g)
                    if m is not None: return [(u,v)]+m
    return go({c:1 for c in T})
def deficit(T): return 4-sum(up(c) for c in T)
def main():
    ok=lambda name,**k: print('OK ',name,k or '',flush=True)
    # F0
    assert {(bool(u),tuple(map(tuple,T))) for u,T in D['footprints']}==FOOT
    from collections import Counter
    cnt=Counter(len(T) for _,T in FOOT); assert dict(cnt)=={1:2,2:3,3:6,4:14,5:12,6:27,7:24,8:48}
    n=60
    for u,T in FOOT:
        b=(30,0) if u else (30,1); Z=[pqs(n,(b[0]+r,b[1]+x)) for r,x in T]
        for i in range(3):
            d=[z[i]-z[i-1] for z in Z]; assert max(d)-min(d)<=5
        assert sum(up((b[0]+r,b[1]+x)) for r,x in T)<=4
        assert norm([turn(n,(b[0]+r,b[1]+x)) for r,x in T]) in FOOT
    for z in [(r,x) for r in range(n) for x in range(-r,r+1)]: assert turnk(n,z,3)==z and {turn(n,c) for c in nbrs(z)}==set(nbrs(turn(n,z)))
    ok('F0 footprints: 136 translation classes, differences vary by <=5, closed under the turn, at most 4 up cells')
    # F1 plane pattern S
    for r in range(8):
        for x in range(-24,25):
            z=(r,x); T=seamplane(z); assert z in T and norm(T) in FOOT and deficit(T)==0 and all(seamplane(c)==T for c in T)
            if abs(x)>w0:
                save=SEAM.get((r,x)); assert save is None     # beyond w0 only blocks are prescribed
    assert all(abs(x)<=w0 for r,x in SEAM)
    for (r,x),T in SEAM.items():
        if any(abs(b)>w0 for a,b in T): raise SystemExit('seam piece leaves |x|<=13')
    ok('F1 seam pattern S is an 8-periodic exact cover by deficit-0 footprints; only blocks beyond |x|=13')
    # F2 wedge
    assert max(r for r,x in TIP)<=24 and max(abs(x) for r,x in TIP)<=w0, (max(r for r,x in TIP),max(abs(x) for r,x in TIP))
    P=set()
    for r in range(44):
        for x in range(-r,r+1):
            z=(r,x); T=wedge(z); assert z in T and norm(T) in FOOT and all(0<=a and abs(b)<=a for a,b in T) and all(wedge(c)==T for c in T); P.add(T)
    d=sum(deficit(T) for T in P); assert d==5 and all(deficit(T)==0 or all(c in TIP for c in T) for T in P)
    ok('F2 wedge pattern = tip + S is an exact cover of rows 0..43 inside the wedge',tip_rows=max(r for r,x in TIP),deficit=d)
    # F3 bottom pattern for each n mod 4 (n=200..203), rows p<=44, |x|<=24
    for n in range(200,204):
        t=wt(n); P=set(); assert all(abs(x+wc(n))<=w0 for r,x in WALL[t]) and all(abs(x+wc(n))<=w0 and -20<=r<=-1 for r,x in FT[t])
        for p in range(45):
            for x in range(-24,25):
                z=(n-1-p,x); T=bottom(n,z); assert z in T and norm(T) in FOOT and all(c[0]<n for c in T) and all(bottom(n,c)==T for c in T); P.add(T)
        assert sum(deficit(T) for T in P)==2 and all(all((c[0]-n,c[1]-wc(n)) in FT[t] for c in T) for T in P if deficit(T))
        # F4 same blocks seen from both ends
        for p in range(0,8):
            for x in list(range(-60,-40))+list(range(40,60)):
                z=(n-1-p,x); T=bottomblock(n,z,x<0); k=2 if x<0 else 1
                a=[turnk(n,z,j) for j in (1,2)]; good=0
                for j in (1,2):
                    y=turnk(n,z,j); P3,Q,S=pqs(n,y)
                    if P3>max(Q,S): good+=1; assert tup(turnk(n,c,3-j) for c in seamplane(y))==T
                assert good==1
    ok('F3 wall+foot pattern is an exact cover of the bottom rows, deficit 2, blocks beyond |x|=13 (all n mod 4)')
    ok('F4 blocks prescribed from the corner and from the side agree')
    # F5 base partitions
    res=[]
    for n in range(158,182):
        K=keep(n); cov={}
        for T in K:
            for c in T: assert c not in cov and 0<=c[0]<n and abs(c[1])<=c[0]; cov[c]=T
        patch=[tup(T) for T in D['patch'][str(n%24)]]; k=n-D['patch_n'][str(n%24)]; assert k%24==0
        patch=[tup((r+2*k//3,x) for r,x in T) for T in patch]
        for T in patch:
            assert norm(T) in FOOT
            for c in T: assert c not in cov and 0<=c[0]<n and abs(c[1])<=c[0]; cov[c]=T
        assert len(cov)==n*n
        H=set(c for T in patch for c in T); assert all(central(n,z,w+5) for z in H) and min(min(pqs(n,z)) for z in H)>=21
        tot=len(K)+len(patch); dd=sum(map(deficit,K))+sum(map(deficit,patch)); assert sum(map(deficit,K))==21 and 4*tot==n*(n+1)//2+dd
        # smallest n in the class from which the family is below the conjectured value
        m=n%24
        def below(N): return (N*(N+1)//2+dd)//4 < -(-(N*N+2*N+10)//8)
        first=min(N for N in range(n%24,3000,24) if N>0 and below(N) and all(below(M) for M in range(N,N+240,24)))
        res.append((n,n%24,dd,first)); print('   n=%d  residue %d  D=%d  pieces %d  conjecture %d'%(n,n%24,dd,tot,-(-(n*n+2*n+10)//8)),flush=True)
    ok('F5 base partitions n=158..181'); mx=max(d for _,_,d,_ in res)
    print('max D =',mx,' => for every n>=158: at(T_n) <= n(n+1)/8 +',mx/4)
    Dm={m:d for _,m,d,_ in res}
    last=max(n for n in range(72,2*mx) if (n*(n+1)//2+Dm[n%24])//4>=conj(n))      # for n > 2*mx-10 the family is below by algebra
    print('family below the conjectured value for every n >=',last+1,'; first n >= 72 per residue:',{m:max(f,m+72 if m<24 else 0) for _,m,_,f in sorted(res,key=lambda t:t[1])})
if __name__=='__main__':
    a=sys.argv[1:]
    if not a: main()
    elif a[0] in ('build','range'):
        for n in (map(int,a[1:]) if a[0]=='build' else range(int(a[1]),int(a[2]))):
            P=member(n); d=full_check(n,P); print('n=%d residue %d pieces %d formula %d gain %d D=%d'%(n,n%24,len(P),conj(n),conj(n)-len(P),d),flush=True)
    elif a[0]=='moves':
        n=int(a[1]); P=member(n); full_check(n,P)
        M=[[[u[0],u[0]+u[1]],[v[0],v[0]+v[1]]] for T in P for u,v in moves(T)]
        json.dump(dict(board='T%d'%n,stacks=len(P),moves=M),open(a[2],'w')); print('wrote',len(M),'moves,',len(P),'stacks')
