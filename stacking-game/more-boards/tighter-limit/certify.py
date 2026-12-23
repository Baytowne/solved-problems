#!/usr/bin/env python3
"""certify.py : (1) replay every base piece in pieces/, write base_cert.txt; (2) recompute the cutting table in Python (independent of dp.cpp);
(3) constant over the window 224..487; (4) build whole boards from the table and replay all moves. usage: certify.py [N] [sample count]"""
import json,sys,glob,random,array,os
from fractions import Fraction
from check_rect import check
N=int(sys.argv[1]) if len(sys.argv)>1 else 487;SAMP=int(sys.argv[2]) if len(sys.argv)>2 else 6
P={}
for f in sorted(glob.glob('pieces/*.json')):
    d=json.load(open(f));z=check(d);a,b,k=d['rows'],d['cols'],len(z)
    if a>b:d=dict(rows=b,cols=a,stacks=[dict(root=s['root'][::-1],moves=[[x[::-1],y[::-1]] for x,y in s['moves']]) for s in d['stacks']]);a,b=b,a
    if (a,b) not in P or k<P[a,b][0]:P[a,b]=(k,d)
open('base_cert.txt','w').write(''.join(f'{a} {b} {k}\n' for (a,b),(k,_) in sorted(P.items())))
print(len(P),'base pieces replayed')
INF=10**9;T=[[INF]*(N+1) for _ in range(N+1)];C={}
for a in range(1,N+1):
    Ta=T[a]
    for b in range(a,N+1):
        best=P[a,b][0] if (a,b) in P else INF
        # T[i][b]+T[a-i][b] using column b of rows <=a (row b holds them for i<=a by symmetry)
        Tb=T[b];lb=-(-a*b//66)
        if best>lb and a>1:
            m=min(map(int.__add__,Tb[1:a//2+1],Tb[a-1:a-a//2-1:-1]));best=min(best,m)
        if best>lb and b>1:
            m=min(map(int.__add__,Ta[1:b//2+1],Ta[b-1:b-b//2-1:-1]));best=min(best,m)
        Ta[b]=best;Tb[a]=best
print('table done');W=range(224,488)
if N>=487:
    mx=max((Fraction(T[a][b])-Fraction(a*b,66),a,b) for a in W for b in W if b>=a);H={}
    for a in W:
        for b in W:e=T[a][b]+(-a*b//66);H[e]=H.get(e,0)+1
    print('max of T-ab/66 on 224..487:',mx[0],float(mx[0]),'at',mx[1:],' T-ceil:',sorted(H.items()))
def build(a,b,r0,c0,tr,out):
    """partition of a x b placed at (r0,c0); tr: transposed"""
    if a>b:return build(b,a,r0,c0,not tr,out)
    t=T[a][b]
    if (a,b) in P and P[a,b][0]==t:
        g=(lambda x:[r0+x[1],c0+x[0]]) if tr else (lambda x:[r0+x[0],c0+x[1]])
        out+=[dict(root=g(s['root']),moves=[[g(x),g(y)] for x,y in s['moves']]) for s in P[a,b][1]['stacks']];return
    for i in range(1,a//2+1):
        if T[i][b]+T[a-i][b]==t:
            build(i,b,r0,c0,tr,out);build(a-i,b,r0+(0 if tr else i),c0+(i if tr else 0),tr,out);return
    for j in range(1,b//2+1):
        if T[a][j]+T[a][b-j]==t:
            build(a,j,r0,c0,tr,out);build(a,b-j,r0+(j if tr else 0),c0+(0 if tr else j),tr,out);return
    raise SystemExit('no split')
R=random.Random(5);todo=[(a,b) for a,b in ([(mx[1],mx[2])] if N>=487 else [])]+[(R.randrange(min(224,N//2),N+1),R.randrange(min(224,N//2),N+1)) for _ in range(SAMP)]
for a,b in todo:
    o=[];build(a,b,0,0,False,o);z=check(dict(rows=a,cols=b,stacks=o));assert len(z)==T[a][b];print('board',a,'x',b,'replayed:',len(z),'stacks; ab/66 =',round(a*b/66,2))
