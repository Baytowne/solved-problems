# python3 roots_a.py m n : writes roots_m_n.txt, the triples of end cells that pass the counting rule.
# joint depth budget (paper Lemma 4.6): stacks N_i rooted at C_i with radii d_i need sum kappa_{d_i}(N_i) cells in union of balls
import itertools,sys
m,n=int(sys.argv[1]),int(sys.argv[2])
C=[(q,r) for q in range(m) for r in range(n)];I={c:i for i,c in enumerate(C)}
def d(a,b):x,y=a[0]-b[0],a[1]-b[1];return max(abs(x),abs(y),abs(x+y))
kap=lambda dd,N:sum(bin(t).count('1')<=dd for t in range(N))
bc=lambda x:bin(x).count("1")
R=range(6);ball=[[sum(1<<j for j,x in enumerate(C) if d(c,x)<=r) for r in R] for c in C]
K={(r,s):kap(r,s) for r in R for s in range(1,33)}
SZ=[(a,b,m*n-a-b) for a in range(32,0,-1) for b in range(a,0,-1) if 1<=m*n-a-b<=b]
print('sizes',SZ)
ok={s:[i for i in range(len(C)) if all(K[r,s]<=bc(ball[i][r]) for r in R)] for s in {x for t in SZ for x in t}}
print({s:len(v) for s,v in ok.items()})
sym=[lambda c:c,lambda c:(m-1-c[0],n-1-c[1])]+([lambda c:(c[1],c[0]),lambda c:(n-1-c[1],m-1-c[0])] if m==n else [])
rad=sorted(itertools.product(range(1,6),repeat=3),key=lambda t:abs(sum(t)-9))
tot=0;U=set();per={}
pc={}
for sz in SZ:
  c0=0
  for a in ok[sz[0]]:
    for b in ok[sz[1]]:
      if a==b or sz[0]==sz[1] and a>b:continue
      if any(K[x,sz[0]]+K[y,sz[1]]>bc(ball[a][x]|ball[b][y]) for x in range(1,6) for y in range(1,6)):continue
      for c in ok[sz[2]]:
        if c in(a,b) or sz[1]==sz[2] and b>c:continue
        if all(K[r[0],sz[0]]+K[r[1],sz[1]]+K[r[2],sz[2]]<=bc(ball[a][r[0]]|ball[b][r[1]]|ball[c][r[2]]) for r in rad):
          c0+=1;U.add(min(tuple(sorted(I[s(C[t])] for t in(a,b,c))) for s in sym))
  per[sz]=c0
print(per);print('configs',sum(per.values()),'root triples up to symmetry',len(U))
open(f'roots_{m}_{n}.txt','w').write('\n'.join(' '.join(map(str,t)) for t in sorted(U)))
