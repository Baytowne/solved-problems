"""Plain Python 3, standard library only.  Usage: python3 check_witnesses.py [quick]
Plays the games directly from the rules.  No solver, no criterion and no formula from PROOF.md decides who wins here.
 1. ranges: the failing ranges of PROOF.md plus its single witnesses cover every pair k+2 <= n <= 10k (k <= 60) except (5,2),(6,2)
 2. witnesses: q is lost for the player to move in SN(n,{k,n}) and won in SN(n,{k}), for the single pairs and samples of each family
 3. boxes: every small position, for (5,2), (6,2), n=k+1 (no violation) and (4,2) (violations expected)
 4. Rule R, and the class table: every small position that PROOF.md section 7 claims to be lost is really lost
"""
import itertools,os,re,sys,time
sys.setrecursionlimit(100000)
HERE=os.path.dirname(os.path.abspath(__file__));QUICK='quick' in sys.argv;BAD=[]
TEXT=open(os.path.join(HERE,'PROOF.md')).read()
# ---------- the games.  A position is a tuple c, c[h] = number of stacks of height h, c[0] = empty stacks.
def hits(c,k):                                   # all ways to pick k nonempty stacks, up to stacks of equal height
    H=len(c)-1;room=[0]*(H+2)
    for h in range(H,0,-1): room[h]=room[h+1]+c[h]
    def rec(h,left):
        if h>H: yield ();return
        for x in range(max(0,left-room[h+1]),min(c[h],left)+1):
            for r in rec(h+1,left-x): yield (x,)+r
    return rec(1,k) if k<=room[1] else iter(())
def apply(c,x):
    d=list(c)
    for h,y in enumerate(x,1): d[h]-=y;d[h-1]+=y
    return tuple(d)
def loses(c,k,both,memo):
    """True if the player to move loses; both=True also allows the move on all n stacks."""
    if both and c[0]: both=False                 # an empty stack stays empty: the n-move is gone
    key=(c,both);v=memo.get(key)
    if v is None:
        v=True
        if both and loses(c[1:]+(0,),k,True,memo): v=False
        if v:
            for x in hits(c,k):
                if loses(apply(c,x),k,both,memo): v=False;break
        memo[key]=v
    return v
def counts(text,env={}):                         # "1^(k+1) 2 6^(k-4)" -> {height: count}
    r={}
    for h,a,b in re.findall(r'(\d+)(?:\^\(([^)]*)\)|\^(\w+))?',text): r[int(h)]=r.get(int(h),0)+value(a or b or '1',env)
    return r
def value(t,env): return eval(re.sub(r'(?<![A-Za-z0-9])(\d+)(?=[A-Za-z(])',r'\1*',t),{},env)
def violation(n,k,d):
    d={h:m for h,m in d.items() if m};assert sum(d.values())==n and min(d.values())>0,(n,k,d)
    c=tuple(d.get(h,0) for h in range(max(d)+1));memo={}
    return loses(c,k,True,memo) and not loses(c,k,False,memo)
def report(name,ok,t,extra=''):
    if not ok: BAD.append(name)
    print(f'{"ok  " if ok else "FAIL"} {name} {extra} ({time.time()-t:.1f}s)',flush=True)
# ---------- 1. ranges, and the witness each gives
def band(n,k):
    d=n-k;m=-(-k//d);R=m*d-k
    return {2*m-3:R,2*m:n-2*R,2*m+2:R} if R else {2*m-1:1,2*m:n-2,2*m+2:1}
def family(n,k):                                 # None if no range of PROOF.md applies
    r,s,X=n-2*k,n-3*k,n//(2*k)*2*k;v=n-X-k;e=dict(n=n,k=k,s=s,r=r)
    f=lambda txt,**w: counts(txt,{**e,**w})
    if k+2<=n<=2*k: return band(n,k)
    if k==2 and n%4==2 and n>=10 and n not in (14,18):
        I=n//4%3-2;I+=3*(I<0);J=(n-10-4*I)//12;a,x,y=n-3,4*J+4+2*I,8*J+5
        d={1:a}
        for z in (x,y,a+x+y): d[z]=d.get(z,0)+1
        return d
    if 0<r<k:
        if 2*r<=k-1: return f('2^(k+2r) 3^(k-r)')
        if 2*r>=k+2: return f('2^(k+r+1) 3^r 4^(k-1-r)')
        return (f('3 4^(n-2) 6') if k%2==0 else f('1 4^(n-2) 6')) if k>=7 else None
    if s==0: return f('2^k 3^(k+1) 6^(k-4) 8^3') if k>=7 else None
    if 0<s<k:
        if 2*s>=k+1 or (k>=7 and (2*s in (k,k-1) or (2*s==k-2 and k%4==2))): return f('2^(2s+1) 3^(3k-1-s)')
        if 2*s<=k-3: return f('2^s 3^(k+s) 4^(2k-s)')
        return f('1^(9t-2) 3^2 4^(5t-1)',t=k//4) if k>=8 and 2*s==k-2 and k%4==0 else None
    if n==4*k: return f('2^(3k+1) 3^(k-2) 5') if k>=7 else None
    if 1<=n-X<=k-1: return f('2^(n-k+1) 3^(k-1)')
    if n==X: return f('2^(n-k+1) 3^(k-2) 5')
    if v<=k-3: return f('2^(n-k+1) 3^v 5^(k-1-v)',v=v) if n>=6*k or k>=4 else None
    return f('2^(n-3k+1+v) 3^(3k-1-v)',v=v) if (k>=3 and 3*v>=k) or (k==2 and v==1) else None
def singles():
    rows=re.findall(r'\((\d+),(\d+)\) `([^`]*)`',TEXT.split('<!-- singles -->')[1])
    return {(int(n),int(k)):counts(w) for n,k,w in rows}
def part1():
    t=time.time();S=singles();gap={(n,k) for k in range(2,61) for n in range(k+2,10*k+1) if family(n,k) is None}
    report('1 ranges: pairs outside the ranges are the single pairs and (5,2),(6,2)',gap==set(S)|{(5,2),(6,2)},t,f'{len(S)} single pairs')
    return S
def part2(S):
    t=time.time();report('2 single witnesses',all(violation(n,k,d) for (n,k),d in S.items()),t,len(S))
    kmax=6 if QUICK else 9;t=time.time();ok=True;num=0
    for k in range(2,kmax+1):
        for n in range(k+2,8*k+3):
            d=family(n,k)
            if d and not violation(n,k,d): ok=False;print('   not a violation',n,k,d)
            num+=bool(d)
    report(f'2 family witnesses, k<={kmax}',ok,t,num)
def part3():
    for n,k,H,want in ((5,2,9,0),(6,2,8,0),(4,2,9,1),(3,2,14,0),(4,3,11,0),(5,4,9,0)) if QUICK else ((5,2,18,0),(6,2,14,0),(4,2,18,1),(3,2,40,0),(4,3,25,0),(5,4,15,0),(6,5,11,0)):
        t=time.time();memo={};bad=num=0
        for h in itertools.combinations_with_replacement(range(H+1),n):
            c=tuple(h.count(i) for i in range(H+1));num+=1
            bad+=loses(c,k,True,memo) and not loses(c,k,False,memo)
        report(f'3 box n={n} k={k} heights<={H}',(bad>0)==bool(want),t,f'{num} positions, {bad} violations')
def rule_R():
    t=time.time();bad=num=0
    for k in range(2,7 if QUICK else 10):
        memo={}
        for o in range(6*k):
            for two in range(5*k):
                s=(o+2*two)%(2*k);num+=1;bad+=loses((0,o,two),k,False,memo)!=((o<=s or o>=2*k-s) if s<k else o<2*k-s)
    report('4 Rule R (section 7.1)',bad==0,t,f'{num} positions, {bad} wrong')
# ---------- 4. the class table, read from PROOF.md
def cond(t):
    t=re.sub(r'(?<![<>=!])=(?!=)','==',re.sub(r'(?<![A-Za-z0-9])(\d+)(?=[A-Za-z(])',r'\1*',t));return compile('('+t+',)' if t else '()','t','eval')
def part4():
    t=time.time();lo,hi=TEXT.split('**n = ceil(5k/2).**');row=re.compile(r'^- `(\w+)(?:\(([\w,]*)\))?`(?: for `([^`]*)`)?: `([^`]*)`',re.M)
    rows=[(5,)+r for r in row.findall(lo)]+[(6,)+r for r in row.findall(hi)];env0=dict(And=lambda *a:all(a),Or=lambda *a:any(a))
    tot=0;empty=[];wrong=0;seen=set();top=0;Smax=40 if QUICK else 80
    for k in ((2,3,5) if QUICK else (2,3,4,5,6,7,8,9)):
        memo={};bysum={}
        def positions(S,H):                      # all count vectors with S tokens and heights 1..H
            if (S,H) not in bysum:
                def rec(h,left):
                    if h==1: yield (left,);return
                    for x in range(left//h+1):
                        for r in rec(h-1,left-h*x): yield r+(x,)
                bysum[S,H]=[]
                for c in rec(H,S):
                    d={f'c{h}':(c[h-1] if h<=H else 0) for h in range(1,7)};ex=lambda j:sum((h-j)*c[h-1] for h in range(j+1,H+1))
                    d.update(S=S,N=sum(c),o=sum(c[0::2]),M2=sum(c[1:]),M3=sum(c[2:]),E1=ex(1),E2=ex(2),E3=ex(3));bysum[S,H].append((c,d))
            return bysum[S,H]
        for H,name,ps,guard,text in rows:
            ps=ps.split(',') if ps else []
            G=cond(guard);explicit=re.match(r'\d(\^| |$)',text);C=None if explicit else cond(text)
            m=re.match(r'S=([^,]*),',text);SS=cond(m[1]) if m else None
            for v in itertools.product(*[range(0,Smax+1,2*k) if q=='X' else range(0,2*k) for q in ps]):
                e=dict(env0,k=k,**dict(zip(ps,v)))
                if not all(eval(G,e)): continue
                if explicit:
                    todo=[]
                    for w in text.split('|'):
                        d=counts(w,e);assert min(d.values())>=0,(name,k,d);todo.append(tuple(d.get(h,0) for h in range(1,H+1)))
                    todo=[c for c in todo if sum(h*x for h,x in enumerate(c,1))<=Smax]
                else:
                    sums=[eval(SS,e)[0]] if SS else range(Smax+1)
                    todo=[c for S in sums if 0<=S<=Smax for c,d in positions(S,H) if all(eval(C,{**e,**d}))]
                for c in todo:
                    seen.add((H,name));tot+=1
                    if not loses((0,)+c,k,False,memo): wrong+=1;print('   not lost:',name,k,v,c)
            if k==(5 if QUICK else 9) and (H,name) not in seen: empty.append(name)
    report(f'4 class table, positions with at most {Smax} tokens',wrong==0 and len(rows)>60,t,f'{len(rows)} classes, {tot} members, {wrong} wrong; no member this small in: {" ".join(empty) or "-"}')
if __name__=='__main__':
    S=part1();part2(S);part3();rule_R();part4()
    print('ALL OK' if not BAD else f'FAILED: {BAD}');sys.exit(bool(BAD))
