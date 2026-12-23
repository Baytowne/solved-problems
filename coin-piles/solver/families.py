"""Section 7 of PROOF.md: the families with n > 2k, k symbolic.
Usage: python families.py z3 | cvc5     prove everything with that solver
       python families.py table         print the class table that PROOF.md contains
Every class is defined by the text shown in PROOF.md; the text itself is what gets evaluated.
A position is its vector (c1,..,cH) of stack counts; empty stacks are dropped, which is harmless in SN(n,{k})."""
import os,re,sys,time
from z3 import *
MODE=sys.argv[1] if len(sys.argv)>1 else 'z3'
assert MODE in('z3','cvc5','table'),__doc__
k,s,r,u,n,X=Ints('k s r u n X');SYM=dict(k=k,s=s,r=r,u=u,n=n,X=X)
H=5;KNOWN={};USED=set();FAIL=[];COUNT=0;T0=time.time();TABLE=[]
# ---------- text -> formula
def py(t): return re.sub(r'(?<![<>=!])=(?!=)','==',re.sub(r'(?<![A-Za-z0-9])(\d+)(?=[A-Za-z(])',r'\1*',t))
def stats(p):
    d={f'c{h}':p[h-1] for h in range(1,len(p)+1)};ex=lambda j:Sum([(h-j)*p[h-1] for h in range(j+1,H+1)])
    at=lambda j:Sum(p[j-1:])
    d.update(S=ex(0),N=at(1),o=Sum(p[0::2]),M2=at(2),M3=at(3),E1=ex(1),E2=ex(2),E3=ex(3),hi=Sum(p[4:]));return d
def ev(t,env): return eval('['+py(t)+']',dict(And=And,Or=Or,**env)) if t.strip() else []
def vector(t,env):                               # "1^(k+1) 2 3^(k-2)" -> counts
    v=[IntVal(0)]*H
    for h,e1,e2 in re.findall(r'(\d)(?:\^\(([^)]*)\)|\^(\w+))?',t):
        e=e1 or e2 or '1';v[int(h)-1]=v[int(h)-1]+ev(e,env)[0]
    return [simplify(x) for x in v]
def formula(t,p,env):                            # a list of conditions, or explicit positions separated by "|"
    if re.match(r'\d(\^| |$)',t):
        return Or([And([a==b for a,b in zip(p,vector(w,env))]) for w in t.split('|')])
    return And(ev(t,{**env,**stats(p)}))
# ---------- the game
def V(a): return [Int(f'{a}{i}') for i in range(1,H+1)]
def nonneg(p): return And([x>=0 for x in p])
def after(p,m): return [p[i]-m[i]+(m[i+1] if i+1<H else 0) for i in range(H)]
def legal(p,m): return And([And(m[i]>=0,m[i]<=p[i]) for i in range(H)]+[Sum(m)==k])
def down(p): return list(p[1:])+[IntVal(0)]      # one token off every stack
# ---------- positions known to be P
def terminal(p): return Sum(p)<k
def even(p): return Sum(p[0::2])==0              # all stacks even: repeat the opponent's move
def R(Y,a,b):                                    # Rule R, for S in [Y+2ka, Y+2k(b+1)), Y a multiple of 2k
    multiple(Y)
    def f(p):
        d=stats(p);L=[]
        for j in range(a,b+1):
            t=d['S']-Y-2*k*j;L+=[And(t>=0,t<k,Or(d['o']<=t,d['o']>=2*k-t)),And(t>=k,t<2*k,d['o']<2*k-t)]
        return And([x==0 for x in p[2:]]+[Or(L)])
    return f
def multiple(Y):                                 # Y must be a multiple of 2k whenever X is
    if isinstance(Y,int): assert Y==0;return
    for kk in (3,5,7):
        for j in range(4): assert simplify(substitute(Y,(k,IntVal(kk)),(X,IntVal(2*kk*j)))).as_long()%(2*kk)==0,Y
def ref(name,*args):                             # a class of the table, with its side conditions, at the given parameters
    USED.add(name)
    def f(p):
        ps,guard,text=KNOWN[name];env=dict(SYM)
        assert len(args)==len(ps)
        for q,v in zip(ps,args):
            if q=='X': multiple(v)
            env[q]=IntVal(v) if isinstance(v,int) else v
        return And(ev(guard,env)+[formula(text,p,env)])
    return f
def refs(t):                                     # "Y(X-2k), A1" -> targets
    env=dict(SYM);env.update({a:(lambda *z,a=a:ref(a,*z)) for a in KNOWN})
    t=re.sub(r'\b([A-Z]\w*)\b(?!\()',lambda m:m[1]+'()' if m[1] in KNOWN else m[1],t)
    return ev(t,env)
# ---------- proving
def cvc5_unsat(txt):
    import cvc5
    tm=cvc5.TermManager();sl=cvc5.Solver(tm);sl.setOption('tlimit-per','300000');sl.setLogic('LIA')
    P=cvc5.InputParser(sl);P.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,txt,'q');sm=P.getSymbolManager();out=''
    while True:
        c=P.nextCommand()
        if c.isNull(): return out.strip()=='unsat'
        out+=str(c.invoke(sl,sm))
def z3_unsat(A):                                 # Z3's search can stall by accident, so try its two procedures in turn
    for make,sec in ((Solver,10),(Tactic('qsat').solver,60),(Solver,600),(Tactic('qsat').solver,600)):
        f=make();f.set('timeout',1000*sec);f.add(A);v=f.check()
        if v!=unknown: return v==unsat
    return False
def implies(name,hyp,goal):
    global COUNT
    COUNT+=1;t=time.time();f=Solver();f.add(hyp,Not(goal))
    ok=cvc5_unsat(f.to_smt2()) if MODE=='cvc5' else z3_unsat([hyp,Not(goal)])
    if not ok: FAIL.append(name)
    if not ok or time.time()-t>20: print(f'   {name}: {"proved" if ok else "OPEN"} ({time.time()-t:.0f}s)',flush=True)
def nonempty(name,hyp):
    f=Solver();f.add(hyp)
    if f.check()!=sat: FAIL.append(name+' is empty')
def reply(p,targets):
    y=V('y');z=after(p,y);return Or([Exists(y,And(legal(p,y),T(z))) for T in targets])
def losing(name,params,guard,text,targets='',leaf=None,given='',note=''):
    """name(params) = the positions satisfying `guard` and `text`.  Proves: every move out of it has a reply that is terminal,
    in Rule R, or in one of `targets`.  `given` may only state facts true for every multiple X of 2k."""
    ps=params.split();KNOWN[name]=(ps,guard,text);TABLE.append((GROUP,name,ps,guard,text,targets,note))
    if MODE=='table': refs(targets);return
    p,x=V('p'),V('x');hyp=[k>=2,nonneg(p),ref(name,*[SYM[q] for q in ps])(p)]+ev(given,SYM);USED.discard(name) 
    L=[terminal]+(leaf or [R(0,0,8)])+refs(targets)
    nonempty(name,hyp);implies(name,And(hyp+[legal(p,x)]),reply(after(p,x),L))
def fails(name,size,cond,witness,known,leaf=None,special=None):
    """The criterion of section 1 for the witness.  `special`: hits of the one option that needs case (c)."""
    TABLE.append((GROUP,'*'+name,size,cond,witness,known,special))
    if MODE=='table': refs(known);return
    c=[k>=2]+ev(cond,SYM);q=vector(witness,SYM);x=V('x');K=[terminal]+(leaf or [R(0,0,13)])+refs(known)
    P=lambda p:Or([T(p) for T in K]);p=after(q,x);t0,f0=time.time(),len(FAIL)
    nonempty(name,c);implies(name+': witness has n stacks',And(c),And(nonneg(q),Sum(q)==ev(size,SYM)[0]))
    implies(name+': q in N',And(c),reply(q,K));implies(name+': q-1 in N',And(c),reply(down(q),K))
    ok=[And(x[0]==0,p[0]>=1,P(down(p))),reply(p,K)]          # case (b), case (a)
    if special:
        h=vector(special,SYM);p0=after(q,h);ok.append(And([a==b for a,b in zip(x,h)]))
        implies(name+': case (c)',And(c),And(legal(q,h),h[0]==0,p0[0]==0,P(down(p0)),reply(down(down(p0)),K)))
    implies(name+': options',And(c+[legal(q,x)]),Or(ok))
    print(f'{name}: {"proved" if len(FAIL)==f0 else "OPEN"} ({time.time()-t0:.0f}s)',flush=True)
def group(g,h=5):
    global GROUP,H
    GROUP=g
    if h!=H: H=h;KNOWN.clear()
# ====================================================================================================================
if MODE!='table':                                # the two hand-proved leaves, as programmed above: every move out has a reply back in.
                                                # Known about X: it is even, and 0, 2k or at least 4k
    p,x=V('p'),V('x');hyp=[k>=2,nonneg(p),legal(p,x)]
    implies('Rule R',And(hyp+[X>=0,X%2==0,Or(X==0,X==2*k,X>=4*k),R(X,0,0)(p)]),reply(after(p,x),[terminal,R(X,-1,0)]))
    implies('all stacks even',And(hyp+[even(p)]),reply(after(p,x),[even]))
def b(lo,hi): return R(0,lo,hi)
def rx(a,c): return R(X,a,c)
group('n = 2k+r')
losing('B1','r','r>=1, 2r<=k-1','1^(k+2r-1) 2^(k-1-2r) 3^(r+1)',leaf=[b(0,3)])
fails('n=2k+r, 2r<=k-1','2k+r','r>=1, 2r<=k-1','2^(k+2r) 3^(k-r)','B1(r)',leaf=[b(0,3)])
losing('A0','r','2r>=k+2, r<=k-1','1^(k+2) 2^(2r-2) 3^(k-r)',leaf=[b(0,3)])
losing('A1','','','S=3k-2, N>=2k',leaf=[])
losing('A2','r','2r>=k+2, r<=k-1','1 2^(k+2r) 3^(k-1-r)',leaf=[b(0,3)])
fails('n=2k+r, 2r>=k+2','2k+r','2r>=k+2, r<=k-1','2^(k+r+1) 3^r 4^(k-1-r)','A0(r), A1, A2(r)',leaf=[b(0,3)])
group('n = 2kJ+r, J>=2')          # family F; proved by hand in section 7.2, repeated here as a cross-check
fails('n=X+r, X>=4k, 1<=r<=k-1','X+r','X>=4k, r>=1, r<=k-1','2^(X+r-k+1) 3^(k-1)','',leaf=[rx(-2,2),R(2*X,-2,2)])
group('n = 2kJ, J>=3')
losing('Y','X','X>=4k','S=X+1, c5=0, c3+c4<=1, M2<=k-1, Or(X>=6k, And(c4=0, c2+c3<=1))','Y(X-2k)',leaf=[rx(-1,0)])
losing('L','X','X>=4k','S=X+1, c1=2k-2, c3=1, c4=0, c5=0',leaf=[rx(-1,0)])
losing('Th','X','X>=6k','S=X+1, c1=1, c3=0, c4=1, c5=0','L(X-2k)',leaf=[rx(-1,0)])
fails('n=X, X>=6k','X','X>=6k','2^(X-k+1) 3^(k-2) 5','Y(X), Th(2X)',leaf=[rx(-4,2),R(2*X,-3,2)])
group('n = 2kJ+k+s, J>=3, s<=k-3')
losing('Q1','','k>=3','1^(k+1) 2 3^(k-2)',leaf=[b(0,2)])
losing('Q2','X','k>=3, X>=0','S=X+2k-3, c1=1, c3=0, c5=0, c4<=k-2','Q2(X-2k)',leaf=[rx(-1,0)],given='Or(X=0, X=2k, X>=4k)')
losing('Q3','','k>=3','1^(2k-2) 2^2 3 4^(k-2)','Q1, Q2(2k)',leaf=[b(0,3)])
losing('Q4','X','k>=3, X>=6k','S=X+2k-3, c1=1, c3=0, c5=0, c4=k-1','Q4(X-2k), Q2(X-2k), Q3',leaf=[rx(-1,0)],given='Or(X=6k, X>=8k)')
for h,g in ((2,''),(3,'D2(X-2k,s)'),(4,'D3(X-2k,s)')):
    losing(f'D{h}','X s',f's>=0, s<=k-3, X>={2*h}k','S=X+k-3-s, M2<=k-1'+''.join(f', c{i}=0' for i in range(h+1,6)),g,leaf=[rx(-1,0)])
fails('n=X+k+s, X>=6k, 0<=s<=k-3','X+k+s','X>=6k, s>=0, s<=k-3','2^(X+s+1) 3^s 5^(k-1-s)','D4(X+2k,s), '+', '.join(f'{q}(2X{d})' for q in('Q2','Q4') for d in('','+2k','-2k')),leaf=[rx(-4,2),R(2*X,-3,2)])
group('n = 5k+s, s<=k-3')
bal='Or(o<=k-3, o>=k+3)';ev_=[b(0,7),even]
losing('F5','','k>=4',f'S=5k-3, {bal}, c3<=1, c4=0, c5=0',leaf=ev_)
losing('F7a','','k>=4',f'S=7k-3, {bal}, c3=0, c4<=1, c5=0','F5',leaf=ev_)
losing('F7b','','k>=4',f'S=7k-3, {bal}, c3<=1, c4=0, c5=0','F5',leaf=ev_)
losing('F7c','','k>=4','S=7k-3, o>=k+3, c3<=1, c4<=1, c5=0','F5',leaf=ev_)
losing('F9','','k>=4','S=9k-3, o>=k+3, c3<=k-2, c4+c5<=1','F7a, F7b, F7c',leaf=ev_)
losing('F9t','s','k>=4, s>=0, s<=k-3','1^(k+2) 2^(3k-1+2s) 4^(k-2-s) 5','F9',leaf=ev_)
losing('G3','s','k>=4, s>=0, s<=k-3','S=5k-3-s, M2<=k-1, c3<=k-3-s, c4=0, c5=0',leaf=[b(0,7)])
losing('G4','s','k>=4, s>=0, s<=k-3','S=7k-3-s, M2<=k-1, c4<=k-3-s, c5=0','G3(s)',leaf=[b(0,7)])
fails('n=5k+s, 0<=s<=k-3, k>=4','5k+s','k>=4, s>=0, s<=k-3','2^(4k+1+s) 3^s 5^(k-1-s)','F9t(s), G4(s), '+', '.join(f'Q2({2*j}k)' for j in range(1,7))+', Q2(0), Q4(6k), Q4(8k), Q4(10k), Q4(12k)',leaf=[b(0,7)])
group('n = 2kJ+k+s, s large')
losing('Z','X s','s>=1, s<=k-1','S=X+k+s-1, c1=0, c3=k-1-s, c4=0, c5=0, c2>=s+1',leaf=[rx(-2,1)])
def large(tag,size,cond,side,need,extra):
    losing('W'+tag,'X s',side,f'S=X+s-1, c4=0, c5=0, o=2k+1-s, c3<=k-s+1, c2>={need}',f'W{tag}(X-2k,s)',leaf=[rx(-2,1)])
    losing('U'+tag,'X s',side,f'S=X+s-1, c4=0, c5=0, c1=1, c3=2k-s, c2>={extra}',f'W{tag}(X-2k,s)',leaf=[rx(-2,1)])
    fails(f'n=X+k+s, {cond}','X+k+s',cond,'2^(X-2k+1+2s) 3^(3k-1-s)',', '.join(f'{q}(2X{d},s)' for q in('Z','U'+tag) for d in('-2k','','+2k','+4k')),leaf=[rx(-4,3),R(2*X,-3,3)])
large('a','',  'X=2k, 2s>=k+1, s<=k-1','s>=1, s<=k-1, 2s>=k+1','2k-1','2k')
large('b','',  'X>=4k, k>=3, 3s>=k, s<=k-1','k>=3, s>=1, s<=k-1, 3s>=k','k+2c3','3k-2s+3')
large('c','',  'X>=4k, k=2, s=1','k=2, s=1','k+c3','2k+1')
group('n = 3k+s, 1<=s, 2s<=k-3')
losing('T3','s','s>=0, s<=k-1','S=3k+s, E2>=s+1, E1<=k+s')
G2='k>=4, s>=0, 2s<=k-2';G3='k>=5, s>=1, 2s<=k-3'
losing('L3','s',G2,'S=3k+s, c5=0, o<=k-s-1, Or(M2>=k, c4<=1)','T3(s)')
losing('L5','s',G2,'S=5k+s, c5=0, o<=k-s-1, Or(E2<=k+s, E1>=3k+s+1, M3>=k)','L3(s), T3(s)')
losing('V5','s',G2,'S=5k+s, c5=0, o>=k+s+2, M3<=k-1, E2<=k+s, Or(E1>=2k+2s+1, c4>=s+1)','L3(s), T3(s)')
losing('N5','s',G2,'S=5k+s, c5=0, o>=k+s+2, M3>=k+s+1','L3(s), T3(s)')
FIVE='L5(s), V5(s), N5(s)'
losing('L7','s','k>=5, s>=1, 2s<=k-2','S=7k+s, c5=0, o<=k-s-1',FIVE)
losing('T7','s','k>=4, s>=0, 2s<=k-3','S=7k+s, c5=0, o>=k+s+2, Or(N=3k, And(N=3k+1, Or(c3>=s+1, o>=k+s+4))), Or(M2>=2k+s+1, c4>=s+1)',FIVE)
losing('K7','','k>=4','S=7k, c5=0, o<=k-1, M2>=3k-1',FIVE.replace('(s)','(0)'))
losing('U7','','k>=4','S=7k, c4=0, c5=0, o>=k+2, E1>=3k+2, M2>=2k+1',FIVE.replace('(s)','(0)'))
losing('P7','s',G3,'1^(k+s) 2^s 3^(2k-s)',FIVE.replace('(s)','(0)'))
S9='S=9k+s, c5=0, o>=k+s+2, '
losing('Q9a','s',G3,S9+'M2=3k+1, c1=s-1, Or(c2<=k-s, c4>=2s)','T7(s), L7(s)')
losing('Q9b','s',G3,S9+'M2=3k, c1<=s, Or(c2<=k-s-1, c4>=2s+1)','T7(s), L7(s)')
losing('Q9c','s',G3,S9+'M2>=3k, M2<=3k+1, c1<=1','T7(s), L7(s)')
losing('H3','X s',G3+', X>=0','S=X+s, c4=0, c5=0, o<=s',leaf=[rx(-1,0)],given='Or(X=0, X=2k, X>=4k)')
losing('H4','X s',G3+', X>=0','S=X+s, c1=0, c3=s, c5=0','H4(X-2k,s), H3(X-2k,s)',leaf=[rx(-1,0)],given='Or(X=0, X=2k, X>=4k)')
fails('n=3k+s, 1<=s, 2s<=k-3','3k+s',G3,'2^s 3^(k+s) 4^(2k-s)','T7(0), K7, U7, P7(s), Q9a(s), Q9b(s), Q9c(s), T7(s), L7(s), '+', '.join(f'{q}({j}k,s)' for q in('H3','H4') for j in(6,8,10)),leaf=[b(0,8)],special='3^k')
group('n = 14s-1, k = 4s')
G='k=4s, s>=2'
losing('J2','s',G,'S=2k+s, o<=s, c4=0, c5=0')
losing('J4a','s',G,'S=4k+s, o>=2k-s, c3<=s, c4=0, c5=0','T3(s)')
losing('J4b','s',G,'S=4k+s, o>=2k-s, c3>=k, c4=0, c5=0','T3(s), J2(s)')
losing('J6','s',G,'1^(9s-2) 2 3^k 4^s','J4a(s), J4b(s)')
losing('J3','s',G,'c1<=2, c2=k+2-2c1, c3=s-1+c1, c4=0, c5=0')
fails('n=3k+s\', 2s\'=k-2, k=4s','14s-1',G,'1^(9s-2) 3^2 4^(5s-1)','J3(s), J6(s), L5(s), V5(s), N5(s)',leaf=[b(0,8)])
group('n = 3k+s, k-2<=2s<=k')
losing('C4','s','k>=3, s>=1, s<=k-1','S=4k+s-1, o>=2k+1-s, c3<=s-1, c4=0, c5=0',leaf=[b(0,13)])
losing('C6','s','k>=3, s>=1, 2s<=k','S=6k+s-1, o>=2k+1-s, c3<=2s-1, c4=0, c5=0','C4(s)',leaf=[b(0,13)])
G='k>=7, Or(2s=k, 2s=k-1, And(2s=k-2, s%2=0))'
losing('C8','s',G,'1 2^(2s+k-1) 3^(2k-s)','C6(s), C4(s)',leaf=[b(0,13)])
fails('n=3k+s, k-2<=2s<=k','3k+s',G,'2^(2s+1) 3^(3k-1-s)','C8(s), Z(2k,s), Z(4k,s), Z(6k,s), Z(8k,s)')
group('n = 4k')
losing('O3','','k>=2','S=3k+1, c4<=1, c5=0, o<=k-2')
losing('O5','','k>=7','S=5k+1, c1=k-3, c3=0, c4=1, c5=0','T3(1)')
losing('O7','','k>=7','S=7k+1, c1=k-3, c3=0, c4=1, c5=0','O5')
losing('O5b','','k>=7','1^7 2^(k+1) 3^(k-4) 4','T3(1), O3')
losing('O7b','','k>=7','1^4 2^(2k-1) 3^(k-2) 5','T3(1), O5, O5b')
losing('O6','','k>=2','1^(2k-2) 2^(2k) 3')
losing('O8','','k>=7','1 2^(4k-2) 4','O6')
losing('O4','','k>=3','S=4k+1, c3=1, c4=0, c5=0, c2<=k-2')
fails('n=4k','4k','k>=7','2^(3k+1) 3^(k-2) 5','O7, O7b, O8, O4')
group('n = ceil(5k/2)',6)
a4='c5=0, c6=0'
losing('T3','','k>=6','S=3k+1, E2>=2, E1<=k+1')
losing('L3','','k>=6','S=3k+1, c5+c6<=1, o<=k-2, Or(M2>=k, And(c4<=1, c5+c6=0))','T3')
losing('L5','','k>=6','S=5k+1, c5+c6<=1, o<=k-2, Or(E2<=k+1, E1>=3k+2, M3>=k)','L3, T3')
losing('V5','','k>=6','S=5k+1, c5+c6<=1, o>=k+3, M3<=k-1, E2<=k+1, Or(E1>=2k+3, E3>=2)','L3, T3')
losing('N5','','k>=6','S=5k+1, c5+c6<=1, o>=k+3, M3>=k+2','L3, T3')
losing('B3','','k>=6','S=3k+1, c4=0, c5=1, c6=0, o=k-1','T3, L3')
losing('B5','','k>=6','S=5k+1, c4=0, c5=1, c6=0, o=k-1, c2>=k+1','T3, L3, B3')
FIVE='L5, V5, N5, B5'
ge='k=2u, u>=4';go='k=2u-1, u>=4'
losing('B7','u',ge,'2^(k-1) 3^(k+2) 4^(u-2) 5 | 1 2^(k-1) 3^k 4^(u-1) 6 | 1^2 2^(k-2) 3^(k-1) 4^u 6 | 1^3 2^(k-3) 3^(k-2) 4^(u+1) 6',FIVE)
losing('PE','u',ge,'3^(k+1) 4^(3u-2) 6','B7(u)')
losing('B8','u',go,'2^(k-2) 3^(k+2) 4^(u-2) 5 | 1 2^k 3^k 4^(u-2) 6 | 1^2 2^(k-1) 3^(k-1) 4^(u-1) 6 | 1^3 2^(k-2) 3^(k-2) 4^u 6 | '
   '1 2^(k-1) 3^(k+1) 4^(u-2) 5 | 1^2 2^(k-2) 3^k 4^(u-1) 5 | 2^(k-1) 3^(k+1) 4^(u-2) 6 | 1 2^(k-2) 3^k 4^(u-1) 6 | 1^2 2^(k-3) 3^(k-1) 4^u 6',FIVE)
losing('PO','u',go,'1 3^k 4^(3u-3) 6','B8(u)')
g='k>=6, s>=1, s<=k-2';gg='k>=6, 2s>=k, 2s<=k+2'
losing('W2a','s',g,f'S=2k+s, {a4}, o<=s-2c4')
losing('W2b','s',g,f'S=2k+s, {a4}, o>=2k-s+2(c3+c4)')
losing('W4a','s',gg,f'S=4k+s, {a4}, c4<=1, o>=2k-s, Or(E2<=s, c3+c4>=k)','W2a(s), W2b(s)')
losing('W4b','s',g,f'S=4k+s, {a4}, o<=s, Or(And(c4=0, c3<=s), And(c4=1, c3=0, 2s>=k))','W2a(s), W2b(s)')
losing('W6e','u',ge,'2^(k+1) 3^(3u-2) 5 | 2^k 3^(3u-1) 4','W4a(u+1), W4b(u+1)')
losing('W6o','u',go,'2^(k-1) 3^(3u-2) 4 | 2^k 3^(3u-3) 5','W4a(u), W4b(u)')
for j in(1,2,3): losing(f'I{j}','','k>=6',f'S={2*j}k+1, {a4}, o=1, Or(c1=0, N<{j if j>1 else ""}k, N>{j if j>1 else ""}k)',f'I{j-1}' if j>1 else '')
losing('I4','','k>=6','S=8k+1, c1=0, c6=0, o=1, 2N>=5k-1, 2N<=5k+1','I3')
fails('n=5k/2, k even','5u',ge,'3 4^(5u-2) 6','PE(u), W6e(u), I4, T3',leaf=[b(0,8)],special='4^k')
fails('n=(5k+1)/2, k odd','5u-2',go,'1 4^(5u-4) 6','PO(u), W6o(u), I4',leaf=[b(0,8)])
# ====================================================================================================================
def table():
    out=[];g=None
    for t in TABLE:
        if t[0]!=g: g=t[0];out.append(f'\n**{g}.**'+(' Heights at most 6 in this group.' if 'ceil' in g else '')+'\n')
        if t[1][0]!='*': out.append(f"- `{t[1]}{'('+','.join(t[2])+')' if t[2] else ''}`"+(f" for `{t[3]}`" if t[3] else '')+f": `{t[4]}`."+(f" Replies also in `{t[5]}`." if t[5] else ''))
        else: out.append(f"- **Witness for `n = {t[2]}`**, `{t[3]}`: `{t[4]}`. "+(f"Uses `{t[5]}`." if t[5] else 'Uses Rule R only.')+(f" The option hitting `{t[6]}` is case (c)." if t[6] else ''))
    return '\n'.join(out).strip()
if MODE=='table': print(table());sys.exit()
proof=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','PROOF.md')
if table() not in open(proof).read(): FAIL.append('PROOF.md does not contain this class table')
print(f'{COUNT} checks with {MODE}, {len(FAIL)} open, {time.time()-T0:.0f}s',*FAIL,sep='\n   ' if FAIL else ' ')
sys.exit(bool(FAIL))
