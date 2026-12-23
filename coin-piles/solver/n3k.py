"""Section 5 of PROOF.md: n=3k for every k>=7.
Builds all 304 checks, writes each to OUT/qNNN.smt2 and proves it with Z3.  Usage: python n3k.py [OUT]
A position is its histogram c[0..8] (c[h] = number of stacks of height h, sum 3k).
Every check asks for a counterexample, so 'unsat' means proved."""
import json,os,sys,time
from z3 import *
HERE=os.path.dirname(os.path.abspath(__file__));H=8
DATA=json.load(open(os.path.join(HERE,'n3k_data.json')))
OUT=sys.argv[1] if len(sys.argv)>1 else 'smt'
k,a=Ints('k a')
def vec(n): return [None]+[Int(f'{n}{h}') for h in range(1,H+1)]
x,y,u=vec('x'),vec('y'),vec('u')            # first move, reply, next move: hits per height
C=[Int(f'c{h}') for h in range(H+1)]
# ---------- the game
def F(c,j): return Sum([min(h,j)*c[h] for h in range(1,H+1)]) if j else IntVal(0)
def move(c,x): return [c[h]-(x[h] if h else 0)+(x[h+1] if h<H else 0) for h in range(H+1)]
def legal(c,x): return And([And(x[h]>=0,x[h]<=c[h]) for h in range(1,H+1)]+[Sum(x[1:])==k])
def level(m): return [And([v>=0 for v in C]),Sum(C)==3*k,F(C,H)==m*k+3]
def pos(d):                                  # explicit position {height: count}; c[0] is what is left of 3k
    c=[IntVal(0)]*(H+1)
    for h,e in d.items(): c[h]=IntVal(e) if isinstance(e,int) else e
    c[0]=3*k-Sum(c[1:]);return c
def same(c,d): return And([c[h]==d[h] for h in range(1,H+1)])
# ---------- the classes of section 5
def tis(c,t): return And(F(c,t)>=t*k,F(c,t+1)<(t+1)*k)                       # t(h)=t
def ab(c,j):
    A=Sum([((2*j-h+1)//2)*c[h] for h in range(0,min(2*j,H+1))]) if j else IntVal(0)
    B=Sum([((2*j-h)//2)*c[h] for h in range(0,min(2*j,H+1))]) if j else IntVal(0)
    return A,B
def good(c,t):
    j=(t+1)//2;A,B=ab(c,j);return A<=2*k*j if t%2==0 else B>2*k*j
def trapped(c,l):
    A,_=ab(c,l);o=Sum([c[h] for h in range(1,min(2*l,H+1),2)]);e=Sum([c[h] for h in range(2,min(2*l+2,H+1),2)]);w=A-2*k*l+k
    return And(w>=1,w<=o,e>=k-w+1)
def T1(c): return And(F(c,1)>=2*k,F(c,2)<3*k)
def ex6(c): return And(c[0]==0,c[1]>=1,c[1]+c[3]+c[5]+c[7]<=3)
def psi_t(c,t,m):
    r=[tis(c,t),good(c,t)]+[Not(trapped(c,l)) for l in range(1,t//2+1)]
    if m==6 and t==6: r.append(Not(ex6(c)))
    return And(r)
def psi(c,m): return Or([psi_t(c,t,m) for t in range(m+1)])
def phi(c,m): return Or([T1(c)]+[psi_t(c,t,m) for t in range(0,m+1)])
tall=lambda c:Sum(c[4:])==k-1
R8=lambda c:And(Sum(c[4:])==k-1,c[0]>=1,c[3]<=1,psi(c,8))
SB=lambda c:And(c[1]==3,c[2]==k,c[6]==k-4,c[8]==3,c[0]==k-2)
SA=lambda c:And(c[1]==1,c[2]==2*k,c[4]==k-4,c[6]==3,c[0]==0)
SA6=lambda c:And(c[1]==2,c[2]==k,c[3]==1,c[4]==k-5,c[6]==3)
G7=lambda c:And(c[0]>=1,psi(c,7))
C9=lambda c:And(And(tall(c),psi(c,9)),c[7]+c[8]==3,Or(c[4]==0,And(c[4]<=1,c[0]>=1)))
def P4(c): return Or(phi(c,4),Or([And([c[h+1]==al[h]*k+of[h] for h in range(8)]) for al,of in DATA['E4']]))
def reach45(c):                              # some move leads to one of the 45 positions: the hit vector is forced
    r=[]
    for al,of in DATA['E4']:
        z=[None]+[al[h]*k+of[h] for h in range(8)];xs=[None]*9
        for h in range(8,0,-1): xs[h]=Sum([c[i]-z[i] for i in range(h,9)])
        r.append(And([And(xs[h]>=0,xs[h]<=c[h]) for h in range(1,9)]+[Sum(xs[1:])==k]))
    return Or(r)
def stored(name):
    ds=''.join(f'(declare-const {n} Int)' for n in ['k']+[f'c{h}' for h in range(9)])
    return And(*parse_smt2_string(ds+'(assert '+DATA[name]+')'))
R5,R6=stored('R5'),stored('R6')
def at(R,c): return substitute(R,*[(C[h],c[h]) for h in range(9)])
def P5(c): return Not(Or(at(R5,c),reach45(c)))
def P6(c): return Not(at(R6,c))
# ---------- running a check
os.makedirs(OUT,exist_ok=True);NQ=0;OPEN=[];MAN=open(os.path.join(OUT,'manifest.txt'),'w');T0=time.time()
def check(name,*A,qf=False):
    global NQ
    NQ+=1;f=Solver();f.add([simplify(q) for q in A]);open(os.path.join(OUT,f'q{NQ:03d}.smt2'),'w').write(f.to_smt2())
    s=SolverFor('QF_LIA') if qf else Tactic('qsat').solver();s.set('timeout',600000);s.add(*A);r=s.check()
    print(f'q{NQ:03d} {name}',file=MAN)
    if r!=unsat: OPEN.append(NQ);print(f'   q{NQ:03d} {name}: {r}',flush=True)
def done(name,first): print(f'q{first:03d}-q{NQ:03d}  {name}  {"OPEN" if any(q>=first for q in OPEN) else "proved"}  ({time.time()-T0:.0f}s)',flush=True)
def no_reply(p,target): return ForAll(y[1:],Not(And(legal(p,y),target(move(p,y)))))
def closure(name,m,source,target):
    """every move from a level-m position of source outside T1 has a reply in target; split by t before and after the move"""
    q0=NQ+1
    for t in range(0,m+1):
        for tp in range(0,t):
            p=move(C,x);check(f'{name}, t={t}->{tp}',k>=7,*level(m),source(C),tis(C,t),legal(C,x),tis(p,tp),Not(T1(C)),no_reply(p,target))
    done(name,q0)
def one(name,*A,qf=False): q0=NQ+1;check(name,k>=7,*A,qf=qf);done(name,q0)
def template(p,T):                           # reply vector: 'c',v = hit v stacks; 'a',v = hit all but v; 'r' = the rest
    v=[None]*9;rem=None
    for h in range(1,9):
        t=T[h-1]
        if t=='r': rem=h
        elif t[0]=='c': v[h]=IntVal(t[1])
        else: v[h]=p[h]-t[1]
    v[rem]=k-Sum([v[h] for h in range(1,9) if h!=rem]);return v
def fails(p,T,i):                            # the template is illegal here, or the position it gives has a move into P6
    v=template(p,T);w=vec(f'u{i}_');r=move(p,v)
    return Or(Not(legal(p,v)),And(legal(r,w),P6(move(r,w))))
def parts(v,hi): return [v==0,And(v>0,v<hi),And(v==hi,hi>0)]
# ---------- step 1
for m in range(1,7): closure(f'step 1: psi_{m} -> phi_{m-2}',m,lambda c:psi(c,m),lambda z:phi(z,m-2))
closure('step 1: psi_7 with an empty stack -> phi_5',7,G7,lambda z:phi(z,5))
# ---------- step 2
one('step 2: a level-4 position outside P4 has a move into phi_3',*level(4),Not(P4(C)),ForAll(x[1:],Not(And(legal(C,x),phi(move(C,x),3)))))
one('step 2: no move from P5 into P4',*level(5),P5(C),legal(C,u),P4(move(C,u)),qf=True)
one('step 2: a level-6 position outside P6 has a move into P5',*level(6),Not(P6(C)),ForAll(x[1:],Not(And(legal(C,x),P5(move(C,x))))))
# ---------- step 3
closure('step 3: R8 -> phi_6',8,R8,lambda z:phi(z,6))
closure('step 3: 1^3 2^k 6^(k-4) 8^3 -> phi_6',8,SB,lambda z:phi(z,6))
closure('step 3: 1 2^2k 4^(k-4) 6^3 -> phi_6 or SA6',8,SA,lambda z:Or(phi(z,6),SA6(z)))
closure('step 3: SA6 = 1^2 2^k 3 4^(k-5) 6^3 -> phi_4',6,SA6,lambda z:phi(z,4))
p0=pos({2:2*k,3:1,6:k-4,8:3});p=move(p0,x)
one('step 3: every move from p0 has a reply',legal(p0,x),no_reply(p,lambda z:Or(R8(z),SB(z),SA(z))))
# ---------- step 4
closure('step 4: C9 -> T1 or psi_7 with an empty stack',9,C9,lambda z:Or(T1(z),G7(z)))
Za=pos({1:k,2:k-1,3:2,6:k-4,7:1,8:2});Zb=pos({1:k,2:k-1,3:2,5:1,6:k-5,8:3});Fa=pos({1:a,2:2*k+1-2*a,3:a,5:k-4,7:3})
for nm,c in (('Za',Za),('Zb',Zb)):
    p=move(c,x);one(f'step 4: {nm}, explicit replies',And([v>=0 for v in c]),legal(c,x),*[fails(p,T,i) for i,T in enumerate(DATA['templates'][nm])],qf=True)
p=move(Fa,x);q0=NQ+1
for l in range(4):
    for q5 in parts(x[5],k-4):
        for q1 in parts(x[1],a):
            check('step 4: F(a), explicit replies',k>=7,a>=3,a<=k-2,legal(Fa,x),x[7]==l,q5,q1,*[fails(p,T,i) for i,T in enumerate(DATA['templates']['F'])],qf=True)
done('step 4: F(a), 3<=a<=k-2, explicit replies',q0)
# ---------- step 5
q=pos({2:k,3:k+1,6:k-4,8:3});p=move(q,x);aa=If(x[2]>=3,x[2],3)
Faa=[None]+[simplify(substitute(v,(a,aa))) for v in Fa[1:]]
one('step 5: every option of q except p0 has a move into C9, Za, Zb or F(a)',legal(q,x),x[3]!=k,no_reply(p,lambda z:Or(C9(z),same(z,Za),same(z,Zb),And(aa<=k-2,same(z,Faa)))))
# ---------- step 6
p01=pos({1:2*k,2:1,5:k-4,7:3});q1=pos({1:k,2:k+1,5:k-4,7:3});p02=pos({1:1,4:k-4,6:3})
one('step 6: every move from p0-1 has a reply in T1',legal(p01,x),no_reply(move(p01,x),T1))
one('step 6: q-1 has the option p0-1',ForAll(x[1:],Not(And(legal(q1,x),same(move(q1,x),p01)))))
one('step 6: p0-2 has a move to a finished position',ForAll(x[1:],Not(And(legal(p02,x),Sum(move(p02,x)[1:])<k))))
MAN.close()
print(f'{NQ} checks, {len(OPEN)} open, {time.time()-T0:.0f}s');sys.exit(bool(OPEN) or NQ!=304)
