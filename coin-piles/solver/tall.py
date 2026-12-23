"""Lemma 3 of PROOF.md (one very tall stack).  Usage: python tall.py z3 | cvc5
Proves for all a,x,y>=0 that the rule F is the set of P-positions of L(a;x,y): F holds iff no option satisfies F.
All congruences in F are constant on the cosets of a lattice of index 7200, symmetric in x and y, so on each coset only linear inequalities remain."""
import sys,time,itertools
MODE=sys.argv[1] if len(sys.argv)>1 else 'z3';assert MODE in('z3','cvc5'),__doc__
if MODE=='z3': from z3 import *
else: from cvc5.pythonic import *
def cl(a,x,y): return ((a+x+y)%3,a%3,(3*(y-x)-a)%5,(2*y-a-x)%4,(y-x-a)%2)
def cls(a,x,y): return cl(a,x,y)+cl(a,y,x)
zero=cls(0,0,0)
def first(f): return next(v for v in f if cls(*v)==zero)
b3=first((0,0,y) for y in range(1,61))
b2=first((0,x,y) for x in range(1,61) for y in range(60))
b1=first((a,x,y) for a in range(1,61) for x in range(60) for y in range(60))
IDX=b1[0]*b2[1]*b3[2]
reps={}
for v in itertools.product(range(b1[0]),range(b2[1]),range(b3[2])): reps.setdefault(cls(*v),v)
assert len(reps)==IDX
def G(a,x,y,n): # n = numeric representative of the same coset (python ints)
    A,X,Y=n; d=3*(Y-X)-A; r=-d; D=3*(y-x)-a; same=(X-A)%2==0
    r3=If(D>=-1,BoolVal(same and d%6 in(0,5)),BoolVal((r%10<=1 and same) or (r%10 in(5,6) and not same)))
    r2=BoolVal((2*Y-A-X)%4==0); r1=BoolVal((A+X+Y)%3==0)
    return If(And(3*x>=a,4*x+y>=2*a),r3,If(2*y>=a+x,r2,r1))
def F(a,x,y,n): return If(x<=y,G(a,x,y,n),G(a,y,x,(n[0],n[2],n[1])))
mv=[(1,0,0),(2,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]
if __name__=='__main__':
    print('basis',b1,b2,b3,'index',IDX)
    p,q,r=Ints('p q r');t=time.time();bad=0
    for c,n in reps.items():
        a,x,y=[n[i]+p*b1[i]+q*b2[i]+r*b3[i] for i in range(3)]
        opt=[And(a>=i,x>=j,y>=k,F(a-i,x-j,y-k,(n[0]-i,n[1]-j,n[2]-k))) for i,j,k in mv]
        f=F(a,x,y,n);s=Solver()
        s.add(a>=0,x>=0,y>=x,f==Or(opt));res=s.check()   # kernel: F iff no option in F
        if res!=unsat:
            bad+=1;print('OPEN',c,n,res,flush=True)
    print(f'{len(reps)} checks with {MODE}, {bad} open, {time.time()-t:.0f}s');sys.exit(bool(bad) or len(reps)!=7200)
