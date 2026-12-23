"""Section 6 of PROOF.md: (n,k)=(6,2) and (5,2).  Usage: python small_cases.py z3 | cvc5
The stacks are sorted, a<=b<=c<=d<=e<=f (a=0 for five stacks).  Every parity and mod-4 condition is constant on a residue class, so each check is linear."""
import sys,time,itertools
MODE=sys.argv[1] if len(sys.argv)>1 else 'z3';assert MODE in('z3','cvc5'),__doc__
if MODE=='z3': from z3 import *
else: from cvc5.pythonic import *
def rule(x,r):  # x: linear terms (sorted 6 stacks), r: python residues mod 4 of the same position
    a,b,c,d,e,f=x;ra,rb,rc,rd,re,rf=r
    E=(rb-ra)%2==0 and (rd-rc)%2==0 and (re-rd-ra)%2==0;Fl=(rd-rc)%2==0;S=sum(r);K=S%4==1
    if S%2==0: return BoolVal(E)
    s=a-b+c-d-e+f;u=s-2*(a+d-e)+1        # T=min(s,u)
    pos=And(s>0,u>0);neg=Or(s<0,u<0);zero=And(Not(pos),Not(neg))
    return Or(And(pos,BoolVal(E)),And(zero,BoolVal(Fl and K)),And(neg,BoolVal(K)))
def B(x,r): # exceptional set for (5,2); x has a=0
    _,b,c,d,e,f=x;_,rb,rc,rd,re,rf=r
    return And(b>=1,-b+c-d-e+f<0,BoolVal(sum(r)%4==1 and rb%2==1 and (rc-rd)%2==0 and (rd-re)%2==0))
def dec(x,r,I): return [x[i]-(i in I) for i in range(6)],[(r[i]-(i in I))%4 for i in range(6)]
def moves(x,r,idx,g): # one move per multiset: take from the lowest stacks of each run of equal stacks
    for I in itertools.combinations(idx,2):
        ok=And([x[i]>=1 for i in I]+[Implies(x[i]==x[i-1],BoolVal(i-1 in I)) for i in I if i-1>=idx[0]])
        yield ok,dec(x,r,I)
t0=time.time();cnt=bad=0
for n in (6,5):
    idx=range(6-n,6)
    # residues mod 4 matter only through parities and the sum mod 4: normalise to r_i in {0,1}, and f in {0,1,2,3}
    for r in itertools.product(*([(0,1)]*(n-1)+[(0,1,2,3)])):
        r=[0]*(6-n)+list(r);m=Ints('m0 m1 m2 m3 m4 m5');v=Int('v')
        # x_i=2*m_i+r_i, with sum of the m_i (stacks below the last) + ... even is encoded by v so that the class of S mod 4 is fixed
        x=[2*m[i]+r[i]%2 for i in range(6)];S0=sum(q%2 for q in r)
        if r[5]>=2: con=[Sum(m)==2*v+1];rr=[q%2 for q in r];rr[5]+=2
        else: con=[Sum(m)==2*v];rr=[q%2 for q in r]
        con+=[m[i]==0 for i in range(6-n)]+[x[0]>=0]+[x[i]>=x[i-1] for i in range(1,6)]
        def q(*A):
            global cnt,bad
            s=Solver();s.add(*con,*A);res=s.check();cnt+=1
            if res!=unsat: bad+=1;print('OPEN',r,res,flush=True)
        pre=[And([x[i]>=1 for i in idx])]
        full=dec(x,rr,set(idx))
        if n==6:
            L=[And(ok,rule(*z)) for ok,z in moves(x,rr,idx,1)]
            q(rule(x,rr)!=Not(Or(L)))                         # P2 rule is exact
            q(*pre,rule(x,rr),rule(*full))                    # p and p-1 are never both P
        else:
            W=lambda z:And(rule(*z),Not(B(*z)))
            L=[And(ok,rule(*z)) for ok,z in moves(x,rr,idx,1)];q(rule(x,rr)!=Not(Or(L)))
            q(B(x,rr),Not(rule(x,rr)))
            LW=[And(ok,W(z)) for ok,z in moves(x,rr,idx,1)]+[And(*pre,W(full))];q(W((x,rr))!=Not(Or(LW)))   # W is exactly P({2,5})
print(f'{cnt} checks with {MODE}, {bad} open, {time.time()-t0:.0f}s');sys.exit(bool(bad) or cnt!=448)
