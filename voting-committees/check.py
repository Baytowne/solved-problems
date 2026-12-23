from itertools import permutations, product
from fractions import Fraction as F
R=list(permutations((0,1,2)))
def T(w,s,pr):
    t=[0,0,0]
    for x,r in zip(w,pr): t[r[0]]+=x; t[r[1]]+=x*s
    return t
win=lambda t:min(range(3),key=lambda a:(-t[a],a))
A=((1329,948,114,1201,210),F(62,251)); B=((2807,1946,230,2521,408),F(50,199))
print('same table:',all(win(T(*A,p))==win(T(*B,p)) for p in product(R,repeat=5)))
P=[(3,'210 102 012 012 201'),(2,'102 021 102 201 102'),(2,'012 201 102 120 201'),(1,'012 210 012 102 201')]
tot=[0]*5
for m,l in P:
    pr=[tuple(map(int,x)) for x in l.split()]
    print(l,'winner',win(T(*A,pr)),win(T(*B,pr)),'T1-T0 at 1/4 per voter:',[str(T([1],F(1,4),[r])[1]-T([1],F(1,4),[r])[0]) for r in pr])
    for i,r in enumerate(pr): t=T([1],F(1,4),[r]); tot[i]+=m*(t[1]-t[0])
print('weighted sum:',[str(x) for x in tot])
