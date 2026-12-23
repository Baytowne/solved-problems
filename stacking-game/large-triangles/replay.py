# independent replay using geometry only: cells as triangles with explicit vertices, adjacent iff they share two vertices
import sys,json  # python3 replay.py moves/T15_33.json
d=json.load(open(sys.argv[1])); n=int(d['board'][1:])
def V(r,c):  # vertices as (row, index) of the triangular point lattice, row i has i+1 points
    i=c//2
    return {(r,i),(r+1,i),(r+1,i+1)} if c%2==0 else {(r,i),(r,i+1),(r+1,i+1)}
H={(r,c):1 for r in range(n) for c in range(2*r+1)}; assert len(H)==n*n
for a,b in d['moves']:
    a=tuple(a);b=tuple(b); assert H[a]>0 and H[b]>0 and len(V(*a)&V(*b))==2 and H[a]<=H[b]; H[b]+=H[a]; H[a]=0
left=[v for v in H.values() if v]; print('n',n,'stacks',len(left),'tokens',sum(left),'sizes',sorted(left),'conjecture',-(-(n*n+2*n+10)//8))
