# When is P(SN(n,{k,n})) contained in P(SN(n,{k}))?

A proposed answer to Open Problem 5 of Dufour and Heubach [1]. Version of December 23, 2026. Not peer reviewed.

In slow A-Nim SN(n,A) there are n stacks. A move picks a stacks for some a in A, all nonempty, and removes one token from each. The player who cannot move
loses. A P-position is one that is lost for the player to move; all others are N-positions.

**Theorem.** Let 1<k<n. Then P(SN(n,{k,n})) is a subset of P(SN(n,{k})) if and only if k=n-1, or (n,k)=(5,2), or (n,k)=(6,2).

| Range | Inclusion | Where | Kind of proof |
|---|---|---|---|
| n=k+1 | holds | Dufour and Heubach [1], Theorems 6 and 8 | published, not reproved here |
| (5,2), (6,2) | holds | section 6 | solver |
| k+2<=n<=2k | fails | section 3 | hand |
| n=2k+r with 1<=r<=k-1; k>=7 if 2r is k or k+1 | fails | section 7.4 | solver |
| n=3k, k>=7 | fails | section 5 | solver and hand |
| n=3k+s with 1<=s<=k-1; k>=7 if k-2<=2s<=k | fails | section 7.4 | solver |
| n=4k, k>=7 | fails | section 7.4 | solver |
| n=2kJ+r with J>=2, 1<=r<=k-1 | fails | section 7.2 | hand |
| n=2kJ+k+s with J>=2, 0<=s<=k-1, except (15,3) and k=2, s=0 | fails | section 7.4 | solver |
| n=2kJ, J>=3 | fails | section 7.4 | solver |
| k=2, n=2 mod 4, n>=10, except 14 and 18 | fails | section 4 | solver lemma and hand |
| 23 single pairs | fails | section 7.5 | direct play |

"Solver" means that a statement about linear inequalities in integers, valid for all k at once, was proved by Z3 and separately by cvc5. Both solvers read the
same translation of the game, so an error in that translation would not be caught by the second one. Section 8 lists what guards against that.

**Notation.** d=n-k. A position is h=(h_1..h_n), zeros allowed. P_k, N_k are the P- and N-positions of SN(n,{k}). A k-move is given by its
*skip set* E, |E|=d, which must contain every empty stack; the other k stacks lose one token. q-1 means one token off every stack.
"Inclusion" is P(SN(n,{k,n})) subset of P_k. x^+ = max(x,0). a^b means b stacks of height a. An option of a position is what one move turns it into.

## 1. Criterion
Let q have n nonempty stacks, q in N_k and q-1 in N_k. Suppose every k-option p of q satisfies one of
(a) p in N_k;
(b) p has no empty stack and at least one stack of height 1, and p-1 in P_k;
(c) all stacks of p are >=2, p-1 in P_k, p-2 in N_k.
Then inclusion fails.
*Proof.* Once a stack is empty the n-move is gone for good, so the two games agree from there. Assume inclusion; then every member of N_k is an
N-position of the big game G=SN(n,{k,n}). So q-1 and the options (a) are N in G. (b): the n-move from p to p-1 is legal, p-1 has an empty stack, so it is P in G,
and p is N in G. (c): every k-option of p-1 is in N_k, and so is p-2; so all options of p-1 are N in G, p-1 is P in G and p is N in G. Hence all options of q
are N in G, q is P in G, and q is in N_k: contradiction. QED

## 2. Short games are solved exactly
Def_s(h) = sum (s-h_i)^+,  a_i(h) = sum ceil((2i-h_j)^+/2),  b_i(h) = sum floor((2i-h_j)^+/2).
Termwise: a_i+b_i = Def_{2i};  a_i+b_{i+1} = Def_{2i+1};  a_i-b_i = o_i := #{odd h_j < 2i};  b_i-a_{i-1} = e_i := #{even h_j < 2i}.   (1)
Def_s and a_i are convex, and 0 at 0. Let t(h) = max{s : Def_s(h) <= ds}; it is finite since Def_s has slope n > d for large s. By convexity Def_s<=ds exactly for s<=t.
t(h)=0 iff more than d stacks are empty iff h is terminal.

**Good**: h is good if t(h)=2j and a_j<=dj, or t(h)=2j-1 and b_j>dj. Terminal positions are good (j=0).

Let y be the k-option of h with skip set E. Comparing hit and skipped stacks one at a time:
 (2) Def_{s-1}(y) = Def_s(h) - #{E: h<s};  hence t(y) <= t(h)-1.
 (3) b_i(y) = a_i(h) - #{E: h odd, h<2i}.
 (4) a_{i-1}(y) = b_i(h) - #{E: h even, h<2i}.

**Lemma 1.** No option of a good position is good.
*Proof.* Let h be good. First, a_i(h) <= di for all i<=J, where J=j if t(h)=2j and J=j-1 if t(h)=2j-1. By convexity i=J suffices. For t=2j it is the definition.
For t=2j-1: a_{j-1}+b_j = Def_{2j-1} <= d(2j-1) and b_j>dj give a_{j-1}<d(j-1).
Let y be an option, t(y)<=t(h)-1.
 - t(y)=2i-1. Then i<=J, and b_i(y)<=a_i(h)<=di by (3). Not good.
 - t(y)=2i with i+1<=J. By (1), a_i(y)+b_{i+1}(y)=Def_{2i+1}(y)>d(2i+1), and b_{i+1}(y)<=a_{i+1}(h)<=d(i+1). So a_i(y)>di. Not good.
 - t(y)=2i with i=J. Then t(h)=2j-1 and i=j-1. By (4), a_{j-1}(y)>=b_j(h)-d>d(j-1). Not good. QED

**Lemma 2.** Let h be not good, and let l be the least i with a_i(h)>di. Then l exists and l<=ceil(t(h)/2). If t(h)=2l-1, or if b_l(h) >= dl-k+1, then h has a good option.
*Proof.* Put A_i=a_i-di, B_i=b_i-di, t=t(h)>=1, j=ceil(t/2). If t=2j, A_j>=1 by definition. If t=2j-1, B_j<=0 and A_j+B_j=Def_{2j}-2dj>0, so A_j>=1. So 1<=l<=j. By (1)
 B_i = A_{i-1}+e_i-d,  A_i = B_i+o_i.  Also A_{l-1}<=0. There are at most d empty stacks, as t>=1.
*Case I: t=2l-1.* Here B_l<=0. The number d+B_l = e_l+A_{l-1} is at most e_l and at most d. Choose E containing all empty stacks and at least d+B_l stacks of even height <2l.
 By (4) a_{l-1}(y) <= d(l-1). So Def_{2l-2}(y) <= 2a_{l-1}(y) <= d(2l-2), t(y)=2l-2, and y is good.
*Case II: t>=2l.* Then A_l+B_l<=0, so B_l<=-1 and A_l=B_l+o_l<o_l. Let T = n-e_l-o_l, the number of stacks of height >=2l.
 IIa: A_{l-1}=0. Then e_l=d+B_l<d. Let E consist of all e_l even stacks below 2l, A_l-1 odd stacks below 2l, and 1-A_l-B_l stacks of height >=2l: total d.
  The last number is <=T because T-1+A_l+B_l = k-1+B_l >= 0. By (4) a_{l-1}(y)=b_l-e_l=d(l-1), and by (2) Def_{2l-1}(y)=2dl+A_l+B_l-(d-1+A_l+B_l)=d(2l-1)+1. So t(y)=2l-2 and y is good.
 IIb: A_{l-1}<=-1, so B_l<=e_l-d-1. Choose E with all empty stacks, any number of even stacks <2l, at most A_l-1 odd stacks <2l and at most -(A_l+B_l) stacks >=2l.
  This is possible since e_l+(A_l-1)-(A_l+B_l) = e_l-1-B_l >= d and e_l+(A_l-1)+T = n+B_l-1 >= d.
  By (3) b_l(y)>=dl+1, and by (2) Def_{2l-1}(y) <= 2dl+A_l+B_l-d-(A_l+B_l) = d(2l-1). Since Def_{2l}(y)>=2b_l(y)>2dl, t(y)=2l-1 and y is good. QED

**Theorem A.** If d*floor(t(h)/2) < k, then h is in P_k iff h is good. If d*floor((t(h)-1)/2) < k and h is good, then h is in P_k.
*Proof.* Induct on tokens. In Case II, l<=floor(t/2), so dl-k+1<=0 and Lemma 2 always applies in the first statement; options have smaller t. Second statement: options y have t(y)<=t(h)-1, are not good, hence in N_k. QED

## 3. Inclusion fails for every k+2 <= n <= 2k
Let 2<=d<=k, m=ceil(k/d), R=md-k. So 0<=R<d, d(m-1)<k and n=(m+1)d-R. The witness is
 q = (2m-3)^R (2m)^(n-2R) (2m+2)^R if R>=1 (then m>=2);   q = (2m-1)^1 (2m)^(n-2) (2m+2)^1 if R=0.
By Theorem A: t(h)<=2m-1 => (P_k iff good);  t(h)<=2m and good => P_k.   (5)
Consequently (Lemma 2): if h is not good, t(h)<=2m+1, and (l=m+1, or l<m, or b_m(h)>=R+1), then h is in N_k.   (6)
 [l=m+1 forces t(h)=2m+1=2l-1; for l<m, dl<k; for l=m, dm-k+1=R+1. The good option y has t(y)<=2m, so it is in P_k.]
*q is good with t(q)=2m+2:* a_{m+1}(q) = 3R+(n-2R) = n+R = d(m+1) if R>=1, and 2+(n-2) = n = d(m+1) if R=0. Def_{2m+3}(q) = 3n+R > 2n+2R+d since k>R (R>=1), and 3n-1 > 2n+d since k>=2 (R=0).
So by Lemma 1 every option p of q is not good and has t(p)<=2m+1.

### 3a. R>=1
Let p be an option of q. Let r = number of hit stacks of height 2m-3; alpha, beta = number of skipped stacks of height 2m, 2m+2.
b_m(p)=R+r. If r>=1, p is in N_k by (6). Let r=0, so alpha+beta=d-R>=1 and
 p = (2m-3)^R (2m-1)^(n-2R-alpha) (2m)^alpha (2m+1)^(R-beta) (2m+2)^beta,  a_m(p)=n-alpha=dm+beta.
*beta=0:* a_m(p)=dm, so l=m+1 and p is in N_k by (6).
*beta>=1:* we show p-1 in P_k, and p-2 in N_k when m>=3. (When m=2, p has a stack of height 1.)
 p-1 = (2m-4)^R (2m-2)^(n-2R-alpha) (2m-1)^alpha (2m)^(R-beta) (2m+1)^beta. Def_{2m-1}(p-1)=n+R-alpha=d(m+1)-alpha<=d(2m-1) as m>=2, and b_m(p-1)=n-alpha=dm+beta>dm. So t=2m-1, good, in P_k by (5).
 p-2 (m>=3): Def_{2m-2}=d(m+1)-alpha<=d(2m-2); Def_{2m-1}=2n-alpha=2dm+2d-2R-alpha>d(2m-1) since 2R+alpha<=2d; a_{m-1}=n-alpha>d(m-1). So t=2m-2, not good, in N_k by (5).
So every option satisfies (a), (b) or (c).
*q in N_k.* Take an option p with r=0, beta=1, alpha=d-R-1 (possible: n-2R-alpha=k-R+1>0). We show p in P_k. Let z be an option of p, x = number of skipped stacks that are odd and <2m. t(z)<=2m.
 Def_{2m-1}(z)<=Def_{2m}(p)=n+R-alpha=d(m+1)-alpha<=d(2m-1), so t(z)>=2m-1. By (3) b_m(z)=dm+beta-x.
 At most alpha+R=d-beta stacks of p are not odd-and-<2m, so x>=beta and b_m(z)<=dm: if t(z)=2m-1, z is not good and lies in N_k.
 If t(z)=2m: b_{m+1}(p)=n, and only the alpha stacks 2m are even and <2m+2, so a_m(z)>=n-alpha=dm+beta by (4): not good. Also b_m(z)>=dm+beta-d>=R+1 since d(m-1)>=d>R. By (6) z is in N_k.
*q-1 in N_k:* p-1 is a k-option of q-1 and lies in P_k. The criterion applies. QED

### 3b. R=0 (k=md, n=(m+1)d, m>=1, d>=2)
Let r=1 if the stack 2m-1 is hit, else 0. b_m(p)=r; if r=1, p is in N_k by (6). Let r=0; alpha as before, beta in {0,1}, alpha+beta=d-1, a_m(p)=n-1-alpha=dm+beta.
*beta=0:* l=m+1, p in N_k by (6).
*beta=1:* p = (2m-1)^(md+1) (2m)^(d-2) (2m+2).
 p-1 = (2m-2)^(md+1) (2m-1)^(d-2) (2m+1). For m=1 it has d+1 empty stacks, is terminal, and p has a stack of height 1. For m>=2, Def_{2m-1}=md+1<=d(2m-1) and b_m=md+1>md: t=2m-1, good, in P_k.
 p-2 (m>=2): Def_{2m-1}=2(md+1)+d-2=2md+d>d(2m-1), so t<=2m-2. For m>=3 Def_{2m-2}=md+1<=d(2m-2), t=2m-2 and a_{m-1}=md+1>d(m-1): not good. For m=2, Def_2=2d+1>2d and Def_1=0: t=1, b_1=0: not good. In N_k by (5).
*q in N_k:* this p (beta=1) is in P_k. Let z be an option of p, x as before. t(p)<=2m+1 so t(z)<=2m. Def_{2m-1}(z)<=Def_{2m}(p)=md+1, which is <=d(2m-1) if m>=2; if m=1, z has at most k=d empty stacks. So t(z)>=2m-1.
 b_m(z)=md+1-x with x>=1, as only d-1 stacks of p are not odd-and-<2m. So for t(z)=2m-1, z is not good, in N_k. For t(z)=2m: a_m(z)>=(md+1+d-2)-(d-2)=md+1, not good, and b_m(z)>=md+1-d>=1. By (6), z in N_k.
*q-1 in N_k:* p-1 is an option of q-1 in P_k. QED

(d=1 is excluded: there alpha=d-2<0, consistent with inclusion holding for n=k+1.)

## 4. k=2, n = 2 mod 4, n >= 10: inclusion fails
### 4a. One very tall stack
L(a;x,y): stacks: a ones, one stack x, one stack y (zeros allowed). A move removes 1 or 2 tokens, from different stacks. It is the game SN(a+3,{2}) on
1^a, x, y, z when z >= a+x+y. Indeed every 2-move takes 1 or 2 of its tokens outside the stack z, so a+x+y drops by at least 1 while z drops by at most 1,
and z >= a+x+y persists. The stack z can reach 0 only together with the last token outside it, and it is positive as long as any token is left outside. So a
move of L that removes two tokens is the 2-move without z, a move of L that removes one token is the 2-move with z, and this is a bijection. Hence
(1^a,x,y,z) is in P_2 iff (a;x,y) is a P-position of L.

**Lemma 3 (solver).** Let x<=y and D=3(y-x)-a. (a;x,y) is a P-position of L iff
 - (3x>=a and 4x+y>=2a) and: x=a mod 2 and D mod 6 in {0,5} when D>=-1; when D<-1, with r=-D: r mod 5 in {0,1} and floor(r/5)=x-a mod 2;
 - otherwise, if 2y>=a+x: a+x even and y=(a+x)/2 mod 2;
 - otherwise: a+x+y=0 mod 3.
*Proof.* The rule F must satisfy: F holds iff none of the at most 7 options satisfies F. All congruences in F are constant on the cosets of a lattice of index 7200
(basis (30,2,22),(0,4,44),(0,0,60), symmetric under x<->y). On each coset the claim is a statement about linear inequalities in three integers. All 7200 are proved by
Z3 and again by cvc5 (`solver/tall.py`; both runs use the same translation). Direct solving confirms the rule for a<=260, y<=300 (11.8 million positions; not part of the proof and not included here). QED(solver)

### 4b. The witness
Write n=12J+10+4I with I in {0,1,2} and J>=0, J>=1 if I>0. This is every n=2 mod 4, n>=10, except 14 and 18. Put
 a=12J+7+4I, x=4J+4+2I, y=8J+5, z any number >= a+x+y;  q = 1^a, x, y, z.
P-positions used (all three from the first case of Lemma 3, D-values in brackets):
 p0=(a;x-1,y)    [3(x-1)-a=2+2I, 4(x-1)+y-2a=3, D=-1-10I, x-1-a even]
 r1=(a-2;x,y-1)  [3x-(a-2)=7+2I, 4x+y-1-2(a-2)=10, D=-5-10I, x-a odd]
 r2=(a-1;x-2,y-1)[3(x-2)-(a-1)=2I, 4(x-2)+y-1-2(a-1)=0, D=-10I, x-2-(a-1) even]
The seven 2-options of q: (a;x-1,y) is p0. Of the others, (a-1;x,y), (a-2;x,y), (a;x,y-1), (a-1;x,y-1) have the option r1 or are one move from it:
 (a-1;x,y)->r1 by a one and y; (a-2;x,y)->r1 by y and z; (a;x,y-1)->r1 by two ones; (a-1;x,y-1)->r1 by a one and z;
 (a-1;x-1,y)->r2 by x and y;  (a;x-1,y-1)->r2 by a one and x.  So these six are in N_2.
p0 contains ones, and p0-1 = {x-2, y-1, z-2} has x-2 and y-1 even. In L(0;even,even) the second player repeats every move, so p0-1 is in P_2: case (b) of the criterion.
q is in N_2 (option p0). q-1={x-1,y-1,z-1} has the option p0-1, so it is in N_2. The criterion applies. QED
The two exceptions n=14 and n=18 are single pairs (section 7.5).

## 5. n=3k, k>=7: inclusion fails
Witness: **q = 2^k 3^(k+1) 6^(k-4) 8^3**, with S = 11k+3 tokens. Here d=2k. Notation t, a_i, b_i, good as in section 2.
Every move removes k tokens, so all positions below have S=mk+3 and heights <=8; m is the *level*. c_h = number of stacks of height h, including the empty
stacks c_0 = 3k-c_1-..-c_8. L_m is the set of all P-positions at level m. Each solver step below asks for a counterexample with k and the c_h as unknown
integers and finds that there is none.

**Classes.**
 T1: at least 2k nonempty stacks and sum min(h,2) < 3k. *T1 is in P_k.* Let N stacks be nonempty and N2 of them >=2, so N>=2k, N+N2<=3k-1 and N2<=k-1.
  Answer any move on k other nonempty stacks, taking stacks of height 1 first; there are at least N-k>=k to choose from. If the two moves together hit every
  stack of height 1, at most N2<=k-1 stacks are left. Otherwise the answer hit k ones and the first move hit at least k-N2 ones, so at most
  N-k-(k-N2)<=k-1 stacks are left. Either way the opponent cannot move.
 *Trapped at l* (1<=l<=t/2): with w=a_l-2kl+k and o_l the number of odd stacks below 2l: 1<=w<=o_l, and at least k-w+1 stacks have height in {2,4,..,2l}.
 psi_m: level m, good, and not trapped at any l; at m=6 leave out the positions with t=6, no empty stack, a stack of height 1 and at most 3 odd stacks.
 phi_m = T1 (at level m) together with psi_m.
 (Lemma 1 already forbids a move from good to good. Being trapped is the only way the good reply of Lemma 2 can be lost. This remark is not used.)

**Step 1 (solver, checks 1-84).** For m=1..6, every move from psi_m has a reply in phi_(m-2). The same holds from psi_7 when c_0>=1. Level 0 has 3<k tokens and
 is finished, and at level 1 no move exists from psi_1. By induction phi_m is in P_k for m<=6, and so is psi_7 with c_0>=1.
**Step 2 (solver, checks 85-87).** Three sets P4, P5, P6 of positions at levels 4, 5, 6 are given by explicit linear conditions (`solver/n3k_data.json`; P4 is phi_4 and
 45 further positions). Nothing is claimed about how they were found, and they need not be the exact P-sets. The checks are:
 85: a level-4 position outside P4 has a move into phi_3. Since phi_3 is in L_3, this gives L_4 subset of P4.
 86: no position of P5 has a move into P4. So P5 is a subset of L_5.
 87: a level-6 position outside P6 has a move into P5. So L_6 is a subset of P6.
 Hence a level-7 position none of whose moves enters P6 has no move into L_6, and is in L_7. Call the set of these positions Q7.
**Step 3 (solver, checks 88-217).** p0 = 2^(2k) 3 6^(k-4) 8^3 is in P_k. Every move from it has a reply in one of
 R8 = {psi_8, exactly k-1 stacks >=4, c_0>=1, c_3<=1},  1^3 2^k 6^(k-4) 8^3,  1 2^(2k) 4^(k-4) 6^3.
 From the first two, every move has a reply in phi_6; from the third in phi_6 or in 1^2 2^k 3 4^(k-5) 6^3, all of whose moves have replies in phi_4.
**Step 4 (solver, checks 218-300).** These level-9 positions are in P_k, because every move has a reply in T1, in psi_7 with c_0>=1, or in Q7:
 C9 = {psi_9, exactly k-1 stacks >=4, c_7+c_8=3, and c_4=0 or (c_4=1, c_0>=1)};
 Za = 1^k 2^(k-1) 3^2 6^(k-4) 7 8^2;  Zb = 1^k 2^(k-1) 3^2 5 6^(k-5) 8^3;  F(a) = 1^a 2^(2k+1-2a) 3^a 5^(k-4) 7^3 for 3<=a<=k-2.
 C9 needs only the first two. For Za, Zb and F(a) the replies are taken from explicit lists of 17, 23 and 25 formulas and lead into Q7. The check says that no first move
 defeats the whole list, where a reply is defeated if it is illegal or its result has a move into P6. F(a) is split into 36 cases by the hits on heights 7, 5 and 1.
**Step 5 (solver, check 301).** Every k-option of q other than p0 (hit k stacks of height 3) has a move into C9, Za, Zb or F(max(3,x)), x = number of 2s hit. So it is in N_k.
**Step 6 (hand, and checks 302-304).** p0 has all stacks >=2.
 p0-1 = 1^(2k) 2 5^(k-4) 7^3 is in P_k: only k-1 stacks are tall, so every move hits x>=1 of the 2k+1 low stacks; answer with k+1-x low stacks, including the 2 if it
 is still there, and x-1 tall ones. This leaves 1^(k+1) and k-1 stacks >=3, that is 2k stacks with sum min(h,2)=3k-1, which is in T1.
 p0-2 = 1 4^(k-4) 6^3 has k nonempty stacks; its only move leaves k-1. So it is in N_k. Hence p0 satisfies (c).
 q has the option p0, and q-1 = 1^k 2^(k+1) 5^(k-4) 7^3 has the option p0-1 (hit k of the 2s). So both are in N_k. The criterion applies. QED(solver)

`solver/n3k.py` builds and proves all 304 checks with Z3 and writes them out. `solver/n3k_cvc5.py` proves the same 304 files with cvc5. 265 of the checks have a
quantifier: they assume that no reply works. For 261 of these the assumption is first replaced by finitely many instances of itself, the explicit replies in
`solver/n3k_replies.json`. The remaining question has no quantifiers and is already contradictory, which is enough. This needs 1,724 replies in all; 207 of the 261 need
none, since they are empty cases of the subdivision. Nine checks (13, 15, 30, 49, 76, 77, 83, 84, 87) that cvc5 did not finish unaided are settled by 625 of the replies. For k<=6 see section 7.5; k=2 is the pair (6,2).

## 6. (5,2) and (6,2): inclusion holds
Write six stacks a<=b<=c<=d<=e<=f (five stacks: a=0), S their sum, E: b-a, d-c and e-d-a even; s=a-b+c-d-e+f, T=min(s, s-2(a+d-e)+1).
The P-positions of SN(6,{2}) and SN(5,{2}) are known [2]; the form used here is proved again. S even: E. S odd: E if T>0; d-c even and S=1 mod 4 if T=0; S=1 mod 4 if T<0.
 - (6,2): p and p-1 are never both in P_2. So adding the 6-move changes no P-position, and the two P-sets are equal.
 - (5,2): P(SN(5,{2,5})) = P_2 minus {b odd, c=d=e mod 2, S=1 mod 4, s<0}. A subset of P_2 by construction.
*Proof (solver).* A set W is the P-set of a game with finite play iff every position is in W exactly when none of its options is in W. For each parity pattern of
the stacks and each value of S mod 4 this is a statement about linear inequalities. `solver/small_cases.py` has 256 checks for six stacks and 192 for
five, all proved by Z3 and by cvc5. This is one translation read by two solvers, not two translations. Separately, `check_witnesses.py` plays
both games directly on small boxes and finds no violation. QED(solver)

## 7. The remaining pairs with n>2k
### 7.1 Rule R
Let all stacks have height at most 2, S tokens, o stacks of height 1, and s = S mod 2k. The position is in P_k exactly when
 s<k and (o<=s or o>=2k-s),   or   s>=k and o<2k-s.
*Proof.* Let u2 be the number of 2s. A move uses i ones and k-i twos, 0<=i<=o, 0<=k-i<=u2, and gives S'=S-k, o'=o+k-2i. Note o=S mod 2, and |o-k|<=o'<=o+k.
If fewer than k stacks are nonempty, then S<2k; if S<k then o<=S, and if S>=k then o+S=2(o+u2)<2k. So the rule says P, correctly. Otherwise a move exists. Induct on S.
*s<k.* Here s'=s+k, so the result is in P_k iff o'<k-s. If o<=s, then o'>=k-o>=k-s; if o>=2k-s, then o'>=o-k>=k-s. No move reaches P_k.
 If s<o<2k-s, take i=min(o,k): o'=|k-o|<k-s. This is legal when o+u2>=k.
*s>=k.* Put v=s-k. The result is in P_k iff o'<=v or o'>=2k-v. If o<k-v, then o'>=k-o>v and o'<=o+k<2k-v. No move reaches P_k. Let o>=k-v.
 If o<=k take i=o: o'=k-o<=v. If o>k and (o-k<=v or o-k>=2k-v) take i=k. Otherwise v<o-k<2k-v; take i=(o-k+v)/2, an integer by parity with 0<=i<=k, i<=o. Then o'=2k-v.
 It needs k-i<=u2, that is S>=3k-v; since S>=o>k+v and S=k+v mod 2k, even S>=3k+v holds. QED
(If o+u2<k the rule says P, so the N cases always have o+u2>=k.)

### 7.2 n>=4k+1 with r = n mod 2k in {1,..,k-1}
Witness q = 2^(n-k+1) 3^(k-1). There are only k-1 stacks of height 3, so every option hits i>=1 of the 2s and is p = 1^i 2^(n-2i+1) 3^(i-1).
 p-1 (empty stacks dropped) has S=n-1, s=r-1<k and o=n-2i+1>=n-2k+1>=2k+2, so it is in P_k by Rule R: case (b).
 For i=1, p = 1 2^(n-1) has S=2n-1, s=2r-1, o=1. If s<k then o<=s. If s>=k then 1<2k-s as r<=k-1. So p is in P_k and q is in N_k.
 q-1 = 1^(n-k+1) 2^(k-1) has S=n+k-1, s=k+r-1>=k and o=n-k+1>=2k-s, so it is in N_k. The criterion applies. QED

### 7.3 Method for the other ranges, and why they cover everything
Empty stacks are dropped, which is harmless in SN(n,{k}). For each witness q, section 7.4 lists classes of positions, each given by linear conditions. A solver proves for each class, for
all k and all parameters at once: every move out of a member has a reply that is finished (fewer than k stacks), or in P_k by Rule R, or in one of the classes named
under "Replies also in", with its side conditions. In the group n=5k+s, positions with all stacks even also count, since there the second player repeats every move.
A move and its reply remove 2k tokens, so by induction on the number of tokens every class is in P_k. With these classes the solver then proves that q has n stacks, that q and q-1 have an
option in P_k, and that every option of q satisfies (a) or (b) of the criterion, except for one option where (c) is proved instead.
Rule R and the rule for all-even positions are proved by hand, and the program also checks its own versions of them.

*Notation.* c1, c2, .. are the numbers of stacks of height 1, 2, ..; heights are at most 5 unless stated otherwise. S = tokens, N = stacks, o = odd stacks, M2 and M3 = stacks of height at least 2 and at least 3.
E1, E2, E3 = sum of (h-1)^+, (h-2)^+, (h-3)^+ over the stacks. X always stands for a multiple of 2k. A comma means "and". `|` separates alternatives.
A class without c-conditions allows any stacks up to the height bound.

*Coverage.* Let k+2<=n and n>2k; write n=2kJ+u, 0<=u<2k.
 J=1, u=r in 1..k-1: 2r<=k-1 and 2r>=k+2 have their own witnesses; 2r=k or k+1 is n=ceil(5k/2), k>=7. Left: (5,2), (8,3), (10,4), (13,5), (15,6).
 J=1, u=k: section 5 for k>=7. Left: (6,2), (9,3), (12,4), (15,5), (18,6).
 J=1, u=k+s, s in 1..k-1: 2s>=k+1; 2s=k or k-1 for k>=7; 2s=k-2 for k>=7, k=2 mod 4, and for k>=8, k=0 mod 4; 2s<=k-3.
  Left: (7,2), (10,3), (13,4), (14,4), (17,5), (20,6), (21,6).
 J=2, u=0: k>=7. Left: (8,2), (12,3), (16,4), (20,5), (24,6).
 J>=2, 1<=u<=k-1: section 7.2.  J>=3, u=0: covered.
 J>=2, u=k+s: s<=k-3 is covered for J>=3, and for J=2 if k>=4; left: (15,3). If s>=k-2 and k>=3, then 3s>=k, covered. If k=2: s=1 is covered; s=0 is n=2 mod 4, n>=10, section 4.
So what is left is (5,2), (6,2) and the 21 pairs in the first list of section 7.5. `check_witnesses.py` confirms this count for k<=60.

### 7.4 Classes and witnesses
The list is printed by `solver/families.py`, which evaluates exactly these strings; it refuses to pass if this section and the program differ.

**n = 2k+r.**

- `B1(r)` for `r>=1, 2r<=k-1`: `1^(k+2r-1) 2^(k-1-2r) 3^(r+1)`.
- **Witness for `n = 2k+r`**, `r>=1, 2r<=k-1`: `2^(k+2r) 3^(k-r)`. Uses `B1(r)`.
- `A0(r)` for `2r>=k+2, r<=k-1`: `1^(k+2) 2^(2r-2) 3^(k-r)`.
- `A1`: `S=3k-2, N>=2k`.
- `A2(r)` for `2r>=k+2, r<=k-1`: `1 2^(k+2r) 3^(k-1-r)`.
- **Witness for `n = 2k+r`**, `2r>=k+2, r<=k-1`: `2^(k+r+1) 3^r 4^(k-1-r)`. Uses `A0(r), A1, A2(r)`.

**n = 2kJ+r, J>=2.**

- **Witness for `n = X+r`**, `X>=4k, r>=1, r<=k-1`: `2^(X+r-k+1) 3^(k-1)`. Uses Rule R only.

**n = 2kJ, J>=3.**

- `Y(X)` for `X>=4k`: `S=X+1, c5=0, c3+c4<=1, M2<=k-1, Or(X>=6k, And(c4=0, c2+c3<=1))`. Replies also in `Y(X-2k)`.
- `L(X)` for `X>=4k`: `S=X+1, c1=2k-2, c3=1, c4=0, c5=0`.
- `Th(X)` for `X>=6k`: `S=X+1, c1=1, c3=0, c4=1, c5=0`. Replies also in `L(X-2k)`.
- **Witness for `n = X`**, `X>=6k`: `2^(X-k+1) 3^(k-2) 5`. Uses `Y(X), Th(2X)`.

**n = 2kJ+k+s, J>=3, s<=k-3.**

- `Q1` for `k>=3`: `1^(k+1) 2 3^(k-2)`.
- `Q2(X)` for `k>=3, X>=0`: `S=X+2k-3, c1=1, c3=0, c5=0, c4<=k-2`. Replies also in `Q2(X-2k)`.
- `Q3` for `k>=3`: `1^(2k-2) 2^2 3 4^(k-2)`. Replies also in `Q1, Q2(2k)`.
- `Q4(X)` for `k>=3, X>=6k`: `S=X+2k-3, c1=1, c3=0, c5=0, c4=k-1`. Replies also in `Q4(X-2k), Q2(X-2k), Q3`.
- `D2(X,s)` for `s>=0, s<=k-3, X>=4k`: `S=X+k-3-s, M2<=k-1, c3=0, c4=0, c5=0`.
- `D3(X,s)` for `s>=0, s<=k-3, X>=6k`: `S=X+k-3-s, M2<=k-1, c4=0, c5=0`. Replies also in `D2(X-2k,s)`.
- `D4(X,s)` for `s>=0, s<=k-3, X>=8k`: `S=X+k-3-s, M2<=k-1, c5=0`. Replies also in `D3(X-2k,s)`.
- **Witness for `n = X+k+s`**, `X>=6k, s>=0, s<=k-3`: `2^(X+s+1) 3^s 5^(k-1-s)`. Uses `D4(X+2k,s), Q2(2X), Q2(2X+2k), Q2(2X-2k), Q4(2X), Q4(2X+2k), Q4(2X-2k)`.

**n = 5k+s, s<=k-3.**

- `F5` for `k>=4`: `S=5k-3, Or(o<=k-3, o>=k+3), c3<=1, c4=0, c5=0`.
- `F7a` for `k>=4`: `S=7k-3, Or(o<=k-3, o>=k+3), c3=0, c4<=1, c5=0`. Replies also in `F5`.
- `F7b` for `k>=4`: `S=7k-3, Or(o<=k-3, o>=k+3), c3<=1, c4=0, c5=0`. Replies also in `F5`.
- `F7c` for `k>=4`: `S=7k-3, o>=k+3, c3<=1, c4<=1, c5=0`. Replies also in `F5`.
- `F9` for `k>=4`: `S=9k-3, o>=k+3, c3<=k-2, c4+c5<=1`. Replies also in `F7a, F7b, F7c`.
- `F9t(s)` for `k>=4, s>=0, s<=k-3`: `1^(k+2) 2^(3k-1+2s) 4^(k-2-s) 5`. Replies also in `F9`.
- `G3(s)` for `k>=4, s>=0, s<=k-3`: `S=5k-3-s, M2<=k-1, c3<=k-3-s, c4=0, c5=0`.
- `G4(s)` for `k>=4, s>=0, s<=k-3`: `S=7k-3-s, M2<=k-1, c4<=k-3-s, c5=0`. Replies also in `G3(s)`.
- **Witness for `n = 5k+s`**, `k>=4, s>=0, s<=k-3`: `2^(4k+1+s) 3^s 5^(k-1-s)`. Uses `F9t(s), G4(s), Q2(2k), Q2(4k), Q2(6k), Q2(8k), Q2(10k), Q2(12k), Q2(0), Q4(6k), Q4(8k), Q4(10k), Q4(12k)`.

**n = 2kJ+k+s, s large.**

- `Z(X,s)` for `s>=1, s<=k-1`: `S=X+k+s-1, c1=0, c3=k-1-s, c4=0, c5=0, c2>=s+1`.
- `Wa(X,s)` for `s>=1, s<=k-1, 2s>=k+1`: `S=X+s-1, c4=0, c5=0, o=2k+1-s, c3<=k-s+1, c2>=2k-1`. Replies also in `Wa(X-2k,s)`.
- `Ua(X,s)` for `s>=1, s<=k-1, 2s>=k+1`: `S=X+s-1, c4=0, c5=0, c1=1, c3=2k-s, c2>=2k`. Replies also in `Wa(X-2k,s)`.
- **Witness for `n = X+k+s`**, `X=2k, 2s>=k+1, s<=k-1`: `2^(X-2k+1+2s) 3^(3k-1-s)`. Uses `Z(2X-2k,s), Z(2X,s), Z(2X+2k,s), Z(2X+4k,s), Ua(2X-2k,s), Ua(2X,s), Ua(2X+2k,s), Ua(2X+4k,s)`.
- `Wb(X,s)` for `k>=3, s>=1, s<=k-1, 3s>=k`: `S=X+s-1, c4=0, c5=0, o=2k+1-s, c3<=k-s+1, c2>=k+2c3`. Replies also in `Wb(X-2k,s)`.
- `Ub(X,s)` for `k>=3, s>=1, s<=k-1, 3s>=k`: `S=X+s-1, c4=0, c5=0, c1=1, c3=2k-s, c2>=3k-2s+3`. Replies also in `Wb(X-2k,s)`.
- **Witness for `n = X+k+s`**, `X>=4k, k>=3, 3s>=k, s<=k-1`: `2^(X-2k+1+2s) 3^(3k-1-s)`. Uses `Z(2X-2k,s), Z(2X,s), Z(2X+2k,s), Z(2X+4k,s), Ub(2X-2k,s), Ub(2X,s), Ub(2X+2k,s), Ub(2X+4k,s)`.
- `Wc(X,s)` for `k=2, s=1`: `S=X+s-1, c4=0, c5=0, o=2k+1-s, c3<=k-s+1, c2>=k+c3`. Replies also in `Wc(X-2k,s)`.
- `Uc(X,s)` for `k=2, s=1`: `S=X+s-1, c4=0, c5=0, c1=1, c3=2k-s, c2>=2k+1`. Replies also in `Wc(X-2k,s)`.
- **Witness for `n = X+k+s`**, `X>=4k, k=2, s=1`: `2^(X-2k+1+2s) 3^(3k-1-s)`. Uses `Z(2X-2k,s), Z(2X,s), Z(2X+2k,s), Z(2X+4k,s), Uc(2X-2k,s), Uc(2X,s), Uc(2X+2k,s), Uc(2X+4k,s)`.

**n = 3k+s, 1<=s, 2s<=k-3.**

- `T3(s)` for `s>=0, s<=k-1`: `S=3k+s, E2>=s+1, E1<=k+s`.
- `L3(s)` for `k>=4, s>=0, 2s<=k-2`: `S=3k+s, c5=0, o<=k-s-1, Or(M2>=k, c4<=1)`. Replies also in `T3(s)`.
- `L5(s)` for `k>=4, s>=0, 2s<=k-2`: `S=5k+s, c5=0, o<=k-s-1, Or(E2<=k+s, E1>=3k+s+1, M3>=k)`. Replies also in `L3(s), T3(s)`.
- `V5(s)` for `k>=4, s>=0, 2s<=k-2`: `S=5k+s, c5=0, o>=k+s+2, M3<=k-1, E2<=k+s, Or(E1>=2k+2s+1, c4>=s+1)`. Replies also in `L3(s), T3(s)`.
- `N5(s)` for `k>=4, s>=0, 2s<=k-2`: `S=5k+s, c5=0, o>=k+s+2, M3>=k+s+1`. Replies also in `L3(s), T3(s)`.
- `L7(s)` for `k>=5, s>=1, 2s<=k-2`: `S=7k+s, c5=0, o<=k-s-1`. Replies also in `L5(s), V5(s), N5(s)`.
- `T7(s)` for `k>=4, s>=0, 2s<=k-3`: `S=7k+s, c5=0, o>=k+s+2, Or(N=3k, And(N=3k+1, Or(c3>=s+1, o>=k+s+4))), Or(M2>=2k+s+1, c4>=s+1)`. Replies also in `L5(s), V5(s), N5(s)`.
- `K7` for `k>=4`: `S=7k, c5=0, o<=k-1, M2>=3k-1`. Replies also in `L5(0), V5(0), N5(0)`.
- `U7` for `k>=4`: `S=7k, c4=0, c5=0, o>=k+2, E1>=3k+2, M2>=2k+1`. Replies also in `L5(0), V5(0), N5(0)`.
- `P7(s)` for `k>=5, s>=1, 2s<=k-3`: `1^(k+s) 2^s 3^(2k-s)`. Replies also in `L5(0), V5(0), N5(0)`.
- `Q9a(s)` for `k>=5, s>=1, 2s<=k-3`: `S=9k+s, c5=0, o>=k+s+2, M2=3k+1, c1=s-1, Or(c2<=k-s, c4>=2s)`. Replies also in `T7(s), L7(s)`.
- `Q9b(s)` for `k>=5, s>=1, 2s<=k-3`: `S=9k+s, c5=0, o>=k+s+2, M2=3k, c1<=s, Or(c2<=k-s-1, c4>=2s+1)`. Replies also in `T7(s), L7(s)`.
- `Q9c(s)` for `k>=5, s>=1, 2s<=k-3`: `S=9k+s, c5=0, o>=k+s+2, M2>=3k, M2<=3k+1, c1<=1`. Replies also in `T7(s), L7(s)`.
- `H3(X,s)` for `k>=5, s>=1, 2s<=k-3, X>=0`: `S=X+s, c4=0, c5=0, o<=s`.
- `H4(X,s)` for `k>=5, s>=1, 2s<=k-3, X>=0`: `S=X+s, c1=0, c3=s, c5=0`. Replies also in `H4(X-2k,s), H3(X-2k,s)`.
- **Witness for `n = 3k+s`**, `k>=5, s>=1, 2s<=k-3`: `2^s 3^(k+s) 4^(2k-s)`. Uses `T7(0), K7, U7, P7(s), Q9a(s), Q9b(s), Q9c(s), T7(s), L7(s), H3(6k,s), H3(8k,s), H3(10k,s), H4(6k,s), H4(8k,s), H4(10k,s)`. The option hitting `3^k` is case (c).

**n = 14s-1, k = 4s.**

- `J2(s)` for `k=4s, s>=2`: `S=2k+s, o<=s, c4=0, c5=0`.
- `J4a(s)` for `k=4s, s>=2`: `S=4k+s, o>=2k-s, c3<=s, c4=0, c5=0`. Replies also in `T3(s)`.
- `J4b(s)` for `k=4s, s>=2`: `S=4k+s, o>=2k-s, c3>=k, c4=0, c5=0`. Replies also in `T3(s), J2(s)`.
- `J6(s)` for `k=4s, s>=2`: `1^(9s-2) 2 3^k 4^s`. Replies also in `J4a(s), J4b(s)`.
- `J3(s)` for `k=4s, s>=2`: `c1<=2, c2=k+2-2c1, c3=s-1+c1, c4=0, c5=0`.
- **Witness for `n = 14s-1`**, `k=4s, s>=2`: `1^(9s-2) 3^2 4^(5s-1)`. Uses `J3(s), J6(s), L5(s), V5(s), N5(s)`.

**n = 3k+s, k-2<=2s<=k.**

- `C4(s)` for `k>=3, s>=1, s<=k-1`: `S=4k+s-1, o>=2k+1-s, c3<=s-1, c4=0, c5=0`.
- `C6(s)` for `k>=3, s>=1, 2s<=k`: `S=6k+s-1, o>=2k+1-s, c3<=2s-1, c4=0, c5=0`. Replies also in `C4(s)`.
- `C8(s)` for `k>=7, Or(2s=k, 2s=k-1, And(2s=k-2, s%2=0))`: `1 2^(2s+k-1) 3^(2k-s)`. Replies also in `C6(s), C4(s)`.
- **Witness for `n = 3k+s`**, `k>=7, Or(2s=k, 2s=k-1, And(2s=k-2, s%2=0))`: `2^(2s+1) 3^(3k-1-s)`. Uses `C8(s), Z(2k,s), Z(4k,s), Z(6k,s), Z(8k,s)`.

**n = 4k.**

- `O3` for `k>=2`: `S=3k+1, c4<=1, c5=0, o<=k-2`.
- `O5` for `k>=7`: `S=5k+1, c1=k-3, c3=0, c4=1, c5=0`. Replies also in `T3(1)`.
- `O7` for `k>=7`: `S=7k+1, c1=k-3, c3=0, c4=1, c5=0`. Replies also in `O5`.
- `O5b` for `k>=7`: `1^7 2^(k+1) 3^(k-4) 4`. Replies also in `T3(1), O3`.
- `O7b` for `k>=7`: `1^4 2^(2k-1) 3^(k-2) 5`. Replies also in `T3(1), O5, O5b`.
- `O6` for `k>=2`: `1^(2k-2) 2^(2k) 3`.
- `O8` for `k>=7`: `1 2^(4k-2) 4`. Replies also in `O6`.
- `O4` for `k>=3`: `S=4k+1, c3=1, c4=0, c5=0, c2<=k-2`.
- **Witness for `n = 4k`**, `k>=7`: `2^(3k+1) 3^(k-2) 5`. Uses `O7, O7b, O8, O4`.

**n = ceil(5k/2).** Heights at most 6 in this group.

- `T3` for `k>=6`: `S=3k+1, E2>=2, E1<=k+1`.
- `L3` for `k>=6`: `S=3k+1, c5+c6<=1, o<=k-2, Or(M2>=k, And(c4<=1, c5+c6=0))`. Replies also in `T3`.
- `L5` for `k>=6`: `S=5k+1, c5+c6<=1, o<=k-2, Or(E2<=k+1, E1>=3k+2, M3>=k)`. Replies also in `L3, T3`.
- `V5` for `k>=6`: `S=5k+1, c5+c6<=1, o>=k+3, M3<=k-1, E2<=k+1, Or(E1>=2k+3, E3>=2)`. Replies also in `L3, T3`.
- `N5` for `k>=6`: `S=5k+1, c5+c6<=1, o>=k+3, M3>=k+2`. Replies also in `L3, T3`.
- `B3` for `k>=6`: `S=3k+1, c4=0, c5=1, c6=0, o=k-1`. Replies also in `T3, L3`.
- `B5` for `k>=6`: `S=5k+1, c4=0, c5=1, c6=0, o=k-1, c2>=k+1`. Replies also in `T3, L3, B3`.
- `B7(u)` for `k=2u, u>=4`: `2^(k-1) 3^(k+2) 4^(u-2) 5 | 1 2^(k-1) 3^k 4^(u-1) 6 | 1^2 2^(k-2) 3^(k-1) 4^u 6 | 1^3 2^(k-3) 3^(k-2) 4^(u+1) 6`. Replies also in `L5, V5, N5, B5`.
- `PE(u)` for `k=2u, u>=4`: `3^(k+1) 4^(3u-2) 6`. Replies also in `B7(u)`.
- `B8(u)` for `k=2u-1, u>=4`: `2^(k-2) 3^(k+2) 4^(u-2) 5 | 1 2^k 3^k 4^(u-2) 6 | 1^2 2^(k-1) 3^(k-1) 4^(u-1) 6 | 1^3 2^(k-2) 3^(k-2) 4^u 6 | 1 2^(k-1) 3^(k+1) 4^(u-2) 5 | 1^2 2^(k-2) 3^k 4^(u-1) 5 | 2^(k-1) 3^(k+1) 4^(u-2) 6 | 1 2^(k-2) 3^k 4^(u-1) 6 | 1^2 2^(k-3) 3^(k-1) 4^u 6`. Replies also in `L5, V5, N5, B5`.
- `PO(u)` for `k=2u-1, u>=4`: `1 3^k 4^(3u-3) 6`. Replies also in `B8(u)`.
- `W2a(s)` for `k>=6, s>=1, s<=k-2`: `S=2k+s, c5=0, c6=0, o<=s-2c4`.
- `W2b(s)` for `k>=6, s>=1, s<=k-2`: `S=2k+s, c5=0, c6=0, o>=2k-s+2(c3+c4)`.
- `W4a(s)` for `k>=6, 2s>=k, 2s<=k+2`: `S=4k+s, c5=0, c6=0, c4<=1, o>=2k-s, Or(E2<=s, c3+c4>=k)`. Replies also in `W2a(s), W2b(s)`.
- `W4b(s)` for `k>=6, s>=1, s<=k-2`: `S=4k+s, c5=0, c6=0, o<=s, Or(And(c4=0, c3<=s), And(c4=1, c3=0, 2s>=k))`. Replies also in `W2a(s), W2b(s)`.
- `W6e(u)` for `k=2u, u>=4`: `2^(k+1) 3^(3u-2) 5 | 2^k 3^(3u-1) 4`. Replies also in `W4a(u+1), W4b(u+1)`.
- `W6o(u)` for `k=2u-1, u>=4`: `2^(k-1) 3^(3u-2) 4 | 2^k 3^(3u-3) 5`. Replies also in `W4a(u), W4b(u)`.
- `I1` for `k>=6`: `S=2k+1, c5=0, c6=0, o=1, Or(c1=0, N<k, N>k)`.
- `I2` for `k>=6`: `S=4k+1, c5=0, c6=0, o=1, Or(c1=0, N<2k, N>2k)`. Replies also in `I1`.
- `I3` for `k>=6`: `S=6k+1, c5=0, c6=0, o=1, Or(c1=0, N<3k, N>3k)`. Replies also in `I2`.
- `I4` for `k>=6`: `S=8k+1, c1=0, c6=0, o=1, 2N>=5k-1, 2N<=5k+1`. Replies also in `I3`.
- **Witness for `n = 5u`**, `k=2u, u>=4`: `3 4^(5u-2) 6`. Uses `PE(u), W6e(u), I4, T3`. The option hitting `4^k` is case (c).
- **Witness for `n = 5u-2`**, `k=2u-1, u>=4`: `1 4^(5u-4) 6`. Uses `PO(u), W6o(u), I4`.

### 7.5 Single pairs
For each pair the position shown is lost for the player to move in SN(n,{k,n}) and won in SN(n,{k}). This is decided by playing both games out from the rules
(`check_witnesses.py`, part 2).
<!-- singles -->
 k=2: (7,2) `2^3 3^4`; (8,2) `2^2 5^6`.
 k=3: (8,3) `2 4^6 9`; (9,3) `5^5 6^2 9 12`; (10,3) `3 4^8 5`; (12,3) `2^6 7^6`; (15,3) `1^3 2^10 5^2`.
 k=4: (10,4) `3 4^8 6`; (12,4) `2^2 5 6^3 7^6`; (13,4) `1^7 3^2 4^4`; (14,4) `2^5 3^9`; (16,4) `2^5 5^7 6^4`.
 k=5: (13,5) `1 4^11 6`; (15,5) `1 3^7 4 6^2 8^2 9^2`; (17,5) `1^6 2^3 3^8`; (20,5) `2^4 3^16`.
 k=6: (15,6) `3 4^13 6`; (18,6) `3^10 6^5 9^3`; (20,6) `2^15 5^5`; (21,6) `2^7 3^14`; (24,6) `2^19 3^4 5`.
 Left over from section 4: (14,2) `1^11 6^2 10`; (18,2) `1^15 6 10 14`.
<!-- singles -->

## 8. What supports what
- By hand only: sections 1, 2, 3, 7.1, 7.2, and the deductions between solver checks.
- By solver, each check with both Z3 and cvc5: Lemma 3 (7,200 checks), section 5 (304), section 6 (448), section 7.4 (145).
- The step from the game to formulas is human work, shared by both solvers. Guards against an error there: `check_witnesses.py` uses no formulas for who wins. It plays the
  single pairs and samples of every range for small k, every position of some small boxes, and every member of the section 7.4 classes with few tokens.
  This is finite evidence and cannot rule out an error that shows only for larger parameters.
- The solvers themselves are trusted; no proof objects were checked by a verified checker.
- A limited literature search found no earlier answer. That does not establish priority.

## References
[1] M. Dufour, S. Heubach, INTEGERS 26 (2026), #G3; arXiv:2404.06608. The case n=k+1 is theirs.
[2] More about exact slow k-Nim, INTEGERS 21 (2021), #G4; arXiv:2102.03528. P-positions for exactly two stacks and up to six stacks.
[3] DOI 10.5281/zenodo.24576433 uses the same truncation statistic t as section 2 for the move sets {k,..,n}.
