# The linear term of at(T_n) is n/8, so Conjecture 5.21 fails for every large n

Not peer reviewed. Target: Conjecture 5.21 of H. Hocquard, "How many stacks?", arXiv 2612.32412v2,
which says at(T_n) = ceil((n^2+2n+10)/8) for n = 5 and every n >= 7.

## Statement

**Theorem 1 (upper bound).** There are constants D_0,...,D_23 (table at the end) such that for every n >= 72, with m = n mod 24,

    at(T_n) <= ( n(n+1)/2 + D_m ) / 4 .

Since the paper proves at(T_n) >= n(n+1)/8 (Prop. 5.9), at(T_n) = n^2/8 + n/8 + O(1).

**Corollary.** The conjectured value exceeds n(n+1)/8 by at least n/8 + 5/4, which is unbounded. The conjecture is
therefore false for every n > max(72, 2 max D_m - 10). (If n > 2D-10 then n^2+n+2D < n^2+2n+10.)
Exact first n per residue: table at the end.

**Theorem 2 (lower bound).** For n >= 24, at(T_n) >= ceil((n^2+n+24)/8). For n >= 12, at(T_n) >= ceil((n^2+n+18)/8).

**Corollary.** at(T_15) = 33 exactly (conjectured 34). Certificate: moves/T15_33.json.

What is computer-checked: finite facts F0-F5, by `python3 check.py` (standard library only, under a minute; it regenerates
the footprints from the rule of the game and reads only data.json), and L1, L2 by lower_bound.cpp. Everything else is by hand below.

## Notation

Deficit of a footprint: 4 minus its number of up cells; always >= 0 (paper, Lemma 5.8; rechecked in F0).
A partition of T_n into k footprints of total deficit D has 4k = n(n+1)/2 + D (paper, Lemma 5.11).

Give a cell its line indices p, q, s >= 0 counted from the bottom, left and right sides. Up cells have p+q+s = n-1, down cells n-2.
Row r = n-1-p. Put x = q-s; so x = c-r for the paper's T_{r,c}. The turn (p,q,s) -> (s,p,q) is the 120-degree rotation of T_n.
The three *differences* are q-s, s-p, p-q. Whenever a difference is compared with a number below, its absolute value is meant.

- **F0.** There are 136 footprints up to translation (19 up to isometry). Inside one footprint each difference varies by at most 5, and each of p, q, s by at most 3.

A *block* parallel to a side is the octiamond 8.1 made of 4 consecutive cells on each of two lines 2j, 2j+1 counted from that side.
A side strip (a pair of lines 2j, 2j+1) is tiled by blocks once one residue mod 4 (its phase) is fixed.

## Three patterns

**S (seam).** An 8-periodic (r -> r+8) family in the whole plane. For x < -13 it consists of blocks parallel to the left side whose
coordinate t = 2s+q+e starts at 1 mod 4 (e = 0 for up, 1 for down cells). For x > 13 it consists of blocks parallel to the right
side with t' = 2q+s+e starting at 3 mod 4. In between there are finitely many pieces per period.
- **F1.** S is an exact cover by footprints of deficit 0. Every piece with a cell at |x| > 13 is one of those blocks.

  *Finite check:* r = 0..7, |x| <= 24. This is enough: the rule has period 8 in r, and beyond |x| = 18 only block formulas are involved.

**W (wedge).** The infinite 60-degree wedge |x| <= r: a finite *tip* (rows <= 13), and S elsewhere.
- **F2.** W is an exact cover of the wedge by footprints lying inside it, of total deficit 5, all of it in the tip.

  *Finite check:* rows 0..43. Lower rows: a piece of S there is either within |x| <= 18, hence far from the sides, or a block. The blocks use
  line pairs (0,1),(2,3),..., so they never cross the side.

**M (wall).** A half-plane pattern p >= 0. For x < -13 and x > 13 it consists of blocks parallel to the bottom, starting at x = 2-n and x = n+1 mod 4.
In between there is a wall of period 8 in p, and a finite *foot* (p <= 19).
- **F3.** M is an exact cover of the half-plane, of total deficit 2, all in the foot.

  *Finite check:* p <= 44, |x| <= 24, n = 200..203. This is enough because the rule depends on n only through n mod 4, and has period 8 in p above the foot.

- **F4 (matching).** Along the bottom, t measured from the bottom-left corner is x+n-1, so "t = 1 mod 4" is "x = 2-n mod 4".
  Measured from the bottom-right corner t' = n-1-x, so a block with t' starting at 3 has x starting at n-7 = n+1 mod 4.
  Hence the blocks prescribed by W at the two bottom corners are exactly the blocks prescribed by M. (Also checked by program.)

## How data.json stores the patterns

Cells are stored as (r,x). In W, use the tip on its own cells and S elsewhere. For M, use the entry 1 when n is odd and 3 when n is even, and put
d = -2, 1, 0, -1 for n = 0, 1, 2, 3 mod 4: look up (r-n, x-d) in the foot, then in the wall (period 8), and otherwise use the bottom blocks.
The centre patches are stored at their base sizes 158..181 and move by (16k,0) when n grows by 24k.

## The rule

Fix w = 26 (any w >= 18 works in Lemma A). A cell of T_n is *central* if at least two of its three differences are <= w in absolute value.
C(n) is the set of central cells. To each non-central cell z attach a piece T(z) containing z:

- (a) |q-s| <= w and p > max(q,s): the piece of W containing z;
- (b) |q-s| <= w and p < min(q,s): the piece of M containing z;
- (a'),(b') the same after a turn, when |s-p| <= w or |p-q| <= w;
- (c) no difference is <= w: the block parallel to the nearest side (smallest index), with the phase prescribed at the nearer end of that side.

At a non-central cell with |q-s| <= w the other two differences exceed w, so p is above both or below both. The cases are exhaustive and exclusive.

**Lemma A (consistency).** If z is non-central and z' in T(z) is non-central, then T(z') = T(z).

*Proof.* By F1-F4, in cases (a),(b) with |q-s| > 13, T(z) is the block that formula (c) would give. So T(z) is given by formula (c) unless some
difference is <= 13. Going from z to z' each difference changes by at most 5.
1. *Some difference at z is <= 13,* say |q-s| <= 13. At z' it is <= 18 <= w. As z' is non-central, its other two differences exceed w,
   and they keep their signs (they exceed 26 in absolute value and move by at most 5). So z' is in the same case (a) or (b), and both
   pieces are the piece of the same exact cover containing z'.
2. *All differences at z exceed 13.* T(z) is a block given by (c).
   If all differences at z' exceed 13 too, then T(z') is also given by (c). At least two differences at z exceed w and keep their signs. The third,
   if it is <= w at z, is > 13 at z and at z' and moves by at most 5, so it keeps its sign too. So the nearest side and the nearer end are the same.
   The strip is the same because blocks fill whole line pairs, and so T(z') = T(z).
   If some difference at z' is <= 13, then z' is in case (a) or (b), and the same difference at z is between 14 and 18, hence <= w. So z is in the same case
   (a) or (b), and both pieces come from the same exact cover. QED

**Lemma B.** T(z) is contained in T_n.
*Proof.* (a) W lies in the wedge q,s >= 0, and p > w at z, so p > 0 on T(z). (b) M lies in p >= 0, and q,s > w at z. (c) A block fills lines 2j,2j+1 >= 0 of
the nearest side, and the other two indices exceed w at z. QED

Let K(n) be the set of pieces T(z) that contain no central cell. By Lemma A the pieces of K(n) are pairwise disjoint.
Let H(n) be the set of cells they leave uncovered (the hole). If u is in H(n), then u is central or T(u) contains a central cell. So:

(1) every cell of H(n) has two differences <= w+5 = 31.

**Lemma C (the hole does not depend on n in a residue class).** For n >= 158, H(n+24) = H(n) + (8,8,8) in the coordinates (p,q,s), i.e. 16 rows down with the same x.

*Proof.* If two differences are <= a then min(p,q,s) >= (n-2)/3 - a. For a = 31 and n >= 158 this is at least 21. The shift preserves the three
differences, so it preserves "central" and the case of the rule. C(n+24) = C(n) + (8,8,8), because central cells of T_{n+24} have indices >= 8.
For a non-central cell u with two differences <= 31, T(u) moves with u:
- case (a): r = q+s+e >= 42 is beyond the tip, and 16 rows are two periods of S;
- case (b): p >= 21 is above the foot, 8 is a period of the wall, and n mod 4 is unchanged;
- case (c): 8 lines are 4 line pairs, the phase depends only on n mod 4, and x is unchanged.

So membership in H(n), which depends only on C(n) and T(u) for such u, is preserved. QED

**Lemma D.** For n >= 158, K(n) has total deficit 3*5 + 3*2 = 21.
*Proof.* By F1-F4 the only pieces of positive deficit prescribed by the rule are those of the three tips and the three feet.
On a tip r <= 13, so p >= 144 while q, s <= 13. On a foot p <= 19 and |q-s| <= 13, so q+s >= 137 and min(q,s) >= 62. In both cases the third index is more than 31
away from the other two. So these cells are non-central, the rule selects these pieces there, they contain no central cell, and the six regions are disjoint. QED

## End of the proof of Theorem 1

For 72 <= n <= 157 the partition is built and checked cell by cell (`check.py range 72 158`). Now let n >= 158.

- **F5.** For each n = 158,...,181 (one per residue mod 24), data.json contains an exact cover of H(n) by footprints, checked cell by cell
  together with K(n) as a partition of T_n into footprints. Its total deficit with K(n) is D_m.

For n >= 158 write n = n_0 + 24k with n_0 in 158..181. By Lemma C the cover of H(n_0), moved by (8k,8k,8k), covers H(n).
With K(n) it is a partition of T_n into footprints of total deficit D_m, so it has (n(n+1)/2 + D_m)/4 pieces. By the paper's Theorem 2.7
(a partition into k constructible footprints is the same as an ending with k stacks), at(T_n) is at most this. QED

## Proof of Theorem 2

- **L1.** In any family of disjoint footprints in the infinite wedge that covers rows 0..4, the footprints meeting these rows have total deficit >= 3.
- **L2.** The same with rows 0..10 and total deficit >= 4.

Both come from an exhaustive cell-by-cell dynamic program (lower_bound.cpp: 785 and 19,189 states). It keeps the set of cells already covered, including cells hanging
below. It discards a state when its deficit exceeds the bound, and of two states with the same covered cells it keeps the cheaper one. Deficits are never negative, so both are safe. A SAT solver
(a different program and encoding) gave the same answers: impossible with 2 and with 3.

Let P be a partition of T_n and take the three corner triangles of side R (R = 5 or 11). The pieces of P meeting one of them satisfy L1 or L2.
A cell of the bottom-left triangle has x <= -(n-1)+2(R-1), and a cell of the bottom-right one has x >= (n-1)-2(R-1). A footprint spans at most 5 in x.
So for 2(n-1)-4(R-1) >= 6, i.e. n >= 2R+2, no piece meets two corner triangles. The other pairs follow by symmetry.
So D >= 9 for n >= 12 and D >= 12 for n >= 24, and 4k = n(n+1)/2 + D gives the bounds.
For n = 15, D = -120 = 0 mod 4 and D >= 9 give D >= 12 and k >= 33. QED

## Steps most likely to be wrong, and what was done about each

1. *Case 2 of Lemma A* (crossing between a seam column and a strip region) is the most delicate step. The proof is by hand. check.py tests only the
   pieces that are kept, so it would not notice a disagreement on a piece that is dropped near the centre. A second program, written from this text, tested
   the lemma on dropped pieces too, for n = 158..205 and eleven sizes up to 726.
2. *Congruence of the hole (Lemma C).* The search code cut its own hole differently, and its shape alternated in residue 5 as n grew. The
   proof uses only the explicit rule above, not that code.
3. *Footprint definition.* check.py regenerates footprints from absorptions and gets 1,1,1,3,1,4,2,6 classes and 136 translates; the paper's position
   counts 488 (T_5), 909 (T_6), 9173 (T_14) were reproduced by the search code's list, which is the same 136 classes.
4. *Theorem 2 needs pieces hanging out of the corner to be allowed.* They are: the dynamic program lets them hang below row R-1 and still forbids overlaps.
5. *Dependence on the paper.* Theorem 1 uses only Theorem 2.7 (easy direction: play inside each footprint). Some members of the family were also
   turned into explicit move lists and replayed (moves/).

## Table

D is the total deficit of the family. "First n" is the first size from 72 up from which the family is below the conjectured value for good.

| n mod 24 | D | first n (>= 72) below the formula |  | n mod 24 | D | first n (>= 72) below the formula |
|---|---|---|---|---|---|---|
| 0 | 180 | 360 | | 12 | 54 | 108 |
| 1 | 91 | 193 | | 13 | 41 | 85 |
| 2 | 105 | 218 | | 14 | 55 | 110 |
| 3 | 130 | 267 | | 15 | 36 | 87 |
| 4 | 86 | 172 | | 16 | 64 | 136 |
| 5 | 101 | 197 | | 17 | 43 | 89 |
| 6 | 207 | 414 | | 18 | 41 | 90 |
| 7 | 100 | 199 | | 19 | 42 | 91 |
| 8 | 176 | 344 | | 20 | 42 | 92 |
| 9 | 111 | 225 | | 21 | 41 | 93 |
| 10 | 109 | 226 | | 22 | 51 | 94 |
| 11 | 86 | 179 | | 23 | 48 | 95 |

The largest D is 207, so **at(T_n) <= n(n+1)/8 + 51.75 for every n >= 72**. The family is below the conjectured value for **every n >= 391**
(at n = 390 it is not). The centre patches for residues 0-11 were not optimised; better ones would lower this threshold, not change the argument.

Separately, explicit move lists beat the formula at small sizes: 33 at n = 15 (formula 34), 46 at 18 (47), 51 at 19 (52), 56 at 20 (57), 67 at 22 (68), 73 at 23 (74), 79 at 24 (80), 924 at 85 (926).
