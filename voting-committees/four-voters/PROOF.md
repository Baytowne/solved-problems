# Proof for four voters

Question from Sascha Kurz, *Weighted scoring committees with three alternatives*, [arXiv:2612.34911](https://arxiv.org/abs/2612.34911), Section 6. He proved it for three voters.

## Set-up
- Alternatives 0, 1, 2. A voter with ranking *abc* and weight w gives w points to a, s·w to b, 0 to c, with 0 ≤ s ≤ 1.
- The highest total wins; a tie goes to the smaller name.
- A *game* is the full table "profile of rankings → winner". Weights w₀ ≥ w₁ ≥ … ≥ 0, not all 0, *realize* g at s if they produce that table.
- S_g = all s at which some weights realize g.

## Theorem. For 4 voters every S_g is connected.
The reduction below can be checked by hand. The list of about 6 million points can't, so two programs go through it. This part is not checked by Lean.

**Notation.** All conditions on w have the form r(s)·w > 0 or ≥ 0, where r is one of 648 score rows (entries ±1, ±s, ±(1−s), up to sign)
or an ordering row (w₀−w₁, w₁−w₂, w₂−w₃, w₃). At a fixed s they cut the ordered cone into finitely many faces, and each face has one table.
Every face has a vertex (a ray) in its closure. A vertex is the common zero of 3 independent rows, so as s moves it runs along a curve
w = U(s) with integer polynomial entries of degree ≤ 3. We divide U by the common polynomial factor of its entries, so U(s) is never 0, choose the
sign with positive sum and scale the sum to 1. Then U(s) has a limit at every s₀. Repeated roots, equal weights, zero weights and points where
the 3 rows become dependent are all kept.

**Lemma 1 (where things change).** Take a curve U. The list of tables on the faces around U(s) changes only at an s₀ where
(i) some row not identically zero on U vanishes at U(s₀), or (ii) some three rows that vanish on all of U become dependent.
*Proof.* The faces around U(s) are fixed by the signs of the rows on U(s) and by the signs of the 3×3 determinants of the rows that vanish on U.
Three such rows have cross product κ(s)·U(s) with one polynomial κ (the factor that was divided out), so those signs change only at roots of κ. ∎

**Lemma 2 (every end is visible).** For a point (s₀, w*) let L, P, R be the tables on faces that touch w* just left of s₀, at s₀, just right of s₀.
1. If g is realizable just left of s₀ but not at s₀, then g ∈ L∖P for some w*. The same holds on the right with R∖P.
2. If g is realizable at s₀ but not just right of s₀, then g ∈ P∖R for some w*. The same holds on the left with P∖L.

*Proof.* 1. For s just left of s₀ some vertex touches a face of g. There are finitely many curves and, by Lemma 1, finitely many changes, so one curve U
does this for all s < s₀ close to s₀. Put w* = lim U(s). Then g ∈ L, and g ∉ P since g is not realizable at s₀.
2. At s₀ some vertex w* touches a face of g, so g ∈ P. Since g is not realizable just right of s₀, g ∉ R. ∎

*Why these points are on the list.* In both cases the faces around w* change at s₀. If a curve through w* had neither (i) nor (ii) at s₀, the faces around it, and
with them g, would survive on both sides. So one of the changes (i), (ii) happens there. A curve that touches the ordered cone only at s₀ has an ordering
row that vanishes there, which is a change of type (i). If at s₀ all tied rows together no longer fix w* (31 points), the program adds cuts by coordinate planes
through w* and afterwards forgets the added signs; this only refines the faces.

**Consequence.** Suppose S_g has a hole in (0,1): some missing position lies between two present ones. Positions are "at s₀" and "between two neighbouring
values s₀". Let the missing run go from position a to position b, a ≤ b. Its start is recorded by L∖P or P∖R at a value not after a, its end by R∖P or P∖L at a
value not before b. So the smallest first-missing position of g is ≤ a, the largest last-missing position is ≥ b, and smallest ≤ largest. (If only
the single value s₀ is missing, both are "at s₀".) P∖R and P∖L may contain false alarms. They can only lower the smallest and raise the
largest, so they may create suspects but never hide a hole. Hence, if smallest-first > largest-last for every table, no S_g has a hole.
A table with no recorded end at all would be realizable on all of (0,1), so it has no hole either.

**The computation** (`events2.cpp`, with `exact.h` and `model.h`). It tries 5,135,715 triples of rows. The first row is taken once per class under swapping
voters; the same triple can still turn up in several versions, which does no harm because equal curves are merged exactly. They give 1,208,982 different curves; 331,485 of
them enter the ordered cone. These have 71,146,935 places where Lemma 1 applies, which are 6,070,040 points (s₀, w*) at 142,021 values of s₀.
6,518,216 different tables occur for 0 < s < 1. For *every* table smallest-first > largest-last: **no holes**. By-products (computed):
36,659 critical values of s; 362,790 tables exist at one single s only. Time: 15 minutes on one processor core.

**Exactness.** No decision rests on an unproved rounding.
- *Integers.* Curves, rows and determinants are integer polynomials; the arithmetic stops the program if a 64-bit number would overflow.
- *Values s₀.* Each is stored as its irreducible integer polynomial m and an interval of width 2⁻⁴³ that contains exactly one root. Sturm's theorem confirms that all roots
  in (0,1) were found. The 142,021 intervals do not overlap; the closest two values are 1.6·10⁻⁸ apart.
- *Signs.* To find the sign of q(s₀) the program computes q in floating point together with a proved bound for the error. If the value is larger than the bound, the sign is certain.
  If not, it tests by exact division whether m divides q; then q(s₀) = 0. If m does not divide q, it narrows the interval with big integers until the sign is certain, and it
  stops if it cannot decide. Count: 1,009,561,381 signs by the bound (the closest call was still 3.8 million times the bound), 213,116,286 exact divisions, 0 big-integer cases.
  The big-integer path is tried out on 7 made-up hard cases at every start.
- *Equal curves and points.* Curves are compared by all their coefficients. Two weight vectors S, T at s₀ are the same point if and only if every SᵢT₀ − S₀Tᵢ is 0 at s₀, tested as above.
  Rounded numbers only decide where to look first. An overlooked repeat would mean the same point is handled twice, which is harmless.
- *Equal tables.* Games are stored and compared as full tables, not by a short code. The table lists the set of top alternatives at the 216 profiles where voter 1 votes 012. Relabelling the alternatives in all six ways
  turns the winner table with its tie rule into these sets and back, so two games are equal if and only if these lists are equal.

**End points s = 0 and s = 1** (by hand, for every number of voters).
- *s = 1.* If all voters vote 102, alternatives 1 and 0 tie at s = 1 and the winner is 0. For s < 1 the winner is 1. So no game at s = 1 occurs for any s < 1.
- *s = 0.* Here only first places count. Let g be a game at s = 0 that also occurs at some s > 0 with weights w. By relabelling, the *set* of top alternatives at each profile, in
  this realization too, depends only on first places. Suppose two alternatives tied for the top at some profile. Take a voter with positive weight and swap her second and third choice.
  This leaves the first places alone but changes the difference between the two tied alternatives, so the set of top alternatives changes: contradiction. So the set always has exactly one element.
  The realization of g at s = 0 has the same sets, so all its wins are strict. Finitely many strict inequalities survive a small change of s, so the same weights realize g for all small s ≥ 0.
  Hence no hole can start at 0.

**Second program** (`life2.cpp`, other method, equally certified). It uses no first/last bookkeeping and no symmetry between voters. It tries all 45,982,300 triples, follows each of the
1,445,711 curves in the ordered cone from s = 0 to 1, writes down for every table the exact stretch of positions in which the curve shows it, and merges the stretches of all curves. It covered 56,841,911
positions on curves and 6,070,040 points: **0 holes.** All totals are the same: 6,518,216 games, 362,790 single-value games, 160,881 games next to s = 0, 207,826 next to s = 1, 142,021 candidate values,
36,659 critical values. `cmp2.cpp` compared the two outputs game by game: the same full tables, and for every single game the same first and last position. The two programs share the
arithmetic (`exact.h`) and the list of rows and profiles (`model.h`), so an error there would affect both. (Counts: 1,404,857,710 signs
by the bound, smallest margin again 3.8 million, 127,076,152 exact divisions, 0 big-integer cases. Time: 24 minutes.)

**Controls.** For 3 voters the programs give 1059 games for 0 < s < 1, 48 critical values, 113 single-value games and no hole. The paper's 1068 and 122 also count the 9 games that occur only at s = 0 or s = 1. For 4 voters `events2.cpp` gives the paper's number of games (Table 4) at all nine values tried: s = 200, 601, 801, 1102, 1402, 1603 and 1803 over 2003, and 1/2 and 4/5.
