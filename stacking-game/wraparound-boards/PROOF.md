# Question 11: width 7 has infinitely many exceptions

Not peer reviewed. Numbering follows H. Hocquard, arXiv 2612.32412v2.

**Theorem.** For n >= 28, at(KT(7,n)) >= 14n/131. This is more than ceil(7n/66) for every n >= 1208.

Nothing is claimed here about widths 8 and up.

**Lemma W (computer).** On the cylinder of circumference 7, take two disjoint stacks of 66 whose roots are S columns apart, 8 <= S <= 12.
They never cover all seven cells of every column strictly between the two roots.
All 35 cases (S and the row offset of the second root) are excluded. `python3 check.py` checks the certificate W.cert.gz.

## Proof of the theorem

(a) A stack has at most 66 tokens, so its depth is at most 6. As n >= 28, stacks unfold to the cylinder. Order the k stacks cyclically by the
column of their root, breaking ties in any way.

(b) By Lemma 4.5 a stack of 66 has at least 59 cells of depth at most 4, and a stack of at least 41 has at least 40. These lie within 4 columns of the root.
Two stacks of 66 at column distance S need 118 <= 7(S+9), so S >= 8. A stack of 66 and one of at least 41 need 99 <= 7(S+9), so S >= 6.

(c) Let A and B be consecutive stacks of 66 at distance S, and suppose the stack before A and the stack after B both have at least 41 tokens.
By (b) their roots, and all roots beyond them, are at least 6 columns outside. Their depth is at most 6, so they do not reach the columns strictly between A and B.
So A and B cover those columns alone. If S >= 12, column 6 is at distance at least 6 from both roots, and a stack of 66 has at most F(66,6) = 1 cell that deep,
so at most 2 of its 7 cells are covered. If 8 <= S <= 11, use Lemma W. Both are contradictions.
So two consecutive stacks of 66 always have an outer neighbour with at most 40 tokens.

(d) Let d = 66 - size. Then the sum of d over all stacks is at least k/2. Give each stack a charge of 1/2. A stack of 66 between two smaller ones passes 1/4 to each.
By (c) a run of consecutive 66s has length at most 3, and a run of length 2 or 3 passes its whole charge, at most 3/2, to a neighbour with d >= 26.
A stack with 1 <= d <= 25 ends with at most 1/2 + 1/4 + 1/4 = 1. A stack with d >= 26 ends with at most 1/2 + 3/2 + 3/2 = 7/2.

(e) So 7n = 66k - (sum of d) <= 131k/2, and k >= 14n/131. By arithmetic ceil(14n/131) > ceil(7n/66) for every n >= 1208, and first at n = 47. QED

## KT(7,28) needs 4 stacks

Three stacks would have sizes 66+66+64 or 66+65+65. The first has two consecutive 66s, and the third stack is on both sides of them, so (b), (c) and Lemma W exclude it.
For the second, the argument of (b) and column 6 as in (c) leave seven arrangements of the root columns. All are excluded in columns.cert.gz, also checked by check.py.
KT_7_28_4.json has the moves for 4 stacks. By Proposition 7.21 this is the first exception on width 7.

KT_14_14_3.json and KT_12_22_4.json have the moves for KT(14,14) in 3 stacks and for the perfect tiling of KT(12,22).
Cells are [row, column], and each move is [from, to].
