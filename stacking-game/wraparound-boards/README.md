# 1.7 Wraparound chessboards

[All problems](../../README.md)

## Question

A stack holds at most 66 tokens, so an m by n board needs at least mn/66 stacks, rounded up. The paper asks if that is the exact answer for all but a few wraparound boards with both sides at least 7 (Question 11).

## Answer

No. It fails for endlessly many boards that are 7 wide. A 7 by n board needs at least 14n/131 stacks when n is at least 28, and that is more than the formula for every n of at least 1208.

The first exception that is 7 wide is 7 by 28. It needs 4 stacks, not 3. The 14 by 14 board can be done in 3 and the 12 by 22 board in 4, which match the formula.

I don't know if wider boards have endlessly many exceptions.

## How to check

Run this command here. It takes a few minutes and should print `PASS` twice.

    python3 check.py

## Files

- [PROOF.md](PROOF.md) is the written proof. It has not been checked in Lean.
- [check.py](check.py) checks the two computer searches in [W.cert.gz](W.cert.gz) and [columns.cert.gz](columns.cert.gz).
- [KT_7_28_4.json](KT_7_28_4.json), [KT_14_14_3.json](KT_14_14_3.json) and [KT_12_22_4.json](KT_12_22_4.json) hold the moves.

## Note and source

No note yet.

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
