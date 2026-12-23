# 1.9 Exact answer for large chessboards

[All problems](../../README.md)

## Question

No chessboard stack can hold more than 66 tokens. So an a by b board needs at least ab/66 stacks, rounded up. Can large boards always reach that number? [Problem 1.5](../more-boards) got within 7 of ab/66.

## Answer

Yes. If both sides are at least 291, the fewest stacks is exactly ab/66 rounded up.

The proof builds large boards from 56 small ones. These do most of the work.

| Chessboard | Fewest stacks | Final stacks |
|---|---|---|
| 8 by 33 | 4 | all 66 |
| 18 by 22 | 6 | all 66 |
| 16 by 33 | 8 | all 66 |
| 22 by 27 | 9 | all 66 |
| 17 by 31 | 8 | seven 66s and a 65 |
| 25 by 29 | 11 | ten 66s and a 65 |
| 23 by 43 | 15 | fourteen 66s and a 65 |

The 291 comes from this method. The largest case it misses is 290 by 335, where it gives one stack more than the lower limit. I don't know if that board can do better.

## How to check

Run these here. You need Python 3 and a C++17 compiler. The last line should start with `PASS`.

    python3 replay.py
    c++ -O2 -std=c++17 -o table table.cpp
    ./table

## Files

- [PROOF.md](PROOF.md) is the written proof. It has not been checked in Lean.
- [boards](boards) holds the moves for the 56 boards, and [replay.py](replay.py) replays them.
- [table.cpp](table.cpp) works out which larger boards they build.

## Note and source

No note yet.

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412), Question 4.24
