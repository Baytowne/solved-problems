# 1.10 Twelve more square chessboards

[All problems](../../README.md)

## Question

The paper leaves 24 square chessboards open: 21, 28 to 31, 35, 37 to 39, 42, 45 to 48, 50, 53, 55, 56, 58, 59, 61, 63, 72 and 94. How few stacks do they need? [Problem 1.5](../more-boards) has 28, 30 and 37.

## Answer

These 12 reach the lower limit, the number of cells divided by 66, rounded up. So they are exact, using the paper's limit of 66 tokens per stack.

| Chessboard | Fewest stacks |
|---|---|
| 31 by 31 | 15 |
| 35 by 35 | 19 |
| 39 by 39 | 24 |
| 45 by 45 | 31 |
| 46 by 46 | 33 |
| 47 by 47 | 34 |
| 53 by 53 | 43 |
| 56 by 56 | 48 |
| 59 by 59 | 53 |
| 61 by 61 | 57 |
| 63 by 63 | 61 |
| 94 by 94 | 134 |

46, 53, 56 and 63 are cut from the boards in [problem 1.9](../exact-chessboards), with straight cuts and pinwheels. 35 by 35 was found directly. The other seven also use these five new boards.

| Chessboard | Fewest stacks |
|---|---|
| 14 by 28 | 6 |
| 18 by 29 | 8 |
| 22 by 29 | 10 |
| 23 by 31 | 11 |
| 23 by 37 | 13 |

The six new boards were found by forcing a half-turn symmetry and solving half the board.

The new boards don't lower the 291 in problem 1.9. 290 by 335 still misses.

## How to check

Run this here. The last line should start with `PASS`.

    python3 check.py

## Files

- [boards](boards) holds the moves for all 17 boards.
- [check.py](check.py) replays every move and checks the number of stacks.

## Note and source

None.

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
