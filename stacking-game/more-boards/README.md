# 1.5 Eleven chessboards and four larger triangles

[All problems](../../README.md)

## Question

How few stacks do these 11 chessboards need? Can the 8 by 33 board improve the limit in [problem 1.4](../large-chessboards)? Which larger triangles beat the formula in [problem 1.2](../triangle-15)?

## Answer

### Chessboards

These are the fewest stacks possible on each board, using the paper's limit of 66 tokens per stack.

| Chessboard | Fewest stacks |
|---|---|
| 8 by 33 | 4 |
| 25 by 25 | 10 |
| 26 by 26 | 11 |
| 27 by 27 | 12 |
| 28 by 28 | 12 |
| 30 by 30 | 14 |
| 33 by 33 | 17 |
| 36 by 36 | 20 |
| 37 by 37 | 21 |
| 12 by 22 wraparound | 4 |
| 14 by 14 wraparound | 3 |

The ordinary 8 by 33 board splits into four stacks of 66. Using copies of it, you can finish any a by b chessboard with both sides at least 224 in at most ab/66 + 16 stacks. With more small boards as building blocks, 16 drops to 7. [Problem 1.9](../exact-chessboards) gives the exact answer once both sides are at least 291. Lean accepts a proof with 56. The note for [problem 1.4](../large-chessboards) gives ab/66 + 5191 for a at least 263 and b at least 355.

### Triangles

Each triangle uses one fewer stack than Conjecture 5.21 predicts. I don't know if these four solutions are the best possible.

| Rows | Stacks used | Formula |
|---|---|---|
| 18 | 46 | 47 |
| 19 | 51 | 52 |
| 20 | 56 | 57 |
| 22 | 67 | 68 |

## How to check

Run both commands in this folder.

    python3 check.py
    python3 bound.py

For the limit of 7, run this in the `tighter-limit` folder.

    python3 certify.py

## Files

- [boards](boards) holds the moves for the 11 chessboards and four triangles. [small](small) holds the other boards used to check the limit.
- [check.py](check.py) replays every move in both folders.
- [bound.py](bound.py) checks the ab/66 + 16 limit.
- [tighter-limit](tighter-limit) has the boards and program for the limit of 7.
- [large_rectangles.lean](large_rectangles.lean) proves the limit of 56.

## Note and source

No note yet.

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
