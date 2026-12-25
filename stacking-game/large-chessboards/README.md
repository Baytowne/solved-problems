# 1.4 Large chessboards

[All problems](../../README.md)

[Problem 1.9](../exact-chessboards) gives the exact answer when both sides are at least 291. This page keeps the earlier bound and its Lean proof.

## Question

A chessboard stack holds at most 66 tokens. On an a by b board, that means you need at least ab/66 stacks. Can the number of extra stacks stay below a fixed limit as the board grows?

## Answer

Yes. For a at least 263 and b at least 355, the Zenodo note gives at most ab/66 + 5191 stacks. The Lean proof gives ab/66 + 22661 for the same sizes.

[Problem 1.5](../more-boards) lowers the extra allowance to 7 whenever both sides are at least 224.

On a board with one straight edge and no end in any other direction, every stack can hold exactly 66 tokens. The 8 by 33 wraparound board also splits into four stacks of 66.

## How to check

Run these in this folder. Both check the patterns and the number of cells left over. The second also builds a 283 by 379 board and replays every move.

    python3 check.py
    python3 check.py 283 379

## Files

- [check.py](check.py) reads the moves in [patterns.json](patterns.json).
- [king_boundary_is_bounded.lean](king_boundary_is_bounded.lean) proves the result for the board with one edge and the 22661 limit for finite boards. The note gives the written proof with 5191.

## Note and source

[Zenodo note](https://doi.org/10.5281/zenodo.25559991)

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
