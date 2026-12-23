# 1.1 Five undecided chessboards

[All problems](../../README.md)

## Question

How few stacks can you finish with on each of the five boards the paper left undecided?

## Answer

| Chessboard | Fewest stacks |
|---|---|
| 19 by 19 | 6 |
| 20 by 20 | 7 |
| 22 by 22 | 8 |
| 23 by 23 | 9 |
| 11 by 18 wraparound | 3 |

The paper proves that a stack holds at most 66 tokens. On each board, one fewer stack would leave too little room for all the tokens.

## How to check

Run this command here to replay the moves on all five boards.

    python3 check.py boards.txt

## Files

- [boards.txt](boards.txt) shows each move with an arrow. An `O` marks a final stack.
- [check.py](check.py) checks the moves and reports the minimum implied by the 66-token limit.
- The Lean proofs for [20 by 20](chessboard_20_in_7.lean) and [23 by 23](chessboard_23_in_9.lean) only show that 7 and 9 stacks are enough. Those for [19 by 19](chessboard_19_in_6.lean), [22 by 22](chessboard_22_in_8.lean) and [11 by 18](wraparound_11x18_in_3.lean) prove the exact answers.

## Note and source

[Zenodo note](https://doi.org/10.5281/zenodo.25554621)

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
