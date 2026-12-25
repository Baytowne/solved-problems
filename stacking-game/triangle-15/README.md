# 1.2 The triangle conjecture

[All problems](../../README.md)

[Read the illustrated explanation](https://bayuniverse.com/research/total-acquisition-game). [Problem 1.6](../large-triangles) shows why the formula also fails for every triangle with at least 391 rows.

## Question

Does the formula in Conjecture 5.21 give the fewest stacks for a triangle with 15 rows?

## Answer

No. The formula gives 34 stacks, but the exact answer is 33. [Problem 1.5](../more-boards) gives four larger triangles that also beat the formula, and [problem 1.6](../large-triangles) shows that it fails for every large triangle.

For 13 rows, the paper left two possibilities, 25 or 26 stacks. The answer is exactly 26.

The 18 by 18 chessboard needs exactly 5 stacks, using the paper's limit of 66 tokens per stack.

## How to check

Run these here to replay the 15-row solution, rule out 25 stacks for 13 rows and replay the chessboard solution.

    python3 check_t15.py
    python3 check_t13.py t13_proof.jsonl 13 25
    python3 check_chessboard.py chessboard_18.txt

## Files

- [check_t15.py](check_t15.py) reads [T15_33.json](T15_33.json). [triangle_15_in_33.lean](triangle_15_in_33.lean) proves that 33 stacks suffice. [triangle_15_needs_exactly_33.lean](triangle_15_needs_exactly_33.lean), added after the note, also rules out 32.
- [check_t13.py](check_t13.py) checks [t13_proof.jsonl](t13_proof.jsonl) using [tri.py](tri.py). The 13-row proof is not in Lean.
- [check_chessboard.py](check_chessboard.py) reads [chessboard_18.txt](chessboard_18.txt). [chessboard_18_in_5.lean](chessboard_18_in_5.lean) proves the exact answer.

## Note and source

[Zenodo note](https://doi.org/10.5281/zenodo.25555484)

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
