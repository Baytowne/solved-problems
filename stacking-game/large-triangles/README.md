# 1.6 Large triangles

[All problems](../../README.md)

## Question

Does the formula in Conjecture 5.21 hold for large triangles? [Problem 1.2](../triangle-15) shows that it fails for 15 rows.

## Answer

No. It fails for every triangle with 391 or more rows.

For n rows, the formula grows like n²/8 + n/4. The true answer is n²/8 + n/8 plus or minus a fixed amount. For every n of at least 72, n(n+1)/8 + 51.75 stacks are enough. For every n of at least 24, you need at least (n² + n + 24)/8.

The formula also fails at these sizes. I don't know if these solutions are the best possible.

| Rows | Stacks used | Formula |
|---|---|---|
| 18 | 46 | 47 |
| 19 | 51 | 52 |
| 20 | 56 | 57 |
| 22 | 67 | 68 |
| 23 | 73 | 74 |
| 24 | 79 | 80 |
| 85 | 924 | 926 |

## How to check

Run these here. The first checks the computer part of the proof. The second replays one of the solutions in `moves`.

    python3 check.py
    python3 replay.py moves/T24_79.json

For the lower limit, use a C++17 compiler. Both runs should print `IMPOSSIBLE`.

    c++ -O2 -std=c++17 -o lower lower_bound.cpp
    ./lower 5 2
    ./lower 11 3

## Files

- [PROOF.md](PROOF.md) is the written proof. It has not been checked in Lean.
- [check.py](check.py) reads the patterns in [data.json](data.json).
- [lower_bound.cpp](lower_bound.cpp) checks the corners.
- [moves](moves) holds the solutions, and [replay.py](replay.py) replays them.

## Note and source

No note yet.

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
