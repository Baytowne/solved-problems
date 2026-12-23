# 1.8 Three hexagonal boards

[All problems](../../README.md)

## Question

Can the 8 by 11, 9 by 9 and 9 by 10 hexagonal boards be done in 3 stacks? The paper left all three undecided (Question 6).

## Answer

No. Each needs exactly 4.

## How to check

Run this command here to replay the 4-stack solutions.

    python3 check.py

Two programs show that 3 stacks are not enough. Each lists the possible sets of three end cells, then has a solver rule them out one by one. You need Python 3 and a C++17 compiler.

    python3 -m venv venv
    venv/bin/pip install -r requirements.txt
    c++ -O2 -std=c++17 -o roots_b roots_b.cpp
    venv/bin/python search.py a 8 11 8
    venv/bin/python search.py b 8 11 8

The numbers are the two sides of the board and how many processes to run. Use `9 9` and `9 10` for the other boards. Each run should end with `3 stacks are not enough`.

| Board | Cases in a | Cases in b |
|---|---|---|
| 8 by 11 | 97 | 89 |
| 9 by 9 | 66 | 64 |
| 9 by 10 | 8 | 8 |

With 8 processes on my Mac, program a took under 15 seconds per board and program b took up to 5 minutes. As a test, `8 10` should end with `3 stacks work`.

Both programs rely on Hocquard's proof that a stack here can hold at most 32 tokens (Theorem 6.1). They share no search code, but Claude wrote both and both use the solver CaDiCaL.

## Files

- [HP_8_11_4.json](HP_8_11_4.json), [HP_9_9_4.json](HP_9_9_4.json) and [HP_9_10_4.json](HP_9_10_4.json) hold the moves.
- [check.py](check.py) replays them.
- [search.py](search.py) runs either program.
- [roots_a.py](roots_a.py) and [encode_a.py](encode_a.py) are program a.
- [roots_b.cpp](roots_b.cpp) and [encode_b.py](encode_b.py) are program b.
- [logs](logs) has the output of my runs.

## Note and source

No note yet.

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
