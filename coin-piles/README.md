# 4.1 Adding a move that takes from every pile

[All problems](../README.md)

## Question

There are n piles of coins. A move takes one coin from each of k piles, and a player who can't move loses. Now also allow a move that takes one coin from all n piles.

For which k and n, with 1 < k < n, does every losing position of the new game also lose in the old one? A losing position is one where the player about to move can't win.

## A four-pile example

Start with 1, 2, 2 and 4 coins and take from two piles per turn. Taking from the two piles of size 2 leaves 1, 1, 1 and 4. Whatever the other player does, you can use the remaining single coins on your next turn and leave one nonempty pile.

Allow a move from all four piles and the other player can immediately leave 0, 0, 0 and 3. Here are all the openings up to reordering, with one winning reply to each.

| After the first move | After the reply |
|---|---|
| 0, 1, 1, 3 | 0, 0, 0, 3 |
| 0, 1, 2, 4 | 0, 0, 2, 3 |
| 0, 2, 2, 3 | 0, 1, 2, 2 |
| 1, 1, 1, 4 | 0, 0, 0, 3 |
| 1, 1, 2, 3 | 0, 0, 2, 3 |

Each reply ends the game or leaves exactly two more turns.

## Answer

Only when k = n - 1, and for (n, k) = (5, 2) and (6, 2). Dufour and Heubach proved the case k = n - 1.

For every other pair, [PROOF.md](PROOF.md) gives a position that loses in the new game but wins in the old one. Some ranges are proved by hand. The rest use two solvers, Z3 and cvc5, which read the same translation of the game. My search for earlier work was short.

## How to check

This plays the games directly and needs only Python 3. It takes about 75 seconds.

    python3 check_witnesses.py

The solver parts were tested with Python 3.9, z3-solver 5.5.0.0 and cvc5 1.5.0.

    python3 -m venv venv
    venv/bin/pip install -r requirements.txt
    venv/bin/python solver/tall.py z3
    venv/bin/python solver/tall.py cvc5
    venv/bin/python solver/small_cases.py z3
    venv/bin/python solver/small_cases.py cvc5
    venv/bin/python solver/families.py z3
    venv/bin/python solver/families.py cvc5
    venv/bin/python solver/n3k.py smt
    venv/bin/python solver/n3k_cvc5.py smt

Each script should end with `0 open`. The last one took 8 minutes on a desktop computer and `n3k.py` took 100 seconds. The others take under 40 seconds each. `n3k.py` writes 120 MB to `smt`.

## Files

- [PROOF.md](PROOF.md) has the full proof.
- [check_witnesses.py](check_witnesses.py) plays the games from the rules.
- [solver](solver) has the solver checks and the data they use.

## Note and source

No note yet.

Matthieu Dufour and Silvia Heubach, [arXiv:2404.06608](https://arxiv.org/abs/2404.06608), Open Problem 5. Published in INTEGERS 26 (2026), #G3.
