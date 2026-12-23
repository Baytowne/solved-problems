# Five undecided boards

- 19 by 19 chessboard: 6 stacks
- 20 by 20 chessboard: 7 stacks
- 22 by 22 chessboard: 8 stacks
- 23 by 23 chessboard: 9 stacks
- 11 by 18 wraparound chessboard: 3 stacks

These are the fewest possible, because the paper proves no stack can hold more than 66 tokens.

    python3 check.py boards.txt

The Lean files for 20 by 20 and 23 by 23 only prove that 7 and 9 stacks are enough. The other three prove the exact answer.

Note: https://doi.org/10.5281/zenodo.25554621
