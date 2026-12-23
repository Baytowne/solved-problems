# The triangle conjecture

- The conjecture says a 15-row triangle needs 34 stacks. It can be done in 33, and that is the fewest possible.
- The 13-row triangle needs exactly 26 stacks. The paper left 25 or 26.
- The 18 by 18 chessboard can be done in 5 stacks, the fewest possible.

Run these from this folder:

    python3 check_t15.py
    python3 check_t13.py t13_proof.jsonl 13 25
    python3 check_chessboard.py chessboard_18.txt

The 15-row and 18 by 18 results are also in Lean. The 13-row proof is not. `triangle_15_needs_exactly_33.lean` proves that 32 stacks are not enough. It was added after the note.

Note: https://doi.org/10.5281/zenodo.25555484
