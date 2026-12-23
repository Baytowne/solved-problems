# Large chessboards

- A board with one straight edge, endless in every other direction, splits completely into stacks of 66.
- An a by b board with a at least 263 and b at least 355 can be done in at most ab/66 + 5191 stacks.
- The 8 by 33 wraparound board splits into 4 stacks of 66.

Run these from this folder:

    python3 check.py
    python3 check.py 283 379

The first checks the patterns. The second also builds that board and replays every move. The written proof is in the note. It has not been checked in Lean.

Note: https://doi.org/10.5281/zenodo.25559991
