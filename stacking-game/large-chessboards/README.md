# Large chessboards

- A board with one straight edge, endless in every other direction, splits completely into stacks of 66.
- An a by b board with a at least 263 and b at least 355 can be done in at most ab/66 + 5191 stacks.
- The 8 by 33 wraparound board splits into 4 stacks of 66.

Run these from this folder:

    python3 check.py
    python3 check.py 283 379

The first checks the patterns. The second also builds that board and replays every move. The written proof is in the note. `king_boundary_is_bounded.lean` proves both parts in Lean, with 22661 in place of 5191.

A later find lowers 5191 to 16. See [more boards](../more-boards).

Note: https://doi.org/10.5281/zenodo.25559991
