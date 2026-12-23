# More boards

Chessboards, all with the fewest stacks possible:

| Board | Stacks |
|---|---|
| 8 by 33 | 4 |
| 25 by 25 | 10 |
| 26 by 26 | 11 |
| 27 by 27 | 12 |
| 28 by 28 | 12 |
| 30 by 30 | 14 |
| 33 by 33 | 17 |
| 36 by 36 | 20 |
| 37 by 37 | 21 |
| 12 by 22 wraparound | 4 |
| 14 by 14 wraparound | 3 |

The 8 by 33 board splits into four full stacks of 66. Using it as a building block, every a by b board with both sides at least 224 can be done in at most ab/66 + 16 stacks. The [large chessboards](../large-chessboards) note has 5191 instead of 16.

Triangles that beat the formula in Conjecture 5.21:

| Rows | Stacks | Formula |
|---|---|---|
| 18 | 46 | 47 |
| 19 | 51 | 52 |
| 20 | 56 | 57 |
| 22 | 67 | 68 |

I don't know if these four are the best possible.

    python3 check.py
    python3 bound.py

The first replays every move. The second checks the ab/66 + 16 limit. `small` has the other boards it uses.
