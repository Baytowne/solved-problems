# Proof

Write at(a, b) for the fewest stacks on an a by b chessboard, and c(a, b) = ceil(ab/66).

**Lower limit.** Hocquard proves that no chessboard stack can hold more than 66 tokens (Theorem 4.2). So at(a, b) >= c(a, b). This proof takes that theorem as given.

**Cutting.** If a board is cut into smaller boards, you can play each one on its own. So at(a, b) is at most the sum over the pieces.

**The table.** `replay.py` replays 56 small boards. Three of them have one cell to spare: 17 by 31 in 8 stacks, 25 by 29 in 11 and 23 by 43 in 15. `table.cpp` builds larger boards from these in two ways. One is a straight cut. The other is a pinwheel, where a board from the list sits in the middle and four boards go around it. The table gives:

1. at(a, b) = c(a, b) whenever 291 <= a, b <= 554.
2. at(a, 264) = 4a whenever 56 <= a <= 554.

**All sizes.** First, (2) holds for every a >= 291. Take off strips 264 rows high until between 291 and 554 rows are left. Each strip is 264 by 264, and copies of the 8 by 33 board fill it, since 8 and 33 both divide 264. The 8 by 33 board splits into four stacks of 66.

Now take any a, b >= 291. Write a = a' + 264i and b = b' + 264j with a' and b' between 291 and 554. Cut the board into one a' by b' board, j boards of a' by 264 and i boards of 264 by b. The last two kinds use exactly one stack per 66 cells by (2). So the total is

c(a', b') + (ab - a'b')/66 = c(a, b),

because ab - a'b' is a multiple of 66. This matches the lower limit. ∎
