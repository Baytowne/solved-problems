# Solved problems

Open math problems I've worked on. Each problem links to the files you can use to check the result.

## 1. Stacking game

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)

Each cell starts with one token. You can move a whole stack onto a neighboring stack at least as tall. The goal is to finish with as few stacks as possible. Hocquard proves that a chessboard stack can hold at most 66 tokens. So the number of cells divided by 66 is a lower limit on the number of stacks.

| No. | Problem | Result | Note |
|---|---|---|---|
| 1.1 | [Five undecided chessboards](stacking-game/five-boards) | The four square boards need 6, 7, 8 and 9 stacks. The wraparound board needs 3. | [Zenodo](https://doi.org/10.5281/zenodo.25554621) |
| 1.2 | [The triangle conjecture](stacking-game/triangle-15) | For 15 rows the formula gives 34 stacks. The exact answer is 33. | [Zenodo](https://doi.org/10.5281/zenodo.25555484) |
| 1.3 | [Shapes on a hexagonal grid](stacking-game/hexagon-shapes) | 16,974,721 shapes can form one stack, counting rotations and reflections as the same shape. | [Zenodo](https://doi.org/10.5281/zenodo.25556160) |
| 1.4 | [Large chessboards](stacking-game/large-chessboards) | The number of extra stacks above that lower limit stays bounded as the board grows. | [Zenodo](https://doi.org/10.5281/zenodo.25559991) |
| 1.5 | [Eleven chessboards and four larger triangles](stacking-game/more-boards) | Exact answers for 11 boards. The limit on extra stacks in [1.4](stacking-game/large-chessboards) drops to 7 for boards with both sides at least 224. Four triangles beat the formula in [1.2](stacking-game/triangle-15). | No note yet |
| 1.6 | [Large triangles](stacking-game/large-triangles) | The formula in [1.2](stacking-game/triangle-15) fails for every triangle with 391 or more rows. | No note yet |
| 1.7 | [Wraparound chessboards](stacking-game/wraparound-boards) | The expected formula fails for endlessly many boards that are 7 wide. | No note yet |
| 1.8 | [Three hexagonal boards](stacking-game/hexagon-boards) | The 8 by 11, 9 by 9 and 9 by 10 boards each need 4 stacks. | No note yet |
| 1.9 | [Exact answer for large chessboards](stacking-game/exact-chessboards) | If both sides are at least 291, the fewest stacks is the number of cells divided by 66, rounded up. | No note yet |

## 2. Voting committees

Sascha Kurz, [Weighted scoring committees with three alternatives](https://arxiv.org/abs/2612.34911), Section 6

Voters with different weights rank three options. First place scores 1 and third place scores 0. Which scores for second place keep the winner the same for every set of rankings if you can adjust the weights?

| No. | Problem | Result | Note |
|---|---|---|---|
| 2.1 | [Possible scores for second place](voting-committees) | The range can have a gap with five or more voters. With four it never does. | No note yet |

## 3. Sorting networks

Bert Dobbelaere, [Sorting networks optimized for worst case swap count](https://bertdobbelaere.github.io/sorting_networks_maxswaps.html)

A sorting network sorts any input with a fixed list of comparisons. His table lists networks that need few swaps in the worst case.

| No. | Problem | Result | Note |
|---|---|---|---|
| 3.1 | [Fewer swaps for 15 and 16 items](sorting-networks) | 40 swaps at worst for 15 items and 45 for 16. Not new: [Zeel (Kapersky1337) reported both first](https://github.com/bertdobbelaere/SorterHunter/issues/27). | None |

## 4. Coin piles

Matthieu Dufour and Silvia Heubach, [arXiv:2404.06608](https://arxiv.org/abs/2404.06608), Open Problem 5

Each move takes one coin from each of k of the n piles. A player who can't move loses.

| No. | Problem | Result | Note |
|---|---|---|---|
| 4.1 | [Adding a move that takes from every pile](coin-piles) | Every losing position still loses in the old game only when k = n - 1, and for 5 or 6 piles with k = 2. | No note yet |

## 5. Superpermutations

How short can a string be if it has to contain every ordering of a given set of symbols?

| No. | Problem | Result | Note |
|---|---|---|---|
| 5.1 | [A shorter superpermutation on 14 symbols](superpermutations) | 93,903,135,806 letters. Set the record on December 24, 2026 (UTC), 30 letters shorter than W-0393. | [W-0401](https://superpermutations.com/w/W-0401) |
| 5.2 | [A shorter superpermutation on 12 symbols](superpermutations/W-0402.md) | 522,724,214 letters. Set the record on December 24, 2026 (UTC), 59 letters shorter than W-0383. | [W-0402](https://superpermutations.com/w/W-0402) |
| 5.3 | [Record history for 12, 13 and 14 symbols](superpermutations/RECORDS.md) | Ten Almanac entries through December 25, 2026 (UTC), including the two above. | [W-0410](https://superpermutations.com/w/W-0410), [W-0411](https://superpermutations.com/w/W-0411), [W-0413](https://superpermutations.com/w/W-0413) |

## How to check

Run the commands in each problem's folder. The checkers need only Python 3. [1.3](stacking-game/hexagon-shapes), [1.6](stacking-game/large-triangles), [1.8](stacking-game/hexagon-boards), [1.9](stacking-game/exact-chessboards), [2.1](voting-committees) and [3.1](sorting-networks) also use a C++17 compiler. [1.8](stacking-game/hexagon-boards) also uses python-sat, and [4.1](coin-piles) uses Z3 and cvc5. The Lean proofs need Lean 4 with Mathlib.

## Write-ups

I wrote about [the stacking game](https://bayuniverse.com/research/total-acquisition-game), [the gap in second-place scores](https://bayuniverse.com/research/voting-committees) and [why a shorter word can have more repeats](https://bayuniverse.com/research/superpermutations). Each article links back to the relevant files here.

## Notes and review

Where there is a Zenodo note, it is the official version. None of this has been peer reviewed.

## AI credit

Claude (Anthropic) made the solutions, proofs and programs at my direction.

## Licence

[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
