# Superpermutations on 12, 13 and 14 symbols

Each row shows one of my words and the record it set. Bruno Bucciotti later improved all three lengths with [W-0423](https://superpermutations.com/w/W-0423) on 12 symbols, [W-0424](https://superpermutations.com/w/W-0424) on 13 and [W-0421](https://superpermutations.com/w/W-0421) on 14. The previous column links to the word it beat, which may differ from the construction it started from. Dates follow the Almanac (UTC).

| Word | Dec 2026 | Symbols | Letters | Previous | Saved | File |
|---|---|---|---|---|---|---|
| [W-0401](https://superpermutations.com/w/W-0401) | 24 | 14 | 93,903,135,806 | [W-0393](https://superpermutations.com/w/W-0393) | 30 | [Detour](W-0401.detour) |
| [W-0402](https://superpermutations.com/w/W-0402) | 24 | 12 | 522,724,214 | [W-0383](https://superpermutations.com/w/W-0383) | 59 | [Detour](W-0402.detour) |
| [W-0403](https://superpermutations.com/w/W-0403) | 24 | 12 | 522,723,929 | [W-0402](https://superpermutations.com/w/W-0402) | 285 | [Detour](W-0403.detour) |
| [W-0406](https://superpermutations.com/w/W-0406) | 24 | 14 | 93,903,126,078 | [W-0401](https://superpermutations.com/w/W-0401) | 9,728 | [Detour](W-0406.detour) |
| [W-0407](https://superpermutations.com/w/W-0407) | 24 | 13 | 6,747,666,808 | [W-0384](https://superpermutations.com/w/W-0384) | 45 | [Detour](W-0407.detour) |
| [W-0408](https://superpermutations.com/w/W-0408) | 24 | 12 | 522,723,796 | [W-0405](https://superpermutations.com/w/W-0405) | 78 | [Detour](W-0408.detour) |
| [W-0410](https://superpermutations.com/w/W-0410) | 25 | 12 | 522,723,534 | [W-0409](https://superpermutations.com/w/W-0409) | 235 | [Detour](W-0410.detour) |
| [W-0411](https://superpermutations.com/w/W-0411) | 25 | 13 | 6,747,666,721 | [W-0407](https://superpermutations.com/w/W-0407) | 87 | [Detour](W-0411.detour) |
| [W-0412](https://superpermutations.com/w/W-0412) | 25 | 14 | 93,903,125,110 | [W-0406](https://superpermutations.com/w/W-0406) | 968 | [Detour](W-0412.detour) |
| [W-0413](https://superpermutations.com/w/W-0413) | 25 | 14 | 93,903,123,423 | [W-0412](https://superpermutations.com/w/W-0412) | 1,687 | [Detour](W-0413.detour) |

The Almanac keeps the full history for [12](https://superpermutations.com/n/12), [13](https://superpermutations.com/n/13) and [14](https://superpermutations.com/n/14) symbols. Each word gives an upper bound. The minimum length remains open for all three.

[Read the illustrated example](https://bayuniverse.com/research/superpermutations) for the difference between repeats and windows missing a symbol.

## How to check the counts

Open a word above and find the Windows table. Moving a window of width n along a word of length L gives L − n + 1 positions. Count the first occurrence of each permutation once, then add repeats and windows missing a symbol. For W-0412 the sum is 87,178,291,200 + 16,556,784 + 6,708,277,113 = 93,903,125,097. Add 13 to recover the length.

[The data](records.csv) come from those ten tables. This arithmetic checks consistency. It cannot tell whether the word actually contains every permutation. The linked Almanac entries report that check.

The eight additions are copies of the Almanac downloads. Run `shasum -a 256 -c SHA256SUMS` in this directory to check their bytes. See [W-0401](README.md) and [W-0402](W-0402.md) for the earlier files. Different encodings can represent the same word.

## How the constructions changed

[W-0402](W-0402.md) and W-0403 kept the exterior of [Jay Pantone’s W-0368](https://superpermutations.com/w/W-0368). A CP-SAT search started from the filling with charge 344 used for W-0402. It found one with charge 360 and only five closed trails instead of eleven. W-0403 uses 48 relabelled copies.

The trail construction follows Jay Pantone’s method. I adapted the slice and trail rules from Jakub Halfar’s `geng.py` and `gcore.py` and used his plan format. The join cost matches `dist()` in his `trailsearch.c`. Both builds used `gen12.py`, `geng.py` and `applyplan.py` from [Halfar’s repository](https://github.com/jhalfar/superpermutations) (Apache 2.0) and `detour_encode` from [jaishi17/superpermutations](https://github.com/jaishi17/superpermutations) (MIT).

W-0408 joined 48 closed walks to the exterior without adding letters. W-0410 beat W-0408 by 262 letters. Its record margin was 235 because Andrei Teodorescu had already saved 27 with W-0409.

For 12 symbols, W-0410 retained one filling from W-0408 and used a new one in 47 copies. Re-routing two rows at each join attached 95 closed walks without adding letters. Jakub Halfar’s [W-0405](https://superpermutations.com/w/W-0405) and Andrei Teodorescu’s [W-0404](https://superpermutations.com/w/W-0404) showed how to make those joins. The exterior goes back to Jay Pantone’s [W-0368](https://superpermutations.com/w/W-0368). Google OR-Tools CP-SAT found the new filling.

For 13 symbols, W-0411 changed 74 groups of 12 neighbouring blocks together. That let a walk in one block join a walk in the next. The search alternated Keld Helsgaun’s LKH-3 with a dynamic program that picked the cuts for a fixed order. W-0407 builds on Marin Kisic’s [W-0384](https://superpermutations.com/w/W-0384). The selection appears to follow Pantone’s [W-0369](https://superpermutations.com/w/W-0369), with Stefan Djokovic’s carrier and Halfar’s fillings.

For 14 symbols, W-0412 started from [W-0393](https://superpermutations.com/w/W-0393) by hrsk1234, via Kisic’s [W-0385](https://superpermutations.com/w/W-0385). The construction goes back to Pantone’s [W-0341](https://superpermutations.com/w/W-0341) and [W-0349](https://superpermutations.com/w/W-0349), with Djokovic’s carrier and fillings derived from Karl Mielnicki’s W-0303. Short exchanges merged closed walks. The search replaced the interiors of 36 blocks, then used minimum-cost flow in OR-Tools and moved pieces and cuts to shorten the joins. Earlier ordering work includes Djokovic’s [W-0201](https://superpermutations.com/w/W-0201) and Pantone’s [W-0211](https://superpermutations.com/w/W-0211).

For [W-0413](W-0413.md), the search skipped exchanges that touched 62 selected blocks. It could then replace the interiors of 61 blocks. Codex helped with verification and submission.

The programs adapt rules from `gcore.py` and `geng.py` in [Halfar’s repository](https://github.com/jhalfar/superpermutations) (Apache 2.0). Halfar describes optimizing cuts and credits Theo H. with independently finding the method. Claude (Anthropic) wrote and ran the custom search and checking programs at my direction.

Words by Ethan and table data from the [Superpermutation Almanac](https://superpermutations.com/) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The CSV reformats the counts and adds the previous record for each entry.
