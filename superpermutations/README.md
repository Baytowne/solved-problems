# W-0401 · A superpermutation on 14 symbols

[Record history, files and counts for all three sizes](RECORDS.md) · [W-0402 on 12 symbols](W-0402.md)

On December 24, 2026 (UTC), the [Superpermutation Almanac](https://superpermutations.com/w/W-0401) verified my entry at **93,903,135,806 letters**. It shortened the previous record by 30 letters. The [history for 14 symbols](https://superpermutations.com/n/14) tracks later results. The minimum possible length remains an open question.

## How I saved 30 letters

ABC and BCA fit together as ABCA. They share BC, so adding the second arrangement costs just one letter.

I started with [W-0393](https://superpermutations.com/w/W-0393) by hrsk1234, who adapted [W-0385](https://superpermutations.com/w/W-0385) by Marin Kisic. Cutting wherever the next permutation cost four or more letters gave 545,651 pieces.

A simulated annealing search rearranged groups of pieces using 3-opt moves. Every piece kept its internal order. The cost of joining the pieces fell from 2,419,227 letters to 2,419,197.

## What the checks found

Reading 14 consecutive letters at every possible starting position gives these counts.

| Window type | Count |
|---|---:|
| First occurrence of each permutation | 87,178,291,200 |
| Extra occurrences | 4 |
| Windows missing at least one symbol | 6,724,844,589 |
| Total | 93,903,135,793 |

Two local programs independently counted all 14! permutations. The Almanac reports the same counts. Claude (Anthropic) wrote and ran the search and checking programs at my direction.

## Check the file

[W-0401.detour](W-0401.detour) contains the complete word in the Almanac’s [Detour format](https://superpermutations.com/docs/format). From this folder, compare it byte for byte with the [official download](https://superpermutations.com/w/W-0401/download).

```sh
curl -fsSL https://superpermutations.com/w/W-0401/download -o almanac.detour
cmp W-0401.detour almanac.detour
```

A successful comparison prints nothing. This checks file identity. The [Almanac entry](https://superpermutations.com/w/W-0401) gives the exhaustive coverage result.

SHA-256 of the Detour file

```text
9f14acec062f40d5cb9398f289b5a77b7e1ddb7ab4983198b77b5095562f351c
```

The word and its predecessors are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
