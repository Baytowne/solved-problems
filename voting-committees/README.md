# 2.1 Possible scores for second place

[All problems](../README.md)

[When a quarter point changes the vote](https://bayuniverse.com/research/voting-committees) explains why four elections suffice to rule out 1/4. [Download the weights](https://bayuniverse.com/research/data/voting-committees.csv) in the order used by `check.py`.

## Question

Voters with different weights rank three options. First place scores 1, second scores s and third scores 0. Ties go to the first option in order.

Fix a table that gives the winner for every set of rankings. If you can adjust the weights, do the values of s that produce that table always form one unbroken range?

## Answer

They do for three and four voters. With five or more voters, the range can have a gap. Kurz proved the case of three.

For four voters I checked all 6,518,216 tables by computer. That part is not checked by Lean.

One table for five voters works at s = 62/251 and s = 50/199. No weights give that table at s = 1/4, which lies between those values. Adding voters with weight 0 extends the example to any larger number of voters.

## How to check

Run this command here to compare the winners at the two working scores for all 7,776 sets of rankings. Look for `same table: True`.

    python3 check.py

The four-voter check needs a C++17 compiler. The two programs took 8 and 13 minutes on my Mac. Run this in [four-voters](four-voters):

    c++ -O3 -ffp-contract=off -std=c++17 -w -o events2 events2.cpp
    c++ -O3 -ffp-contract=off -std=c++17 -w -o life2 life2.cpp
    c++ -O3 -ffp-contract=off -std=c++17 -w -o cmp2 cmp2.cpp
    ./events2 e4.bin
    ./life2 l4.bin
    ./cmp2 e4.bin l4.bin

Look for `GAPS (suspects) 0`, `HOLES 0` and `IDENTICAL`.

## Files

- [check.py](check.py) also prints the score differences for four sets of rankings at s = 1/4 and their weighted sum.
- [committee.lean](committee.lean) proves the result for every number of voters from five up.
- [four-voters](four-voters) has the [proof](four-voters/PROOF.md) for four voters and two programs that check every table. They use different methods but share their arithmetic.

## Note and source

No note yet.

Sascha Kurz, [Weighted scoring committees with three alternatives](https://arxiv.org/abs/2612.34911), Section 6
