# 2.1 Possible scores for second place

[All problems](../README.md)

## Question

Voters with different weights rank three options. First place scores 1, second scores s and third scores 0. Ties go to the first option in order.

Fix a table that gives the winner for every set of rankings. If you can adjust the weights, do the values of s that produce that table always form one unbroken range?

## Answer

They do for three voters. Four voters is still open. With five or more voters, the range can have a gap.

One table for five voters works at s = 62/251 and s = 50/199. No weights give that table at s = 1/4, which lies between those values. Adding voters with weight 0 extends the example to any larger number of voters.

## How to check

Run this command here to compare the winners at the two working scores for all 7,776 sets of rankings. Look for `same table: True`.

    python3 check.py

## Files

- [check.py](check.py) also prints the score differences for four sets of rankings at s = 1/4 and their weighted sum.
- [committee.lean](committee.lean) proves the result for every number of voters from five up.

## Note and source

No note yet.

Sascha Kurz, [Weighted scoring committees with three alternatives](https://arxiv.org/abs/2612.34911), Section 6
