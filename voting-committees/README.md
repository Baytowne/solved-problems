# Voting committees

Voters with different weights rank three options. First place scores 1, second scores s and third scores 0. Ties go to the first option in order.

Take a fixed table saying which option wins for every set of rankings. [Weighted scoring committees with three alternatives](https://arxiv.org/abs/2612.34911) by Sascha Kurz asks if the values of s that can give that table always form one unbroken range (Section 6). They do for three voters.

They don't for five or more. One table with five voters works at s = 62/251 and at s = 50/199, but not at s = 1/4, which is between them. Voters with weight 0 extend it to any larger number. Four voters is still open.

    python3 check.py

This checks the five-voter table on all 7776 sets of rankings. `committee.lean` proves the result for every number of voters from five up.
