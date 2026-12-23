# 3.1 Fewer swaps for 15 and 16 items

[All problems](../README.md)

## Question

A sorting network is a fixed list of comparisons that sorts any input. Each comparison swaps two items if they are in the wrong order. How low can the worst number of swaps go, using no more comparisons than the smallest known networks?

## Answer

These beat Bert Dobbelaere's public table. There are two networks for each size.

| Items | Comparisons | Layers | Worst swaps in the table | Worst swaps here |
|---|---|---|---|---|
| 15 | 56 | 10 | 41 | 40 |
| 16 | 60 | 10 | 46 | 45 |

I checked the table on December 23, 2026. Our average number of swaps is higher than the table's, about 22 against 21.5 for 15 items and 24.9 against 23.9 for 16. I don't know if 40 and 45 are the best possible.

One network for 15 items:

    [(0,12),(1,10),(2,14),(3,13),(4,6),(5,9),(7,8)]
    [(0,11),(1,7),(2,4),(3,5),(6,14),(8,10),(9,13)]
    [(0,3),(1,2),(4,8),(5,11),(6,7),(9,12),(10,14)]
    [(0,1),(2,5),(3,4),(6,9),(7,13),(8,11),(10,12)]
    [(1,3),(2,6),(4,7),(5,10),(8,9),(11,13),(12,14)]
    [(1,2),(3,6),(5,8),(7,10),(11,12),(13,14)]
    [(2,3),(4,6),(9,11),(12,13)]
    [(4,5),(6,8),(7,9),(10,11)]
    [(3,4),(5,6),(7,8),(9,10),(11,12)]
    [(6,7),(8,9)]

One network for 16 items:

    [(0,15),(1,13),(2,14),(3,4),(5,10),(6,9),(7,8),(11,12)]
    [(0,7),(1,11),(2,3),(4,14),(5,6),(8,15),(9,10),(12,13)]
    [(0,5),(1,2),(3,12),(4,11),(6,8),(7,9),(10,15),(13,14)]
    [(0,1),(2,7),(3,5),(4,6),(8,13),(9,12),(10,11),(14,15)]
    [(1,3),(2,4),(5,10),(6,9),(7,8),(11,14),(12,13)]
    [(1,2),(3,4),(5,7),(8,10),(11,12),(13,14)]
    [(2,3),(4,6),(9,11),(12,13)]
    [(4,5),(6,7),(8,9),(10,11)]
    [(3,4),(5,6),(7,8),(9,10),(11,12)]
    [(6,7),(8,9)]

## How to check

Run these here. You need Python 3 and a C++17 compiler.

    python3 check.py
    c++ -O2 -std=c++17 -o worst_case worst_case.cpp
    ./worst_case networks.txt

The first tests every input of 0s and 1s, which is enough to show that a network sorts. It also replays an input that uses all 40 or 45 swaps. The second shows that no input uses more.

## Files

- [networks.txt](networks.txt) has one network per line: items, worst swaps, number of comparisons, the comparisons, then a worst input.
- [check.py](check.py) and [worst_case.cpp](worst_case.cpp) are the checkers.

## Note and source

No note yet.

Bert Dobbelaere, [Sorting networks optimized for worst case swap count](https://bertdobbelaere.github.io/sorting_networks_maxswaps.html). The first network found for each size reorders the wires of the one in that table.
