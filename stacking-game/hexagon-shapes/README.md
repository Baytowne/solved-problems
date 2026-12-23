# 1.3 Shapes on a hexagonal grid

[All problems](../../README.md)

## Question

How many shapes on a hexagonal grid let you gather all the tokens into one stack?

## Answer

There are 16,974,721 shapes, ranging from 1 to 32 cells. Moving, rotating or reflecting a shape doesn't count as a new shape.

## How to check

Download `shape_lists.tar` (35 MB) from [Zenodo](https://doi.org/10.5281/zenodo.25556160) into this folder and run the list checker here.

    python3 check_lists.py shape_lists.tar counts.csv

To count the shapes again, use a C++17 compiler. The forward program merges stacks. The backward program reverses the moves for one size, here 16 cells. For 32 cells, compile it with `-DBIG` and run it with 32 instead of 16.

    c++ -O3 -std=c++17 -o forward count_forward.cpp && ./forward 64
    c++ -O3 -std=c++17 -o backward count_backward.cpp && ./backward 16

## Files

- [counts.csv](counts.csv) gives the count for each size.
- [check_lists.py](check_lists.py) checks the counts and looks for duplicates. It checks connectivity and the shape encoding for every shape up to 13 cells and one in 500 above that.
- [count_forward.cpp](count_forward.cpp) and [count_backward.cpp](count_backward.cpp) count shapes independently.

## Note and source

[Zenodo note and shape lists](https://doi.org/10.5281/zenodo.25556160)

Hervé Hocquard, [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412)
