# Hexagon shapes one stack can gather

There are 16,974,721 shapes up to rotation and reflection, from 1 to 32 cells. `counts.csv` has the count at every size.

The full list of shapes (35 MB) is on Zenodo. Download `shape_lists.tar` from there into this folder, then:

    python3 check_lists.py shape_lists.tar counts.csv

To count them again:

    c++ -O3 -std=c++17 -o forward count_forward.cpp && ./forward 64
    c++ -O3 -std=c++17 -o backward count_backward.cpp && ./backward 16

The first builds shapes by merging stacks. The second plays the game backwards for one size. Compile it with `-DBIG` for size 32.

Note and shape lists: https://doi.org/10.5281/zenodo.25556160
