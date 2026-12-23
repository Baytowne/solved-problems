# Solved problems

Open math problems I've worked on, with the solutions and programs to check them yourself.

| Problem | Result | Note |
|---|---|---|
| [Five undecided boards](stacking-game/five-boards) | All five settled | [10.5281/zenodo.25554621](https://doi.org/10.5281/zenodo.25554621) |
| [The triangle conjecture](stacking-game/triangle-15) | False at 15 rows | [10.5281/zenodo.25555484](https://doi.org/10.5281/zenodo.25555484) |
| [Hexagon shapes one stack can gather](stacking-game/hexagon-shapes) | 16,974,721 shapes | [10.5281/zenodo.25556160](https://doi.org/10.5281/zenodo.25556160) |
| [Large chessboards](stacking-game/large-chessboards) | Waste stays under a fixed limit | [10.5281/zenodo.25559991](https://doi.org/10.5281/zenodo.25559991) |
| [More boards](stacking-game/more-boards) | 11 chessboards and 4 triangles | |
| [Voting committees](voting-committees) | The range can have a gap with 5 or more voters | |

The first five come from Hervé Hocquard's paper [How many stacks? Total acquisition on four planar lattices](https://arxiv.org/abs/2612.32412). Every cell of a board starts with one token. A move takes a whole stack onto a neighboring stack that is at least as tall. The goal is to finish with as few stacks as possible.

Where there is a Zenodo note, it is the official version. The solutions, proofs and programs were made by Claude (Anthropic) working at my direction. None of this has been peer reviewed.

The checkers need only Python 3. The `.lean` files need Lean 4 with Mathlib.

Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
