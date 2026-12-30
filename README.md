# Map Folding Complexity in Lean

*Nazeeh Abdul-Hadi, Erik D. Demaine, Ryuhei Uehara, and Yushi Uno*

Can a rectangular map fold into a single square with a prescribed mountain
or valley fold at each unit crease? Jack Edmonds posed this problem in
August 1997. (Here we ask for an instantaneous folding, meaning a layer
order that respects the crease labels and avoids crossings on each side
of the square, not a continuous folding motion.)

The Lean 4 proofs accompanying *The Computational Complexity of Map Folding*
give the following classification.

| Rows | Result |
| --- | --- |
| One | Every assignment folds. |
| Two | Foldability is in P. |
| Any fixed number of rows at least three | Foldability is NP-complete. |
| Both dimensions given as input | Foldability is NP-complete. |

All four results use the [same rectangular grid](MapFolding/Common/Grid.lean)
and the multitape Turing machine model of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier).
We include [Nazeeh Abdul-Hadi’s three-row proof](MapFolding/ThreeRows/README.md),
ported from [open-mathematics](https://github.com/nazeeh111/open-mathematics/tree/672e256981ede99f43e0b13ba9dd42ecacffd1f3/problems/09-map-folding)
to Lean 4.37.
The paper’s revised comparison blocks have separate finite checks.

## Formal abstract

[Abstract.lean](MapFolding/Abstract.lean) states all four results in
`MapFolding.Abstract.mapFolding`. To check that the formalization captures
the intended problem and results, read the definitions and theorem statement
in that file. Lean verifies the proof through
[AbstractBridge.lean](MapFolding/AbstractBridge.lean) and the rest of the library.

## Illustrated guide to two rows

The guide follows a six-column map from its crease labels to a drawing
and then to a successful Horn derivation.

1. [The proof](Proof.md) shows how to pass between a layer order and a
   ray diagram. It explains why the choice of layer order matters.
2. [The algorithm](Algorithm.md) gives pseudocode for recognizing a
   diagram by Horn inference in $O(n^9)$ word-RAM time for $n$ columns.
3. [Comparison with Morgan](Morgan.md) describes the changes to the
   recurrence and ray matching in [Morgan’s thesis](https://erikdemaine.org/theses/tmorgan.pdf).

Run `python -B paper/build.py` to build `output/pdf/TwoRowMapFolding.pdf`
from these three files and the [figures](figures/). This requires Python
3.10+, Pandoc 3, Inkscape and LuaLaTeX with Libertinus and Inconsolata.

## Where to find the proofs

| Result | Lean declaration |
| --- | --- |
| Fixed-height classification | [`fixed_height_classification`](MapFolding/Classification.lean) |
| Both dimensions variable | [`rectangle_npComplete`](MapFolding/Classification.lean) |
| One-row decision | [`oneRow_mem_P`](MapFolding/Complexity/OneRow.lean) |
| Two-row decision in P | [`twoRows_mem_P`, `decideTwoRows_poly`](MapFolding/Classification.lean) |
| Three-row reduction and extra rows | [`mapFolding_npComplete`](MapFolding/Complexity/ThreeRowTime.lean) |
| Two-row drawing equivalence | [`flatFoldable_iff_decoded_diagram`](MapFolding/Correctness.lean) |
| Horn criterion | [`flatFoldable_iff_horn`](MapFolding/HornCorrectness.lean) |
| Cached solver with preprocessing | [`solveAssignmentFastWork_correct`](MapFolding/FastCorrectness.lean) |

The two-row machine proof constructs a Horn formula and proves polynomial
time without specifying a degree. A separate proof bounds the work of
the cached solver under the operation costs in the guide. The
[sweep and converse notes](Sweep.md) connect the geometric arguments
to their Lean modules and give reproducible experiments.

## Build and verify

From the project root with [Elan](https://github.com/leanprover/elan)
and Python installed, run

```sh
python -B checks/build.py +MapFolding.Abstract:olean
python -B checks/classification.py
```

The first command builds the formal abstract and its dependencies. Use
`import MapFolding.Abstract` to access the theorem in Lean. The second
checks the certificate digest and prints the axioms used by the proofs.
Once the Lean toolchain and Lake dependencies are installed, both commands
work offline. See the [verification guide](MapFolding/Common/README.md)
for the input encodings and reductions.

To replay the local library in Lean’s kernel over its external imports, run

```sh
lake env lean -j1 -M2048 --run checks/Replay.lean MapFolding.Abstract
```

The replay excludes unsafe and partial declarations. The joint theorems
use only `propext`, `Classical.choice` and `Quot.sound`.
Run `python -B checks/build.py` without a target for the full local library.
The wrapper uses one worker and a 2 GiB Lean limit for each project module.

## Try the two-row solver

After `python -B checks/build.py +MapFolding.FastSearch:olean`, try
these examples in Lean. Each letter gives the direction of the minority
crease at a junction. For an explicit assignment, `false` means valley.

```lean
import MapFolding.FastSearch

open MapFolding MapFolding.GluingCandidate

#eval solveWordFast [.east, .north, .west, .south]  -- true
#eval solveWordFast [.north, .east, .west, .south]  -- false

def allValleys : Assignment 2 := ⟨fun _ => false, fun _ _ => false⟩
#eval solveAssignmentFast allValleys                -- false
```

Preprocessing decides every map with at most five columns in linear time.
For a reduced word of length `k` that needs the full search, the strip
cache alone has `(k + 2)^4 * (4*k + 3)^2` Boolean entries.

The [worked example](checks/WorkedExample.lean) checks a four-candidate
witness for **NENWS** without building the full table. The
[small-input test](checks/check_small.py) compares the solver with
independent enumeration of layer orders on all 9,362 assignments of
widths one through five. Exactly 674 fold.

```sh
python -B checks/build.py +MapFolding.FastCost:olean +MapFolding.NenwsGluing:olean +MapFolding.Horn:olean
lake env lean -j1 -M2048 --run checks/WorkedExample.lean
lake env lean -j1 -M2048 --run checks/Small.lean | python -B checks/check_small.py
```
