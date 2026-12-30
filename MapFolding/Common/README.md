# Rectangular maps

[Project overview](../../README.md) · [Joint classification](../../checks/Classification.lean)

[Grid.lean](Grid.lean) defines the static model for any height and width.
[Ranking.lean](Ranking.lean) proves that a strict total order of cells
exists exactly when a bounded ranking passes the executable checker.
The dimensions in this library count cells, including the first column.
A true label denotes a mountain.

## Connecting the two developments

[TwoRows.lean](TwoRows.lean) converts assignments in both directions
and proves validity of the same ranking and equivalence of foldability.
[ThreeRows.lean](../../checks/ThreeRows.lean) does the same for
[Nazeeh Abdul-Hadi's original definitions](https://github.com/nazeeh111/open-mathematics/blob/672e256981ede99f43e0b13ba9dd42ecacffd1f3/problems/09-map-folding/lean/MapFolding.lean).
It also preserves each individual strict order.

Run these checks from the project root.

```sh
python -B checks/build.py +MapFolding.Common.TwoRows:olean
python -B checks/three_rows.py
```

Both specialized developments declare `MapFolding.Cell` with different
heights. The three-row check therefore imports the original source in a
separate Lean process together with the same shared model. The script
checks the pinned file's SHA-256 and uses a temporary directory. Pass a
local copy of the original file as its argument to work offline.

## Fixed-height complexity

[Input.lean](Input.lean) defines `language m`. An input consists of the
width in unary and a framed list of Boolean labels. Horizontal creases
come first, followed by vertical creases, both in row-major order.
Zero dimensions and incorrect label counts are rejected.

[The joint check](../../checks/Classification.lean) proves
`MapFolding.Common.fixed_height_classification` in one Lean environment
using cslib-frontier's multi-tape machine definitions. For each positive
fixed height `m`, the language is in P for `m ≤ 2` and NP-complete for
`m ≥ 3`. The statement makes no assumption about whether P equals NP.

[Rectangle.lean](../Complexity/Rectangle.lean) also allows both dimensions
as unary inputs. It proves uniform NP membership by computing the list
of directed creases and checking a layer-order certificate. Prepending
a height of three to a fixed-height instance gives NP-hardness.
The joint theorem for this encoding is
`MapFolding.Common.rectangle_npComplete`.

### One row

Every assignment on a strip folds. [The induction](OneRow.lean) inserts
the last cell immediately above or below its neighbor. The new crease
spans consecutive ranks, so it cannot cross another crease.
The [decision procedure](../Complexity/OneRow.lean) only checks that the
width is positive and that there is one label per interior crease.

### Two-row reduction

[Junctions.lean](../Complexity/Junctions.lean) rejects malformed inputs
and even vertices and reads the compass word. For each possible opening,
[Candidates.lean](../Complexity/Candidates.lean) enumerates the possible
cuts. [Caps.lean](../Complexity/Caps.lean) checks whether a port can close
on its own. [Links.lean](../Complexity/Links.lean) checks whether two
ports can join. [Assemble.lean](../Complexity/Assemble.lean) combines
these tests with separation and station coverage.

Each opening has its own Horn rules and a clause denying acceptance.
[Combine.lean](../Complexity/Combine.lean) gives openings disjoint
variables, so the resulting formula is unsatisfiable exactly when at
least one opening succeeds. Malformed inputs produce the satisfiable
empty formula. [TwoRows.lean](../Complexity/TwoRows.lean) proves
correctness of the resulting Boolean decision procedure.

[Classification.lean](../Classification.lean) proves the entire
compilation polynomial-time, including generation of candidates,
the local tests, and the encoding of clauses. The theorem
`MapFolding.Common.twoRows_mem_P` uses closure of P under complement
and the library's Horn SAT theorem. `decideTwoRows_poly` certifies the
executable solver itself. The separate degree-nine bound for the cached
algorithm uses a different cost model.

### Three-row reduction

[Triples.lean](../Complexity/Triples.lean) turns cslib-frontier's 3SAT into
lists of three-literal clauses. [TapeTime.lean](../../checks/TapeTime.lean)
keeps sparse names binary, comparing names without looping up to their
values. [BoundedTime.lean](../../checks/BoundedTime.lean) proves by structural
induction that each fixed expression of the upstream construction runs
in polynomial time. A bounded sum concatenates unary lists and reads
their total length.

[ThreeRowTime.lean](../../checks/ThreeRowTime.lean) uses the expressions
for width and individual creases to write the shared grid directly.
It transfers the upstream correctness proof and applies the polynomial
[row extension](../Complexity/Pad.lean). The resulting theorem is
`ThreeRows.Bounded.mapFolding_npComplete`. Its only hypothesis is
`3 ≤ m`.

### Reproduce the joint check

```sh
python -B checks/build.py +MapFolding.Classification:olean
python -B checks/classification.py
```

The second command downloads the required Lean modules, certificate
generator, and proof traces at the pinned revision. For offline use,
give it a local `problems/09-map-folding` directory at that revision.
It verifies the combined SHA-256 before executing the generator, then
builds the external proof in a temporary directory. The driver lists
the proof edits for the [pinned Lean version](../../lean-toolchain),
splits the large order certificates into
smaller modules, and renames the upstream namespace to `ThreeRowOriginal`
to avoid the conflicting `Cell` definitions. It prints the axioms used
by the final theorems.

To replay the local library in the kernel separately after the Lake
build, run

```sh
lake env lean -j1 -M2048 --run checks/Replay.lean MapFolding.Classification
```

This rechecks the local logical declarations over the imported libraries.
It excludes unsafe and partial declarations. The joint check above
additionally builds the three-row proof and checks the combined theorem.
