# Rectangular maps

[Project overview](../../README.md) · [Joint classification](../Classification.lean)

[Grid.lean](Grid.lean) defines the static model for any height and width.
[Ranking.lean](Ranking.lean) proves that a strict total order of cells
exists exactly when a bounded ranking passes the executable checker.
The dimensions in this library count cells, including the first column.
A true label denotes a mountain.

## Connecting the two developments

[TwoRows.lean](TwoRows.lean) converts assignments in both directions
and proves validity of the same ranking and equivalence of foldability.
[ThreeRows.lean](ThreeRows.lean) does the same for
[Nazeeh Abdul-Hadi’s three-row model](../ThreeRows/ThreeRowOriginal.lean).
It also preserves each individual strict order. Both specialized models
originally called their cell type `MapFolding.Cell`. The [Lean 4.37
port](../ThreeRows/README.md) uses `ThreeRowOriginal.Cell` for the
three-row model, so we can import both definitions together.

Run these checks from the project root.

```sh
python -B checks/build.py +MapFolding.Common.TwoRows:olean +MapFolding.Common.ThreeRows:olean
```

## Fixed-height complexity

[Input.lean](Input.lean) defines `language m`. An input consists of the
width in unary and a framed list of Boolean labels. Horizontal creases
come first, followed by vertical creases, both in row-major order.
Zero dimensions and incorrect label counts are rejected.

[The classification module](../Classification.lean) proves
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
lists of three-literal clauses. [TapeTime.lean](../Complexity/TapeTime.lean)
keeps sparse names binary, comparing names without looping up to their
values. [BoundedTime.lean](../Complexity/BoundedTime.lean) proves by structural
induction that each fixed expression of the upstream construction runs
in polynomial time. A bounded sum concatenates unary lists and reads
their total length.

[ThreeRowTime.lean](../Complexity/ThreeRowTime.lean) uses the expressions
for width and individual creases to write the shared grid directly.
It transfers the upstream correctness proof and applies the polynomial
[row extension](../Complexity/Pad.lean). The resulting theorem is
`ThreeRows.Bounded.mapFolding_npComplete`. Its only hypothesis is
`3 ≤ m`.

### Reproduce the joint check

```sh
python -B checks/build.py +MapFolding.Abstract:olean
python -B checks/classification.py
```

The first command builds the [formal abstract](../Abstract.lean) and its
dependencies, including the three-row proof and its
[29 certificates](../ThreeRows/Certificates/). The second verifies their
combined SHA-256 digest and [checks the theorem](../../checks/Classification.lean).
It rejects unexpected axioms and follows the definitions in the theorem
statement to make sure only the proof refers to the implementation.
Both commands work without a checkout of the original three-row repository.

To replay the local library in the kernel separately after the Lake
build, run

```sh
lake env lean -j1 -M2048 --run checks/Replay.lean MapFolding.Abstract
```

The replay checks both reductions, the joint classification and the abstract.
To stay within the memory limit, it runs four large groups of finite
checks in separate Lean processes, one at a time. Each starts with only
external libraries. The final pass can import a project module only if
an earlier pass checked it successfully. The replay excludes unsafe and
partial declarations.
