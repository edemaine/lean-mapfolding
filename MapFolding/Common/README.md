# Rectangular maps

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

This checks the stack definitions and certificates. Transferring a
complexity theorem also requires a proof about the input encoding and
a polynomial-time reduction in the chosen machine model.
