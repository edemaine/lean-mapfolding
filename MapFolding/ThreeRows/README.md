# Three-row map folding

This directory contains the part of **Nazeeh Abdul-Hadi’s**
[open-mathematics](https://github.com/nazeeh111/open-mathematics/tree/672e256981ede99f43e0b13ba9dd42ecacffd1f3/problems/09-map-folding)
development used in the [joint classification](../Classification.lean).
We ported it from Lean 4.19.0 to [Lean 4.37.0-rc2](../../lean-toolchain).
The source revision is `672e256981ede99f43e0b13ba9dd42ecacffd1f3`,
under `problems/09-map-folding`.

## How the reduction fits together

1. [Triples.lean](../Complexity/Triples.lean) reduces cslib-frontier’s
   3SAT to the [literal triples](SparseNames.lean) used by the construction.
2. [ThreeRowReduction.lean](ThreeRowReduction.lean) proves that the formula
   is satisfiable exactly when its three-row map folds.
3. [UniformReduction.lean](UniformReduction.lean) gives bounded expressions
   for the crease labels. [ThreeRowTime.lean](../Complexity/ThreeRowTime.lean)
   uses them to write the [shared rectangular encoding](../Common/Input.lean)
   in polynomial time on a multitape Turing machine.

## Changes for this project

- We retained the geometric reduction and ported its proofs to Lean 4.37.
  The shared encoding and NP verifier replace the original interleaved
  bit string and its witness checker. [BoundedTime.lean](../Complexity/BoundedTime.lean)
  proves polynomial time directly for [expression evaluation](BoundedCode.lean)
  using cslib-frontier, so the separate cost model is unnecessary.
- The original `MapFolding.lean` is now [ThreeRowOriginal.lean](ThreeRowOriginal.lean).
  Its namespace changed to `ThreeRowOriginal` to avoid a collision with
  the two-row model. [ThreeRows.lean](../Common/ThreeRows.lean) proves
  that its notion of foldability agrees with the shared grid and that
  the two rank checkers agree on each certificate. The three-row reduction
  uses the [shared construction of ranks](../Common/Ranking.lean) to turn
  a layer order into a certificate.
- [GridReduction.lean](GridReduction.lean) applies the [projection theorem](Projection.lean)
  directly to the local windows and boundary paths of the constructed map.
  We omitted the alternative proof for maps specified by abstract cell indices.
- Each of `TransferEast` and `TransferWest` imports three smaller modules
  with three certificates each. This limits peak memory during checking.
- [OrderTactic.lean](OrderTactic.lean) reads the [certificates](Certificates/)
  relative to the source file. It constructs proof terms that Lean checks
  against the order problems in [GridWindows.lean](GridWindows.lean).

## Certificates

The 29 order certificates cover the original construction. The joint
paper uses modified comparison blocks with separate finite checks.
The files here suffice to build the three-row proof with Lake. No SAT
solver or checkout of the original repository is needed.

To reproduce the certificate files from the source revision, run the
following in its `problems/09-map-folding/reduction` directory.

```sh
python -B check_proofs.py --emit .proofs
```

The generator checks `proofs.gz` using `blocks.py` and `local.py`.
We kept the `.ord` files from `.proofs` with LF line endings. The
[verification command](../../checks/classification.py) checks their
combined digest even on incremental builds. See the [verification
guide](../Common/README.md) for the full build and kernel replay.
