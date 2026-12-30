# From drawings to stacks and back

[The illustrated proof](Proof.md) explains the equivalence for two rows.
This guide locates the two constructions in Lean and shows how to run
the experiments that led to the choice of stack.

Both directions are proved. The [main theorem](MapFolding/Correctness.lean),
`flatFoldable_iff_decoded_diagram`, says that a map folds exactly when
decoding succeeds and the resulting word has a checked ray diagram.

## Drawing to stack

Imagine sweeping a vertical line across a drawing. Each horizontal gap
meets the sweep line over an interval of time. During that interval its
two walls occupy positions in the layer order. A gap that leaves the
sweep line can still constrain the order of walls that arrive later.

The sweep reserves space for these later walls. In the
[NENSWENES example](MapFolding/SweepExamples.lean), a single south
marker at $x=1$ opens a reservation. Three north markers move together
at $x=6$, but only the highest is visible from the ceiling at height 4.
The two events balance at that ceiling even though they move different
numbers of walls.

| Step | Lean proof |
| --- | --- |
| Reverse a batch of walls and check its links | [SweepMirror](MapFolding/SweepMirror.lean), [SweepBatch](MapFolding/SweepBatch.lean) |
| Preserve earlier junctions as the sweep advances | [SweepProgress](MapFolding/SweepProgress.lean) |
| Discard reservations and compress the occupied positions to ranks | [SweepRead](MapFolding/SweepRead.lean) |
| Prove that a higher gap contains a lower one whenever their horizontal interiors overlap | [`Scene.compatible`](MapFolding/SweepExecution.lean) |

The Python implementation [`sweep(runs)`](sweep.py) takes a checked
drawing in traversal order. Each run gives its start, finish, height
and list of ray positions and directions. The function returns ranks
in the two original rows, with rank zero at the bottom. Run the
[examples and regression tests](test_sweep.py) from the project root.

```sh
python -B -m unittest test_sweep
```

## Stack to drawing

A foldable word may have several layer orders. Only one of them needs
to yield a drawing. For a reduced word, first minimize the number of
split pairs of rays. Among ties, minimize the number of tunnel
containments. [PackedBranch](MapFolding/PackedBranch.lean) gives the
two properties used in the proof. No exchange can decrease the split
count, and no exchange can remove containments without adding any.

The main obstacle is a fork. Two branches of nested rays could force
incompatible horizontal coordinates. Section 6 of the illustrated proof
rules this out by induction from outer tunnels to inner ones.

| Step | Lean proof |
| --- | --- |
| Transfer the ordering of exits across a turn | [PackedOuterChain](MapFolding/PackedOuterChain.lean) |
| Locate the possible branching gates | [PackedInnerPeaks](MapFolding/PackedInnerPeaks.lean), [PackedBranchChains](MapFolding/PackedBranchChains.lean) |
| Move a block of visits to remove a containment | [PackedTurnMove](MapFolding/PackedTurnMove.lean), [PackedTurnEvent](MapFolding/PackedTurnEvent.lean) |
| Count visits by parity to rule out branching | [PackedContactTwoRoots](MapFolding/PackedContactTwoRoots.lean), [PackedPeakLabels](MapFolding/PackedPeakLabels.lean) |
| Complete the induction | [`forkFree_of_minimum`](MapFolding/PackedClear.lean) |
| Obtain horizontal spans by counting leaves of the containment forest | [PackedLeaves](MapFolding/PackedLeaves.lean), [PackedBalance](MapFolding/PackedBalance.lean) |

[PackedCompleteness](MapFolding/PackedCompleteness.lean) puts the steps
together. For a reduced word, `drawing_of_minimum` separates coincident
stations and chooses heights. The theorem `solveAssignment_complete`
then handles arbitrary foldable assignments, including words simplified
by preprocessing.

## What if we minimize containments first?

The opposite order of minimization leads to two stronger questions.
Neither is needed for completeness.

1. Does **some** stack with the fewest containments admit a
   [placement](MapFolding/SweepStack.lean) of the word points?
2. Among those stacks, minimize splits to break ties. Does **every**
   remaining stack satisfy the five span conditions with coordinates
   given by the leaf counts?

Try the example from Section 4 of the proof.

```sh
python -B placement.py NWNENWN
```

The [enumerator](placement.py) groups stacks by containment count and
whether they admit a placement. The minimum is eight containments.
Five of the seven minimizing stacks admit placements and two do not.
Thus an arbitrary minimum need not work, even when a good one exists.

The following experiments insert one to four letters into **NWNENWN**.
They keep the initial N, require a final ray and exclude EE, WW and EW.

```sh
python -B placement.py --extensions
python -B placement.py --leaves
python -B placement.py --cuts
```

The first two commands test questions 1 and 2 respectively. Of 5,914
words, 2,903 had a stack. Neither test found a counterexample.
The third command compares tests for forks and searches for exchanges
that improve a stack.

## Testing the split count alone

The [C++ search](check_forks.cpp) asks whether minimizing splits alone
can leave a fork. It inserts one pair of walls at a time. Insertion
preserves existing splits, so a partial order whose split count already
exceeds the best complete count can be discarded.

```sh
g++ -std=c++17 -O3 check_forks.cpp -o /tmp/check_forks
/tmp/check_forks 14
/tmp/check_forks 14 --cuts
```

For lengths 3 through 14 with the same endpoint and adjacent-letter
restrictions, 3,914,115 of 6,926,694 words had a stack. The search
found no fork in a minimum-split stack. The `--cuts` variant checks
whether such a stack spans every junction. These are finite tests.
Use `--words` to supply whitespace-separated words on standard input.
