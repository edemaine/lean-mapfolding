# Two-row map folding in Lean

This Lake project proves correctness of a polynomial-time algorithm for
static flat foldability of fully mountain–valley-labeled two-row maps.
It formalizes the gluing approach from Tom Morgan's
[Map Folding, §§1–4 and Appendix A](https://erikdemaine.org/theses/tmorgan.pdf)
and gives new proofs connecting ray diagrams and static stacks.

## Fixed-height complexity

[The joint theorem](checks/Classification.lean) classifies fully labeled
rectangular maps by their fixed number of rows. Folding is **in P for
one or two rows** and **NP-complete for three or more rows**. Both
parts use the same input encoding and cslib-frontier's multi-tape
machine model. See the [shared grid and replay instructions](MapFolding/Common/README.md).

The [two-row P proof](MapFolding/Classification.lean) is part of the
Lake library. The joint check also loads the pinned three-row proof
from open-mathematics.

## Illustrated guide

Read the guide here or build a single illustrated PDF locally.

- [The proof](Proof.md) explains the gap in the original equivalence,
  exhibits a folding of **ENWS**, and shows why deleting a marker between
  two unconstrained gaps can change the answer. It describes the sweep from drawings to stacks
  and the converse using a stack with the fewest split pairs.
- [The algorithm](Algorithm.md) gives pseudocode from the crease labels to
  the Boolean answer, including the coverage bit, cached strip checks,
  station counts and the Horn rules for joining strips.
- [Comparison with Morgan](Morgan.md) explains the corrections to the
  recurrence and ray scan, why coverage matters, and how the verified
  dynamic program evaluates the Horn rules.

The proof and algorithm follow **NENWS** through a six-column example.
[NenwsWalk.lean](MapFolding/NenwsWalk.lean) verifies the walk from layer
ranks to drawing coordinates. [NenwsGluing.lean](MapFolding/NenwsGluing.lean)
checks the four rows that suffice to witness acceptance.

Run `python -B paper/build.py` to combine the three Markdown files and
[SVG figures](figures/) into `output/pdf/TwoRowMapFolding.pdf`. This
build output is ignored by Git. Use `-o path.pdf` for another location.
The script needs Python 3.10+, Pandoc 3, Inkscape and LuaLaTeX with
Libertinus and Inconsolata fonts.

## Main theorem

Run `lake build +MapFolding.Correctness:olean` from this directory to
check the solver and its proofs. Import
[MapFolding.Correctness](MapFolding/Correctness.lean) to use them.
The full `lake build` also checks examples and alternative reductions.

```lean
import MapFolding.Correctness

open MapFolding MapFolding.GluingCandidate

example {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  solveAssignment_correct mv

#print axioms solveAssignment_correct
#print axioms solveAssignmentWork_correct
```

There are `n + 1` columns and `n` interior vertices. An
[`Assignment`](MapFolding/Stack.lean) gives one bit for every crease.
`FlatFoldable` means there exists an injective ranking of the squares
respecting the crease labels with no alternating pair of creases on
the same side. The theorem concerns a static stack. It makes no claim
about a continuous folding motion.

[`solveAssignmentWork_correct`](MapFolding/Correctness.lean) proves
correctness and an upper bound of `4000000020 * (n + 1)^9` for the
same CSLib `TimeM` computation. This is a unit-cost word-RAM model
with indexed crease access. [AssignmentCost.lean](MapFolding/AssignmentCost.lean)
accounts for decoding and rejection of invalid vertices, then uses
the [cached search bound](MapFolding/SearchCost.lean).
`solveAssignmentWork_ret` equates its result to the executable
`solveAssignment`. Both main proofs use only `propext`,
`Classical.choice` and `Quot.sound`.

The word version is `solveWordCached_iff_flatFoldable`.
`flatFoldable_iff_diagram` proves equivalence with the existence of
a checked ray diagram for either initial seam.
`flatFoldable_iff_decoded_diagram` states the geometric criterion
directly on crease labels. A map folds exactly when some checked
drawing spells the word decoded from the map. After a successful
decode, [`flatFoldable_iff_core_diagram`](MapFolding/FastCorrectness.lean)
lets the drawing spell the reduced word instead.

[ExactAgreement.lean](MapFolding/ExactAgreement.lean) proves that both
algorithms agree with the separate SAT reference on every nonempty map.
The theorems are `solveAssignment_eq_exact` and
`solveAssignmentFast_eq_exact`. To check them independently of the
earlier reductions, build `+MapFolding.ExactAgreement:olean`.
[Consequences.lean](MapFolding/Consequences.lean) re-exports both and
proves `remainingNorthAfterForks`, the last case of the earlier reduction.

## Horn formulation

A proposition `B(v,p)` says the region beyond port `p` of cut `v` can be
filled. Each compatible neighbor contributes a rule. Each possible
root contributes a rule for `Accept`. [Horn.lean](MapFolding/Horn.lean)
proves that the solver accepts exactly when every model of the rules
makes `Accept` true. [HornCorrectness.lean](MapFolding/HornCorrectness.lean)
specializes this to maps, including invalid inputs and one-column maps.

```lean
import MapFolding.HornCorrectness

open MapFolding MapFolding.GluingCandidate

example {n : Nat} (mv : Assignment (n + 1)) :
    FlatFoldable mv ↔ ∃ w, mv.junctions = some w ∧ HornAccepts (Preprocess.core w) :=
  flatFoldable_iff_horn mv

#print axioms flatFoldable_iff_horn
```

The guide processes rules by increasing station count. The existing
executable sorts by candidate count. The two orders compute the same
least model. The exact work bounds apply to the executable.

## Rechecking with a memory limit

For a serial build, [checks/build.py](checks/build.py) sets
`LEAN_NUM_THREADS=1` and gives each project module the Lean options
`-j1 -M2048`. It uses a temporary Lake configuration. With no target
it builds the full library. To build and independently replay just
the two algorithms and their Horn characterization, run

```sh
python -B checks/build.py +MapFolding.HornCorrectness:olean
lake env lean -j1 -M2048 --run checks/Replay.lean MapFolding.HornCorrectness
```

[Replay.lean](checks/Replay.lean) reads the compiled import graph,
checks for project axioms and unresolved proofs, and replays project
declarations in Lean's kernel starting from the external imports.
Lean's replay routine skips unsafe and partial implementation declarations.
Other roots may be supplied as module names after the script name.

## Running the solver

Use [FastSearch.lean](MapFolding/FastSearch.lean) for execution.
It exposes the map procedure `solveAssignmentFast` and a word procedure
that takes the minority direction at each junction. For example, after
`lake build +MapFolding.FastSearch:olean`, try the following in Lean.

```lean
import MapFolding.FastSearch

open MapFolding MapFolding.GluingCandidate

#eval solveWordFast [.east, .north, .west, .south]  -- true
#eval solveWordFast [.north, .east, .west, .south]  -- false

def allValleys : Assignment 2 := ⟨fun _ => false, fun _ _ => false⟩
#eval solveAssignmentFast allValleys                -- false
```

A stack scan cancels adjacent equal turns (EE or WW), including
pairs created by earlier cancellations. The solver then trims turns
before the first ray and after the last. On the resulting word it
rejects an adjacent EW, accepts when no E precedes a W, and otherwise
runs the cached search on that word. The fallback can be expensive.
For a core of length `k`, the strip cache alone has
`(k + 2)^4 * (4*k + 3)^2` Boolean entries.

[`solveAssignmentFast_eq`](MapFolding/FastCorrectness.lean) proves that
this gives the same answer as `solveAssignment`. The corresponding
`solveAssignmentFastWork_correct` bounds the cost of the metered
procedure by `4000000065 * (n + 1)^9` for `n + 1` columns.
[FastCost.lean](MapFolding/FastCost.lean) charges for decoding,
cancellation, trimming and the final scan. The more precise bound is
`65 * n + 12 + 4000000000 * (k + 1)^9` for a reduced core of length `k`.
If the scan decides the word, the bound is just `65 * n + 12`.
This includes every core with at most four letters, so it applies to
all maps with at most five columns. Import `MapFolding.FastCorrectness`
for the proofs.

### Running the worked example

[WorkedExample.lean](checks/WorkedExample.lean) checks the crease labels,
stack and drawing of **NENWS**, then checks the Horn derivation using the four
rows in the guide. `nenws_gluing` proves those rows suffice for the full
table at opening 4. The script also runs both the direct and metered
full searches for both seam labels of a one-column map.

```sh
python -B checks/build.py +MapFolding.FastSearch:olean +MapFolding.NenwsGluing:olean +MapFolding.Horn:olean
lake env lean -j1 -M2048 --run checks/WorkedExample.lean
```

For **NENWS**, candidate generation produces 60,368 rows at each of
openings 0, 2, 4 and 6, and none at the other three. The full recurrence
compares pairs of rows. The four-row check lets you run the example
without paying that quadratic cost.

### Checking small inputs

The following test compares the executable and metered solvers, checks
the linear bound and independently enumerates all layer orders. It
covers all 9,362 fully labeled inputs with one through five columns,
of which 674 are foldable.

```sh
lake build +MapFolding.FastCost:olean
lake env lean -j1 -M2048 --run checks/Small.lean | python -B checks/check_small.py
```

[Small.lean](checks/Small.lean) outputs the accepted labels.
[check_small.py](checks/check_small.py) enumerates permutations of the
squares, rejects crossings and reads off the labels from each surviving
permutation. The check compares the actual label sets at each width.

## Completeness

[`solveAssignment_complete`](MapFolding/PackedCompleteness.lean) proves
that every statically foldable, fully labeled two-row map is accepted by
the cached gluing solver. The same file proves `solveWordCached_complete`
for either initial seam and `diagram_of_flatFoldable` for compass words.
The solver keeps its [polynomial work bound](MapFolding/SearchCost.lean).
The minimization in the proof is only used to choose a witness.

[The word reduction](MapFolding/PackedSplitLevels.lean) orients
the first ray north, contracts equal adjacent turns and uses the
alternating-valley obstruction to exclude adjacent EW. After finding
a diagram on the shorter word, the proof reinserts each deleted pair.

The key result is [`forkFree_of_minimum`](MapFolding/PackedClear.lean).
When the first and last junctions are rays, minimize the number of
split pairs, then minimize containments by inclusion. The resulting
stack has no split fork. The [proof](Sweep.md#clearing-turns-and-forks-from-the-outside-in)
combines a parity count for visits with an exchange at inward turns.
On the reduced word, [`spans_of_minimum`](MapFolding/PackedCompleteness.lean)
shows that the same stack satisfies all five span conditions. Its
leaf counts give the horizontal coordinates up to separating stations.
`drawing_of_minimum` supplies run heights respecting its nesting.
The earlier question of minimizing nesting first is separate.

## A sweep from diagrams to stacks

[`Scene.folded`](MapFolding/SweepExecution.lean) proves soundness for
checked indexed drawings. Its stronger companion `Scene.compatible`
chooses a stack for either initial seam in which the higher of any two
horizontally overlapping gaps contains the lower one. This proves
[`ComponentAssembly.compatibleDrawingOrders`](MapFolding/Consequences.lean).

At each abscissa either a station changes
at most two adjacent gaps, or a ray moves a suffix of the live gaps.
[SweepCounter.lean](MapFolding/SweepCounter.lean) accounts for the
visible markers. [SweepLanding.lean](MapFolding/SweepLanding.lean) finds
room for each moving group and [SweepBatch.lean](MapFolding/SweepBatch.lean)
draws its links in reverse order. [SweepRead.lean](MapFolding/SweepRead.lean)
compresses the completed layout to a static stack.

[Sweep.md](Sweep.md) explains the construction and the converse.
[sweep.py](sweep.py) is a standalone prototype for generating ranks
from checked diagrams.
[SweepReservations.lean](MapFolding/SweepReservations.lean) proves that the
reservation stacks can finish empty exactly under the diagram's balance
condition. [SweepFaces.lean](MapFolding/SweepFaces.lean) verifies the local
noncrossing and access arguments for the ray and turn updates, given the
required slots. [SweepExamples.lean](MapFolding/SweepExamples.lean) verifies a
resulting stack where one ray moves a single tunnel and its partner moves
three.

For the converse, [SweepLevels.lean](MapFolding/SweepLevels.lean) proves
that comparing neighboring levels at the two ends of each gap suffices
for balance. [SweepStack.lean](MapFolding/SweepStack.lean) defines a
horizontal placement of a stack and derives the page parity of aligned rays.
[SweepRunOrder.lean](MapFolding/SweepRunOrder.lean) derives consistent heights
and proves that a placement implies cached acceptance. The proof uses a
further reduction of the word before constructing a placement.
[SweepPlacementExample.lean](MapFolding/SweepPlacementExample.lean) proves
that two stacks minimizing nesting for NWNENWN give different answers
to the placement problem.

[PackedLeaves.lean](MapFolding/PackedLeaves.lean) removes the coordinate
search for a stronger condition. Give each gap width equal to the number
of innermost tunnels it contains, counting itself if innermost.
[PackedSpans.lean](MapFolding/PackedSpans.lean) proves that a walk with
these widths satisfying five conditions yields solver acceptance.
[PackedChoice.lean](MapFolding/PackedChoice.lean) reduces completeness
to the conjecture that a stack minimizing nesting and then split ray
pairs passes these tests. [PackedExample.lean](MapFolding/PackedExample.lean)
verifies the choice for NWNENWN.
[PackedProfiles.lean](MapFolding/PackedProfiles.lean) gives an equivalent
test using inclusion of sets of leaves and a local level condition.

[PackedTiles.lean](MapFolding/PackedTiles.lean) proves a local equivalence
for the normalized phase. On each end of each tunnel, the exits must be
nested and their inside columns must have the tunnel's level. This is
sufficient to assemble a placement. [PackedForks.lean](MapFolding/PackedForks.lean)
separates the problem into local tests for minimum nesting
and a repair problem for split forks.

[PackedSplitLevels.lean](MapFolding/PackedSplitLevels.lean) reduces
the converse to finding one minimum-nesting stack with no split fork
and equal levels at corresponding endpoints of split pairs. For words
with rays at both ends and no consecutive EW, these conditions are
equivalent to the five span tests at minimum nesting.
[PackedSqueeze.lean](MapFolding/PackedSqueeze.lean) and
[PackedChildren.lean](MapFolding/PackedChildren.lean) prove the
key exchange and the resulting restriction on child tunnels.

[PackedBalance.lean](MapFolding/PackedBalance.lean) proves that
the level condition follows from the absence of split forks at
minimum nesting for these words. It also proves that any fork-free
stack can be replaced by one passing all five span tests. This gives
`solveAssignment_complete_of_no_forks`. The main proof applies
`ReducedNesting.spans` directly to its minimizing stack.

[PackedRayEscape.lean](MapFolding/PackedRayEscape.lean) minimizes the
split count alone. If a ray has a split beneath it, so does every ray
in its run. [PackedTerminalFork.lean](MapFolding/PackedTerminalFork.lean)
reduces a possible fork to two rays from runs without descendants.
A fork also forces more split pairs than rays in the enclosing run.

[PackedPacket.lean](MapFolding/PackedPacket.lean) moves a block through
a ray even when the landing slot is nested. Together with the parity
argument in [PackedStrand.lean](MapFolding/PackedStrand.lean), this forces
two disjoint passages between pages on each side of a deepest fork.
[PackedDeepFork.lean](MapFolding/PackedDeepFork.lean) reduces completeness
to finding a stack with fewer splits in that case.

[PackedBranch.lean](MapFolding/PackedBranch.lean) breaks ties by nesting
and finds an innermost branching tunnel with a cut separating two groups.
Each group has exits on both pages and no internal link crosses the cut.

[PackedFacingPassages.lean](MapFolding/PackedFacingPassages.lean)
matches the extreme passages across a fork.
[PackedEndpointEscape.lean](MapFolding/PackedEndpointEscape.lean) gives
a decidable necessary condition on the word, `ForkPattern`.
[PackedRayCount.lean](MapFolding/PackedRayCount.lean) proves existence of
a fork-free stack for foldable words with ray endpoints, no EE, WW or
EW and at most five rays.
[PackedGuarded.lean](MapFolding/PackedGuarded.lean) strengthens the word
test to `GuardedFork`. A fork in a minimum-split stack requires two
terminal descendants between an E and a later W. In a reduced word
there must be at least three rays in that interval.
[PackedGuardedExample.lean](MapFolding/PackedGuardedExample.lean)
checks a folding that passes the old test and fails the new one.
[NorthForkReduction.lean](MapFolding/NorthForkReduction.lean) combines
the stack argument with the earlier word reductions. Its equivalent
formulation `RemainingNorthAfterForks` follows from completeness.

[PackedCut.lean](MapFolding/PackedCut.lean) gives a sufficient repair
criterion for the conjecture. [PackedForest.lean](MapFolding/PackedForest.lean)
bounds the sizes of two branches of a split fork by counting rays leaving
a movable block. [PackedBundleExample.lean](MapFolding/PackedBundleExample.lean)
uses this bound and repairs a stack by moving past two enclosing rays.
See [Sweep.md](Sweep.md) for the general proof and the bounded search.

## Checked results

- [Stack.lean](MapFolding/Stack.lean) specifies valid stacks by distinct layer ranks,
  the prescribed crease directions, and nonalternation of crease endpoints on each
  side of the folded square. `checkStack_iff` verifies a proposed rank assignment.
  The three-row formalization uses the same static model.
  [Three-row reference](https://github.com/nazeeh111/open-mathematics/releases/tag/map-folding-v1.0.0)
- [Junction.lean](MapFolding/Junction.lean) derives the local Maekawa condition from
  valid stack orders and proves that the N/S/E/W word and the first seam label
  reconstruct all the crease labels. `flatFoldable_iff_word` proves that the first
  seam can be normalized to a valley by reversing the layer order.
- [TunnelOrder.lean](MapFolding/TunnelOrder.lean) proves that the wall intervals
  in a valid stack are disjoint or nested. Adjacent intervals are disjoint at
  N/S, nest inward at E, and nest outward at W. [TunnelWalls.lean](MapFolding/TunnelWalls.lean)
  gives an equivalent stack model using ordered wall intervals and noncrossing
  links. [StackRayCoordinates.lean](MapFolding/StackRayCoordinates.lean) uses it
  to characterize the checker under overlap nesting and separated stations.
  Connector clearance is equivalent to excluding intermediate tunnels at
  turn stations. Ray matching is equivalent to equal cut parity for aligned
  rays. The remaining condition is the balance of constrained segments.
- [TunnelLinkOrder.lean](MapFolding/TunnelLinkOrder.lean) characterizes
  noncrossing links by the regions their endpoints occupy relative to each
  junction on the same folded side. The regions depend on tunnel separation
  and containment. `flatFoldable_iff_region_order` gives the resulting
  stack specification. A containment rule for same-side turns detects a
  cycle in the proposed component order for EEW. A ray and a turn avoid
  crossing when both ray tunnels avoid the turn's two wall bands or both
  occupy the same band. A turn whose inner tunnel lies inside a same-side
  ray tunnel must place its outer tunnel inside that tunnel as well.
- [StackAssembly.lean](MapFolding/StackAssembly.lean) characterizes when two
  ranked blocks can be joined without crossing crease links. It checks internal
  links, exposure of joining endpoints, and reversal of endpoint order across
  the two blocks. The construction compresses the resulting wall ranks into a
  single tunnel wall order.
- [TunnelForest.lean](MapFolding/TunnelForest.lean) realizes a prescribed
  containment forest as a wall order. Each separation request between
  incomparable tunnels orders their sibling branches. A wall order extends
  all such requests exactly when the branch constraints are acyclic.
  [ForestStack.lean](MapFolding/ForestStack.lean) gives the equivalent stack
  conditions using one finite priority per tunnel. Its crease checks are
  executable for a decidable containment relation.
- [ForestConstraints.lean](MapFolding/ForestConstraints.lean) characterizes
  when required and forbidden tunnel containments admit a forest. Every
  connected induced subset of the requirements must have an admissible root.
  Removing such a root leaves smaller independent components.
  [TurnForest.lean](MapFolding/TurnForest.lean) verifies that a forest closed
  under the containment rules keeps every same-side pair of turn links
  noncrossing. For E/W-only words this closure suffices to reconstruct a stack.
- [WallAmalgamation.lean](MapFolding/WallAmalgamation.lean) combines orders
  that agree on their common walls. All extending orders are obtained by
  interleaving within the intervals between common walls.
  [WallInterleaving.lean](MapFolding/WallInterleaving.lean) characterizes the
  interleavings by monotone comparisons between the two pieces.
  [DiagramCutAssembly.lean](MapFolding/DiagramCutAssembly.lean) applies this to
  cuts between marker abscissas. The common tunnels nest in height order, and
  the mixed tunnel and crease-link checks characterize exactly when the
  partial orders extend to a stack. In the NNN example, either whole-piece
  order in the lowest interval causes a crossing. A checked interleaving
  realizes the partial orders.
- [CutSAT.lean](MapFolding/CutSAT.lean) encodes the mixed checks and
  interleaving monotonicity in clauses of width at most three. The verified
  cslib-frontier DPLL solver returns a certified interleaving exactly when
  the two fixed orders extend to a compatible stack.
- [RayStationStack.lean](MapFolding/RayStationStack.lean) constructs a partial
  wall order at every ray-diagram abscissa. The orders agree on shared wall
  comparisons. An acyclic union gives one injective coordinate assignment
  that realizes all local steps, nests overlapping gaps by height, and
  keeps links at the same abscissa noncrossing.
- [ComponentWallOrder.lean](MapFolding/ComponentWallOrder.lean) orders
  the branches of the overlap-component forest. Prescribed directions
  at touching branches form an acyclic relation, so the general forest
  construction realizes those directions.
  `RayStationStack.exists_laminar_coordinates` uses that order to make
  every tunnel pair disjoint or nested, while preserving the junction
  directions, overlap nesting, and noncrossing at each abscissa.
- For a gap passing through a junction, `through_gap_exposed` proves that
  both tunnel walls stay outside the junction's link intervals.
  `exists_joined_layout_of_outside_gap_exposure` uses this and the parity
  of coincident points to leave only strictly out-of-span exposure
  conditions in separator assembly.
  Between two rays, a single incident gap passing through the other ray
  suffices for noncrossing. Ray matching puts that gap above both tunnels
  at the other ray.
- [CeilingComponents.lean](MapFolding/CeilingComponents.lean) identifies the visible
  rays at a ceiling with the contacts between lower overlap components.
  Under a covered ceiling, the visible rays index every component meeting
  it except the leftmost one. The balance condition makes the component
  count odd.
  A nonempty set of visible rays also supplies two consecutive opposite
  contacts. The middle component consists exactly of the lower gaps
  between their abscissas.
- [CoveredCeilingAssembly.lean](MapFolding/CoveredCeilingAssembly.lean)
  identifies the lower components of a covered ceiling with the
  consecutive slots of its visible-ray chain. Given child orders with
  exposed ports and opposite facing sides, balance supplies an order for
  the lower tunnels. The ceiling can be inserted when its incident turns
  use the exposed side of an end component.
- [RayChainBalance.lean](MapFolding/RayChainBalance.lean) proves the
  converse for even chains. An order exposing both end tunnels forces
  equal counts of north and south rays. Closing the chain adds two links,
  and contracting adjacent links preserves the signed turn sum.
  [CoveredRunCeiling.lean](MapFolding/CoveredRunCeiling.lean) applies
  this to a ray run in a static layer order when the bounding turns'
  outer tunnels enclose the run.
  The balance proof also applies to an even ray run that stays on one
  side of its starting tunnel and then returns to its band. At a
  first exit from an east turn's enclosing tunnel, the exit must
  use the folded side and compass label of the preceding outer ray.
  An odd ray chain with exposed ends has signed balance one unit,
  with sign fixed by its endpoint order. For a subword with a single
  turn, exposed end walls and nesting in the direction of the turn
  make the signed ray counts on its two sides agree.
  [OneTurnBalance.lean](MapFolding/OneTurnBalance.lean)
  In a two-turn valley, each exposed contact between an outer ray and
  a middle ray equates both their labels and their prefix balances.
  An increasing sequence of such contacts along the full outer run
  gives the anchored match used by the search.
  [ValleyStackTrace.lean](MapFolding/ValleyStackTrace.lean)
  [ValleyProjection.lean](MapFolding/ValleyProjection.lean) shows how
  the middle ray path follows the incident outer rays. Its starting
  tunnel determines the projection, and two projections preserve
  the nesting of their host tunnels.
  [ValleyProjectionOrder.lean](MapFolding/ValleyProjectionOrder.lean)
  places the projected hosts in index order while preserving wall
  order within each host and noncrossing on each folded side.
  [CyclicWallParity.lean](MapFolding/CyclicWallParity.lean) rules out closing
  an odd ray run with a turn. In a valley whose same-side turns enclose
  one another, this forces a middle ray on that side to cross the
  boundary of the smaller enclosing tunnel.
  [ValleyProjectionSteps.lean](MapFolding/ValleyProjectionSteps.lean)
  proves that at least one side reaches the far end of its outer run.
  This also holds for middle paths with turns under explicit parity
  conditions. At least one outer run then has no more rays than the middle
  path, giving another obstruction to a static fold.
  [ValleyProjectionBalance.lean](MapFolding/ValleyProjectionBalance.lean)
  reads the first crossings of a mixed path using phase-adjusted compass
  labels and prefix balances. Equal turn pairs cancel, leaving the signed
  balance of the original rays.
  [ValleyCorrectness.lean](MapFolding/ValleyCorrectness.lean) extracts a
  whole-run match for these paths under the projection parity conditions
  and proves solver correctness for two-turn valleys with nonempty outer
  runs.
  [TwoTurnCorrectness.lean](MapFolding/TwoTurnCorrectness.lean) extends this
  to every word whose core has at most two turns, with arbitrary terminal
  turns on either side.
  [BlockedStripBalance.lean](MapFolding/BlockedStripBalance.lean) accounts
  for rays hidden by unmarked runs inside a covered gap.
  [TerminalValleyCorrectness.lean](MapFolding/TerminalValleyCorrectness.lean)
  uses this balance to extend valley correctness to arbitrary terminal turns.
  [TerminalPruning.lean](MapFolding/TerminalPruning.lean) reduces soundness
  to a shorter word when a terminal turn can be dropped. This includes a
  covered terminal run whose hidden rays all reach one gap after deletion.
  [ValleyContinuation.lean](MapFolding/ValleyContinuation.lean) extends an
  anchored valley by any suffix whose west turns precede its east turns.
  Checked factors can also be joined at their highest runs, with west
  turns before east turns between the two factors. The stack inserts the valley
  prefix inside the first tunnel of the ascending continuation, then joins
  the descending continuation at an exposed tunnel.
- [CoveredCeilingBlock.lean](MapFolding/CoveredCeilingBlock.lean)
  derives the assembly conditions when exterior ports span their children
  and the ceiling turns reach the inner contacts of their end children.
  With no retained child cuts, the required spans follow for nonterminal
  lower ports whenever the ceiling has internal contacts.
  [CoveredCeilingParity.lean](MapFolding/CoveredCeilingParity.lean) proves
  that facing contacts have opposite sides in this case, including when
  an interior child contains both word endpoints and has no spanning gap.
  The opposite-side conclusion also holds when all children retain only
  turns and one child owns both word endpoints. An individual turn-only
  interior child has opposite contacts if it owns neither endpoint and
  the endpoints lie on the same side of its left contact. Turn-only
  interior children with opposite contacts have a uniform folded side
  at their geometric right ends.
  Every component containing neither word endpoint has an even number of
  retained rays. Its crossings at or below its ceiling have constant parity between
  cuts in the interior of the ceiling. This gives opposite facing contacts
  when both word endpoints belong to the same outer child, with no shape
  restriction on the interior children.
  [VerticalCrossingParity.lean](MapFolding/VerticalCrossingParity.lean)
  proves the crossing parity identity.
  [TurnSweepAssembly.lean](MapFolding/TurnSweepAssembly.lean) applies the
  sweep to these interior children and exposes their joining walls.
  If the end children retain no cuts, nonterminal exterior and ceiling
  turn ports supply the required spans. The covered-ceiling certificate
  then assembles these child orders and gives opposite exterior interfaces.
  The child parity equation also counts retained rays. When both word
  endpoints lie outside an interior child on the same side of its left
  contact, its contacts are opposite exactly when its retained ray count
  is even. If an interior child is topped by a covered ceiling with
  cut-free lower children, each of its visible ray abscissas crosses both
  ceilings. When both word endpoints belong to another child, this gives
  even ray counts and allows the two covered ceilings to assemble.
  [RecursiveCeilingAssembly.lean](MapFolding/RecursiveCeilingAssembly.lean)
  extends this construction to arbitrary depth. Descending into an
  interior child adds its parent ceiling to the gaps passing through
  each contact. The construction uses cut-free end children at each
  ceiling. A nested ceiling supplies its own span parity recursively.
  At odd crossing parity, a turn-only interior child must have
  opposite span sides. A turn-only traversal that reaches both ends of
  the child certifies those sides, even if it uses several gaps.
- [RayLinkReduction.lean](MapFolding/RayLinkReduction.lean) shows that in a
  wall order respecting overlap nesting and junction steps, a crossing pair
  of ray links can have horizontal overlap only between its facing gaps.
  When that overlap puts one facing gap inside the other ray's tunnel,
  the lower ray's other gap must also be inside one of the higher ray's
  tunnels, even if its horizontal span is disjoint from both of theirs.
- [ValleyObstruction.lean](MapFolding/ValleyObstruction.lean) shows that at
  an E/W turn pair, the entire lower outer span lies within the middle
  run, where all rays of the lower outer run must match. This excludes
  any factor R E W R, with either kind of ray at each end, from both
  checked diagrams and static foldings.
- [TurnSubdivision.lean](MapFolding/TurnSubdivision.lean) proves that replacing any
  E or W by three copies preserves static flat foldability.
  It also gives an EEENN stack whose restriction to the surviving cells
  after contraction has crossing creases.
  [RayTurnSubdivision.lean](MapFolding/RayTurnSubdivision.lean) proves the same
  insertion rule for ray diagrams and acceptance by the cached solver.
  [RayTurnPairInsertion.lean](MapFolding/RayTurnPairInsertion.lean) allows
  inserting EE or WW at any gap of a checked diagram. It preserves ray
  matching and transfers covered-gap balances through the redraw.
  Inserting such a pair also preserves static foldability.
  Repeated subdivisions of accepted words of length at most six give
  certified positive instances of arbitrary length.
- [TurnContraction.lean](MapFolding/TurnContraction.lean) removes two
  consecutive east or west turns in any static folding.
  [TurnBands.lean](MapFolding/TurnBands.lean) proves the order properties
  of the wall exchange. [EastContraction.lean](MapFolding/EastContraction.lean)
  uses it to reconnect the entering crease while preserving laminarity
  and noncrossing. Reversal gives the west case.
- [RayTurnBalance.lean](MapFolding/RayTurnBalance.lean) contracts any triple
  of equal turns in a checked ray diagram, preserving all three checks.
  [RayTurnSubdivision.lean](MapFolding/RayTurnSubdivision.lean) derives
  invariance of cached acceptance under EEE to E and WWW to W.
  [RayTurnContraction.lean](MapFolding/RayTurnContraction.lean) gives a
  checked NWWW example where fixing the other coordinates makes every
  connector position invalid. In a checked ENWWWW drawing the same
  obstruction occurs internally and survives arbitrary changes to the
  heights.
- [ShortWords.lean](MapFolding/ShortWords.lean) classifies all words of
  length at most four. The only obstruction is R E W R. The same
  classification applies to those cores with any number of leading
  and trailing turns.
- [TopComponents.lean](MapFolding/TopComponents.lean) indexes the maximal
  overlap components in horizontal order. A ray joining different
  components crosses a separator between consecutive components.
  [ComponentAssembly.lean](MapFolding/ComponentAssembly.lean) orders
  their layer blocks and proves noncrossing for links at the same
  interface or with no component in common. Its assembly theorem
  preserves overlap nesting and requires the remaining same-side link
  comparisons only for links that share a component.
  [ComponentPorts.lean](MapFolding/ComponentPorts.lean) expresses those
  comparisons in the individual component orders. Internal links must
  be noncrossing, joining ports must be exposed on their folded side,
  and facing same-side ports at neighboring interfaces must be
  separated in the direction of the right interface. A gap spanning
  both interfaces forces their rays onto opposite sides.
  [SmallComponents.lean](MapFolding/SmallComponents.lean) uses this to
  construct a static stack for every checked drawing whose overlap
  components have at most two gaps each. Height determines the local
  nesting order of a pair, and same-side exposure is automatic.
  [SeparatorTraversal.lean](MapFolding/SeparatorTraversal.lean) isolates a
  contiguous traversal between neighboring interfaces. Their folded
  sides differ exactly when the traversal has an even number of
  interior rays. [ThreeGapInterfaces.lean](MapFolding/ThreeGapInterfaces.lean)
  proves that the sides always differ if the shared component has at
  most three gaps. In such a component, a gap passing through an
  internal ray is also exposed to that ray and cannot be constrained.
  [ThreeGapRayOrders.lean](MapFolding/ThreeGapRayOrders.lean) constructs
  the local order for a three-gap component containing an internal
  ray. A separator beyond the ray's other lower gap would force
  coverage of the upper gap, so it cannot cause a same-side conflict
  with an internal turn incident to that upper gap.
  [ComponentLocalOrders.lean](MapFolding/ComponentLocalOrders.lean)
  combines partial wall orders without changing their comparisons.
  [TurnPortExposure.lean](MapFolding/TurnPortExposure.lean) rules out
  a forced intermediate height at a same-side joining port and
  separators at both ends of a consecutive peak or valley.
  It also characterizes exposure of a third tunnel at a turn by the
  containment condition that if the port is inside the outer tunnel,
  it must also be inside the inner tunnel.
  [ThreeGapTurnOrders.lean](MapFolding/ThreeGapTurnOrders.lean) uses these
  facts to order three-gap components with only internal turns.
  [ComponentTurnForest.lean](MapFolding/ComponentTurnForest.lean) characterizes
  local wall orders in arbitrarily large components with only internal
  turns by a containment forest. It includes the exposure requirements
  at every joining port and constructs a forest when overlap heights
  follow word order or its reverse. In particular, a consecutive
  component whose cuts are all E or all W has such a forest.
  [ComponentFoldedSide.lean](MapFolding/ComponentFoldedSide.lean) proves
  that all right endpoints in a turn-only component have the same folded
  side, including across repeated visits through joining rays.
  [CommonSectionOrders.lean](MapFolding/CommonSectionOrders.lean) proves
  that a component with pairwise-overlapping gaps admits a forest in
  height order. Connector clearance gives the turn and port conditions.
  [SingleDisjointPair.lean](MapFolding/SingleDisjointPair.lean) extends
  the height-order construction to turn-only components with exactly
  one disjoint pair. If such a component has an internal ray and a
  third gap, the ray joins the disjoint pair at a word endpoint and
  every other gap passes above it. In the turn-only case, the disjoint
  pair consists of the first and last gaps of the word.
  [TerminalRayComponent.lean](MapFolding/TerminalRayComponent.lean)
  handles the internal-ray case by placing the two lowest tunnels
  side by side. The remaining turns use the height order on the
  nonterminal gaps, and joining ports remain exposed.
  [ThreeGapComponents.lean](MapFolding/ThreeGapComponents.lean) assembles
  components with at most three gaps or at most one disjoint pair,
  along with turn components that have a supplied containment forest.
- [RaySplice.lean](MapFolding/RaySplice.lean) joins horizontally
  separated ray diagrams along equally high endpoint runs. It verifies
  the merged centerline, ray matching, segment balance, and concatenation
  of the compass words. [ConeDiagram.lean](MapFolding/ConeDiagram.lean)
  gives a highest terminal run for every word with no east turn.
  [PeakDiagram.lean](MapFolding/PeakDiagram.lean) places two such diagrams
  on opposite sides of a common highest run and reverses one traversal.
  This constructs a checked diagram for every word in which no east turn
  precedes a west turn. [PeakStack.lean](MapFolding/PeakStack.lean)
  joins the corresponding static stacks along one column. Its two walls
  are extreme in both stacks, so each side fits in one of the three
  intervals they delimit.
- [HeightCut.lean](MapFolding/HeightCut.lean) proves that deleting higher
  runs preserves the ray, balance, overlap, and retained connector
  conditions. Inserting a new highest run adds just its own run checks.
  For a diagram without a ray separator, `highest_gap_decomposition`
  identifies a unique highest gap that overlaps a gap in every maximal
  lower component.
  A lower gap sharing a left or right endpoint with it belongs to the
  corresponding extreme contacting component.
  If at least two lower components occupy disjoint layer blocks, every
  extension that respects overlaps must put the highest gap around
  all lower tunnels. In this case
  `highest_gap_extension_iff_exposed_of_separated_components` reduces
  extension of a fixed lower order to exposure of its incident walls.
  The checked WEEW example in [ThesisExamples.lean](MapFolding/ThesisExamples.lean)
  has distinct lower layer blocks and a covered incident wall, so its
  fixed order has no extension.
  A connector from below the current gap to a higher run must pass
  beyond one of its ends. If its lower port belongs to the current
  component, it lies in the lower component that reaches that end.
- [TunnelInsertion.lean](MapFolding/TunnelInsertion.lean) gives a necessary
  and sufficient condition for extending a fixed partial wall order by
  an enclosing tunnel. The two new wall slots preserve the old order
  and satisfy the seam, turn, and same-side link comparisons.
  `highest_gap_extension_iff_slots` applies the test to a highest gap.
  The exposure-aware version also keeps specified walls available for
  subsequent joins. When both new walls are outermost, a retained wall
  can stay exposed on a folded side only if it lies between the walls
  of every incident port on that side.
  A checked EEW example admits compatible slots for its retained order
  even though placing both new walls at the layer extremes fails.
  In a checked WEE diagram, one partial order respects all lower
  overlaps and admits no compatible insertion.
- [StripStack.lean](MapFolding/StripStack.lean)
  constructs certified stacks for all N/S-only words and all E/W-only words.
  [SingleRun.lean](MapFolding/SingleRun.lean) proves the stack–diagram equivalence
  for N/S-only words. [TurnStripDiagram.lean](MapFolding/TurnStripDiagram.lean)
  constructs checked indexed diagrams for E/W-only words and proves that the
  cached solver decides static flat foldability on this class.
- [ConeStack.lean](MapFolding/ConeStack.lean) characterizes when each new cell
  can be placed above or below all preceding columns. This construction applies
  exactly to words with no east turn. [ConeDiagram.lean](MapFolding/ConeDiagram.lean)
  gives Morgan's cone for these words and proves that the stack and ray-diagram
  models agree and that the cached solver accepts.
  [Map Folding, §3.1](https://erikdemaine.org/theses/tmorgan.pdf#page=23)
- [RayMatching.lean](MapFolding/RayMatching.lean) verifies the greedy edge test from
  Appendix A. Equal rays match when their cumulative turns agree, so the test reduces
  to greedy subsequence matching and a total-turn check. Each match consumes
  its bottom ray, as required by the injective matching in the proof of Lemma A.0.1. When the top word is empty, the single
  bottom gap carries the sum of the two boundary contributions.
- [HiddenTree.lean](MapFolding/HiddenTree.lean) implements the dynamic program in §4.1
  with one array entry per candidate and port. Under the nested-region hypothesis,
  a child's region has strictly fewer candidates than its parent's. The internal
  branch requires the edge with both ends partial to pass its validity test.
  This follows the proof in §4.1.4. The printed disjunction in (4.1) would bypass
  that test at an internal neighbour. [HiddenTreeWitness.lean](MapFolding/HiddenTreeWitness.lean) proves that
  acceptance is equivalent to existence of a tree satisfying these local oracle
  conditions with distinct candidate vertices.
- The dynamic program uses [cslib-frontier](https://github.com/cslib-community/cslib-frontier)
  to verify an oracle-query bound of `(vertices * ports) * (vertices * 3)`. Its
  query program evaluates to the same result as the executable solver.
  [RayMatchingCost.lean](MapFolding/RayMatchingCost.lean) bounds the greedy scan's
  comparisons by the number of bottom rays and proves a multitape polynomial-time
  bound for subsequence matching on already annotated rays.
- [StripCost.lean](MapFolding/StripCost.lean) charges the word scans and
  matching work of the strip and cap oracles. [SearchCost.lean](MapFolding/SearchCost.lean)
  uses those costs in the recurrence's CSLib query program, proves
  that it computes the same answer as `solveWord`, and bounds the total
  oracle work across all exterior openings by $O(n^{10})$ in the
  stated unit-cost model. The schedule's rank annotations use exactly one
  separation query per state and candidate, followed by the CSLib
  merge-sort comparison bound. [PreparationCost.lean](MapFolding/PreparationCost.lean)
  verifies that the candidate and station table construction takes
  $O(n^5)$ and $O(n^2)$ work, respectively, per exterior opening.
- [SearchCost.lean](MapFolding/SearchCost.lean) also verifies the full
  word-RAM work bound, including the final root scan and table updates.
  The uncached search takes $O(n^{10})$ work. The executable
  `solveWordCached` computes the same answer and takes $O(n^9)$ work in
  the model. It shares a direct-address [strip cache](MapFolding/FacingCache.lean)
  of $O(n^6)$ entries across openings and stores each candidate's mouths,
  decoded state, exterior rank, and cap result once per opening.

## Ray diagrams and gluing candidates

- [RayDiagram.lean](MapFolding/RayDiagram.lean) checks the three ray-diagram
  conditions of §2.2.1 on a finite drawing. The coverage test only inspects
  endpoints. Lean proves that the rays in a covered window match a subsequence
  of the rays below and that constrained segments have zero visible imbalance.
- [RayNormalization.lean](MapFolding/RayNormalization.lean) proves that the
  checker depends only on the order of the coordinates. Every valid diagram
  can be compressed to horizontal coordinates below the word length plus two
  and heights below the number of runs.
- [RayExtension.lean](MapFolding/RayExtension.lean) verifies a repair for a
  highest final run. If all other constrained segments balance, extending
  its free endpoint beyond the preceding runs yields a valid diagram with
  the same word. The executable repair chooses the endpoint and verifies
  the earlier unbalanced NW example.
  Any checked diagram also admits a terminal E or W turn. Spacing the
  coordinates leaves room for a short unmarked run at the free endpoint.
  [TerminalTurn.lean](MapFolding/TerminalTurn.lean) connects this construction
  to acceptance by the cached solver and proves that appending an E/W suffix
  preserves and reflects static flat foldability. In the checked NWEE
  example, deleting the last run exposes an imbalance in the prefix diagram.
- [WordReversal.lean](MapFolding/WordReversal.lean) proves that reading a
  word from the other endpoint preserves static flat foldability.
  [RayReversal.lean](MapFolding/RayReversal.lean) constructs the reversed
  checked diagram and reflects its abscissas when needed. On words, this
  reverses the order and exchanges E with W. The symmetry preserves the
  cached solver's answer and transfers the terminal-turn results to the
  starting endpoint.
- [EndpointReduction.lean](MapFolding/EndpointReduction.lean) verifies both
  cone cases even with E/W turns before and after the cone word. It reduces
  completeness of `solveAssignment` for static foldability to compass words
  that contain both E and W and start and end with N or S.
- [FiveJunctions.lean](MapFolding/FiveJunctions.lean) verifies soundness
  and completeness through five junctions and for any number of terminal
  E/W turns surrounding such a core. A flat stack restricts to any
  contiguous factor. Ray matching and connector clearance independently
  rule out the same factors **REWER**, **RWEWR**, **NESWN**, and **SENWS**,
  where **R** stands for N or S.
- [EvenDescentValley.lean](MapFolding/EvenDescentValley.lean) settles a
  ray-bounded valley consisting of a nonempty descent chain and a nonempty
  ascent chain. The solver and the static model both accept exactly when
  at least one chain has even length. This equivalence extends to any
  terminal turns. [OddTurnChains.lean](MapFolding/OddTurnChains.lean) proves
  the two-odd-chain obstruction in any context.
- [SixJunctions.lean](MapFolding/SixJunctions.lean) extends correctness to
  cores of at most six junctions. Lean verifies a stack and a diagram
  for each positive representative and checks that every other
  six-junction valley core contains a proved obstruction.
- [SevenJunctions.lean](MapFolding/SevenJunctions.lean) proves correctness
  for every word of length at most seven, covering maps through 2 × 8.
  Lean checks explicit stacks and ray diagrams for positive cases and
  LRAT refutations of both models for negative cases.
  [IndexedDiagramSAT.lean](MapFolding/IndexedDiagramSAT.lean) proves the
  equivalence between an indexed ray diagram and a SAT instance used
  to check these certificates.
- [OddValley.lean](MapFolding/OddValley.lean) rules out a ray followed
  by an odd number of E turns, one W turn, and another ray, in either
  traversal direction. In a static stack, the outer tunnel of the ascent
  must fit inside the first descent's tunnel. The first place it could
  enter the containment chain forces crossing links. In a ray diagram,
  connector clearance forces a bounding ray to reach an unmarked run.
- [AlternatingValleyObstruction.lean](MapFolding/AlternatingValleyObstruction.lean)
  rules out one or more consecutive E W pairs bounded by rays, with an optional W
  before the pairs or E after them. The first peak must exceed its neighbor
  and the final peak must exceed its neighbor. In both models an interior
  minimum is impossible. The stack proof uses same-side turns, and the
  diagram proof uses connector clearance.
  [AlternatingValleys.lean](MapFolding/AlternatingValleys.lean) finds such
  a block around any E W between rays after equal turns are cancelled.
- [MarkedValley.lean](MapFolding/MarkedValley.lean) treats a ray, an E
  turn, an arbitrary sequence of rays, a W turn, and another ray.
  At least one bounding ray must agree with a middle ray in both label
  and folded side. The diagram proof uses alignment. The static proof
  follows the middle tunnels inside the two enclosing tunnels.
  The same file rules out two extensions of a one-ray valley when
  the ray before E differs from the middle ray. After W there can
  be two rays, or an E turn and a ray. The obstruction also holds
  in the reverse traversal.
- [DescentAfterValley.lean](MapFolding/DescentAfterValley.lean) rules
  out a ray followed by E W, any nonempty chain of E turns, and
  another ray, in either traversal direction. In the drawing, every
  descending run after W stays above and within the unmarked valley
  run, so the final ray cannot match. The stack proof follows the
  inner tunnel of the valley through each descending turn.
- [DiagramTunnels.lean](MapFolding/DiagramTunnels.lean) proves that a marker
  separates all segment interiors at or below its run. Overlap components
  therefore have a unique highest segment, and their spans give laminar
  wall intervals that nest every overlapping pair in its diagram order.
  These intervals give distinct layer ranks indexed by the word's columns.
  Any laminar realization of the overlaps places each component inside
  one of its own tunnels. If one covered segment sees every marker of
  a facing run, balance puts the two turns bounding that run on opposite
  folded sides.
- [RayParity.lean](MapFolding/RayParity.lean) builds the centerline graph with
  edges between consecutive aligned rays. For a genus-zero rotation, even
  parity on its faces is equivalent to aligned rays sharing a folded side.
  The face-accounting theorem reduces this parity to the even counts of
  visible markers under covered ceiling segments. The NWEN example checks
  that centerline simplicity and ray matching alone allow opposite parities.
- [DiagramSeparation.lean](MapFolding/DiagramSeparation.lean) studies a vertical
  separator that crosses no segment interior. Any ray marker on a highest run
  gives a separator with gaps on both sides. Overlap nesting forces the
  reversal of joining endpoint order, and turn obstructions stay within a
  single block. The verified NEN example assembles a valid stack using this rule.
- [DiagramSlice.lean](MapFolding/DiagramSlice.lean) proves that clipping between
  separators preserves ray matching, segment balance, and the clearance of
  turns inside the window. Slices may contain several centerline paths. The
  slice still satisfies the run conditions. `slice_blocks` identifies its
  segments with the columns assigned to each block by the joining rule.
  A cut through a segment keeps its two clipped parts. When the cut avoids
  markers, their coverage flags combine by conjunction and their visible
  balances add to the original balance.
- [PositionedStrip.lean](MapFolding/PositionedStrip.lean) verifies the greedy
  test for any fixed placement of the bottom rays. [DiagramStrip.lean](MapFolding/DiagramStrip.lean)
  proves that facing strips of valid ray diagrams pass the test with the
  corresponding boundary data. [SegmentGlue.lean](MapFolding/SegmentGlue.lean)
  proves how coverage and balance compose across cuts through marker gaps.
- [GluingCandidate.lean](MapFolding/GluingCandidate.lean) enumerates the raw
  candidate codes and proves their quartic bound. [VerticalContact.lean](MapFolding/VerticalContact.lean)
  finds the nearest contacts and proves that both are at infinity exactly at
  the extreme stations. [GluingEncoding.lean](MapFolding/GluingEncoding.lean)
  encodes each station of a valid diagram as a prepared candidate. A finite
  contact uses a marker gap. An unbounded contact uses the station's horizontal
  rank, giving the order on the exterior boundary without increasing the
  degree of the candidate bound.
- [GapTransition.lean](MapFolding/GapTransition.lean) carries a coverage bit
  when a cut divides an upper marker gap. It verifies the balance condition
  for fully covered gaps and admits imbalance in exposed gaps.
  [GluingOracle.lean](MapFolding/GluingOracle.lean) reads facing strips from
  the junction word and checks caps at finite turns and at the lower exterior opening.
- [RunSlice.lean](MapFolding/RunSlice.lean) proves that a slice between encoded
  gaps reads exactly the diagram's rays in left-to-right order. Its run-end
  scan reaches the corresponding geometric endpoint.
  [DiagramTransition.lean](MapFolding/DiagramTransition.lean) proves that
  measured prefix states satisfy the finite and exposed strip checks.
  [SiteMouth.lean](MapFolding/SiteMouth.lean) connects those checks to the
  encoded station ports and verifies local cap checks at turns and at the
  exterior opening.
- [VerticalSlab.lean](MapFolding/VerticalSlab.lean) proves that the active
  runs are constant between station coordinates. Adjacent runs in that
  order bound a finite strip, and the lowest active run bounds an exposed strip.
  At a station, only the incident runs enter or leave the active list. At a
  turn these runs are adjacent on the side where they are active. Each
  encoded port opens onto a gap between consecutive active runs, with
  missing boundaries at infinity. Gaps separated from the connector
  persist across the station.
- [GapSweep.lean](MapFolding/GapSweep.lean) traces every port with at least
  one finite boundary through intervening stations to a unique station
  where it meets another port or ends at a turn. The same bounds give a
  facing strip or an exposed strip throughout the trace.
  [StripAdjacency.lean](MapFolding/StripAdjacency.lean) proves that these
  strip adjacencies are symmetric, have at most one neighbour per port,
  and pass the strip checks on the encoded candidates. Every port has a
  cap that passes the local check or has a neighbouring port. Once the
  separation oracle identifies the two ports, the prepared candidates
  pass the full edge check. The lower slit at the leftmost station
  yields a checked cap at each end of its strip.
- [BoundarySweep.lean](MapFolding/BoundarySweep.lean) relates the geometric
  walls of a traced strip to the opened boundary. A finite wall between two
  contacts has no third contact in the strict interior of its encoded
  interval. It also proves that the opening cut and every other prepared
  cut are mutually separated by the boundary-arc oracle.
- [OpeningEdge.lean](MapFolding/OpeningEdge.lean) proves that the upper
  strip at the designated opening passes the executable edge check on the
  candidates read from the diagram. The separation oracle selects the
  geometric ports, and the return arc contains no other station besides
  the opening. The candidate array contains this edge for all endpoint masks.
  The opening candidate passes the root oracle with only its upper port active.
  The edge's station count passes when the neighbour's inactive ports have
  no stations to cover.
- [StripOrder.lean](MapFolding/StripOrder.lean) proves that the cyclic
  order of the two wall intervals determines both separation ports.
  With no stations in the walls or in the child's inactive ports, the
  executable station count agrees with coverage of the parent port.
  [BoundaryPosition.lean](MapFolding/BoundaryPosition.lean) treats marker
  gaps and station endpoints as positions on a run face.
  [CapBoundary.lean](MapFolding/CapBoundary.lean) verifies finite caps at
  all three ports and proves their arcs are empty, along with those of
  the exterior end caps. A finite cap also fixes the cyclic order of
  all three cut points at its station.
  [LowerOpening.lean](MapFolding/LowerOpening.lean) checks the far port
  of the lower slit and proves the cyclic order at the far station.
  Every prepared diagram port either passes the cap check on an
  empty arc or has a retained strip to a neighbouring station.
  [RetainedWalls.lean](MapFolding/RetainedWalls.lean) proves that between
  two nonopening stations the upper wall runs left and the lower wall
  runs right in the opened boundary order. Both finite and exterior walls
  have no stations or cut contacts in their interiors. Matching the
  directed wall feet to the prepared arcs gives the separation order.
- [StripGraph.lean](MapFolding/StripGraph.lean) pairs the finite caps with
  the turn connectors and counts one retained strip per run after omitting
  the lower slit. Connectivity then suffices for the retained station
  graph to be a tree, with one strip for each edge.
- [BoundaryWalk.lean](MapFolding/BoundaryWalk.lean) follows each wall
  to the next cut foot, using horizontal position to order contacts
  that share a marker gap. The walk connects the retained station graph.
  Since the graph is a tree, the walk returns to each station through
  the port it left, fixing the cyclic order of all three cut points.
  This verifies the separation and edge checks for every retained strip,
  along with station accounting when the destination's inactive arcs are empty.
- [BoundaryCut.lean](MapFolding/BoundaryCut.lean) proves that circular-arc
  containment satisfies the hidden-tree nesting condition. It also verifies
  prefix counts for the stations inside each port. The edge check compares
  these counts to verify coverage of the parent port with a constant number
  of array reads.
  [GluingSearch.lean](MapFolding/GluingSearch.lean) combines the candidate and
  strip checks with the hidden-tree recurrence. Acceptance gives a checked tree
  with one node per station. The CSLib query model bounds oracle calls by
  $O(n^8)$ for a designated exterior station and $O(n^9)$ across all openings.
- [DiagramCompleteness.lean](MapFolding/DiagramCompleteness.lean) chooses
  the active mask at each station, uses the local edge and cap checks to
  build a solution of the recurrence, and proves that `solveWord` accepts
  the word of every valid ray diagram.
- For the reverse direction, [GluingSearch.lean](MapFolding/GluingSearch.lean)
  identifies the unique accepted candidate at each station, verifies that
  inactive arcs contain no stations or cut feet in their interiors, and
  extracts the checked strip along each active port. The common interior
  of the facing boundary arcs of an accepted strip contains no cut foot.
  [GluingOracle.lean](MapFolding/GluingOracle.lean)
  identifies the run of each finite wall and places its top rays over
  increasing positions of its bottom rays. The run-end scan reaches a
  station on the same run, including for a word without a given drawing.
- [WordWalls.lean](MapFolding/WordWalls.lean) recovers the boundary
  coordinates of finite wall feet directly from the junction word. It
  proves that checked edges join their feet in physical wall order,
  including at the exterior opening. This propagates the opening's
  orientation to every cut of an accepted tree.
- [HiddenTreeTour.lean](MapFolding/HiddenTreeTour.lean) proves that a
  checked tree has a boundary tour visiting each port exactly once.
  [AcceptedBoundary.lean](MapFolding/AcceptedBoundary.lean) traces an
  accepting certificate from the lower slit to the final exterior foot.
  The traversal orders repeated cut-foot codes and partitions the opened
  boundary into wall and cap intervals. Each face of a ray marker is
  strictly inside a unique interval. For a finite strip wall away from
  the opening, its interval contains exactly the letters of its wall slice.
- [IndexedMatching.lean](MapFolding/IndexedMatching.lean) recovers
  which letter indices a checked finite strip pairs, with the balance
  and gap coverage of the original check. It places the matched
  occurrences on the corresponding boundary trace walls away from the
  opening. The check holds at any common horizontal coordinates for the
  pairs that satisfy the horizontal inequalities of the tree.
- [CoordinateOrder.lean](MapFolding/CoordinateOrder.lean) states the
  horizontal inequalities from runs, finite contacts, strips, caps, and
  the order along each exterior face. It gives vertical inequalities
  from turns and finite walls. For prescribed classes of coincident ray
  markers, CSLib's acyclicity theorem gives bounded horizontal coordinates
  and distinct run heights exactly when the respective inequalities have
  no strict cycle.
- [SlabOrder.lean](MapFolding/SlabOrder.lean) proves that strict local
  height orders compatible across overlapping slabs admit one global
  ranking. When the slab orders witness the tree's vertical
  inequalities, that ranking satisfies them as well.
  [SlabSweep.lean](MapFolding/SlabSweep.lean) constructs those orders from
  unordered gap intervals and station replacements. The resulting global
  ranking keeps the endpoints of every finite gap adjacent within its slab.
  [StationSweep.lean](MapFolding/StationSweep.lean) identifies the local gaps
  at each station and constructs intervals for checked strips, finite caps,
  and the lower opening strip given horizontal coordinates. It shows that
  the station gaps witness every required vertical comparison, and that
  at most one station besides the opening has two unbounded contacts.
- [GapCoverage.lean](MapFolding/GapCoverage.lean) proves that a checked
  connection stays on one of the three parts of the opened boundary. The
  two boundaries between these parts identify the unique lower opening
  strip tip and the unique station other than the opening with two
  exterior contacts. [TurnCoverage.lean](MapFolding/TurnCoverage.lean)
  follows the inner face of each turn to a unique checked finite cap
  and proves that the cap terminates at that turn.
- [GapEndPairing.lean](MapFolding/GapEndPairing.lean) constructs the
  interval list from paired left- and right-facing slots and verifies
  that both endpoint lists account for each slot exactly once.
  [RunEndpoints.lean](MapFolding/RunEndpoints.lean) identifies the two
  station patches incident to each run and recovers the first and last
  slab of the run from any horizontal station order.
  [RunOccupancy.lean](MapFolding/RunOccupancy.lean) uses that information
  and the interval endpoints to derive run occupancy and freshness.
- [AcceptedGapPairing.lean](MapFolding/AcceptedGapPairing.lean) proves that
  every accepted port, inner turn gap, and exterior end has precisely one
  partner. The checked pairs agree on their walls and face each other.
  [AcceptedGapSweep.lean](MapFolding/AcceptedGapSweep.lean) accounts for
  all entering and leaving gaps at each station. Any compatible horizontal
  coordinates that separate the stations yield the full sweep and a
  global height ranking. In particular, acyclicity of the horizontal
  inequalities implies acyclicity of the vertical inequalities.
- [AcceptedRayMatching.lean](MapFolding/AcceptedRayMatching.lean) recovers
  the checked strip at every paired gap. Finite strips and caps give
  indexed upper and lower ray pairs with the corresponding balance checks.
  The accepted boundary trace assigns each ray face to at most one finite
  gap, including where different cut feet have the same boundary code.
  The chosen pairs have opposite boundary orders on the two walls of
  each gap.
  [RayBoundaryOrder.lean](MapFolding/RayBoundaryOrder.lean) proves that the
  selected pairs form nonalternating chords of the opened boundary.
  Every accepted cut has all three feet on one side of each ray chord.
  [BoundaryChords.lean](MapFolding/BoundaryChords.lean) uses the boundary
  tour to order tied cut feet and puts both cut chords and ray chords
  in one noncrossing collection. Each ray endpoint lies strictly between
  consecutive cut feet and identifies its selected pair. Corresponding
  copies of each letter give a noncrossing pairing across the other
  side of the boundary.
  [BoundaryReflection.lean](MapFolding/BoundaryReflection.lean) extends
  that pairing to finite contacts, keeping their reflected positions
  distinct from actual feet. It also locates the exterior contacts by rank.
  [BoundaryConnections.lean](MapFolding/BoundaryConnections.lean) adds
  the connections from station feet to their centerline codes and
  joins both copies of the opening seam. It proves noncrossing on the
  outside.
  [BoundaryArrangement.lean](MapFolding/BoundaryArrangement.lean)
  puts both collections on one finite boundary. Contracting the chords
  attaches each cut foot to its station and identifies each selected ray
  pair.
  [BoundaryOrder.lean](MapFolding/BoundaryOrder.lean) orients intervals
  eastward along the run faces and the ordered exterior contacts. Strict
  finite intervals use marker-gap endpoints and actual contacts.
  [BoundaryPaths.lean](MapFolding/BoundaryPaths.lean) and
  [BoundaryStrip.lean](MapFolding/BoundaryStrip.lean) turn each local
  horizontal inequality into a path along these intervals after
  contraction. [BoundaryOpening.lean](MapFolding/BoundaryOpening.lean)
  gives each nonopening word point a predecessor, so acyclicity implies
  that the opening precedes every other word point.
  [BoundaryCompression.lean](MapFolding/BoundaryCompression.lean) collapses
  each station foot to its centerline code, preserving nonalternation
  and the endpoints of strict intervals.
  [BoundaryPerimeter.lean](MapFolding/BoundaryPerimeter.lean) subdivides
  the wall intervals into directed perimeter edges and verifies that
  every centerline edge has a unique direction. Contracting the neutral
  perimeter edges and page chords gives a finite graph whose acyclicity
  suffices for acyclicity of the original boundary order.
  [BoundaryEmbedding.lean](MapFolding/BoundaryEmbedding.lean) draws the
  perimeter vertices on a line and the two chord pages on opposite
  sides. It verifies the polygonal embedding in cslib-frontier, proves
  connectivity, and derives the face count for a genus-zero rotation.
  Two slots on a page share a face whenever the same chords span them.
  [BoundaryGraph.lean](MapFolding/BoundaryGraph.lean) identifies the
  solver's eastward edges and equality classes with the corresponding
  darts and neutral-edge contractions of this indexed graph.
  [BoundaryExterior.lean](MapFolding/BoundaryExterior.lean) locates the
  closing cap and describes exactly which ordinary perimeter edges are
  neutral. It puts an eastward dart out of the opening and one into the
  closing cap on the same face of the embedded graph.
  [PlanarOrientation.lean](MapFolding/PlanarOrientation.lean) counts
  orientation changes around vertices and faces. A connected genus-zero
  orientation with an incoming and an outgoing edge at every vertex
  has at least two coherently directed faces.
  [PlanarCycle.lean](MapFolding/PlanarCycle.lean) proves that a simple
  cycle is the boundary between two face colors and that the forward
  darts stay on the same side throughout the cycle.
  [RotationRestriction.lean](MapFolding/RotationRestriction.lean) retains
  selected edge occurrences in a genus-zero rotation and preserves face
  steps between retained darts. [PlanarSide.lean](MapFolding/PlanarSide.lean)
  uses this restriction to keep the faces on one side of a simple cycle
  and obtains one exterior face. [PlanarAcyclicity.lean](MapFolding/PlanarAcyclicity.lean)
  rules out a directed cycle when every face has both signs and every
  monochromatic vertex is incident to a common face.
  [NeutralContraction.lean](MapFolding/NeutralContraction.lean) constructs
  a genus-zero rotation on the retained darts. The new vertex labels
  identify exactly the classes generated by neutral edges, and retained
  darts on a common face stay on a common face.
  [BoundaryClosing.lean](MapFolding/BoundaryClosing.lean) gives incoming
  edges at all nonopening word points and outgoing edges at all
  nonclosing word points in the perimeter quotient.
  [BoundaryContraction.lean](MapFolding/BoundaryContraction.lean) embeds
  the perimeter quotient in the contracted vertex labels and carries
  strict steps to the contracted orientation. Every monochromatic vertex
  is incident to the same exterior face, which has both signs.
  [BoundaryPagePairs.lean](MapFolding/BoundaryPagePairs.lean) finds an
  oppositely oriented partner on the same face for every strict dart
  on the outside page, including the exterior arcs and slots affected
  by compression.
  [BoundaryInside.lean](MapFolding/BoundaryInside.lean) locates strict
  slots and matched rays in the compressed trace. Cut chords span both
  walls of a checked strip or neither. Matched rays inside a segment
  belong to the facing gap at its departure port.
  [BoundaryInsidePartners.lean](MapFolding/BoundaryInsidePartners.lean)
  pairs each slot of an active strip with a slot on the opposite wall
  spanned by the same inside chords.
  [BoundaryWallDirections.lean](MapFolding/BoundaryWallDirections.lean)
  verifies the opposite directions on those walls, including at the
  opening, and gives an inside-page partner for every active slot.
  [RayCoordinates.lean](MapFolding/RayCoordinates.lean) identifies the
  word points paired by those checks. Each ray has at most one match on
  either face, and any two points in one class are joined by a directed
  path of matches. Stations stay in singleton classes.
  Acyclicity of the strict order on the resulting classes is equivalent
  to existence of a bounded horizontal layout that realizes the matches.
  Acyclicity of the contracted boundary implies acyclicity of that order.
- [AcceptedCenterline.lean](MapFolding/AcceptedCenterline.lean) uses the
  sweep to prove that no third run crosses a turn connector. A horizontal
  layout for the ray classes therefore gives a simple centerline that
  reads back to the accepted word.
- [WallPlacement.lean](MapFolding/WallPlacement.lean) identifies the rays
  of a finite wall with the rays of its run strictly between the slot
  stations. [RayVisibility.lean](MapFolding/RayVisibility.lean) proves
  that a selected pair sees each other across its gap, and that every ray
  with a run below it is matched on the first run it meets. This
  establishes the matching-rays check for any compatible layout.
- [GapWindow.lean](MapFolding/GapWindow.lean) recovers the geometric
  facing and exposed windows of the accepted gaps.
  [AcceptedBalance.lean](MapFolding/AcceptedBalance.lean) proves that the
  checked transitions carry the measured coverage and balance across
  successive pieces of each run. Every segment ends at a checked marker
  or run endpoint. Together with connector clearance and matching rays,
  this yields a checked ray diagram from any compatible horizontal
  layout of an accepted tree.
- [CenterlineDrawing.lean](MapFolding/CenterlineDrawing.lean) builds the
  run list from word-point coordinates and run heights. The tree's
  inequalities guarantee that it reads back to the original word, and
  matched ray indices give markers on the corresponding runs. With
  distinct heights and separated station coordinates, validity reduces
  to clearing the vertical connectors, matching each ray on the first
  run below it, and balancing the constrained segments.
- [ThesisExamples.lean](MapFolding/ThesisExamples.lean) gives both a static
  stack and a ray diagram for **ENWS**, which §2.2.1 and Figure 2-8 describe as
  nonfoldable. [ThesisDiagnostics.lean](MapFolding/ThesisDiagnostics.lean)
  checks that moving the start past the lower N makes the first gap
  balance. The last run extends past the east turn before reaching S,
  leaving part of the upper gap uncovered. The same file checks two
  examples of injective matching from the discussion of Appendix A.
  A second diagram checks why a gluing cut through
  a partially exposed gap must retain coverage information. The recurrence
  accepts checked trees for both diagrams and for a single straight run.
  The middle N of **NENWS** bounds two unconstrained segments in a checked
  diagram. Deleting it removes the match for the other N and gives
  nonfoldable **NEWS**. Coverage of the adjacent segments alone cannot
  justify the deletion suggested in §2.2.1.
  The same file proves that **NEWN** is nonfoldable. Inserting WE into
  foldable **ENWS** can give nonfoldable **ENWEWS**. In a checked drawing
  of **NWEEWS**, the first W and E bound an unconstrained segment.
  Deleting both gives **NEWS**. The cached search accepts **NWEEWS** and
  rejects **NEWS** by the corresponding diagram proofs.
  [Morgan, §2.2.1 and Figures 2-8–2-9](https://erikdemaine.org/theses/tmorgan.pdf#page=21)
- For **WNWW** the search accepts a tree whose exterior rank labels at the
  start and the last turn contradict the horizontal order forced by their
  finite contacts. The word admits a checked drawing. Thus a reconstruction
  that preserves every label as a literal station rank would require more
  than the current local checks.

## Exact reference solver

[Exact.lean](MapFolding/Exact.lean) reduces static stack existence to SAT.
`Exact.solve` uses the cslib-frontier DPLL solver and `Exact.solve_iff` proves
that its answer is equivalent to `FlatFoldable` for every labeled two-row map.
`Exact.findStack` also returns a certified layer order when the map folds.
The solver has DPLL worst-case running time.

## Earlier reductions and special cases

The general proof in [Correctness.lean](MapFolding/Correctness.lean)
settles both directions. The following results document earlier
reductions, some of which impose stronger requirements on the stack.

`solveWord_iff_diagram` and `solveWordCached_iff_diagram` in
[BoundaryFiniteCaps.lean](MapFolding/BoundaryFiniteCaps.lean) prove that both
gluing searches accept exactly the words admitting a valid ray diagram.
`solveWordCached_iff_indexed_diagram` supplies a drawing indexed by the
original word, with distinct run heights and separated stations.
`solveWordCached_iff_indexed_balance` expresses the last check as a signed
sum of visible word markers at each covered gap.
`solveAssignment` reads a fully labeled map and runs the cached search,
with the same ray-diagram specification.
[CorrectnessReduction.lean](MapFolding/CorrectnessReduction.lean) combines
earlier sufficient conditions in `solveAssignment_correct_iff_no_long_alternating_runs`.
`solveAssignment_correct_of_remaining_ceiling_cases` combines the two
ceiling obligations for soundness with a completeness case now proved above.
The stronger reduction `solveAssignment_correct_of_highest_gaps_after_paired_caps`
raises any locally highest run with a visible ray or an endpoint
attachment. A turn on the attaching page can expose the terminal tunnel when
it encloses the retained drawing and an incident gap of every other
junction on the page lies outside its inner tunnel. A ray can certify
this by separating the gaps. Another turn on the same page as a ray
can rule out nesting through its two links. When two consecutive turns
share an outer tunnel, the neighboring rays also rule out nesting
across the two folded pages. The rule uses either matching rays at the
two turns or a consecutive matching ray beyond the second turn.
Two rays with opposite orders at the selected ends also expose a link.
When the far tunnel of the first ray lies in one tunnel of the second
ray and the attaching port lies in the other, both first-ray links
stay outside the port's walls.
These rules apply when the terminal ceiling overlaps a retained interior gap.
When the two highest gaps are consecutive at an endpoint, extending
the higher run after removing the terminal one gives a shorter drawing.
Reattaching the lower ceiling preserves the order of the retained walls.
The same construction handles three consecutive terminal gaps when they
are the highest three, starting with the highest and ending with the
second highest. The two removed runs fit inside the original roof,
and two terminal turns restore their nesting and the retained wall order.
It also handles an ascending chain of unmarked final runs above all earlier
runs. Every earlier gap that overlaps the chain must reach past the lowest
run's start in its direction of traversal. Extending that run preserves
those overlaps, and the terminal west turns restore the entire chain.
The same repair allows both east and west turns when the relative heights
of every overlapping pair agree with the turn after the earlier run,
reading toward the endpoint. Each inserted tunnel inherits the preceding
tunnel's containment relations with the retained prefix. Reversing the
run list gives the corresponding repair at the initial end.
At either endpoint, the cap can start below retained runs that miss it.
Raising it above the retained runs and below the rest of the chain preserves
the checks, the height order at every overlap, and the comparisons that govern
mixed east and west turns. The repair then restores the whole chain.
A second-highest terminal gap can be deleted when the highest gap is
interior and nonadjacent. A disjoint terminal gap never hides rays from
the higher run. An overlapping terminal gap lies entirely under it by
connector clearance. If the retained roof stays covered, the rays
revealed by deletion have the balanced sum of the deleted run.
This gives a shorter accepted word for the terminal pruning induction.
The deleted run can be restored just inside the roof when its port and
its lower overlap contacts reach the roof by rising overlaps. The roof's
own turn on the attaching page can certify that these slots avoid a
retained link even when one of its gaps does not reach the roof.
A retained ray can separate the roof's port from that link. If the
terminal port already encloses all the required lower contacts, the
restored tunnel can sit immediately around that port, inside the roof.
Reversing the traversal gives the same reduction at the other endpoint.
A ceiling can span two anchors with the same strict
containers when the slots agree with the ports on each folded page.
Every insertion that encloses a retained tunnel has such anchors at
its extreme enclosed walls. The redraw preserves the checks and all
overlap nesting requirements. Two disjoint highest gaps can also be added to a
shared lower order using disjoint anchors or links on different pages.
The remaining soundness cases have a highest gap with a single lower
component and lack these attachment and two-ceiling certificates. When their top two gaps are
disjoint, the remaining gaps belong to one common lower component.
An overlapping interior second ceiling has a visible ray, a common lower
base, or a cut crossed by exactly the two ceilings. The crossing runs
go in opposite directions, so the intervening traversal is an excursion.
Replacing that excursion by a turn gives a smaller checked exterior
drawing whenever it removes a whole run.
Each clipped drawing preserves the overlap components of its retained
segments. The two ceilings still enclose their respective components.
For a rising excursion in either direction, adding two caps gives an interior
order with both ports exposed when the capped word has smaller induction size.
Inserting two matching test markers at the cut preserves validity and
shows that the shortcut removes an even number of junctions. The exterior
wall order transfers to the original retained columns with the same
letters, pages, phases, and overlap nesting.
The retained exterior links avoid crossing the two links that join the
corresponding walls at the cut. When each exterior private gap reaches
the upper ceiling by rising overlaps, the exterior order exposes both
common walls on its required page. The interior order preserves its
exposure and overlap nesting when transferred to the original columns.
If every interior private gap reaches the lower ceiling by rising
overlaps, the smaller uncapped interior order exposes both ports.
When the interior gaps reach the upper ceiling, one cap exposes the
lower port and upper-ceiling containment exposes the other port.
Together the exterior and interior orders assemble the full drawing.
Traversal reversal preserves the cut, visibility, and rising paths, so
both rising and falling excursions admit these constructions. Two
junctions outside a nonempty excursion pay for one cap. In that case,
if the cut still gives no layout, some retained local maximum is
disjoint from both ceilings.
For two nonadjacent ceilings, pruning an initial or final run gives the
lower wall order by induction, including when the other ceiling is interior.
Rising overlaps and link intervals in the drawing can certify the placements
of two disjoint ceilings. A chain of retained rays separates the anchors
when every step follows the same wall order. With nested anchors, the higher
ceiling encloses the lower one. On a shared page, the lower anchor must rise
to the higher port or be separated from it by retained rays.
The same assembly can start with two lower unmarked runs. The selected
roof must be highest wherever it meets another run, and its companion
must be highest at each overlap among the remaining runs. Raising the
pair preserves the drawing checks and the rising paths that certify
the anchor slots or the placement of a final run just inside the roof.
Two ceilings on different folded pages can attach to a shared base.
On the same page, the exterior port can fit the second ceiling through
a rising path to its attaching tunnel or through the base enclosure.
For disjoint ceilings over an exposed common base, one insertion order
works for all same-page ports when the word has at least six junctions.
When the base root spans its component, exterior turns attach to the
root gap itself. This forces the two ceilings to the same terminal end
unless the word has at most two junctions. The terminal-cap
constructions handle these spanning bases directly.
The same cap repair applies when both ceilings lie within the base
root’s horizontal interval.
The earlier reduction left north-opening cases with at least seven ray
letters and four turns.
They exclude both double-descent valley orientations
and the turn sequences EEWE, EEWW, and WEWW. The EEWE reduction also
allows arbitrary leading west turns, in either traversal direction.
[AlternatingFourTurnValley.lean](MapFolding/AlternatingFourTurnValley.lean)
proves completeness for east-west-east-west words with rays in the two
outer runs and the two descents. The middle ascent can be ray-free.
An outer run that cannot match its valley floor forces a nested
projection in the opposite reading direction. If its two descents have
equal lengths, the opposite projection rules out mutual containment of
their opening tunnels. With a ray-free ascent, the two traversals force
at least one outer run to match its valley floor.
A nested E-W-E valley can attach to a leading cone of west turns and
rays. In a W-E-W-E word with ray endpoints, the two maximal projections
of the floor give a nested match in one direction. If either projection
leaves its inner arm, its last host supplies the entry. If both span
the floor, containment of their hosts selects the inner projection.
A ray-free arm has a constant projection, and the corresponding
nested match uses a balanced suffix of the floor. This proves
completeness for the W-E-W-E turn sequence with ray endpoints.
For the remaining west-leading E-W-E words, the opening arm must
match into the floor in either applicable reading direction.
An east-east-east-west word also satisfies completeness when the opening
run has an anchored match into the second run. In reverse, the matched
suffix of the second run supports a new highest run while preserving the
opposite extreme endpoint. The proof applies in either traversal direction.
When the middle descent matches a prefix of the bottom run, either outer
arm can instead match the second run together with the exposed tail of
the bottom run. The unused end of that sequence can extend beyond the
matched arm. Lean constructs the checked drawing for either match.
[TripleDescentCombinedFloor.lean](MapFolding/TripleDescentCombinedFloor.lean)
If both static arm projections span the valley and neither passes its
entering host across the matched section, one projection reaches its far
end. The matched section contributes zero to the adjusted prefix balance,
so its deletion preserves the labels and balances at the retained crossings.
[TripleDescentStaticProjection.lean](MapFolding/TripleDescentStaticProjection.lean)
A static fold can also contract the matched section by placing two new
seam walls while preserving the order of all other walls. The placement
must satisfy the two adjacent junctions and preserve their crease regions
on each folded side. The resulting two-turn valley supplies the match.
[TripleDescentContraction.lean](MapFolding/TripleDescentContraction.lean)
The remaining cases also exclude words that splice at the final runs of two checked
factors, with the second read backwards. Only runs higher than the join
must stop short of it. The two diagrams may thus join at different
types of endpoints, such as a highest run and a horizontal extreme.
At the word level this certificate is equivalent to a splice at two
extreme finishes, since a clear finish can extend to an extreme.
A bridge with extreme endpoints at opposite horizontal ends converts
a finish clear of higher runs into an extreme finish. From there, any
sequence of checked bridges and words without east turns preserves
the extreme finish.
A matched double descent supplies a bridge for arbitrary ray-run lengths.
Terminal exposure supplies extreme finishes for factors with at most two turns,
alternating three-turn factors, and double descents with a leading west cone.
A west turn and an east turn at the bridge boundaries certify the exposures
when each encloses its factor.
[FourRayCompleteness.lean](MapFolding/FourRayCompleteness.lean) checks the
reduced words with at most four rays using explicit diagrams and LRAT refutations.
[FiveRayCompleteness.lean](MapFolding/FiveRayCompleteness.lean) reduces the
five-ray cases to checked drawings and refuted contiguous factors.
[SixRayFourTurnCertificates.lean](MapFolding/SixRayFourTurnCertificates.lean)
checks the remaining six-ray words with four turns by the same method.
[SixRayManyTurnCertificates.lean](MapFolding/SixRayManyTurnCertificates.lean)
extends that check to six-ray words with at least five turns.

For each static refutation, [StackCore.lean](MapFolding/StackCore.lean)
checks only the clauses used in the certificate. A valid stack would
satisfy every one of them under its comparison valuation. This avoids
expanding the full cubic list of transitivity clauses in the kernel.
[CertificateFile.lean](MapFolding/CertificateFile.lean) uses the
cslib-frontier LRAT checker to verify that the clauses cannot all hold.
For other formulas it checks that the clauses form a sublist of the
original formula. The polynomial decision theorem is independent of
these finite classifications.

The correctness reduction combines these results and the exposed split
construction with the remaining ceiling orders for soundness.
The reduced-word criterion excludes adjacent EE and WW. Deleting
such a pair preserves cached acceptance and static
foldability.
[RayTurnPairContraction.lean](MapFolding/RayTurnPairContraction.lean)
[TurnContraction.lean](MapFolding/TurnContraction.lean)
The reduction also rules out alternating ray runs with more disjoint
internal tunnel pairs than walls outside the run. Contraction of such a
run preserves both cached acceptance and static foldability.
[AlternatingRayReduction.lean](MapFolding/AlternatingRayReduction.lean)

- Soundness for checked words of length at least eight with a maximal overlap component of
  at least five gaps and at least two distinct nonoverlapping pairs.
  The component has an internal ray and lacks a local wall order with
  opposite folded sides at its interfaces. Components of at most four
  gaps are handled by the small-component and four-gap constructions.
  [FourGapRayChains.lean](MapFolding/FourGapRayChains.lean)
  [FourGapSingleRayOrders.lean](MapFolding/FourGapSingleRayOrders.lean)
  The residual component has at least two distinct lower runs. The
  single-lower-run construction has no size bound. An uncovered ceiling
  overhangs a terminal end of the lower run, so only the other end of
  the lower run needs to be exposed.
  [CoveredRunCeiling.lean](MapFolding/CoveredRunCeiling.lean)
  Under a covered ceiling with two lower heights, each child is a
  single floor gap or an intermediate gap over a contiguous floor
  interval. Coverage balances the interval. Unit intermediate gaps
  and gaps bounded by matched rays give the spanning gaps that
  determine the contact parities and allow the child orders to join.
  With aligned exterior rays, a nonterminal contact port in a
  cut-free end child can certify the folded side of an exterior port
  that stops short of the contact. The two exterior rays then lie on
  opposite sides by the span of the ceiling.
  [CoveredCeilingBlock.lean](MapFolding/CoveredCeilingBlock.lean)
  [CoveredCeilingTwoLevels.lean](MapFolding/CoveredCeilingTwoLevels.lean)
  An uncovered ceiling with one lower ray run on either side of an
  empty cut also has a certified order. Each run reaches a different word
  endpoint, and every exterior ray aligns with an endpoint of the ceiling.
  [UncoveredTwoRunCeiling.lean](MapFolding/UncoveredTwoRunCeiling.lean)
  In general, each nonempty side of the empty cut is a chain of
  touching lower components. The chains can be assembled with alternating
  contact sides, child orders exposing their joining walls, and compatible
  exterior and turn ports. When both exterior interfaces align with
  the ends of the ceiling, this gives a certified component order.
  [CeilingCutChains.lean](MapFolding/CeilingCutChains.lean)
  For cut-free lower children, spanning gaps determine the contact
  sides and expose the required ports. Aligned exterior interfaces
  then give a certificate from the checked drawing and the cut, even
  when either side has no lower columns.
  Lower children away from the exterior can also retain turns when
  the interior children have spanning gaps and the outer children
  are cut-free.
  [CeilingCutPorts.lean](MapFolding/CeilingCutPorts.lean)
  Cutting the drawing inside the ceiling preserves the diagram checks
  on both sides. The two slices read the prefix and suffix at the gap
  and certify solver acceptance of each. Clipping preserves the
  overlap components of retained columns and keeps the shortened
  ceiling as the root of its component.
  The traversal list identifies each retained gap by its original
  position, with only the ceiling's endpoint changed on each side.
  After normalizing the first heading, each slice again has indexed
  coordinates with the same word, segment indices, and overlap components.
  [CeilingCutRestriction.lean](MapFolding/CeilingCutRestriction.lean)
  Orders for the shorter words transfer to the original wall indices.
  The two halves assemble when their shortened ceilings enclose the
  lower columns and the aligned exterior ports remain exposed.
  Connections below the ceiling stay on one side of the cut.
  [CeilingHalfOrders.lean](MapFolding/CeilingHalfOrders.lean)
  For an uncovered nonterminal ceiling, the component order follows from
  the component-order property on strictly shorter words. A lower exterior
  port sharing a folded side with a retained ceiling turn must lie in that
  turn's half. Exposure in that half supplies the comparison for reassembly.
  If the ceiling itself meets one exterior interface and the interfaces
  have opposite folded sides, the required half placement follows from
  the checked drawing. The other interface may miss the ceiling endpoint.
  When both exterior interfaces share a folded side, both ports must lie
  below the ceiling. The right interface determines which half lies lower.
  The induction property requires overlap nesting,
  enclosure by the highest gap, and compatibility at exterior ports.
  It holds for every component in a drawing with at most two runs.
  More generally, it holds when all gaps below the component maximum
  lie on a single run, for turn-only components, and for ceilings with
  chain certificates, including cut-free lower components when the ceiling is
  terminal or one side is empty. Proving it in the remaining cases
  would give soundness of the public solver.
  [CeilingCutInduction.lean](MapFolding/CeilingCutInduction.lean)
  A final run can be deleted if each of its segments is maximal.
  This preserves the ray-diagram checks and the traversal indices of
  the surviving gaps. The lower components of a deleted ceiling
  become maximal components in the shorter drawing. For an uncovered
  ceiling, the prefix orders give the child orders when the attaching
  gap is highest in its child or the child retains no link on the
  attaching side. Spanning interior children, a cut-free outer child,
  and aligned interfaces give the contact parities and exterior ports
  when the ceiling starts at the attaching turn.
  Under a covered ceiling, the prefix supplies the child orders across
  its full span. Cut-free end children and spanning interior gaps
  give a certificate, including when an interior child retains rays.
  [RaySplice.lean](MapFolding/RaySplice.lean)
  [CeilingCutInduction.lean](MapFolding/CeilingCutInduction.lean)
  A ceiling on a maximal first run similarly uses the suffix.
  Orienting the suffix preserves its lower components, and the transfer
  accounts for the change to the initial phase and folded-side indices.
  [InitialRunCeiling.lean](MapFolding/InitialRunCeiling.lean)
  The checked drawing of SESESWW shows why requiring enclosure for
  every pair in the overlap forest is too strong. Two such pairs
  force a link crossing, even though the word admits a fold that
  respects direct overlaps and enclosure by the highest gap.
  [CeilingContainmentExamples.lean](MapFolding/CeilingContainmentExamples.lean)
  The word has no adjacent EE or WW. After trimming leading and trailing E/W
  turns, it still has at least seven junctions and an east turn before a
  west turn.
  A checked final run also permits deleting an exposed suffix of
  rays. If the original terminal gap is uncovered, the enlarged gap
  stays uncovered and the run endpoints can stay fixed. A highest
  final run can instead stretch its terminal gap beyond all lower runs.
  Doubling the abscissas lets us clip the last ray when its outgoing
  gap is maximal in its overlap component. The surviving gaps retain
  their traversal indices, heights and overlaps. Components with a
  retained root keep that root, and the children of the deleted root
  become maximal components of the shorter drawing.
  For covered and uncovered terminal ceilings with compatible ports,
  their lower wall orders now come from the clipped prefix.
  For a covered terminal gap, the clipped prefix also certifies the
  facing-port order needed when consecutive contacts below the ceiling
  use the same folded side. Lower ports entering from the left can
  stay exposed even when they share a side with the first contact.
  When the clipped components have opposite parities at their span
  endpoints, the full terminal component can be reassembled with
  exterior ports at either end and inherits the same parity property.
  Empty cuts through uncovered nonterminal components preserve the
  endpoint comparisons in both shorter halves. A ray fixes the span
  endpoint at its abscissa when it lies on the ceiling.
  For an uncovered nonterminal ceiling, these comparisons put
  each exterior port on the side of its corresponding half.
  Marked final gaps, covered or uncovered, inherit orders from
  the shorter drawing when its components satisfy span parity.
  The same span-parity transfer applies to covered unmarked final turns.
  Traversal reversal transfers these parity proofs to marked or
  covered initial gaps.
  Partial wall orders reverse with the same wall coordinates and
  exposure comparisons. This supplies wall orders for marked initial gaps.
  An uncovered initial or final turn can be assembled when the ceiling
  spans its component and the attaching gap is the child root or no
  retained cut uses the attaching side. An uncovered turn may also
  overhang its attaching child at either word endpoint when it attaches
  at that child's root. Every covered endpoint turn attaching at a child
  root inherits its lower wall orders from the shorter word. The child
  span phases locate the attaching port in the contact chain, and the
  root enclosure preserves the exterior port comparisons. A covered
  endpoint turn can also attach below its child root if no retained cut
  uses the attaching side and the attaching gap lies above and overlaps
  each exterior port it must enclose.
  For any covered ceiling, child span parity puts both turn ports on
  exposed ends of the child chain. Child orders assemble when a lower
  exterior port on the same page as an attaching turn fits inside
  that turn's port. Exterior rays aligned with the ceiling edges
  satisfy this condition without further comparisons.
  A covered ceiling that spans its whole component therefore assembles
  when its lower children retain only turns. The span places the
  attaching turns at child boundaries and aligns the exterior rays.
  A recursive covered decomposition can use covered children at
  either end. At each level, an attaching turn can meet a span
  endpoint or the root of a covered child that encloses its lower
  gaps. Wall orders pass their exposed ports up from the leaves.
  For an uncovered ceiling, split the lower components into
  chains of touching spans. At most one end of each chain needs
  exterior exposure. The chains assemble independently, and a
  turn and an exterior port on the same page use the same lower
  component. This also applies to ceilings inside other components.
  In either construction, a turn can attach below its child's root
  on a page without retained links if the exterior ports on that
  page are enclosed by the attaching tunnel. Turn-only leaves can
  enclose their lower tunnels inside the root. Their other ports need
  to meet the span ends only on pages with retained links. A leaf
  with no retained cuts exposes every gap.

  When two disjoint ceilings share a lower component, their wall order can put the
  geometrically lower ceiling outside the higher one. The recursive
  decomposition tracks that enclosing gap separately so a parent
  can attach to it. Lean verifies this construction for **WESNWW**.
  [CeilingPairOrders.lean](MapFolding/CeilingPairOrders.lean)
  [CeilingContainmentExamples.lean](MapFolding/CeilingContainmentExamples.lean)

  A recursive certificate can stack successive ceilings over one base.
  Each insertion preserves exposure when the exterior ports fit the new
  turn links. The **SNWEW** certificate uses an interior attachment on
  a page with a retained ray. In **WEWEWENE**, a rising chain of overlaps
  supplies the required containment for two disjoint gaps. An attaching
  turn transfers a common phase on the base's exterior turns to the
  second ceiling. A spanning base supplies that phase and its exterior
  endpoints. Only the ports of cuts to the highest ceiling need rising
  paths. In **NWEEW**, one lower local maximum is disjoint from the second
  ceiling, but the required port overlaps it. Maximal
  sublevel orders only need overlap comparisons and exposed interfaces.
  Their enclosing tunnel may be below the highest gap.
  [CeilingPairOrders.lean](MapFolding/CeilingPairOrders.lean)
  [CeilingContainmentExamples.lean](MapFolding/CeilingContainmentExamples.lean)

  If no enclosing gap gives a recursive certificate, Lean finds a
  lowest failing sublevel whose strict sublevels already have certificates.
  An ordinary assembly then has a child with two conflicting forced
  ports or a forced port the child cannot enclose. The same obstruction
  records the failed base conditions for the single-base and paired-ceiling
  constructions.
  On a maximal final run, a covered gap after the first marker inherits
  its child orders from the shorter prefix. The final run's entering
  turn attaches to a different component.
  A covered gap before the last marker of a maximal first run has the
  corresponding construction from the shorter suffix.
  The joint induction makes both properties available for each
  shorter word. Its remaining wall-order cases have covered ceilings
  or uncovered endpoint ceilings. The general sweep supplies compatible
  orders without this case split.
  The joint induction applies the existing ceiling certificates before
  passing unresolved components to its order and span-parity obligations.
  A maximal component between the word endpoints has opposite folded
  sides at its exterior interfaces. The parity induction handles such
  components directly.
  A covered component containing neither word endpoint also has
  opposite span sides when its two end children have opposite span sides.
  Spanning gaps certify this condition, as do end children with no
  retained cuts. The same parity rule applies when both word endpoints
  lie to one side of the ceiling. Both endpoints in a single end child
  also suffice, even when an endpoint lies beneath the ceiling.
  Spanning gaps in the interior children certify alternating contacts
  independently of the word endpoints. The lower crossing parity can change
  between interior cuts only through a word endpoint at or below the ceiling.
  A recursive certificate tracks the right-end parity of gaps visible
  on the upper boundary. It starts with a spanning gap and propagates
  through covered ceilings anchored at one span edge or a retained turn.
  It also propagates through a ceiling with two anchored edges. For a
  nonterminal maximal gap, each edge is anchored by a ray or a turn
  into a lower child. An uncovered endpoint turn can use a certified
  attaching child even when its attaching gap lies below the child's root.
  An exposed attaching port supplies the full wall order at an uncovered
  final turn when its exterior ports satisfy the geometric compatibility
  condition.
  Every sublevel component of a checked drawing has opposite folded
  sides at its span endpoints. At an uncovered ceiling, a synchronized
  pair of opposite rays at a lower child's boundary aligns its folded
  side with the ceiling. Covered ceilings combine their children's
  span parities. The same argument certifies the visible phase of
  uncovered ceilings and covered ceilings with contacts if their
  children's visible phases are available. A covered ceiling with
  known span parity also determines a missing child parity from its
  siblings, including either end child. The soundness reduction now
  requires only the remaining ceiling wall orders.
  [TerminalRayCeiling.lean](MapFolding/TerminalRayCeiling.lean)
  A covered decomposition with both word endpoints outside its maximal
  component also supplies a wall order. If those endpoints straddle
  the component, their crossing contributes one to the parity used
  at each depth. The decomposition then requires spanning interior
  gaps at the opposite depths.
  [RecursiveCeilingAssembly.lean](MapFolding/RecursiveCeilingAssembly.lean)
  A covered ceiling with alternating contact sides can also retain turns
  in its end children. When the ceiling turn ports and exterior ports span
  their children, a spanning gap or one-sided exits determine each end
  child's span parity. This supplies the local wall order and the span
  parity of the ceiling. The end-child parity certificate also applies
  when the interior children contain rays. The order construction can
  combine turn-only end children with recursively covered interior children.
  [TurnSweepAssembly.lean](MapFolding/TurnSweepAssembly.lean)
  [RecursiveCeilingAssembly.lean](MapFolding/RecursiveCeilingAssembly.lean)
  Components away from the clipped ray inherit their full wall order,
  including exposure and comparisons at exterior ports.
  A new exterior port is also exposed if it lies on the enclosing gap
  and adds no same-side comparison.
  [RetainedComponent.lean](MapFolding/RetainedComponent.lean)
  [RayExtension.lean](MapFolding/RayExtension.lean)
- Completeness for statically foldable words of length at least eight
  with a north opening, an N/S endpoint, an east turn before a west turn,
  and no adjacent EE, WW, or EW. The induction assumes cached acceptance for
  every shorter statically foldable word, including each proper factor.
  Two checked factors ending at their highest runs can be joined by a word
  whose west turns precede its east turns, with the right factor read in
  reverse. NESWS is accepted, and no checked drawing of it can finish
  at its highest run. A contiguous EW between rays in a
  reduced word would belong to a ray-bounded alternating valley, which
  both the cached solver and the static stack model reject.
  [AlternatingValleys.lean](MapFolding/AlternatingValleys.lean)
  [RayReflection.lean](MapFolding/RayReflection.lean) exchanges north and
  south while preserving static foldability and cached solver acceptance.

Both cases exclude ray-bounded valleys consisting of one descent chain and
one ascent chain after trimming terminal turns. They also exclude words
obtained by inserting equal turn pairs into accepted seeds that have at
most six junctions or at most two turns.
The cached solver is correct for all words with at most
three turns.
The word avoids the patterns in `KnownValleyObstruction`. Two-turn valleys
with nonempty outer ray runs are settled for all three run lengths.
The cached search accepts exactly when a whole outer run matches the middle
run with zero balance in the gaps towards the shared turn. An anchored match
constructs a static stack, and a static stack supplies an anchored match by
projecting the middle run onto an outer run and reading its first crossings.
Both a static fold and an accepted drawing rule out an unarranged two-turn
valley as a contiguous factor. The remaining cases also exclude an anchored
valley followed by a suffix with every west turn before every east turn, in
either reading direction. Two oppositely oriented anchored valleys can
be joined through a word whose west turns precede its east turns. If the
shared run contains more rays than either valley floor, both outside
matches are necessary and sufficient.
For a two-turn valley, exposing both terminal walls on the next folded
side is equivalent to admitting a checked diagram whose final run is
highest. Extending an exposed stack by a sufficiently long ray suffix
forces a match of the opposite arm. Terminal exposure also characterizes
the existence of a checked drawing whose endpoint is clear from above,
for both a two-turn valley and a single east descent. A west turn followed
by a word with every west turn before every east turn and then an east turn
can join two such factors. Each end tunnel encloses its own factor, supplying
terminal exposure and a checked splice for the completeness induction.
For an arbitrary checked drawing with an endpoint beyond every earlier
span, adding one west turn gives a highest run spanning the entire
drawing. The component-order property for that extension implies
terminal exposure in the original word's static stack.
Two checked drawings ending at horizontal extremes can also be joined
after reversing one of them. This splice allows either final run to lie
below earlier runs. It reduces completeness to finding a split of each
static fold into two factors with terminal exposure and constructing a
checked drawing ending at a horizontal extreme for each exposed factor.
The factor construction is verified for ascending cones, a single east
turn with a nonempty opening ray run, and ray-bounded two-turn valleys.
An extreme endpoint can be extended through any sequence of rays and
west turns and still end beyond the earlier spans.
Static terminal exposure also survives those extensions. In either model,
the longest suffix with an exposed finish when read in reverse starts at
the beginning of the word or immediately after a west turn.
An equal pair of turns preserves terminal exposure in a static fold and
can be restored in a checked drawing with an extreme finish. For the
exposed-split construction, it suffices to consider words with at least
three turns, ray endpoints, an east turn before a west turn, and no adjacent
EE, WW, or EW. Long alternating ray runs can also be shortened for this
construction. The joined stack of the shorter factors exposes their
shared column, and restoring the two rays preserves that exposure.
A matched arm exposes an endpoint of a ray-bounded two-turn valley.
Alternating three-turn valleys with ray endpoints also admit exposed splits.
An anchored left match exposes an interior split, and a nested right match
exposes the initial page. Completing a nested suffix through a prefix of
rays and east turns preserves its initial exposure.
A leading turn can be restored in a checked drawing with an extreme
finish. Reversal makes the finish an extreme start, and a short turn
at the other end preserves that separation.
A terminally exposed order with an initial ray can be extended by a
ray to rule out adjacent EW in a reduced word. Extending first by a
west turn also rules out a terminal east turn. The remaining
extreme-finish construction concerns ray-ended words containing an
east turn, with at least three turns and no adjacent EE, WW, or EW.
It also suffices to exclude long alternating ray runs. Shortening such a
run preserves static terminal exposure, and reinserting the two rays
preserves the extreme endpoint in the checked drawing.
For a west-east peak, a sufficiently long ray extension forces a
nested match. For a double descent, reversing the exposed one-east
suffix gives an extreme start. The additional turn and ray run extend
the drawing on the far side without covering that start. The resulting
rightmost highest run can be spliced to a descending cone, so a leading
word with no east turns can precede the double descent.
If a west turn and rays follow the double descent, terminal exposure of
the final valley supplies the match for the double descent's drawing.
Static foldability alone gives a match on one arm of that valley.
A left-arm match yields the extreme finish, while a right-arm match
anchors a reversed valley followed by a cone. Completeness therefore
also holds for the reversed family, with arbitrarily many trailing
east turns. Both families are excluded by
`solveAssignment_complete_iff_excluding_double_descent_valleys`.
The solver is correct for a double descent followed by one or two west
turns, with arbitrary earlier west turns. In the two-west case it also
supports arbitrary trailing east turns. A match in the middle valley
supplies a capped stack for the bare double descent. The ray chain puts
the suffix beginning at its attaching child in one interval. Inserting
the first east turn around that interval puts its two initial walls in
the same region on the preceding page. Earlier rays and west turns can
then be added inside the cap.
The east-east-west-east pattern is also correct for all ray-run lengths.
If its first run is highest, removing that run preserves the checked
suffix. Otherwise the inner valley has an anchored left match.
The same two match constructions supply soundness and completeness.
For completeness, each match yields a highest finish facing the rest of
the word. In the nested case the highest finish appears in reverse, where
the original leading west turns come after the reversed descents.
The west-east-west finish uses a long ray extension to force the nested
match in reverse. Its positioned drawing starts beyond all lower runs.
For east-west-east with an unmarked ascent, the opening arm can be
inserted below the ascent in the reversed drawing. Its matched rays
replace the rays it hides with the same total balance.
An east-west-east extreme finish exists exactly when three matches
are compatible. The first descent matches a window of the final descent,
the opening arm matches a suffix of the first descent in horizontal
order, and the ascent matches the rays visible after those two placements.
Terminal exposure supplies the three matches in the same wall order.
An order-preserving ray extension forces both projections. The opening
projects into the ascent throughout the overlap, and first crossings
show that both compressions preserve every ray used by the ascent.
[ValleyThirdTurn.lean](MapFolding/ValleyThirdTurn.lean)
[CorrectnessReduction.lean](MapFolding/CorrectnessReduction.lean)
A split exposed on the two folded sides of a static wall order induces
the required terminal exposure in each factor by restriction and reversal.
The word **NNNNENW** has one valid wall order with every split blocked
and another with an exposed split at gap 4.
Two independently exposed factor orders can also be assembled into a
static fold. On each folded side, the links of one factor stay in a
single interval relative to the shared walls. The assembly reverses the
order of the factor blocks above the shared tunnel to preserve nesting.
[PeakStack.lean](MapFolding/PeakStack.lean)
The construction of an extreme endpoint is equivalent to making the
run of an appended west turn highest and spanning. The corresponding
static extension has its last tunnel enclosing every other tunnel.
Both directions of the correctness proof therefore reduce to the
correspondence for these west extensions once the respective
decompositions into factors are established.
An empty ceiling cut splits the drawing into two extreme finishes when
both factors are read towards the cut. If each side has at least two
junctions, component orders for the shorter capped drawings certify the
original static fold.
[CeilingCutRestriction.lean](MapFolding/CeilingCutRestriction.lean)
[WordIntervalOrders.lean](MapFolding/WordIntervalOrders.lean)
[RayExtension.lean](MapFolding/RayExtension.lean)
[AnchoredValleySplice.lean](MapFolding/AnchoredValleySplice.lean)
[ValleyCorrectness.lean](MapFolding/ValleyCorrectness.lean)
[ValleyArrangement.lean](MapFolding/ValleyArrangement.lean)

For a descent, ascent, and descent with no rays between the last two
turns and with marked outer runs, a checked drawing exists exactly
when the left arm has an anchored match on the floor or the last arm
has an anchored match on a balanced suffix of the floor. Lean proves
both the balance condition and the drawing construction. The checked
drawing characterization also allows rays on the central ascent. In
the nested case, the final descent matches a window of the floor, and
the ascent matches the visible sequence of final-descent rays and
exposed floor rays. Both matches have zero boundary balances.
[ValleyThirdTurn.lean](MapFolding/ValleyThirdTurn.lean)
A static fold of a three-turn valley with marked outer runs gives
the same matches. When the left match fails and the ascent has rays,
the floor projects into the ascent and follows the final descent to
its last ray. First crossings recover labels at equal prefix balances.
The ascent's matches in the covered floor window use rays selected by
the descent, so they survive when that window is replaced by the
descent's rays. The reverse construction orders the overlapping runs
and leaves a floor wall exposed. This proves correctness for the
whole family. Empty outer runs reduce to a peak or a two-turn valley
after removing a terminal turn. Any alternating three-turn word
rejected by the solver is therefore an obstruction as a contiguous
factor. A nested match also certifies both models when east turns and rays
precede the valley.
For an E-W-E-E word, a match into a balanced floor block can supply
the last descent before it reaches any ray of the preceding descent.
The construction preserves the visible balance in every gap of the
preceding descent and applies in either reading direction.
The final descent can also stop inside the preceding descent's floor window.
It copies the preceding descent's rays up to the cut and can use additional
floor rays. The signed turns on the two sides of the cut cancel in the
preceding descent's gap.
[NestedFloorDescent.lean](MapFolding/NestedFloorDescent.lean)
In the static model, with an unmarked ascent and an odd first descent,
the nested floor projection leaves the last host on the page of the
second east turn. The block between the final entrance and that exit
is balanced, and its last tunnel lies inside the terminal descent.
For an opposite terminal ray, the floor rays after its crossing have zero
balance, which anchors its match in the reversed block. The exit exposes
the last wall of the projection. Its balance through that wall gives the
match before the final entrance, even when the projection returns to an
earlier host. The reduction uses aligned start phases and pages, an exposed
starting wall, and a balanced floor suffix.
The unmarked-ascent classification supplies that suffix and its entry
wall. The forward projection can end at a ray exit or at the west turn
with the far host inside that turn. Either boundary gives the balance
needed for the opposite terminal ray. If the opening arm matches the floor,
the rest of the word extends that valley with only east turns and rays.
Together these cases prove completeness for E-W-E-E words with a marked
opening, an unmarked ascent, a nonempty first descent, and a single terminal
ray, in either traversal direction. It also covers a terminal descent whose
tunnels all lie in the preceding descent's last tunnel in some static fold.
This containment follows when the preceding ray cannot match after a balanced
terminal prefix. Reading the floor block backwards gives a projection through
the terminal run, with an exposed entry wall that preserves the balances of
the matched prefixes.
If the terminal descent copies a prefix of the preceding descent in reverse,
the floor window can be cut at the last copied match.
The construction also handles a terminal run that projects entirely into
the first descent and visits earlier tunnels. Composing the floor and terminal
projections identifies the first crossings in the reversed floor. The matching
splits there with opposite balances at the cut.
[ProjectedTerminalCompleteness.lean](MapFolding/ProjectedTerminalCompleteness.lean)
If the terminal run leaves the preceding descent, its prefix through the
last enclosed gap matches the entire preceding descent in reverse with zero
boundary balances. The departing ray then leaves the ascent's outer tunnel.
The exterior floor tunnel lies inside the terminal tunnel reached by that
ray. If the floor also enters through a ray, the two rays have the same label.
[UnmarkedAscentDeparture.lean](MapFolding/UnmarkedAscentDeparture.lean)
A terminal run that copies the whole preceding descent in reverse and adds
one ray can use this match to continue onto the exposed floor.
[CopiedTerminalDeparture.lean](MapFolding/CopiedTerminalDeparture.lean)
The same construction accepts a longer extension if the exterior floor projects
through the remaining terminal tunnels and reaches the terminal end.
[ProjectedTerminalContinuation.lean](MapFolding/ProjectedTerminalContinuation.lean)
A terminal prefix can match the preceding descent with balanced gaps between
its rays. The terminal drawing joins that matched window to the exterior
floor at the departure, for any balance of the unused exterior floor.
The exterior projection either reaches the terminal end, uses all earlier
floor rays before that end, or returns through an opposite ray on the
departure page. A departure requires a ray entry, and one on the last
terminal ray always supplies the exterior match. Consequently this
four-turn family is complete when the terminal run has at most one
more ray than the preceding descent.
[TerminalDepartureWindow.lean](MapFolding/TerminalDepartureWindow.lean)
[UnmarkedAscentExteriorCompleteness.lean](MapFolding/UnmarkedAscentExteriorCompleteness.lean)
[NorthCompletenessReduction.lean](MapFolding/NorthCompletenessReduction.lean)
[TerminalDescentProjection.lean](MapFolding/TerminalDescentProjection.lean)
[TerminalRayRunProjection.lean](MapFolding/TerminalRayRunProjection.lean)
[ValleyThreeProjection.lean](MapFolding/ValleyThreeProjection.lean)
[ValleyThirdTurnStack.lean](MapFolding/ValleyThirdTurnStack.lean)
[ValleyThirdTurnStatic.lean](MapFolding/ValleyThirdTurnStatic.lean)

A returning exterior projection has the signed balance and endpoint order
of a single ray. Replacing the excursion with that ray gives a shorter
static fold if the intervening ray links between the departure tunnels
clear the shortcut.
[TerminalReturnBlock.lean](MapFolding/TerminalReturnBlock.lean)
[TerminalReturnShortcut.lean](MapFolding/TerminalReturnShortcut.lean)
The indexed floor return gives a shorter fold or a ray crossing the
shortcut. A matched departure or a match within the floor window in the
shorter word lifts to the original. One boundary ray is retained and
the other rays form a balanced floor insertion. The north-opening
induction supplies acceptance of the shorter word.
[ExteriorFloorReturnReduction.lean](MapFolding/ExteriorFloorReturnReduction.lean)
[TerminalReturnExpansion.lean](MapFolding/TerminalReturnExpansion.lean)
[NorthExteriorFloorReduction.lean](MapFolding/NorthExteriorFloorReduction.lean)

When the exterior floor runs out first, the visited terminal tunnels
certify a matched terminal departure for a proper prefix of the terminal
run. The remaining terminal rays lie beyond that prefix.
[ExhaustedExteriorFloor.lean](MapFolding/ExhaustedExteriorFloor.lean)
The projection continues across the opening turn in the same tunnel.
An exit through an opening ray on the departure page has the same label
as the departure ray.
[OpeningTailProjection.lean](MapFolding/OpeningTailProjection.lean)
If the projection reaches the terminal end while following the opening
rays, the terminal tail splits into a floor match and an opening match.
The opening turn shifts the balance between the matches without
consuming a terminal ray.
[OpeningTailMatch.lean](MapFolding/OpeningTailMatch.lean)
If the opening projection visits a lower host than the floor projection,
its lowest visit splits a terminal prefix into the same two matches.
[OpeningTailPrefixMatch.lean](MapFolding/OpeningTailPrefixMatch.lean)
For a return through the opening, the parity of the turn forces the exposed
tunnels to nest. The order of their walls determines the balance difference
between the earlier floor and the visited opening rays. When both blocks
have equal balance and the retained bridge rays clear the shortcut,
contracting to the opening turn produces a shorter flat-foldable word.
A retained ray can obstruct the shortcut only if it joins the two
exit tunnels. It clears the shortcut exactly when its endpoint on the
retained side lies inside the smaller entry tunnel. The ascent rules
out bridge rays from the floor entry through the terminal departure.
[OpeningBridgeClear.lean](MapFolding/OpeningBridgeClear.lean)
[OpeningReturnAscent.lean](MapFolding/OpeningReturnAscent.lean)
A matched terminal departure or a match within the floor window in the
shorter word lifts back to the original word.
[OpeningReturnBalance.lean](MapFolding/OpeningReturnBalance.lean)
[OpeningReturnShortcut.lean](MapFolding/OpeningReturnShortcut.lean)
[OpeningReturnReduction.lean](MapFolding/OpeningReturnReduction.lean)
Unequal balance reverses the nesting order. With the corresponding
bridge clearance it contracts to a west turn in the original traversal.
[OpeningReturnOpposite.lean](MapFolding/OpeningReturnOpposite.lean)
The reduction gives a shorter fold or a ray that crosses the proposed
join. Such a ray lies before the opening exit or after the terminal
departure and runs inside both departure tunnels. Alternating rays on
both retained ends rule out this crossing.
[OpeningReturnDichotomy.lean](MapFolding/OpeningReturnDichotomy.lean)
[OpeningReturnAlternating.lean](MapFolding/OpeningReturnAlternating.lean)

For the two-middle-ray case, there is also a separate certificate proof.
A contiguous factor caps each outer run at three rays.
[ValleyTwoMiddleFormula.lean](MapFolding/ValleyTwoMiddleFormula.lean)
proves that every wall order satisfies any selection of transitivity
constraints. [ValleyTwoMiddle.lean](MapFolding/ValleyTwoMiddle.lean)
uses the nine certificate files to select the needed instances, checks
every clause against the resulting formula and verifies each refutation
with the cslib-frontier LRAT checker.

A construction through tunnel coordinates must account for both the
choice of stack and the balance of the drawing. In
[StackRayCoordinates.lean](MapFolding/StackRayCoordinates.lean),
`swses_stack_without_nested_coordinates` exhibits a valid stack for **SWSES**
for which no ordered drawing satisfies the overlap–nesting rule.
`swses_compatible_coordinates` gives a different stack for the same word
and a compatible valid diagram.
`compatible_coordinates_can_be_unbalanced` shows that even compatible
coordinates can fail the balance check.
In the other direction, `eew_components_force_crossing` shows why the
component spans alone do not determine a static stack. A valid **EEW**
drawing has a stack that respects all actual overlaps, but every stack
that preserves its entire component nesting would cross two same-side
crease links. `exists_layout_respecting_diagram_iff` reduces global stack
construction to choosing a containment forest and branch priorities that
satisfy the crease checks. The separator construction leaves the within-block orders
and the exposure of joining endpoints to establish.
[RisingOverlap.lean](MapFolding/RisingOverlap.lean) constructs local orders
for turn-only components whose higher overlapping neighbors are comparable
by rising paths. [TurnSweepAssembly.lean](MapFolding/TurnSweepAssembly.lean)
constructs a local order for every turn-only component. Its horizontal
sweep inserts simultaneous starts adjacently in the nesting order and
keeps continuing gaps outside closing pairs. These invariants ensure
noncrossing same-side turn links and expose the endpoints at joining rays.
The remaining components have internal rays, which require disjoint
tunnels at their incident gaps.
[InternalRayColumns.lean](MapFolding/InternalRayColumns.lean) identifies the
first ceiling at each internal ray abscissa. Its incident ray tunnels are
in separate overlap components below the ceiling and join at the ceiling.
A covered ceiling pairs its visible marker with an opposite ray in the
same component. An uncovered ceiling admits a cut through it with no
lower gap. The checked **ENSESNNSW** example in the same file has a
compatible stack, but every compatible stack must depart from the
separate layer blocks of some height-restricted overlap components.
[RayLinkReduction.lean](MapFolding/RayLinkReduction.lean) shows that
crossing links at distinct same-side rays require an intervening
opposite-side point, and that a turn whose inner tunnel passes through
a ray cannot cross its links.
[RayGeometry.lean](MapFolding/RayGeometry.lean) embeds the ray-contact graph
using simplicity and ray matching, and verifies its clockwise rotation with the
cslib-frontier genus-zero checker. [RayFaces.lean](MapFolding/RayFaces.lean)
proves coverage of nonexterior ceiling gaps and relates visible markers to
straight events on those faces in both directions.
[RayFaceAccounting.lean](MapFolding/RayFaceAccounting.lean) equates their counts
and signed sums, and concludes that aligned rays in a checked diagram lie on
the same folded side. [RayFaceExamples.lean](MapFolding/RayFaceExamples.lean)
gives two drawings of **SNWES** with the same contact graph and clockwise
successor table. One passes the balance check. The other has balances
−1 and +1 on two ceiling gaps in the same bounded face, although every bounded
face has signed sum zero.
[RayBalancePairing.lean](MapFolding/RayBalancePairing.lean) characterizes
balance by pairing opposite rays under each covered gap. A redraw can
retain whole pairs and change their ceiling if each pair still sees the
same covered gap. [RayPairRoutes.lean](MapFolding/RayPairRoutes.lean) realizes
these pairs by disjoint simple orthogonal routes after scaling run heights.
The routes meet the original graph only at the markers they join.
[RayPairInsertion.lean](MapFolding/RayPairInsertion.lean) constructs a
checked diagram after inserting an NS or SN pair immediately beside an
exposed point of a run. Spacing the old abscissas gives room for the pair.
The new gaps are uncovered, and every old gap sees both new rays or
neither, so its signed balance is preserved.
[AlternatingRayContraction.lean](MapFolding/AlternatingRayContraction.lean)
replaces NSN by N or SNS by S in a stack when the layer interval of the
two deleted tunnels contains no retained wall. The contracted stack
preserves the relative layer order of every retained wall.
[AlternatingRayExpansion.lean](MapFolding/AlternatingRayExpansion.lean)
restores the removed tunnels when the first tunnel of the shortcut
contains no other wall. The four inserted ranks leave all retained
wall comparisons unchanged.
[AlternatingRayRun.lean](MapFolding/AlternatingRayRun.lean) guarantees
a clear band when an alternating run has more disjoint internal
tunnel pairs than walls outside it. All contraction sites in the
run give the same shortened word.
[AlternatingRayInsertion.lean](MapFolding/AlternatingRayInsertion.lean)
extends a checked alternating block by two rays when the block is
longer than the word outside it. Each covered marker requires a
matching lower marker, so the count supplies an exposed site.
The reverse contraction follows when there are more disjoint marker
pairs than points on other runs. The long-run bound in the completeness
reduction therefore gives a solver acceptance equivalence.
[RayPairAugmentation.lean](MapFolding/RayPairAugmentation.lean) appends all
pairing edges simultaneously to a planar orthogonal drawing.
[RayPairContraction.lean](MapFolding/RayPairContraction.lean) contracts the
two edges between the three turn stations in this rotation. All chords
survive, and chord endpoints are identified only when they were already
the same marker. [WireColumns.lean](MapFolding/WireColumns.lean) assigns
fixed columns to a finite family of wires whose orders agree whenever
they are active together. [RayWireGeometry.lean](MapFolding/RayWireGeometry.lean)
proves that the two connectors at the ends of an unmarked run meet the
clearance criterion for splicing these wires.
[RayWireInventory.lean](MapFolding/RayWireInventory.lean) constructs a wire
for each station and each stack of coincident rays.
[RayWireRemap.lean](MapFolding/RayWireRemap.lean) joins the three turn columns
while preserving the order of active wires at every retained run height.
[RayTurnContraction.lean](MapFolding/RayTurnContraction.lean) uses this order
to prove that every such redraw passes the centerline and ray matching checks.
[WireBundle.lean](MapFolding/WireBundle.lean) and
[RayWireBundle.lean](MapFolding/RayWireBundle.lean) carry wires ending at
either deleted ceiling through the splice and keep each group together
relative to the points of every higher retained run.
[RayTurnBalance.lean](MapFolding/RayTurnBalance.lean) preserves sightlines
to surviving ceilings and accounts for the groups from deleted ceilings.
Each group from a covered gap has signed sum zero. An uncovered gap
supplies a downward probe that travels with its rays and witnesses that
their new gap is still uncovered.
The unbalanced **ENW** drawing in `enw_unbalanced_overlaps_force_impossible_nesting`
shows the role of balance. Its actual overlaps and same-side turn links
would force nesting at the north marker, where the crease requires
disjoint tunnels.
