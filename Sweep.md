# Constructing a stack by sweeping a ray diagram

**Claim.** Every diagram passing `RayDiagram.check` has a static stack for
its word. In fact, whenever two gaps overlap in a positive horizontal
interval, the higher gap's tunnel contains the lower one's tunnel.

[`Scene.compatible`](MapFolding/SweepExecution.lean) proves this nesting
property for the indexed drawings supplied by the solver, for either
initial seam. The sweep remembers each containment after one of the
two gaps leaves the active list. The final compression of the wall
order preserves these containments. The companion
[`sweep.py`](sweep.py) constructs the order. The
[converse](#clearing-turns-and-forks-from-the-outside-in) uses a
separate induction on a stack minimizing splits and containments.

## Events and counters

Sweep from left to right. A gap is the stretch of one run between consecutive
word points, including the two ends of the path among the points. Keep the
gaps meeting the current open slab in decreasing height order, outermost
first. Simplicity and matching give just three events.

* A path endpoint inserts or removes one gap.
* A vertical turn inserts or removes two consecutive gaps. No other run
  crosses its connector.
* A ray column replaces a nonempty suffix of the list by gaps at the same
  heights. Indeed every lower run is marked, all with the same letter,
  and stations never coincide with markers.

Give each gap a counter, initially zero. Add a permanent outer frame above
everything, also with a counter. A ray column increments the counter of
the last **unchanged** gap, or the outer frame if none, by +1 for N and
−1 for S. Only the top marker in the column can contribute to a visible
balance, and it is visible precisely to this gap if there is one.

If a gap is ever innermost, reset its counter during one such slab
to the negative of its remaining contributions. The
[Lean proof](MapFolding/SweepCounter.lean) does this at the first
opportunity. The Python implementation uses the last one. A reset is
permitted precisely for uncovered gaps. All coordinates are integers, and a slab
with no lower gap contains an uncovered unit interval. Conversely an
uncovered unit interval lies in such a slab, since the sweep includes
all the run endpoints. Thus at its right end every real gap has counter
zero, by the reset or by the balance condition. This applies also to
every member of a suffix about to move. The permanent frame never ends.

## A book with three pages

The spine is the ordered list of wall positions. The seam page joins the
two walls of each real gap. The other two pages, numbered 0 and 1, carry
the two row links of each junction. On one page two positions not incident
to any chord on that page are in the same face if each chord contains
both positions strictly between its ends or neither. Joining positions in
the same face crosses no old chord on that page. A position immediately
next to a free position has the same face as that position.

Represent each live gap and the permanent frame by two positions. After
each place a stack of virtual frames, one for each unit of its counter,
all with the sign of that counter. Here “after” refers to the list from
outermost to innermost. Each virtual frame also has two spine positions,
but no seam or row links. All frames in the list nest strictly. An inactive
real gap keeps its positions and all its chords forever.

Each frame has a page, called its outgoing page. Start the permanent frame
on page 0. A real child inherits the parent's page. A virtual child has
the opposite page. For a sign and a page define the **side** by

| outgoing page | N | S |
| --- | --- | --- |
| 0 | high | low |
| 1 | low | high |

The protected end of a virtual frame is the side for its sign and its
**parent's** page. Negating the sign and switching pages preserves the side.

Maintain the following invariants in addition to noncrossing on each page.

1. The two positions of each live frame are free and in the same face on
   its outgoing page. In that face one can also reach both ends of its
   direct child if real, or the protected end of that child if virtual.
2. The two slots immediately inside each frame, one next to each of its
   positions, are in the same seam face. For a real frame this follows
   from noncrossing with its seam. For a virtual or permanent frame no
   seam separates its two positions.

Initially there are just the two permanent positions. Use fresh positions
in the indicated slots, retaining the relative order of all old positions.
Fresh slots can hold any finite number of positions.

## Updates

**Birth.** Insert a real frame or pair of nested real frames just inside
the parent, surrounding the old interior. When inserting below a gap use
the innermost of its virtual frames as parent if it has any. The two slots
agree on the seam page and on the parent's outgoing page, so the seams
can be drawn and the new frames inherit that outgoing face, including
access to the old child. For a pair, join low to low and high to high on
the other page. Each link joins consecutive new positions on its flank,
so it separates no old positions.

**Death.** The disappearing frames are real and have no virtual frames
of their own because their counters are zero. For a pair their common
outgoing face allows low to low and high to high links. These disjoint
links lie in the bands between the disappearing frames. Every surviving
live position is outside both bands. The parent has access to the next
child by transitivity through the disappearing frames. A single endpoint
needs no links.

**Reset.** There are no real descendants. Forget the old virtual frames
below the gap and make the required new ones, each nestled in a single
fresh slot immediately inside its parent. Both ends of each new frame
therefore agree on every page. No chord is added.

**Ray.** All moving frames are real with zero counters, so they have one
outgoing page \(p\) and all their walls are in one face on \(p\), including
the positions of their immediate parent \(P\). Let \(s\) be the side for the
letter and \(p\). Replace the suffix by a fresh nested copy in one slot on
side \(s\), using one of the following two rules.

* **Push.** If \(P\) is real, permanent, or virtual with the same sign as the
  letter, use the slot immediately inside \(P\) at side \(s\). Surround the
  new copy with a fresh virtual frame in that same slot. Its protected end
  is on side \(s\), beyond the whole new copy.
* **Pop.** Otherwise \(P\) is virtual with opposite sign. Its protected end
  is on side \(s\) by the table. Use the slot immediately **outside** that
  end, still inside its parent. Remove \(P\) from the live list.

In both cases every new wall is beyond all moving old walls on side \(s\),
and is in their face on \(p\). Connect old to corresponding new walls in
reverse spine order on \(p\). These links are nested and cross no old link.
Reversal pairs the same heights and exchanges low and high walls. The
new seams are nested in one fresh slot.

The new copy has outgoing page \(1-p\). Its positions agree there since
they occupy one old slot and all new links use \(p\). On a push, the new
virtual frame agrees with the copy on \(1-p\), and its protected end is
outside all the new links on \(p\), still accessible from \(P\). On a pop,
the new copy inherits access on \(1-p\) from the protected end of \(P\)
to its parent. All surviving ancestors enclose every new link, so no
other required access changes. This proves the invariants. In particular
the sizes of the moving suffixes at a push and its pop need not agree.

The [formal sweep](MapFolding/SweepExecution.lean) puts the spine
positions in the rationals. The finite set of occupied positions
leaves an empty interval next to any frame tip. A decreasing affine
map sends the old batch into this interval. [SweepMirror.lean](MapFolding/SweepMirror.lean)
proves the order reversal, [SweepBatch.lean](MapFolding/SweepBatch.lean)
verifies all links, and [SweepProgress.lean](MapFolding/SweepProgress.lean)
retains earlier junctions when extending the layout.

For example, in [the NENSWENES drawing](MapFolding/SweepExamples.lean)
the ceiling at height 4 spans [0,8]. At x = 1 a single S on height 2
opens a reservation. The S at x = 3 is hidden from that ceiling by
height 2. At x = 6 three N markers on heights 3, 2, and 1 move together,
using the reservation. Only the one at height 3 counts toward that
ceiling's balance. The two moves therefore cancel even though they
produce different numbers of links. Run `python -B -m unittest test_sweep`
to reproduce the ranks checked in Lean.

## Reading the stack

At a real gap the page on its geometric left is opposite its outgoing
page on the right. This is explicit at a birth, and a ray switches the
outgoing page. Thus the pages of junctions alternate in traversal order,
regardless of traversal direction. If necessary exchange page names and
reflect the spine together so junction zero uses page 0. This preserves
the side table. For the empty word just use the unique tunnel.

The gaps alive together are nested in decreasing height order, so turns
have exactly the E and W containments. At a ray the side table gives
precisely `RayStationStack.leftBelow false` after normalization. Turns
preserve wall identities and rays exchange them. Assigning the initial
upper wall to row zero and following these links therefore realizes the
two rows of `Assignment.fromJunctions false`. Delete virtual and permanent
positions and compress the real ones to ranks. No comparison changes.
The three pages are noncrossing, which proves the claim by the tunnel
wall characterization.

[SweepRead.lean](MapFolding/SweepRead.lean) implements the same
normalization by reading the first outgoing page as the initial seam
sign. Complementing the crease labels preserves flat foldability,
which allows either choice of first seam.

## A local criterion for the converse

Here is an equivalent way to test balance. It leaves a scheduling problem
for the converse. Give the first gap level 0. Traverse the word, keeping
the level at turns. At a ray add the sign of the letter (+1 for N, −1 for
S) if traveling right, and subtract it if traveling left. These levels are
fixed by the word. They are independent of the heights in the drawing.

For any simple centerline with matching rays, balance on covered gaps is
equivalent to both of these local conditions.

* At a ray column, all old gaps in the moving suffix have the same level.
  Consequently the new gaps also have a common level.
* At a birth or death, the gaps entering or leaving have the same level
  as the first unaffected gap immediately below them, if one exists.
  Include path endpoints in this test.

For necessity, use the counters above. Label each active gap by the sum
of the counters **strictly above** it, including the permanent frame.
The label is constant throughout its life. A reset takes place with
nothing below. A birth inserts zero counters, a death removes zeros, and
a ray changes a counter only above the suffix being replaced. The labels
of a pair at a turn agree, and along a run from left to right the label
changes by the ray sign. The path is connected, so these labels are the
word levels plus one common constant. At the two types of events the
required equalities follow from the zero counters.

For sufficiency fix a covered gap. Follow the level of its immediate lower
neighbor from left to right. It starts and ends at the level of the gap
by the two local tests, including when the gap itself starts or ends at
a ray column. An interior birth or death preserves the tracked level.
An interior ray column changes it exactly when its top marker is visible
to the gap, and then by the sign of the letter. Telescoping gives balance.

So the missing step is to deduce a legal schedule of these events from
the existence of a static order, with the two local tests and the usual
order of the gaps at a turn. Such a schedule already yields coordinates.
Number the events from left to right. When a run begins, insert it in
a total height order of all runs seen so far between its live neighbors.
The live order never swaps two runs, so these choices remain valid.

A successful sweep may choose a different stack from a given witness,
as the SWSES example in
[`StackRayCoordinates.lean`](MapFolding/StackRayCoordinates.lean) illustrates.
Even a pair of same-page ray links nested at both incident tunnels need
not have matching levels. For NNN take the four intervals [1,2], [5,6],
[0,3], [4,7]. The first ray sits inside the last at both ends, but their
level pairs are (0,1) and (2,3). The single horizontal run is valid and
has no aligned pair.

## A sufficient condition on a static stack

[Placement](MapFolding/SweepStack.lean) takes a static stack and one
integer coordinate per word point. A gap is live in a unit interval if
it spans that interval. There are five requirements.

1. The gap endpoints occur in strict order according to their directions.
2. Each station has its own coordinate, shared with no other word point.
3. The live tunnels form a chain under containment in each unit interval.
4. At a turn, no gap strictly between the incident tunnels continues
   through the turn coordinate.
5. In the first and last unit interval of each gap, its immediate inner
   live neighbor, if present, has the same word level.

These conditions suffice for acceptance. Here are the main steps of the
Lean proof.

* At a ray, the old and new tunnels are disjoint. A live tunnel inside
  the old one cannot persist through the ray, since it would be disjoint
  from the new tunnel. Thus every live descendant ends there too. Applying
  condition 5 down the chain gives equal levels. Their parity is precisely
  the page at the geometric right of each ending gap.
* The relative order of two runs cannot reverse across adjacent unit
  intervals. If only one changes gaps, reversal would nest its two disjoint
  tunnels. If both change, their links use the same page. Noncrossing
  forces the inner run to remain in the union of the two outer tunnels.
  A reversal would contradict disjointness of these outer tunnels.
* Consequently comparisons agree throughout the intersection of any
  two run spans. [The interval order argument](MapFolding/SlabOrder.lean)
  gives global heights. The stack then supplies matching and clearance.
  [The level argument](MapFolding/SweepLevels.lean) above supplies balance.

[Placement.solve](MapFolding/SweepRunOrder.lean) proves cached acceptance
without any additional assumptions. For the full converse,
`solveAssignment_complete_of_placements` leaves the existence of a
placement for some stack of each foldable word with ray endpoints and
both kinds of turn. The proof below uses a further word reduction before
constructing the placement.

### A tie at minimum nesting

For [NWNENWN](MapFolding/SweepPlacementExample.lean), number the gaps
0 through 7. Count each strictly nested pair once. Both of the following
stacks minimize the count at eight.

| Stack | Tunnel intervals in word order |
| --- | --- |
| Impossible to place | [1,2] [13,14] [8,15] [0,7] [4,5] [10,11] [9,12] [3,6] |
| Placeable | [11,12] [13,14] [10,15] [0,9] [2,3] [6,7] [5,8] [1,4] |

To see the lower bound, group tunnels by the four north rays into
A = (0,1), B = (2,3), C = (4,5), D = (6,7). The turns put 1 in 2,
4 in 3, and 5 in 6. On the common page of the north rays, if one
member of a group is inside either tunnel of another group, its partner
is also inside one of the two. Thus A lies in B, C lies in B, and
C lies in D. The B and D tunnels containing 5 are comparable, giving
one more group containment. Each of the four contributes two pairs.

In the first stack disjointness of (0,2), (5,7), (1,4), and (3,5)
forces the first three ray coordinates to coincide. The positive
gap lengths and those disjointness constraints give
`x₁ ≤ x₃ ≤ x₅ ≤ x₁` and `x₇ ≤ x₅`. Then gaps 1 and 6 must overlap,
although their tunnels are disjoint. For the second stack the word
points can be placed at `5,6,7,4,0,2,3,2,1`. Lean checks the minimum,
the obstruction, and this placement.

### Searching for a minimum stack that works

Run `python -B placement.py NWNENWN` to enumerate the stacks for this
word with the initial seam fixed. Of the seven minimum stacks, five
admit placements. All six stacks with twelve nested pairs do too.
These enumeration counts are experimental.

[The search](placement.py) inserts the next pair of walls into the
current order, testing the new seam and the two links on the current
page. Deleting that pair recovers the unique preceding order. For
each stack the placement search remembers the set of word points
already passed. This determines the live gaps and their order. Each
step takes either one ready station or a nonempty subset of ready rays.
A point is ready when all gaps ending there have started. Test the
disappearing gaps on the old slab and the appearing gaps on the new
slab. Coordinates are just event numbers, since removing unused
coordinates preserves all five conditions.

The open conjecture is that **some** minimum stack admits a placement
for each foldable word. To test words obtained by inserting one to four
letters in NWNENWN, run `python -B placement.py --extensions`. This keeps
the initial N, requires a final ray and excludes EE, WW and EW. Each
row gives the length, number of distinct words, and number with a stack.
The search stops on the first foldable word that has no placeable
minimum stack. In the experiment, 2,903 of 5,914 words had a stack,
and every one of those 2,903 had a placeable minimum stack. This
conjecture is stronger than the existence statement needed for completeness.

## Computing spans directly from a stack

There is a stronger sufficient condition for which the horizontal
coordinates are determined by the stack. Call a tunnel a *leaf* if it
contains no other tunnel. Count the leaves in each tunnel, including
the tunnel itself if it is a leaf. Walk the word, taking a horizontal
step of this length for each gap, starting rightward and reversing at
each turn. The result gives a span for each gap. For a word of length
n the Lean walk starts at n+1 to allow leftward steps. The Python
experiment uses signed coordinates and translates the minimum to zero.

[Spans](MapFolding/PackedSpans.lean) allows coincident stations and
requires five properties of the coarse coordinates.

1. Every gap has positive length in the prescribed direction.
2. Gaps with overlapping interiors have nested tunnels.
3. Containment of tunnels implies containment of their spans.
4. At a turn, all tunnels strictly between the two incident tunnels
   have the level of the turn.
5. When two nested spans share a left or right endpoint and the inner
   gap has a ray there, their levels agree.

### Why counting leaves suffices

Suppose any coordinates satisfy these properties. Replace each coordinate
by the number of leaf spans beginning strictly to its left. The difference
between the new endpoints of a gap counts exactly its leaves. Indeed a
leaf starting in its half-open span overlaps it, hence lies inside it or
equals it. Conversely, every descendant leaf starts in that span.

Compression preserves the first four properties. For the fifth, a ray
strictly inside a span stays strictly inside. Both its incident gaps
overlap that span, and neither can contain it since both terminate at
the interior point. Each therefore contributes at least one leaf on
its own side. This rules out new endpoint coincidences involving rays
inside a containing gap. The compressed coordinates agree with the walk
up to translation by induction along the word.
[PackedLeaves.lean](MapFolding/PackedLeaves.lean) proves this equivalence
for a fixed stack. It concerns nested spans, a stronger requirement than
the original placement test.

### Separating the stations

At a shared coordinate, keep the rays in the center. Put stations where
gaps end to the left, and stations where gaps begin to the right. On each
side, order stations from the center outward by increasing lower-wall
rank of their outermost incident tunnel. This only shrinks spans, and a
large enough scale preserves every strict inequality.

For a turn, every intermediate tunnel reaches the same coarse endpoint
by containment. Condition 4 puts its endpoint on the same page. The
noncrossing links then force its partner, if present, to be intermediate
too, and the junction to be a turn. Its station moves farther from the
center, clearing the connector. At a refined endpoint any live descendant
must reach the same coarse endpoint. A ray there gives equal levels by
condition 5. A descendant station reaching that far must have an outer
partner at least as high as the gap in the containment order, giving equal
levels by condition 4 or by the turn itself.
[PackedStations.lean](MapFolding/PackedStations.lean) and
[PackedSpans.lean](MapFolding/PackedSpans.lean) prove the refinement and
cached acceptance.

### Which stack to choose

Count a *split pair* when two rays are on the same page and the two
tunnels of one lie one apiece inside those of the other. For nested spans,
these are exactly the pairs of distinct rays sharing a coordinate.
Consequently two distinct rays splitting across the same outer pair
must form a split pair themselves. [PackedAlignment.lean](MapFolding/PackedAlignment.lean)
proves both claims. In the impossible NWNENWN stack, rays 0 and 4 split
across ray 2 but fail this last test.

Minimize the number of nested pairs first, then minimize split pairs
among the ties. [PackedChoice.lean](MapFolding/PackedChoice.lean) proves
that every ray–E–ray–W–ray factor forces its middle ray to split across
at least one flanking ray. This lower bound proves that the good
NWNENWN stack is optimal with counts (8,1). The bad stack has counts
(8,4). The good stack gives the walk `8,9,10,8,6,7,8,7,6`.
[PackedExample.lean](MapFolding/PackedExample.lean) verifies acceptance
from that walk.

**Stronger conjecture, still open.** Every stack minimizing both counts in this order
satisfies the five span properties under the leaf walk. The theorem
`solveAssignment_complete_of_best` states this sufficient condition.
The [proof below](#clearing-turns-and-forks-from-the-outside-in) takes
the split count first and needs no assumption about this order of minimization.
The experiment `python -B placement.py --leaves` checked every tied
optimum on the same 5,914-word family as above. All passed for the
2,903 words with at least one stack.

### Testing the conjecture without coordinates

[PackedProfiles.lean](MapFolding/PackedProfiles.lean) proves
`spans_iff_cuts`. For each leaf, start with a bit that toggles whenever
the traversal crosses the leaf itself or any of its ancestors. Complement
the bit if needed to make it zero at the geometric left end of that leaf.
Write `P(p)` for the set of bits on at word point `p`. The five span
conditions for the leaf walk are equivalent to three tests.

1. For every gap, its left set is a subset of its right set.
2. Any two word points have comparable sets under inclusion.
3. For every consecutive pair of tunnels with exactly one strictly
   inside a tunnel `g`, the inside tunnel has the level of `g`.

In a drawing, a bit records whether its leaf begins strictly to the left
of the current point. Conversely, assign coordinate `|P(p)|`. The set
difference across a gap is precisely its descendant leaves. Comparability
therefore gives horizontal nesting, and any overlapping gaps share a
leaf. [PackedLevels.lean](MapFolding/PackedLevels.lean) proves the third
test handles both turns and rays. For example, NSWENS with intervals
`[1,6] [8,9] [10,11] [0,13] [2,3] [4,5] [7,12]` passes the first two
tests. Gap 1 lies inside 6 and gap 0 lies outside, but the levels of 1
and 6 differ. This stack does not minimize nesting.

### A local characterization by exits

Fix a stack in the normalized phase (`first = false`). A junction
between columns `a` and `b` is an exit from the strict interior of
`g` if `a` lies strictly inside `g` and `b` does not. In particular
`b` may be `g` itself. Record the exit at the geometric end of `a`
where the junction occurs. [PackedTiles.lean](MapFolding/PackedTiles.lean)
proves `spans_iff_ports`. The canonical walk works exactly when both
of the following hold, with no minimality assumption.

1. At each end of each `g`, the inside columns of the exits form a
   chain under containment.
2. Each such inside column has the level of `g`.

For necessity, the inside column must touch the corresponding end
of the enclosing span. Two positive spans touching that end from
inside overlap, hence are nested. See [PackedPorts.lean](MapFolding/PackedPorts.lean).

For sufficiency, build the placement recursively. Project links between
distinct maximal subtrees to links between their roots. Each page
gives a partial matching. Indeed, two links leaving the same branch on
the same page leave through the same end by the level test. Their
sources are nested, so noncrossing forces their targets to be nested
too. The projected matching is still noncrossing in lower-wall order.

A cycle of projected links would give two noncrossing perfect matchings
on its vertices. Going from lower to higher rank raises the level by one
on one page and drops it by one on the other. This is impossible.
[SweepMeander.lean](MapFolding/SweepMeander.lean) contracts an arc
between consecutive vertices, splicing the two arcs on the other page.
Noncrossing and the signed level rule survive. The last two vertices
would require opposite changes of level along the same edge.
[PackedBridges.lean](MapFolding/PackedBridges.lean) applies this argument
even when the original ray endpoints lie deep inside their branches.

An exit from the entire region pins its branch to the corresponding
boundary. [PackedRegions.lean](MapFolding/PackedRegions.lean) proves
that a pinned end cannot also require a neighbour and that every
proper nonempty subfamily has a pin or a link to its complement.
The latter follows by taking a step of the word leaving that subfamily.
[SweepPacking.lean](MapFolding/SweepPacking.lean) places a pinned
branch first, or uses a free end if there are no pins. Its neighbour
inherits the pin in the smaller problem. Wrap the parent around the
result, using width one for a leaf. Shared junctions now agree on
coordinates. Applying `Spans.canonical` gives the leaf walk.

### Separating the split forks

Group the exits of a tunnel by page (junction index modulo two).
Once levels agree, this grouping is equivalent to grouping by end.
If `g` itself meets a ray on the page, every exit on that page must
split across this ray. Two incomparable exits therefore give a fork.
[PackedForks.lean](MapFolding/PackedForks.lean) proves `spans_iff_forks`.
The walk works exactly when there is no split fork and both remaining
tests (`Residual`) pass.

* On a page where `g` meets a turn or has no incident junction, the
  inside columns of its exits form a chain.
* An inside column comparable with every other inside column on its
  page has the level of `g`.

The distinction matters even on NNN. In the stack with intervals
`[0,3] [4,7] [1,2] [5,6]`, the last ray splits across the first,
with no fork. Column 2 exits column 0 on page 0 with level 2 instead
of 0. This stack has two nested pairs and the minimum is zero.

### Reducing the tests to split pairs

[PackedSplitLevels.lean](MapFolding/PackedSplitLevels.lean) proves a
sharper result for the words needed for completeness. Assume both
end junctions are rays and there is no consecutive EW. In any stack
minimizing nesting, `spans_iff_splits` says that the leaf walk works
if and only if

1. no two incomparable rays split across a common ray, and
2. for each split pair, each inner column has the level of the outer
   column containing it.

Here is how minimality enters. Call a page *loose* at a tunnel if its
junction there turns outwards or is absent. At least one page at each
tunnel is not loose. Two outward turns would be an EW, and the
endpoint columns each meet a ray.

[PackedSqueeze.lean](MapFolding/PackedSqueeze.lean) proves that on
the opposite page from a loose page, every nonempty prefix or suffix
of the children in rank order has a link leaving it. Otherwise swap
this block of whole subtrees past the adjacent wall. At an outward
turn include the entire band up to and including the corresponding
wall of the partner. This band is closed on the loose page by
noncrossing. The moving block is closed on the other two pages.
It loses its parent and gains no new container, contradicting minimality.

Now exclude split forks and induct from the leaves up.
[PackedChildren.lean](MapFolding/PackedChildren.lean) proves the chain
test on both pages. On a page with a ray this follows from the fork
test. At an inward turn all exits pass through the inner tunnel, so
its chain test suffices. On a loose page, suppose the parent has any
children. Applying the preceding exchange argument to all children
gives an exit on the opposite page. Let `c` be the child carrying it.
No sibling can lie on either side of `c`. Otherwise the siblings on
that side would have to send a link somewhere on the opposite page.
They cannot leave the parent by the chain test there. They cannot
cross over `c` by noncrossing with the exit. Finally, they cannot link
into `c` by the chain test inside `c` and noncrossing. Thus `c` is
the only child, and the loose page inherits its chain test.

The same induction transfers levels. At a ray use condition 2, and
at an inward turn use equality of the two incident levels. The unique
child at a loose page has the parent's level because the opposite
page's exit has both levels. This proves the full boundary level test.

### Why the level condition follows

[PackedBalance.lean](MapFolding/PackedBalance.lean) proves
`spans_iff_forkFree`. For the same words and a minimum-nesting
stack, **condition 1 alone suffices**. More generally,
`spans_iff_chains` applies to any word at minimum nesting. If the
inside columns of exits form a chain on each page at each tunnel,
all boundary levels agree automatically.

Project each junction between distinct outermost branches to a
link between their roots. Each page gives a partial matching.
To see this without assuming level agreement, consider two links
leaving the same branch on the same page. Their sources are nested
by the chain property, so noncrossing makes their targets nested.
Thus both links go to the same branch.

**Unrolling.** Follow the word with an integer initially zero. Keep
it unchanged within a branch. When a step crosses between branches
on page `p`, replace `k` by `p − k`. Inside each branch, sort the
walls by this integer, breaking ties by their original rank.
Both walls of a tunnel have the same integer. A link internal to a
branch stays in one copy. Links between two branches reverse the
order of copies, and within copies keep their original endpoint order.
The partial matching property rules out competing destinations.
[SweepCopies.lean](MapFolding/SweepCopies.lean) proves noncrossing
for this refinement.

The new stack retains precisely the old nested pairs whose indices
agree. Minimum nesting therefore makes the index constant throughout
each branch, since every column lies under its root.
[PackedUnroll.lean](MapFolding/PackedUnroll.lean) proves this
in `Forest.constant`. Every nonempty set of roots now has a free
side. Otherwise from a root of maximum index in the set, following
page 0 and then page 1 would reach a root with index one larger.

**Inside a tunnel.** Apply the same projection to its children.
Represent all columns outside the strict interior by a single
point of rank zero, with real children ordered by lower wall.
The exit chain gives at most one child connected to zero per page.
Noncrossing prevents a link on that page from passing over this
child or connecting it to a sibling. For any nonempty set of children,
some word step leaves the union of their branches, so they have a
free side relative to the set. [PackedProjected.lean](MapFolding/PackedProjected.lean)
verifies these properties.

**Recovering levels.** For an arc from lower to higher rank require
a level increase of one on page 0 and a decrease of one on page 1.
An arc touching zero requires equal levels. [SweepPotential.lean](MapFolding/SweepPotential.lean)
proves these equations have a solution. Peel off any real vertex
missing a link and extend the solution back to it. If every real vertex
has both links, contract a shortest page-0 arc between real vertices
and splice the two incident page-1 arcs. The new equation is the sum
along the three old arcs, even when one endpoint is zero. If no such
page-0 arc remains, at most one real vertex remains.

Translate each local solution to make the exterior level zero, then
add offsets along each branch. This gives every exit the level of its
container. Each word step has exactly the prescribed change of level
because the endpoint offsets below the separating link are zero.
The word is a path, so these levels equal the word levels up to a
single additive constant.

### Removing the minimum-nesting hypothesis

For words with rays at both ends and no EW,
`exists_spans_iff_exists_forkFree` proves that a stack passing all five
span tests exists exactly when a fork-free stack exists. The two stacks
can differ. Starting from any fork-free stack, minimize nesting **among
fork-free stacks**. Both operations used in the proof preserve fork
freedom.

* In the loose-page exchange, every lost containment has its outer
  tunnel cut by the wall block. All such tunnels contain or equal the
  parent. If one containment of a split survives, noncrossing forces
  the other to survive too. Otherwise both inner columns would lie
  on one side, impossible since the move creates no containment.
  Losing both is impossible because the two outer tunnels are disjoint.
  Thus the split relation is unchanged.
* Unrolling can erase splits. Suppose two rays still split across
  the same outer ray. If they were comparable before, take a nested
  pair of their columns. Both must lie on the same side of the outer
  ray, so both have that side's copy index. The nesting survives,
  hence so does comparability.

### Improving a stack by exchanging blocks

[StackExchange.lean](MapFolding/StackExchange.lean) proves that two
adjacent blocks of ranks may trade places if, on each of the three
pages, at least one block is closed under the links on that page.
The choice of block may depend on the page. When both blocks consist of
whole tunnels, this preserves all containments.

Consider moving a block of whole tunnels across the facing walls of
one or more rays on the same page. For each ray the block leaves one
container and enters its partner. The block of facing walls can also
include whole tunnels. Require that block to be closed on the rays'
page and the moving block to be closed on the other row page.
[PackedSlide.lean](MapFolding/PackedSlide.lean) and
[PackedBoundary.lean](MapFolding/PackedBoundary.lean) give rank tests
for the move and prove that nesting cannot increase.

An *exit* is a ray with exactly one incident tunnel in the moving block.
Let there be `e` exits and `k` enclosing rays crossed by the move. An exit
splits across either all of these rays or none of them, by noncrossing
and the separation of the old and new containers
([PackedUniform.lean](MapFolding/PackedUniform.lean)). If `c` exits
split, the exchange removes `kc` split pairs and creates at most
`k(e − c)`. Thus at an optimum `2c ≤ e`. Equality allows a further
move from the resulting optimal stack.

[PackedForest.lean](MapFolding/PackedForest.lean) proves that split
pairs form a forest, with the outer ray above the inner ray. If the
block touches a ray splitting across an enclosing ray, every descendant
of that inner ray contributes an exit too. For two incomparable branches
of sizes `m` and `n` touched by the move, an optimum requires at least
`2(m + n)` exits.

* [PackedRepair.lean](MapFolding/PackedRepair.lean) repairs NWNENWN
  with two slides and a neutral reorder. The split counts are 4, 2, 2,
  and 1, all at nesting count 8.
* [PackedBundleExample.lean](MapFolding/PackedBundleExample.lean)
  exhibits two branches of size two but only four exits for
  NESNNENSSESSNSSNWSSS. Moving past rays 0 and 4 together takes the
  split count from 12 to 4, keeping nesting at 41. Lean verifies that
  the original stack admits no nested spans and the new one does.

### Minimizing split pairs alone

[PackedRayEscape.lean](MapFolding/PackedRayEscape.lean) proves an
exchange rule even when the destination has more ancestors than the
source. At a ray joining tunnels `u` and `v`, take a nonempty slice
of whole tunnels inside `u` next to the wall facing `v`. Suppose
every link leaving the slice uses the ray's page and leaves `u`.
Noncrossing forces its other end inside `v`. Swap the slice with
the block between the facing walls, including both walls. This block
is closed on the ray's page. The slice is closed on the other pages.

After the move the slice sits just inside the wall of `v`. Every new
containment has an outer tunnel containing or equal to `v`. Both ends
of every ray touching the slice now lie inside `v`, so these new
containments cannot contribute to any split. At least one link leaves
the slice since the word is connected. Its split across the original
ray disappears. Thus in a stack with the fewest split pairs, every
such slice has a link on the opposite page or a link back into `u`.

Take the whole interior of `u`. If nonempty it has an exit on the
opposite page. Between two consecutive rays this works in both
directions, so either the shared tunnel is a leaf or **both** rays
have a split beneath them. This property propagates along the run.

[PackedPacket.lean](MapFolding/PackedPacket.lean) allows the moving
slice to start anywhere in the interior. Insert it just before its
nearest linked wall in the partner, reading from the source toward
the partner. Noncrossing with that link closes the intervening band
on the ray page. The landing slot can lie inside other tunnels of the
partner. [PackedRelocate.lean](MapFolding/PackedRelocate.lean) shows
that a new split is still impossible. It would need two outer tunnels
inside the partner and just one moved inner endpoint. The stationary
endpoint was already inside one of the outer tunnels before the move,
so its mate had to be inside their union, contradicting its origin.

[PackedGather.lean](MapFolding/PackedGather.lean) removes the need for
the moving group to be consecutive in rank order. Select whole pieces
of the word inside a tunnel, closed under steps that stay inside it.
On each page require the selected exits to be nearer a chosen wall
than every unselected exit. Sort the selected tunnels to that side,
retaining the old order within each part. Internal links in different
parts now occupy disjoint blocks. Links leaving the tunnel retain
their relative endpoint order on each page. The sort can remove
containments but creates none. The new stack therefore still minimizes
the split count. By the exchange rule the group must have an exit on
the opposite page (`Gather.escape`).

This forces a **contiguous segment of the word** joining opposite
pages inside each tunnel of a ray with a split beneath it
(`Split.through`). Otherwise select every piece of the interior with
an exit on the ray's page. All exits on that page are selected and
none on the other page are, so the order condition is automatic.
This proves existence of a passage on each side.

### Two passages on each side of a deepest fork

Choose a fork with no fork below it in the split forest. On either
side, the exits on the ray page under any one exit form a chain.
Take a passage and follow one row along it. Count its walls below a
given rank modulo two. On either page the walls pair off except for
one at the passage end. Noncrossing makes the parity constant along
every other internal link on that row. At any exit the parity just
records which side of the unmatched wall the exit occupies.
[PackedStrand.lean](MapFolding/PackedStrand.lean) proves these facts.

Some exit on the ray page must be disjoint from the passage's exit
there, by the chain property below each exit. Gather the pieces
touching exits on that flank. If none reaches the opposite page,
all selected exits are on the ray page, ordered before or after
the unselected ones, contradicting `Gather.escape`. The parity test
puts the second passage on the same flank at its other end too.
[PackedFlanks.lean](MapFolding/PackedFlanks.lean) and
[PackedDeepFork.lean](MapFolding/PackedDeepFork.lean) thus give two
disjoint passages on **each** side. Any adjacent ray also has a fork.

These local conditions alone are possible. In the NNNNNSNWES example
in [test_sweep.py](test_sweep.py), rays 1 and 5 split across ray 9.
The passages in tunnel 9 are singleton columns 2 and 5, and those
in tunnel 10 are columns 1 and 6. No move in `cut_moves` applies.
Moving both facing walls to the right absorbs columns 0 and 1 into
tunnel 9 and leaves just the split of ray 5 across ray 9.

### A cut in an innermost branching tunnel

[PackedBranch.lean](MapFolding/PackedBranch.lean) breaks ties among
stacks with the fewest splits by minimizing nesting. No stack can have
a strict subset of the resulting containments, since deleting
containments never adds a split pair. This suffices for the loose-page
exchange and unrolling arguments above.

Given a fork, choose an innermost tunnel `g` with incomparable exits
on some page. All strictly inner tunnels pass both chain tests.
If the failing page is loose and the opposite page passes, the
only-child argument gives a contradiction. Otherwise the failing page
has a ray, since at an inward turn all exits lie under the inner
tunnel. Its ray is a deepest fork, so the two-passage theorem forces
failure on the other page too. Thus both pages fail, and every ray at
`g` is a deepest fork. Support guarantees at least one such ray.

The chain tests below `g` make the same flank of a passage gatherable
on both pages. Sort it to one side. This cannot change any containment,
so all exit and fork relations survive. There is now a gap between the
halves of `g` that cuts no inner tunnel and no word step internal to
`g`. Each half has exits on both pages (`divided_exists`).

Even a gap on both sides of a ray can occur at minimum nesting.
In NNNWNNNENNN the two halves in each of tunnels 5 and 6 are singleton
passages. The neighboring forks at rays 4 and 6 lack second passages
in tunnels 4 and 7 respectively, because one column in each is a word
endpoint. Either endpoint can move across its enclosing ray and save
one split. The regression test enumerates all 252 stacks of this word.

### Matching the two extreme branches

[PackedFacingPassages.lean](MapFolding/PackedFacingPassages.lean)
matches passages across a deepest fork. Take a passage whose exit
on the ray page is as far to the left as possible. There can be no
exit strictly to its left, since the flank argument would find a
passage farther left. The rightmost case is symmetric. The two
extremes cannot be nested. Otherwise every exit would be comparable
with the enclosing extreme, and the chain property below that exit
would make the entire family a chain.

Noncrossing reverses the order of disjoint exits across the ray.
Hence the partner of the leftmost passage exit and the rightmost
passage exit in the opposite tunnel must be nested or equal.
The corresponding split rays are comparable, and likewise for the
other pair of extremes (`DeepFork.aligned`). In the divided tunnel
the two passages start on opposite sides of the cut. When all rays
below the fork are terminal, each matched pair of passages joins
directly across one ray (`DeepFork.join`).

[PackedTerminalFork.lean](MapFolding/PackedTerminalFork.lean) calls a
ray *terminal* if it has no split beneath it. A fork exists exactly
when two distinct terminal rays split across the same ray. Descend
each branch to a terminal ray, using disjointness of the two subtrees.
In a stack with the fewest splits, every tunnel between consecutive
rays in either terminal run is a leaf. The outer ray's run contributes
at least its length plus one split pairs, since the outer ray itself
contributes twice. In particular, a witness with at most as many
splits as the shortest nonempty ray run suffices for fork freedom
in a minimizer (`exists_free_of_run_bound`).

### Where terminal rays can occur

[PackedEndpointEscape.lean](MapFolding/PackedEndpointEscape.lean)
applies the packet exchange to a complete subtree, including its two
outer walls. At an outlet across a ray, any link on the ray page
leaving this subtree goes into the opposite tunnel. Thus some link on
the opposite page must leave the subtree, or it could move as a packet.

If a terminal ray splits across another ray, neither of its columns
can be a word endpoint. Such a column would have a loose page. If it
were a nonleaf, the loose-page exchange would force a split below the
terminal ray. If it were a leaf, there could be no opposite departure.

A terminal descendant of a deepest fork must be at least four
junctions away from it. The two ray indices have the same parity.
At distance two the intervening step cannot be a ray, since the
entire terminal run has no splits below it. A turn would put the
terminal column inside the fork column and make it a leaf by the
loose-page argument. All opposite exits of the fork column would then
lie under this one leaf, contradicting the two disjoint passages.

The decidable predicate `ForkPattern w` looks for a ray and two
distinct interior rays on its page, each at least four positions
away and outside its run. If this test fails, any foldable word with
ray endpoints and no EW is accepted (`solveWordCached_of_no_pattern`).
For example, NNNNWNWENWN fails this test despite having seven rays.

[PackedRayCount.lean](MapFolding/PackedRayCount.lean) counts the
additional rays forced by the three indices. In a word with no EE,
WW or EW every three consecutive junctions include a ray. If the
two terminal rays are just two positions apart, the intervening step
is also a ray, since their columns are disjoint. Thus there is another
ray in each gap between the three indices in word order. With ray
endpoints this gives at least six rays, or seven when the deepest fork
is internal. This proves fork-free stack existence through five rays
without using finite classification.

### Rejoining at a terminal ray

Cut the word at a terminal ray and keep one piece fixed. On the page
of the cut, both walls of the fixed endpoint are in the same face
after deleting the two links of the cut. Otherwise a link leaving
that tunnel would give a split below the terminal ray.
[PackedWordCut.lean](MapFolding/PackedWordCut.lean) proves this
face property. Insert the moving piece in a single slot just beside
the fixed endpoint, on the side prescribed by the ray. The moving
endpoint must be uncovered by its own piece on that page. Then the
links of the cut can be drawn without crossing any other links
([PackedInsert.lean](MapFolding/PackedInsert.lean) and
[PackedRejoin.lean](MapFolding/PackedRejoin.lean)).

Every stationary tunnel containing a moving column contains the
fixed endpoint too. Thus a split cannot use columns from both pieces.
If the moving piece retains its internal order or has no internal
splits, the new stack loses every split spanning the cut and gains
none. In particular, in a minimum-split stack any terminal ray spanned
by a split must have a covering link on each side. This puts it at
least two positions from either end
([PackedCompactPiece.lean](MapFolding/PackedCompactPiece.lean)).

If the prefix has no E, rebuild it from the beginning. Each new
tunnel goes above, below or around **all** earlier tunnels, according
to its relation to its predecessor. Disjoint steps on the same page
cannot cross, since the two walls of the earlier step are on the same
side of each wall of the later step. The final tunnel is exposed.
The later end of each ray contains no tunnel, so that ray has no
split below it. The same construction works backwards from the end
of a suffix with no W. See [PackedGrow.lean](MapFolding/PackedGrow.lean)
and [PackedGrownPiece.lean](MapFolding/PackedGrownPiece.lean).

Consequently each terminal descendant of a split has an E before it
and a W after it. Call such positions *guarded*. The decidable test
`GuardedFork` in [PackedGuarded.lean](MapFolding/PackedGuarded.lean)
requires two guarded descendants of a deepest fork and two more on
the opposite page if there is an adjacent ray. In a reduced word
there is another ray between the first two descendants, so at least
three rays are guarded. This proves acceptance for foldable reduced
words with ray endpoints and at most two guarded rays, regardless
of the number of other rays. For example,
[NNNNWENWNEN](MapFolding/PackedGuardedExample.lean) has a stack with
three splits and passes `ForkPattern`, but only one ray is guarded.

### Cuts between split pairs

Call a junction *spanned* if it belongs to the closed interval between
the indices of a split pair. The intervals from two terminal descendants
to their common ancestor overlap. They cover every junction between the
descendants, including the third guarded ray found above.
[PackedPeakCut.lean](MapFolding/PackedPeakCut.lean) proves that the
solver accepts if unspanned junctions in a minimum-split stack separate
the guarded rays into groups of at most two
(`solveWordCached_of_separators`).

An unspanned junction need not be available at a ray. In NENWENWN,
the W and E in the middle turn into the same outer tunnel. Neither
inner tunnel can contain the other, since a ray cannot start between
the two tunnels of a turn on its page. Thus the two adjacent rays stay
inside the peak. Each must leave the tunnel on its other side, forcing
splits (2, 0) and (5, 7) in every stack, with indices starting at zero.
These cover all four rays. Lean verifies the forced splits, a stack
leaving both central turns unspanned, and acceptance.

The weaker conjecture that every minimum-split stack has at least
one unspanned junction survived the finite search below. One such
junction alone does not suffice for the separator theorem.

### Returning to an outermost tunnel

Call a maximal consecutive sequence of columns under one outermost
tunnel a *visit*. A crossing between visits is a ray. Each attachment
of a visit is exposed on its crossing page when the visit is taken
alone. A link covering the attachment would have to cover its mate
in a different outermost tunnel, beyond both ends of the link.

[PackedRelay.lean](MapFolding/PackedRelay.lean) extends the rejoining
argument to rebuilt pieces. Insert an exposed prefix immediately
beside the first column of the next visit. This preserves exposure
at the far end of that visit unless the two crossings use the same
page and the outgoing column is inside the incoming column. In this
exceptional case the outgoing ray splits across the incoming ray.
The insertion adds no internal split pairs.
[PackedRelayPrefix.lean](MapFolding/PackedRelayPrefix.lean) gives
initial exposed pieces and the test for a split straddling a cut.

Consequently, a spanned terminal crossing in a minimum-split stack
requires two returns. Among consecutive crossings up to and including
it, some later ray splits across the earlier one. Among consecutive
crossings from there onwards, some earlier ray splits across the later
one. [PackedRelayRoots.lean](MapFolding/PackedRelayRoots.lean) proves
these statements in `Forest.exists_prefix_return_split` and
`Forest.exists_suffix_return_split`.

There is also a conservation law at every outermost tunnel. Take a
rank cut between two such tunnels. Apply the copy construction to
the two sides of this cut. A link changing sides has just one possible
destination side. Thus this construction works even in the presence
of split forks. At minimum containment, the copy index is constant
within each outermost tunnel.

Negate the index on the left side and keep it on the right. This
quantity changes by the page number on a step from left to right,
and by its negative on the reverse step. Subtract the values for
cuts just before and just after one outermost tunnel. The difference
counts page-1 entries into that tunnel minus page-1 departures.
It depends only on the current outermost tunnel. In particular every
portion of the word returning to its starting tunnel has equal numbers
of such entries and departures at *each* outermost tunnel.
[PackedCutUnroll.lean](MapFolding/PackedCutUnroll.lean) proves the
potential formula in `MinimalContainments.rootPotential`.

Two consequences restrict repeated visits.

* Leaving a root and returning to it without an intermediate visit
  uses the same page both times. If crossings alternate pages,
  choose a shortest interval witnessing a repeated visit. Every
  intervening root occurs in one visit within that interval. Its
  entry and exit must use the same page by conservation. Hence there
  are no repeated visits under alternation, and no crossing can
  participate in a split. At minimum split count every crossing is
  then unspanned by the prefix argument.
  [PackedRootPath.lean](MapFolding/PackedRootPath.lean)
* Every nonempty subset of roots has a root missing a page within
  that subset. Otherwise a walk alternating pages could continue
  indefinitely. Its first repetition violates conservation at the
  first intermediate vertex. If each root other than the two endpoint
  roots has both pages, the target on each page is unique. Indeed,
  following two distinct neighbours on the same page and continuing
  with alternating pages would require two different endpoints on
  that side, plus one on the opposite side or at the starting vertex.
  [PackedRootGraph.lean](MapFolding/PackedRootGraph.lean) proves
  this for a finite graph with the potential formula.
  [PackedRootIncidence.lean](MapFolding/PackedRootIncidence.lean)
  applies it to stacks and shows that a root incident to a deepest
  fork must have both pages at minimum split count.

There is a restriction on the particular visit containing the root
column itself. If the visit has a crossing on the same page at both
ends, its first and last columns are nested. To see this, follow one
row backwards from the low wall of the root and the other forwards
from its high wall. At each wall of one path count the preceding
walls of the other path modulo two. Paired contributions cancel by
noncrossing, and unpaired endpoints are exposed or extremal. The
result fixes one comparison between the ends. Exchanging the two
rows gives the opposite comparison on the remaining walls, excluding
disjoint intervals. Both crossings therefore lead to the same other
root and one ray splits across the other.
[PackedExposedPeak.lean](MapFolding/PackedExposedPeak.lean) proves
this in `Forest.same_page_visit`.

[PackedRootReturns.lean](MapFolding/PackedRootReturns.lean) combines
these tests. In a stack with the fewest splits, excluding either
direction of consecutive return splits is equivalent to having no
spanned crossings. In this case each root containing neither word
endpoint meets both pages. At minimum containment the target on
each page is unique.

For reduced words, `FewestSplits.fork_return_or_same_root` leaves two
possibilities for a fork. Either both directions of consecutive return
splits occur, or three guarded rays lie within a single visit.
Excluding one return direction and separating every such triple
by a crossing suffices for acceptance with ray endpoints.

### Moving a family of nested rays

Fix a ray `j` with endpoints `x` and `y`. A set of moving columns lies
entirely on the side of `x` facing `y`. Preserve the wall order within the
set and within its complement. There are two ways to insert the set as
one block.

* If its boundary consists of `j` and all rays splitting across `j`, with
  the `y` ends moving, place the block immediately outside `x`. Any new
  container of a moving column also encloses `x`. Both ends of any step
  touching that column then lie inside the container. This creates no
  split and removes every split with `j` as the inner ray.
  [PackedFan.lean](MapFolding/PackedFan.lean) and
  [PackedFanImprove.lean](MapFolding/PackedFanImprove.lean) prove this.
  [PackedFanEscape.lean](MapFolding/PackedFanEscape.lean) deduces a
  necessary exit from any proposed moving region when `j` has an ancestor.
* If the boundary consists of all strict descendants of `j` and both
  ends of `j` stay fixed, insert the block immediately inside `x` instead.
  Now `x` itself can be a new container. Both ends of every descendant
  lie inside it, so every split across `j` disappears. This contradicts
  minimum split count whenever there is a descendant.
  [PackedStrictFan.lean](MapFolding/PackedStrictFan.lean)

Partition the wall order into consecutive intervals called zones, keeping
both walls of each column in one zone. The exposure argument above still
works, and split pairs always cross the same zones.
[PackedZones.lean](MapFolding/PackedZones.lean) and
[PackedZoneCompact.lean](MapFolding/PackedZoneCompact.lean) show how to
update the partition after the first insertion. Assign the moving block
to the zone of `x`. This deletes the crossings of `j` and its descendants
and leaves every other crossing unchanged.

[PackedZoneDescent.lean](MapFolding/PackedZoneDescent.lean) proves that it
suffices to make this deletion when a nonterminal crossing is next to a
terminal one in the crossing sequence. Indeed, take a terminal descendant
of any nonterminal crossing. It is spanned, so the prefix and suffix
arguments give nonterminal crossings on both sides of it. Take the
closest one on either side. Each is next to a terminal crossing. At
least one of these two subtrees omits the other nonterminal crossing.
Deleting that subtree leaves a nonterminal crossing in a strictly
shorter sequence, contradicting induction.

[PackedReturnShade.lean](MapFolding/PackedReturnShade.lean) supplies
the local move. For the visit between a nonterminal crossing `j` and
a terminal one `i`, count the visit walls below a column modulo two.
Both walls of a column outside the visit give the same parity. Internal
links preserve it, since the visit walls pair off on either page
except at its attachments. At a link leaving the zone, the attachment
at `i` contributes nothing by terminality. The attachment at `j`
contributes one precisely for a strict descendant of `j`.

If `i` is a descendant, take the visit together with the odd columns
in its zone and apply the outside insertion
([PackedReturnRestriction.lean](MapFolding/PackedReturnRestriction.lean)).
Otherwise take only the odd columns outside the visit. This gives the
strict insertion even if the two crossings are on different pages
([PackedOpenVisit.lean](MapFolding/PackedOpenVisit.lean)).

**Every crossing between outermost tunnels is unspanned** at minimum
split count. [PackedZoneReturns.lean](MapFolding/PackedZoneReturns.lean)
combines both moves with descent. In particular,
`FewestSplits.split_enclosure` puts all columns between and including
the two ends of a split under a common tunnel. The first alternative of
`FewestSplits.fork_return_or_same_root` is impossible. A fork would
require three guarded rays in the same visit, with every junction
between them spanned.

### Working inside an enclosing tunnel

The parity calculation extends to an arbitrary interval of columns
bounded by two rays. For a step with both columns outside the interval,
parity changes exactly when the step splits across an odd number of
the two boundary rays. In particular, for two terminal boundary rays,
parity is constant on each exterior piece. See
[PackedIntervalShade.lean](MapFolding/PackedIntervalShade.lean).

[PackedFlankVisit.lean](MapFolding/PackedFlankVisit.lean) applies this
identity to the part of the word that stays entirely on one side of
a fixed column `x`. If the word enters this side at a nonterminal ray
`j` incident to `x` and leaves it at a terminal ray `i`, then `i`
splits across `j` and `j` has no split ancestor. The same holds in
reverse. [PackedStrictEscape.lean](MapFolding/PackedStrictEscape.lean)
gives a complementary restriction. A region on that side containing
all columns strictly inside the other end `y`, but excluding `y`
itself, must have a visit from a strict descendant to an exit other
than a strict descendant.

### Separating one branch of a fork

It is enough to move a nonempty portion of the strict contacts if
their walls are consecutive among the contact walls. Insert the moving
columns inside `x`, just beyond the last fixed contact toward `y`.
A stationary link separating two fixed contacts would have to separate
their moving mates too. Its end between the moving contacts would then
violate consecutiveness. The insertion is therefore valid, and the
relocation argument rules out new splits.
[PackedFanSlice.lean](MapFolding/PackedFanSlice.lean) and
[PackedSliceMove.lean](MapFolding/PackedSliceMove.lean) prove this test.

Suppose the outer ray and its descendants cut off a set on one side
of a deepest fork. Follow the word into the set at the outer ray.
The next exit must be a descendant. Reaching a word endpoint instead
would let the other pieces move by strict insertion.
[PackedFanPartner.lean](MapFolding/PackedFanPartner.lean)

Count the walls of each strand separately over that visit. On each
side of its last contact, these parities select whole pieces of the
moving set. Some other contact is disjoint from the last one, since
otherwise all the contacts would form a chain. On its side the
selected contacts occupy a consecutive interval by the chain property
below each contact. Moving those pieces saves a split.
[PackedFanSide.lean](MapFolding/PackedFanSide.lean) and
[PackedForkSide.lean](MapFolding/PackedForkSide.lean) give the selection.

Thus neither side of a deepest fork admits such a cut. In particular,
when the word enters one side of a fixed column at a deepest fork,
the first step back cannot be a terminal ray.
[PackedForkVisit.lean](MapFolding/PackedForkVisit.lean) proves
`DeepFork.no_fan` and `DeepFork.no_flank_visit`.

Two more restrictions hold at a deepest fork in a stack with the fewest
splits. First, the return cannot be **any** descendant ray. In that
case the two boundary rays have the same page. Parity selects the
contacts of the outer ray except those inside the returning ray.
The missing contacts all lie inside the last contact, so the disjoint
side used in the preceding argument is still available.
[PackedNestedVisit.lean](MapFolding/PackedNestedVisit.lean)

Second, even a turn can serve as the first return only if another step
on its page leaves the interior of the last column of the visit, with
both ends of that step outside the visit. Without such a step the
return makes no contribution to the parity change on the exterior.
This gives the same forbidden cut as a terminal return.
[PackedQuietVisit.lean](MapFolding/PackedQuietVisit.lean)

[PackedFirstReturn.lean](MapFolding/PackedFirstReturn.lean) locates the
first such step strictly between a deepest fork and any one of its
descendants. If it is a ray it has descendants of its own. If it is
a turn it leads into a larger column. On the page of this turn,
every exit from the smaller column goes outside the larger one or
ends at the larger column via the turn itself. In particular the
two columns have the same chain test on that page.
[PackedOuterTurn.lean](MapFolding/PackedOuterTurn.lean)

### Following a fork across a band

Take any consecutive interval of wall ranks containing both walls
of each column it meets. Call this a *band*. A column outside a band
may surround the whole band. Each step between the band and its
complement gives a gate, recorded by its page and inside column.
A visit to the band pairs the entrance and exit gates.
[PackedBand.lean](MapFolding/PackedBand.lean)

Compare two visits with four distinct gates. Fix one row of each
visit. At a gate of the second visit, count how many of the two
endpoints of the first row are on that gate's page and below the
second row. This count has the same parity at the two gates of the
second visit. Indeed, the shade of the first row stays constant along
the second row by noncrossing. At an exterior attachment its wall
is beyond every wall of the band, so only the unmatched endpoints
on that page contribute.
[PackedBandStrand.lean](MapFolding/PackedBandStrand.lean) and
[PackedBandCross.lean](MapFolding/PackedBandCross.lean)

Suppose the word enters a band at a deepest fork in a stack with the
fewest splits. If the exit gate encloses the entrance on its page, it
inherits the two disjoint branches. The reverse nesting is impossible.
In the remaining case, there must be a second visit joining a strict
contact of the entrance to one of the exit. Otherwise parity would
allow the strict contacts of the entrance to move together. On one side
of this second visit there is another entrance contact, since the
entrance forks. Some visit from that side must leave it, by the same
argument with a consecutive group of contacts.
[PackedBandEscape.lean](MapFolding/PackedBandEscape.lean)

The individual row comparisons now give two conclusions. A visit
returning to the entrance contacts must remain on the same side.
A visit going through to the exit contacts must end disjointly from
the second visit. Thus the exit has two disjoint contacts on its
page. In particular, **a ray exit must itself fork**.
[PackedBandParity.lean](MapFolding/PackedBandParity.lean) and
[PackedBandPropagation.lean](MapFolding/PackedBandPropagation.lean)

If the exit is a turn into a column containing the band, some
descendant must require a trip outside that column, provided the other
end of the entrance also lies inside it. Otherwise the two additional
visits give disjoint ends on the same page of one visit containing
that column, contradicting the nesting of the ends.
[PackedVisitLimits.lean](MapFolding/PackedVisitLimits.lean)

For a band consisting of a child of an outermost column and its
subtree, the trip outside is impossible by the split interval theorem.
Thus whenever the visit has a second gate it is another fork, and
cannot be a descendant of the first.
[PackedBandTurn.lean](MapFolding/PackedBandTurn.lean) proves
`DeepFork.root_child_next`. This leaves the possibility of a
return through an ancestor, which need not be a deepest fork.
For a visit reaching a word endpoint, one extra unmatched wall per
row occurs on the unused page. If the endpoint is a leaf, its
contribution vanishes, ruling out this case even at an arbitrary
nonterminal ray.
[PackedBandPartner.lean](MapFolding/PackedBandPartner.lean)

Order the crossings between distinct children of an outermost column
by their positions in the word. The neighbours of a deepest fork in
this sequence have to fork as well. A premature departure to the
parent is impossible by the preceding result. A departure to another
outermost column would be an unspanned crossing and could not fork.
[PackedChildSeries.lean](MapFolding/PackedChildSeries.lean)

Consequently a fork at this level requires **two nested forks**.
Indeed, between a deepest fork and a terminal descendant there must
be a last fork on the way to the terminal ray. That last fork cannot
itself be deepest.
[PackedChildBarrier.lean](MapFolding/PackedChildBarrier.lean)

### Counting branches on both sides of a cut

The nested case can be excluded at the outermost level.
[PackedRootLinear.lean](MapFolding/PackedRootLinear.lean) proves
`Forest.crossChild_linear`. In a stack minimizing the number of splits,
every ray joining two different child subtrees of an outermost column
has linearly ordered split descendants. This result allows arbitrarily
many levels of nesting inside each child.

Cut the strict interior of a column `g` between children, forming two
bands. The gates of either band form a forest ordered by containment
on each page. Add a common root above the maximal gates. Each gate
now represents an edge to its parent. Call a gate a *branch* if it has
at least two immediate children. The gates of a ray between the bands
have exactly the same ancestors and descendants on both sides, given
by the split order. Any fork across the cut has a branch at or below
it crossing the same cut.
[PackedInsideStep.lean](MapFolding/PackedInsideStep.lean),
[PackedBandBranch.lean](MapFolding/PackedBandBranch.lean) and
[PackedSplitBranch.lean](MapFolding/PackedSplitBranch.lean)

Label a vertex by the set of visits whose two gates include an odd
number of edges on the path to the root. The root has the empty
label. At a vertex, a visit uses a direction if exactly one of its
gates lies in that direction, with the gate on the parent edge
counted in the parent direction. Two visits have an *event* at the
vertex if they share an odd number of directions. Each visit uses
zero or two directions, so an event needs at least three directions.

For each fixed pair of visits, every nonempty label has an even
number of events. To see this, count shared directions at ends of
edges with that label modulo two. An unpaired gate contributes
equally at its two ends. At two gates paired by a visit, the two ends
of one edge match the two ends of the other in label and contribution,
with a swap for nested gates. The parity identity for two visits
proves this matching. The extra root contributes only at the empty
label.
[PackedContactPair.lean](MapFolding/PackedContactPair.lean) and
[PackedContactCollision.lean](MapFolding/PackedContactCollision.lean)

Every branch joining the two bands has an event on **each** side.
Take a visit leaving its strict descendants. Such a visit exists by
strict insertion, and it may end at the branch itself. Take the
immediate child containing its starting gate. Some other child is
on one flank of this child. The slice move supplies a visit leaving
the descendants on that flank. By the individual strand comparisons
it either leaves the strict descendants altogether or reaches the
first child. Either way the visits share exactly one direction.
[PackedBranchEvent.lean](MapFolding/PackedBranchEvent.lean)

If there is any branch across the cut, on some side a nonempty label
occurs just once among these branches. Otherwise the number of
nonempty label classes on the two sides together is at most the
number of branches. The parity equations for these classes have
a nonzero solution over the field of two elements. In the equality
case every class has size two and one can select all branches.
Give each step the sum of the selected branches at or below it.
This weight is supported on steps between the bands and is nonzero
at a deepest selected branch. The equation for each class implies
that the weight agrees at the two gates of every visit. Following
the word towards `g`, which belongs to neither band, forces every
weight to be zero.
[PackedParitySupport.lean](MapFolding/PackedParitySupport.lean),
[PackedBandWeight.lean](MapFolding/PackedBandWeight.lean) and
[PackedCutParity.lean](MapFolding/PackedCutParity.lean)

The event at the unique occurrence must therefore repeat at an
**exterior** gate. An exterior ray at an outermost `g` cannot branch
by the unspanned crossing theorem. An exterior turn must reach `g`.
Equality of the nonempty labels gives a visit from an ancestor of
the internal branch to the turn. The two visits witnessing both
events connect strict descendants of the internal branch to separate
contacts below the turn. Those contacts exit beyond `g` on the same
page. If the split intervals of the ancestor stayed under `g`, this
would give two separated ends on the same page of a single visit
containing `g`, which is impossible. At a root all split intervals
do stay under `g`. For a deeper cut, the excursion beyond the outer
end of a turn remains a possibility.
[PackedCutCollision.lean](MapFolding/PackedCutCollision.lean) and
[PackedCutExit.lean](MapFolding/PackedCutExit.lean)

### Clearing turns and forks from the outside in

The excursion above can be handled without bounding its length.
Choose a stack minimizing the number of splits, then minimize the
containment relation by inclusion. Assume the two end junctions are
rays. We prove two things for each column `u`, starting with the
outermost columns.

1. On the page of a turn from `u` to an inner column, all exits from
   the strict interior of `u` are comparable by containment.
2. Every ray joining different child subtrees of `u` has a chain of
   split descendants.

Suppose both statements hold for every strict ancestor of `u`. Any step
from a column in or equal to `u` to a column outside `u` has comparable
exits at its inside endpoint. For a turn this follows from statement 1
at its outer endpoint, by transferring the chain across the turn.
For a ray with a fork, the two endpoints have a common root by split
minimality. Their least common container must strictly contain `u`, so
statement 2 there rules out the fork.
[PackedOuterChain.lean](MapFolding/PackedOuterChain.lean)

For statement 1 use the entire strict interior as a single band. A
turn from `u` to an inner column `v` dominates every gate on its page.
There are at most two maximal gates. Indeed, `u` is internal to the
word because the end junctions are rays. On each page its incident
step is either another inward turn or a step to the exterior, covered
by the preceding argument. Every branching gate must reach `u`, since
a step to the exterior would make its children comparable. Thus if
any two exits on the turn page are incomparable, the turn gate itself
has two distinct children.
[PackedInnerPeaks.lean](MapFolding/PackedInnerPeaks.lean) and
[PackedBranchChains.lean](MapFolding/PackedBranchChains.lean)

Why must this turn gate have an event? Use the same two-visit argument
as for rays. If a required visit does not exist, a nonempty collection
of visits has all its boundary gates strictly below the turn, at one
extreme of their order. Move these visits as one block just outside
`u` on that side. All their exterior partners are beyond `u`, so
comparisons with those partners are unchanged. The extreme position
ensures that a stationary link still sees both ends of a moving bridge
in the same face. The move removes a containment by `u` and creates
none, contradicting the second minimization.
[PackedTurnFace.lean](MapFolding/PackedTurnFace.lean),
[PackedTurnLayout.lean](MapFolding/PackedTurnLayout.lean),
[PackedTurnMove.lean](MapFolding/PackedTurnMove.lean) and
[PackedTurnEvent.lean](MapFolding/PackedTurnEvent.lean)

With at most two maximal gates, the extra root contributes zero even
to the empty label. Each visit uses both root directions or neither.
Thus the event must repeat at a different branching gate with the same
label. This gate must also reach `u`. The two gates incident to `u`
cannot be paired with each other because their intervening word contains
`u`. Equality of their labels would therefore leave both unpaired.
Then the two adjacent visits run to the two word endpoints and leave
no gate for a child. This proves statement 1.
[PackedContactTwoRoots.lean](MapFolding/PackedContactTwoRoots.lean) and
[PackedPeakLabels.lean](MapFolding/PackedPeakLabels.lean)

For statement 2 apply the two-band cut argument. The exterior branching
gate it forces either reaches `u`, where statement 1 applies, or passes
outside `u`, where the induction hypothesis applies. Both alternatives
make its children comparable. This finishes the induction. Every
nonlinear ray would cross two children of its least common container,
so the stack is fork-free.
[PackedClear.lean](MapFolding/PackedClear.lean)

**Completeness.** [`solveAssignment_complete_of_no_EW`](MapFolding/PackedSplitLevels.lean)
reduces to words beginning with N and ending with a ray. Delete equal
adjacent turns until no such pair remains. These deletions preserve
foldability and the ray endpoints. In the reduced word an adjacent EW
would give a [forbidden alternating valley](MapFolding/AlternatingValleys.lean).
After solving the reduced word, [insert the deleted pairs](MapFolding/RayTurnPairInsertion.lean)
in reverse order.

Fix the initial seam to be a valley. For the reduced word,
[`spans_of_minimum`](MapFolding/PackedCompleteness.lean) applies to
every stack with the fewest splits and an inclusion-minimal containment
relation. The same stack is fork-free by the induction above, and the
absence of EW gives support. By `ReducedNesting.spans` its own leaf
walk satisfies the five span conditions. After separating stations,
`drawing_of_minimum` realizes the resulting coordinates by a checked
drawing whose overlapping gaps respect the stack's nesting. Thus
[`solveAssignment_complete`](MapFolding/PackedCompleteness.lean) proves
acceptance for every statically foldable fully labelled two-row map.
The proof uses minimization to establish existence. The executable
decision procedure is still the cached gluing algorithm.

### Other sufficient conditions and finite checks

`solveAssignment_complete_of_terminal` gives a stronger sufficient
claim. In every stack minimizing the split count, two distinct terminal
rays cannot split across the same ray.
`solveAssignment_complete_of_passages` suffices with a repair that
strictly reduces the split count whenever a deepest fork has two
passages on each side.
`solveAssignment_complete_of_divided` further restricts the repair to
a fork with the cut above on an innermost branching side. The repair
may either reduce the split count or delete containments without adding
any. `solveAssignment_complete_of_aligned` supplies the matching of
both extreme branches as well. The NNNNNSNWES example has aligned
passages, so the existence of this configuration alone does not give
a contradiction.

[NorthForkReduction.lean](MapFolding/NorthForkReduction.lean) combines
these restrictions with the earlier induction on shorter words and
reductions by word shape. `solveAssignment_complete_iff_remaining_north_after_forks`
proves that the full converse is equivalent to `RemainingNorthAfterForks`.
[`remainingNorthAfterForks`](MapFolding/Consequences.lean) now proves
that proposition by completeness.

Build [check_forks.cpp](check_forks.cpp) with
`g++ -std=c++17 -O3 check_forks.cpp -o /tmp/check_forks` and run
`/tmp/check_forks 14` to test that stronger claim. The search inserts
one pair of walls at a time. It prunes by split count because inserting
walls preserves every split already present. It checks ties for a fork
and prints an offending order if one exists at the final minimum.
For lengths 3 through 14, starting with N, ending with N or S and
excluding EE, WW and EW, 3,914,115 of 6,926,694 words had a stack.
No minimum-split fork was found. This is a finite experiment.
With `--words`, supply whitespace-separated words on standard input to
get the minimum split count (−1 for no stack) and a fork flag for each.
Adding `--cuts` as the final argument replaces the fork test with a
test for a minimum-split stack spanning every junction. Running
`/tmp/check_forks 14 --cuts` found none in the same family.

Run `python -B placement.py --cuts` to check the residual tests,
compare fork detection and leaf profiles with the walk, check split
levels on passing stacks and search for improvements in the 5,914-word
family. Every minimum-nesting stack passed the residual tests.
All 1,806 failing minimum-nesting stacks had a fork and admitted an
immediate improving move.
The longer word NESNNNNSSSSNWSESNSNS in [test_sweep.py](test_sweep.py)
has a stack where the search needs a neutral move first.
