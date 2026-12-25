# Folding a two-row map in polynomial time

## 1. The result and the proof gap

A $2 \times m$ map has two rows and $m \ge 1$ columns of unit squares. Each crease is labeled mountain ($\mathrm{M}$) or valley ($\mathrm{V}$). Can the $2m$ squares be stacked in a single square with all crease directions respected and no crossings?

**The answer can be decided in $O(m^9)$ time.** Tom Morgan's 2012 thesis [*Map Folding*](https://erikdemaine.org/theses/tmorgan.pdf) proposed reducing this question to a planar drawing problem, then searching for the drawing by dynamic programming. The reduction works. Its central equivalence, stated in [§2.2.1](https://erikdemaine.org/theses/tmorgan.pdf#page=18), needs a proof in both directions. Two claims used to motivate it fail. The word $\mathrm{ENWS}$ folds, and deleting a marker between two unconstrained segments can change the answer.

The repair uses different constructions for the two directions.

- **Drawing to stack.** Sweep from left to right. Temporary pairs of positions in the layer order keep space available for later folds. This lets one visible marker balance another even when they move different numbers of layers.
- **Stack to drawing.** Choose a stack that minimizes how often two ray junctions nest on both sides. A parity argument rules out incompatible branches of this nesting. Counting the innermost tunnels then gives horizontal coordinates for the drawing.

The second construction proves existence. The algorithm never enumerates stacks. It searches for a tree of locally compatible pieces of the drawing.

**Theorem 1.** Let $A$ be a fully labeled $2 \times m$ map and let $n=m-1$ be its number of interior vertices.

1. $A$ is statically flat foldable if and only if every interior vertex has an odd number of mountains and the resulting compass word admits a valid ray diagram.
2. In the unit-cost word-RAM model, a decision takes $O(m+(k+1)^9)$ time, where $k\le n$ is the length left after preprocessing. If decoding fails or the linear tests decide the reduced word, the time is $O(m)$. This includes every map with at most five columns.

Sections 2–3 define the two models. Section 4 gives the counterexamples, Sections 5–6 explain the new proofs, and Section 7 relates them to the verified algorithm. The companion [algorithm description](Algorithm.md) gives full pseudocode and traces a six-column example. The Lean entry points are [Correctness.lean](MapFolding/Correctness.lean) and [FastCorrectness.lean](MapFolding/FastCorrectness.lean).

## 2. From a labeled map to an order of tunnel walls

Index the $2m$ squares by $(r, c)$ with $r \in \{0, 1\}$ and $c \in \{0, \dots, m - 1\}$. The $m$ horizontal centerline *seam creases* $s_c$ join $(0, c)$ to $(1, c)$, and the $2n$ vertical creases $v_{r, j}$ join $(r, j)$ to $(r, j + 1)$ for $0 \le j < n$. Following [Morgan §1.1.3](https://erikdemaine.org/theses/tmorgan.pdf#page=10) and [Stack.lean](MapFolding/Stack.lean), a *static flat-folded state* is a bijection
$$\rho : \{0, 1\} \times \{0, \dots, m - 1\} \to \{0, \dots, 2m - 1\}$$
ranking squares from bottom ($0$) to top ($2m - 1$), subject to two conditions.

1. **Crease directions.** Each crease $e$ joins a first square $u$ ($(0, c)$ for $s_c$, $(r, j)$ for $v_{r, j}$) to a second square $v$. Because $180^\circ$ folds alternate face orientation, when the coordinate sum of $u$ is even we require $\rho(u) < \rho(v)$ if and only if $e = \mathrm{M}$, and when that sum is odd we require $\rho(u) < \rho(v)$ if and only if $e = \mathrm{V}$.
2. **Noncrossing attachments.** In the folded $1 \times 1$ stack, every seam $s_c$ lies on the *bottom* edge, every vertical crease $v_{r, j}$ with even $j$ lies on the *right* edge, and those with odd $j$ lie on the *left* edge. Two creases on the same edge with rank intervals $[a, b]$ and $[c, d]$ ($a < b$, $c < d$) must never alternate ($a < c < b < d$ and $c < a < d < b$ are forbidden).

Turning the map over complements all crease labels and reverses ranks via $x \mapsto (2m - 1) - x$, preserving validity. All results here concern this static layer-order model and make no claim about continuous rigid folding motions.

### 2.1 Compass words

Vertex $j \in \{0, \dots, n - 1\}$ meets north $v_{0, j}$, south $v_{1, j}$, east $s_{j+1}$, and west $s_j$. Noncrossing on its four adjacent squares forces an odd mountain count (Maekawa's theorem, [Junction.lean](MapFolding/Junction.lean)), so any even vertex immediately rules out foldability. When every vertex is odd, each vertex $j$ has a unique *minority direction* $w_j \in \{\mathrm{N}, \mathrm{S}, \mathrm{E}, \mathrm{W}\}$ whose crease label differs from the other three ([Morgan §1.1.1](https://erikdemaine.org/theses/tmorgan.pdf#page=8)). Together with $s_0$, the *compass word* $w = w_0 \cdots w_{n-1}$ determines $A$ uniquely. Since flipping $s_0$ complements $A$, foldability depends solely on $w$. Call $\mathrm{N}, \mathrm{S}$ *rays* and $\mathrm{E}, \mathrm{W}$ *turns*.

### 2.2 Tunnel wall orders

The following wall order encodes the information we need from [Morgan's top-edge view](https://erikdemaine.org/theses/tmorgan.pdf#page=13) ([TunnelWalls.lean](MapFolding/TunnelWalls.lean)). In any valid stack $\rho$, column $c$ forms a *tunnel* $T_c = [\ell_c, u_c]$ with $\ell_c = \min(\rho(0, c), \rho(1, c))$ and $u_c = \max(\rho(0, c), \rho(1, c))$. Bottom-edge noncrossing makes $\{T_0, \dots, T_{m-1}\}$ *laminar*. Any two distinct tunnels are disjoint ($T_a < T_b$ meaning $u_a < \ell_b$, or $T_b < T_a$) or strictly nested ($T_a \subset T_b$ meaning $\ell_b < \ell_a < u_a < u_b$, or $T_b \subset T_a$).

Let the *wall phase* $\phi_c \in \{0, 1\}$ be $1$ when row $0$ supplies $\ell_c$ and $0$ when row $1$ supplies $\ell_c$. Setting $s_0 = \mathrm{V}$ gives $\phi_0 = 0$. Across a turn, both seam sign and column parity flip, so $\phi_{c+1} = \phi_c$. Across a ray, seam sign stays fixed and parity flips, so $\phi_{c+1} = 1 - \phi_c$ and the rows swap lower and upper walls. The local step rules at vertex $j$ become the following.

- $\mathrm{E}$ requires $T_{j+1} \subset T_j$, and $\mathrm{W}$ requires $T_j \subset T_{j+1}$.
- $\mathrm{N}$ requires $T_j < T_{j+1}$ when $\phi_j = 0$ and $T_{j+1} < T_j$ when $\phi_j = 1$.
- $\mathrm{S}$ requires $T_{j+1} < T_j$ when $\phi_j = 0$ and $T_j < T_{j+1}$ when $\phi_j = 1$.

Junction $j$ places two links on *page* $j \bmod 2$, connecting $\ell_j$ to $\ell_{j+1}$ and $u_j$ to $u_{j+1}$ at a turn, and $\ell_j$ to $u_{j+1}$ and $u_j$ to $\ell_{j+1}$ at a ray. Links on each page must be pairwise noncrossing. Valid stacks for $A$ correspond bijectively to tunnel wall orders for $w$.

## 3. Ray diagrams and Morgan’s three conditions

A *ray diagram* ([Morgan §2.2](https://erikdemaine.org/theses/tmorgan.pdf#page=16), [RayDiagram.lean](MapFolding/RayDiagram.lean)) draws the centerline as a simple orthogonal polyline on the integer lattice. Vertical connectors join horizontal *runs* at distinct heights. Traversal begins rightward on Run $0$. Each turn reverses horizontal direction vertically ($\mathrm{E}$ drops to a lower height, $\mathrm{W}$ rises to a higher height). Each ray $\mathrm{N}$ or $\mathrm{S}$ places a *marker* of that type strictly inside its run, casting a downward vertical ray to $-\infty$.

The start point, turn connectors, and end point are *stations*. The $m + 1$ *word points* are the start station, the $n$ junction points in word order, and the end station. The $m$ intervals between consecutive word points along runs are *gaps* (called *segments* by Morgan), one per column. A gap $[a, b]$ at height $h$ is *constrained* (covered) if every unit interval $[x, x + 1) \subseteq [a, b)$ with integer $x$ is covered by some run of height $h' < h$. A marker $(x, \tau)$ at height $h' < h$ is *visible* to $[a, b]$ if $a < x < b$ and no run of height $h'' \in (h', h)$ covers $x$.

A ray diagram is *valid* ([Morgan §2.2.1](https://erikdemaine.org/theses/tmorgan.pdf#page=18)) when three conditions hold.

1. **Simple centerline.** Runs have distinct heights, stations have distinct abscissas disjoint from all markers, points along each run strictly follow traversal order, and no other run crosses a vertical turn connector.
2. **Matching rays.** Whenever a marker $(x, \tau)$ lies above a lower run covering $x$, that lower run carries a marker of the same type $\tau$ at $x$.
3. **Visible balance on constrained gaps.** Every constrained gap sees equally many visible $\mathrm{N}$ and $\mathrm{S}$ markers strictly inside $(a, b)$.

## 4. What went wrong

### 4.1 The two missing implications

[Morgan, §2.2.1](https://erikdemaine.org/theses/tmorgan.pdf#page=18) explains what the constraints mean for folded paper. To conclude equivalence one must construct a single layer order realizing all the local constraints and, conversely, produce a drawing for every foldable word. Neither direction follows from the local interpretation alone.

**Why adding tunnels one at a time can fail.** A valid choice for the lower gaps of a drawing may block the insertion of a higher gap. In the checked $\mathrm{WEE}$ example in [ThesisExamples.lean](MapFolding/ThesisExamples.lean), three lower gaps have a partial order respecting every overlap among them. No insertion of the highest gap preserves those comparisons. In $\mathrm{WEEW}$ the same failure occurs even if distinct lower connected components occupy separate blocks. Section 5 shows how to keep the needed positions accessible throughout the construction.

**Why the choice of stack matters.** Consider $\mathrm{NWNENWN}$. Group the tunnels incident to its four north rays as $A=(0,1)$, $B=(2,3)$, $C=(4,5)$ and $D=(6,7)$. Both stacks below minimize the number of strict tunnel containments at eight. A pair *splits across* another if its two tunnels lie one apiece inside the other pair's two tunnels.

![Two orders for NWNENWN. Each bar spans the two ranks of the numbered tunnel. On the left, A, C and D split across B, and C also splits across D. On the right, both tunnels of A lie in tunnel 2.](figures/fork.svg)

A compatible drawing requires gaps that overlap in a positive interval to have nested tunnels. Write $x_0,\ldots,x_8$ for its word-point abscissas. In the left stack, tunnels in each of the pairs $(0,2),(3,5),(1,4),(5,7)$ are disjoint. Using the directions of the runs, disjoint gap interiors give
$$x_1\le x_3\le x_5\le x_1,\qquad x_7\le x_5.$$
Then gaps $1$ and $6$ overlap just to the right of $x_1$, although their tunnels are disjoint too. For the right stack, $(5,6,7,4,0,2,3,2,1)$ works. [SweepPlacementExample.lean](MapFolding/SweepPlacementExample.lean) proves the lower bound and both placement claims. [PackedExample.lean](MapFolding/PackedExample.lean) checks the split counts. This example motivates the order of minimization in Section 6.

### 4.2 A foldable word classified as impossible

[Morgan, pp. 20–21](https://erikdemaine.org/theses/tmorgan.pdf#page=20) and Figures 2-8 and 2-9 assert that $\mathrm{ENWS}$ is a minimal nonfoldable word and that every diagram for it violates condition 3. A five-column stack and a diagram disprove these claims independently.

Take the leftmost seam to be a valley. The seams are $\mathrm{VMMVV}$, the upper row's vertical creases are $\mathrm{VVVV}$ and the lower row's are $\mathrm{VMVM}$. The following ranks give a valid stack.

![A folding of ENWS. Read the ranks in the original grid from 0 at the bottom of the stack. Each family of arcs connects the same squares as the creases on one folded side. No family contains a crossing.](figures/stack.svg)

The seam intervals satisfy $T_1\subset T_0\subset T_3$ and $T_2\subset T_3$, with $T_0<T_2$ and $T_3<T_4$. The row links on the right are $[3,4],[1,2],[0,5],[6,7]$. On the left they are $[3,5],[2,6],[0,9],[7,8]$. The ranks therefore meet the noncrossing condition, and the crease directions can be read directly from the grid. Lean checks the ranking in [ThesisExamples.lean](MapFolding/ThesisExamples.lean).

**The start position is free.** In the thesis drawing the first run starts to the left of the middle run's marker. Its entire span has a run below it, and it sees just that one marker. That particular drawing fails condition 3. Move the start to the right of the marker, still before the east turn. The first gap now sees no markers. The gap from W to S on the highest run sees one N, but it extends beyond the east turn before reaching S. Its exposed part makes the balance test inapplicable. The same two orderings, scaled to integer coordinates, are checked in [ThesisDiagnostics.lean](MapFolding/ThesisDiagnostics.lean).

![The open circle marks the start and the filled circle the finish. In A, adding the dashed extension would give the first run a single visible marker. In B, the upper N requires the lower N even though both gaps next to the lower N are exposed.](figures/overhang.svg)

### 4.3 Deleting a marker can destroy foldability

[Page 21](https://erikdemaine.org/theses/tmorgan.pdf#page=21) suggests that bounding markers of unconstrained segments can be removed without affecting foldability. The problem is that a marker can be needed by a different run.

**Ray deletion.** In panel B, the first run goes from $1$ to $3$ at height $1$, the middle run from $3$ to $0$ at height $0$, and the last from $0$ to $5$ at height $2$. The N markers at $x=2$ match. Both gaps of the middle run are unconstrained, since there is no run below it. The upper gap $[0,4]$ sees one N, but the interval $(3,4)$ leaves it unconstrained too. With a valley at the leftmost seam the following ranks realize $\mathrm{NENWS}$.

| Row | $c = 0$ | $c = 1$ | $c = 2$ | $c = 3$ | $c = 4$ | $c = 5$ |
| --- | --- | --- | --- | --- | --- | --- |
| $r = 0$ | $6$ | $7$ | $8$ | $5$ | $11$ | $0$ |
| $r = 1$ | $3$ | $10$ | $9$ | $4$ | $2$ | $1$ |

Deleting the middle N destroys the match required by the upper N. This explains the failure of this drawing after deletion. To show that deletion really changes the answer, we also need to rule out every possible stack for the shortened word.

**Proposition 2.** *The word $\mathrm{NEWS}$ is not statically flat foldable.*

*Proof.* Suppose $T_0, \dots, T_4$ form a tunnel wall order for $\mathrm{NEWS}$ with $\phi_0 = 0$. The phases are $(0, 1, 1, 1, 0)$. Turns at $j = 1, 2$ force $T_2 \subset T_1$ and $T_2 \subset T_3$, so laminarity gives $T_1 \subset T_3$ or $T_3 \subset T_1$. If $T_1 \subset T_3$, then $\ell_3 < \ell_1 < \ell_2 < u_2 < u_1 < u_3$, and the page-$0$ link $[\ell_0, u_1]$ of $j = 0$ ($\mathrm{N}$, $T_0 < T_1$) crosses the page-$0$ link $[u_2, u_3]$ of $j = 2$ ($\mathrm{W}$). If $T_3 \subset T_1$, then $\ell_1 < \ell_3 < \ell_2 < u_2 < u_3 < u_1$, and the page-$1$ link $[\ell_3, u_4]$ of $j = 3$ ($\mathrm{S}$, $T_3 < T_4$) crosses the page-$1$ link $[\ell_1, \ell_2]$ of $j = 1$ ($\mathrm{E}$). $\square$

**Turn-pair deletion.** In a checked drawing of $\mathrm{NWEEWS}$ the first W and the first E bound an unconstrained run. Deleting both turns again leaves $\mathrm{NEWS}$. [ThesisExamples.lean](MapFolding/ThesisExamples.lean) checks this example and the ray deletion. The algorithm uses a narrower operation with a separate proof. Deleting adjacent *equal* turns, EE or WW, always preserves foldability ([TurnContraction.lean](MapFolding/TurnContraction.lean)).

### 4.4 Corrections to the dynamic program

The missing equivalence is a mathematical gap. The following issues concern the formulation and implementation of the search.

**The internal edge test.** The disjunction in [equation (4.1)](https://erikdemaine.org/theses/tmorgan.pdf#page=34) permits an internal neighbor with at least two branches to bypass the validity check on the joining edge. The proof on [page 35](https://erikdemaine.org/theses/tmorgan.pdf#page=35) uses a conjunction. In [HiddenTree.lean](MapFolding/HiddenTree.lean), both a leaf and an internal neighbor must pass the edge test. An internal neighbor must also fill its remaining active ports.

**Consuming a match.** In [Appendix A, Algorithm 2](https://erikdemaine.org/theses/tmorgan.pdf#page=55), the printed scan advances the lower index $b$ on skips but omits the increment after a match. With both boundary differences zero, try two tiny strips.

| Upper rays | Lower rays | Literal scan | Correct result |
| --- | --- | --- | --- |
| N | N | Counts the matched N again in the suffix and rejects | Accept the single pair |
| NN | NS | Uses the first N twice, then counts the balanced suffix NS and accepts | Reject because the second N has no partner |

The intended injection in Lemma A.0.1 consumes each matched ray. The corrected matcher records the signed prefix sum with each letter, matches this annotated sequence greedily, and checks the total balance. If there are no upper markers there is a single gap, so only the sum of the two boundary contributions matters. See [RayMatching.lean](MapFolding/RayMatching.lean) and [ThesisDiagnostics.lean](MapFolding/ThesisDiagnostics.lean).

**A balance needs a coverage flag.** In [§4.2.4](https://erikdemaine.org/theses/tmorgan.pdf#page=43) a strip may see only part of an upper gap. A nonzero visible balance on a covered piece may be legal because some earlier piece of that same gap was exposed. Store one bit with the running sum. Closing a gap requires zero balance only if the bit says the whole gap was covered. The worked strip in the [algorithm description](Algorithm.md) shows a case that fails without the bit.

**Recovering the order of stations.** Exterior ranks used to label boundary contacts enforce local strip order. They need not agree globally with the order forced by finite contacts. The checked $\mathrm{WNWW}$ example in [ThesisExamples.lean](MapFolding/ThesisExamples.lean) illustrates the conflict. Reconstruction must derive a consistent order from the tree. Sorting all stations by their guessed ranks can fail.

## 5. From a drawing to a stack

We build a static stack from any valid indexed ray diagram by a single left-to-right sweep ([SweepExecution.lean](MapFolding/SweepExecution.lean), [Sweep.md](Sweep.md)).

### 5.1 Slabs, events and counters

For each open unit slab $(t, t + 1)$, list the *active* gaps spanning $(t, t + 1)$ in decreasing run-height order, outermost first. Simplicity and ray matching leave four atomic events at each integer abscissa $t$.

1. **Idle.** No word point lies at $t$.
2. **Endpoint station.** One gap starts or stops in the active list.
3. **Turn station.** Two consecutive active gaps start together (birth) or stop together (death).
4. **Ray batch.** A nonempty suffix of the active list moves from its left gaps to its right gaps at the same heights, all carrying one ray letter $\tau \in \{\mathrm{N}, \mathrm{S}\}$.

Give each active gap an integer *counter* (initially $0$), and add one permanent outer frame above all gaps. Set $\mathrm{turn}(\mathrm{N}) = +1$ and $\mathrm{turn}(\mathrm{S}) = -1$. At a ray batch of type $\tau$, add $\mathrm{turn}(\tau)$ to the counter of the last unchanged gap above the moving suffix (or to the permanent frame if all gaps move). Only the highest marker in that column is visible to that unchanged gap, and no higher gap sees it.

When a gap is innermost on a slab $(t, t + 1)$, it is uncovered there. At its first uncovered slab, *reset* its counter to the negative of its future visible turns ([SweepCounter.lean](MapFolding/SweepCounter.lean)). Covered gaps see zero total visible turn by condition 3, and uncovered gaps cancel remaining turns via this reset. Every real gap therefore reaches its right endpoint, and every moving ray suffix arrives, with counter $0$.

### 5.2 Keeping positions available on three pages

Maintain spine positions in $\mathbb{Q}$ and three noncrossing chord sets, namely the *seam page* (joining the two walls of each real gap) and pages $0$ and $1$ (vertical links). Density of $\mathbb{Q}$ supplies an empty open slot between any two existing positions. On one page, two free positions lie in the same *face* when every chord on that page encloses both or neither, so linking them introduces no crossing.

Represent the permanent frame and each active real gap by a *frame* $f = [\ell_f, u_f]$ with an *outgoing page* $p_f \in \{0, 1\}$. Immediately inside any frame with counter $c \ne 0$, nest $|c|$ chordless *virtual frames* tagged with the sign of $c$. All live frames nest strictly. Real children inherit their parent's outgoing page, and virtual children flip it ($1 - p$). Dead real gaps keep their positions and chords forever. Define $\mathrm{side}(p, \tau) \in \{\text{high}, \text{low}\}$ by $\mathrm{side}(0, \mathrm{N}) = \mathrm{side}(1, \mathrm{S}) = \text{high}$ and $\mathrm{side}(0, \mathrm{S}) = \mathrm{side}(1, \mathrm{N}) = \text{low}$. The *protected end* of a virtual frame with sign $\sigma$ and parent page $p$ is its end on $\mathrm{side}(p, \sigma)$, which is invariant under negating $\sigma$ and flipping $p$.

Along with noncrossing on all three pages, the sweep preserves two invariants ([SweepBook.lean](MapFolding/SweepBook.lean)).

1. **Outgoing access.** Every live frame $f$ has both ends free and in one face on $p_f$, together with both ends of its direct child if real, or the protected end of its direct child if virtual.
2. **Seam access.** For every live frame $f$, the two open slots immediately inside $\ell_f$ and $u_f$ lie in one face on the seam page.

### 5.3 Updating the order and reading the stack

Start with only the permanent frame on page $0$. Each update leaves all earlier positions and chords untouched.

- **Birth.** Insert one fresh real frame (start) or two strictly nested fresh real frames (birth turn) in the two slots immediately inside the parent (using the innermost virtual frame of the preceding gap when present), surrounding the remaining live interior. Both slots share the parent's seam face and outgoing face $p$. For a birth turn, add low-to-low and high-to-high links on page $1 - p$ across the empty flank slots between the two new frames.
- **Death.** Disappearing frames are real with counter $0$, hence have no virtual children. A stop deletes the frame and passes outgoing access by transitivity. A death turn adds disjoint low-to-low and high-to-high links on the shared outgoing page $p$ inside the two bands between the disappearing frames, leaving all surviving frames outside both bands.
- **Reset.** Occurring with no real descendants, a reset discards old virtual frames and nests the newly required ones in one empty slot inside the gap, adding no chords.
- **Ray batch ([SweepBatch.lean](MapFolding/SweepBatch.lean)).** Moving frames in suffix $A$ are real with counter $0$, sharing one outgoing page $p$ and one face on $p$ with their parent $P$. Let $s = \mathrm{side}(p, \tau)$.
  - *Push.* If $P$ is permanent, real, or virtual with the same sign as $\tau$, place a fresh order-reversing affine copy $A'$ of $A$ inside a new virtual frame $V$ in an empty slot immediately inside $P$ on side $s$, with $V$'s protected end on side $s$ beyond $A'$.
  - *Pop.* Otherwise $P$ is virtual with opposite sign, so its protected end lies on side $s$. Place $A'$ in an empty slot immediately outside that protected end (inside $P$'s parent) and remove $P$.

  In both cases, link each wall of $A$ to its image in $A'$ on page $p$. Reversal yields a nested rainbow crossing no old chord, preserves height nesting in $A'$, and swaps low and high walls. Give all frames of $A'$ outgoing page $1 - p$, where they occupy one fresh slot and inherit access to $P$'s parent on a pop. Push and pop can move different numbers of gaps.

![An N followed by an S. The parent frame P contains two nested tunnels with walls a, b, c, d. First copy them in reverse order inside V. Then copy them in reverse order again just beyond the protected end of V. The seam chords are omitted.](figures/sweep.svg)

For a push, the protected end of the new virtual frame lies beyond every new link, so the old parent can still reach it. For a pop, access from the next parent to the protected end transfers to the new copy. The old positions remain in their original order. Thus the two access invariants survive. In the [NENSWENES example](MapFolding/SweepExamples.lean), an S moves one gap and a later N moves three nested gaps. They cancel in the same counter because only the highest marker of each batch is visible to the enclosing gap.

Each real gap has opposite pages at its geometric left and right boundaries. At a birth, the new turn links use the page opposite the outgoing one. At a ray, the copy changes outgoing page. Traversing any gap in either direction therefore alternates the pages of consecutive junctions. If needed, exchange the page names and reflect the spine together so junction zero is on page $0$. This preserves the side rule. For the empty word there is just one tunnel.

Discard the permanent and virtual positions and compress the remaining positions to $0,\ldots,2m-1$. The order has the E and W containments because simultaneously live gaps were nested by height. The side rule gives the N and S comparisons, and reversal at a ray swaps the wall identities. This gives the required stack for either initial seam ([SweepRead.lean](MapFolding/SweepRead.lean)). The sweep also proves that every positive-length horizontal overlap is realized by containment of the lower tunnel in the higher one (`Scene.compatible` in [SweepExecution.lean](MapFolding/SweepExecution.lean)).

## 6. From a stack to a drawing

The converse is existential. It allows us to replace the given stack with a more convenient one for the same word. The key step is to rule out branching among rays that will have to share one horizontal coordinate. This section gives the argument and indicates where to find the detailed exchange and parity lemmas in [Sweep.md](Sweep.md) and the Lean development.

### 6.1 Reducing the word and choosing the stack

Ray-free words always have a simple zig-zag diagram. Otherwise reduce $w$ reversibly ([PackedSplitLevels.lean](MapFolding/PackedSplitLevels.lean)). Repeatedly contract adjacent equal turn pairs ($\mathrm{EE}$ or $\mathrm{WW}$), preserving flat foldability ([TurnContraction.lean](MapFolding/TurnContraction.lean)). Trim turns before the first ray and after the last ray. If the first ray is S, exchange N and S throughout. This symmetry reverses all visible sums and preserves their zero tests. In any foldable reduced word with ray endpoints, no adjacent $\mathrm{EW}$ can occur because it forms a forbidden alternating valley ([AlternatingValleys.lean](MapFolding/AlternatingValleys.lean)), generalizing Proposition 2. Once we construct a valid diagram for the reduced word, undoing the symmetry, restoring the trimmed turns and reinserting each contracted $\mathrm{EE}$ or $\mathrm{WW}$ pair in reverse order ([RayTurnPairInsertion.lean](MapFolding/RayTurnPairInsertion.lean)) yields a valid diagram for $w$.

Define the *word level* $\lambda(c) \in \mathbb{Z}$ from the word alone by setting $\lambda(0) = 0$, keeping $\lambda$ unchanged across turns, and adding $\mathrm{turn}(w_j)$ across a rightward ray $w_j$ or subtracting it across a leftward ray. Fix a tunnel wall order $s$ for the reduced word with $\phi_0 = 0$. Two same-page rays $i, j$ ($i \equiv j \pmod 2$) form a *split pair*, written $i \prec j$, if one incident tunnel of $i$ lies strictly inside $T_j$ and the other strictly inside $T_{j+1}$. The relation $\prec$ is a strict partial order. A *split fork* is a pair of $\prec$-incomparable rays $i_1, i_2$ both splitting across one ray $j$. Call $s$ *fork-free* if no split fork exists.

Why avoid a fork? Suppose each tunnel is assigned a horizontal span containing those of its descendants, and gaps with overlapping interiors have nested tunnels. In a split pair, each of the two smaller spans must meet the other at the common boundary of the two larger ones. Thus the two rays share a coordinate. Two rays forced there by the same outer ray overlap on each side, so their tunnels on each side must be comparable. Noncrossing makes the containment directions agree. The two rays must themselves form a split pair. A fork makes this impossible ([PackedAlignment.lean](MapFolding/PackedAlignment.lean)).

Choose a stack $s$ by minimizing two counts in order.

1. Minimize the number of ordered split pairs $(i,j)$ over all stacks for the word.
2. Among those minimizers, minimize the number of strictly contained tunnel pairs.

This gives both `FewestSplits` and `MinimalContainments` ([PackedBranch.lean](MapFolding/PackedBranch.lean)). The latter rules out **any** valid change whose containment relation is a proper subset of the old one. Indeed, keeping only old containments cannot create a split pair, so such a change would still attain the first minimum and improve the second.

The order matters to the proof. Some exchanges below remove splits and may add containments. Others remove containments while introducing none. An earlier approach minimized containments first and then splits. Whether *every* minimizer in that order satisfies the required span conditions is a separate conjecture. The theorem here needs no such assumption.

### 6.2 Ruling out forks from the outside in

**Theorem 3 ([PackedClear.lean](MapFolding/PackedClear.lean)).** For a word whose first and last junctions are rays, every tunnel wall order $s$ satisfying `FewestSplits` and `MinimalContainments` is fork-free.

The containment forest has one vertex per tunnel. A tunnel's children are the maximal tunnels strictly inside it, in rank order. A **band** is a consecutive block of wall positions containing both walls of each tunnel it meets. A word step between a column in the band and one outside it gives a **gate**, identified by its page and its inside column. Each maximal visit of the word to the band pairs its entrance and exit gates, except that visits touching a word endpoint may leave unpaired gates.

**The parity argument.** Take two visits $P,Q$ with four distinct gates and follow one row of each visit. Inside the band, count the walls of the chosen row of $P$ below the current wall of $Q$, modulo two. On a step of $Q$, links of $P$ on that page cannot cross the step. Their two endpoints therefore contribute equally. At a boundary step of $Q$, its outside wall is beyond all band walls, so the uncanceled contributions come from the endpoints of $P$ on the same page. The parity of these endpoints below the chosen row of $Q$ agrees at the two gates of $Q$ ([PackedBandCross.lean](MapFolding/PackedBandCross.lean)).

Order the gates on each page by containment of their inside tunnels. Join the maximal gates to a common root. Think of a gate as the edge from its vertex to its parent. A gate *branches* when its vertex has at least two children. Use visits with two gates for the following counts.

- Label a vertex by the set of visits with exactly one gate on its path to the root.
- At a vertex, a visit uses a direction if exactly one of its two gates lies in that direction. Count the parent edge in the parent direction. A visit uses zero or two directions.
- Two visits have an *event* if they share exactly one direction. That requires at least three directions, hence a branching gate or the added root.

For a fixed pair of visits, the number of events at each **nonempty** label is even. Count shared directions modulo two at the ends of edges with that label. An unpaired gate contributes equally at its ends. At two gates paired by a visit the ends match in label and contribution by the parity argument, with a swap when the gates are nested. The root has the empty label. This is the event-pairing lemma in [PackedContactCollision.lean](MapFolding/PackedContactCollision.lean).

**The base case.** A split cannot straddle two distinct roots of the containment forest. The proof uses the first minimum. Partition the wall order into consecutive groups of whole outermost tunnels and consider the steps crossing between groups. A crossing is terminal if no smaller ray splits across it. For consecutive crossings, one nonterminal $j$ and one terminal $i$, consider the intervening visit to one group. For each column outside the visit, count the visit walls below each of its walls. The two counts have the same parity. By noncrossing this parity is constant along internal links between such columns. For another step leaving the group, the attachment at $i$ contributes nothing by terminality. The one at $j$ contributes one precisely on strict descendants of $j$.

Select the columns in that group outside the visit with odd parity. If $i$ splits across $j$, move the visit and the selected columns just outside the fixed end of $j$. This can only remove splits. If the split count stays unchanged, the new stack is still a minimizer. Reassign the moving block to the group of the fixed end. This removes $j$ and its descendants from the crossing sequence. In the other case move the selected columns alone just inside the fixed end. This removes every split across $j$ without creating any, contradicting minimality directly.

It remains to justify that these moves suffice. If a nonterminal crossing exists, choose a terminal descendant. The return argument puts nonterminal crossings on either side of that descendant. At least one of the two adjacent reductions leaves a nonterminal crossing in a shorter sequence. Descent gives a contradiction. See [PackedReturnShade.lean](MapFolding/PackedReturnShade.lean), [PackedZoneDescent.lean](MapFolding/PackedZoneDescent.lean) and [PackedZoneReturns.lean](MapFolding/PackedZoneReturns.lean).

We now prove two statements for every column $u$, inducting on nesting depth from the outside in ([PackedClear.lean](MapFolding/PackedClear.lean)).

- **Statement 1 (Turn linearity at $u$).** On the page of any inward turn joining $u$ to $v \subset u$, all exits from the strict interior of $u$ have linearly ordered inside columns.
- **Statement 2 (Child-crossing linearity at $u$).** Every ray joining two distinct child subtrees of $u$ has its split descendants linearly ordered by $\prec$.

Assume both statements for all strict containers of $u$. Then every step leaving $u$ or its interior to a column strictly outside $u$ has linearly ordered exits at its inside endpoint (by Statement 1 for a turn, and by Statement 2 at the least common container for a ray).

*Proof of Statement 1.* Take the strict interior of $u$ as one band $B$. Because both word endpoints are rays, $u$ is internal to the word and meets one step per page. Each incident step of $u$ is an inward turn (dominating its page) or an outward step (linear by the outer hypothesis), so $B$ has at most two maximal gates. If an inward turn $m$ at $u$ violates Statement 1, then $m$ branches.

First, $m$ must have an event for some visits $P, Q$. Otherwise a nonempty union of visits has all boundary gates strictly below $m$ at one extreme of their order. Shifting that block just outside $u$ on that flank removes a containment by $u$ without creating any new containment or split, contradicting `MinimalContainments` ([PackedTurnMove.lean](MapFolding/PackedTurnMove.lean)).

Second, with at most two maximal gates, every visit uses both root directions or neither, so the formal root contributes zero even to the empty label. Event pairing supplies a second branching gate $n \ne m$ with the same label. No outward gate can branch by the outer hypothesis, so $n$ is the other inward turn incident to $u$. Since the word between $m$ and $n$ visits $u$, those two gates cannot pair in $B$, and if both were unpaired their visits would run to both word endpoints and leave no child below $m$. Thus $m$ and $n$ have distinct labels, a contradiction.

*Proof of Statement 2.* Suppose a ray between distinct child subtrees of $u$ has a fork below it. Cut the strict interior of $u$ between those children into two bands. The steps crossing this cut have the same split order on both sides. A fork entails a branching gate across the cut, possibly below the original ray.

Each such branch has an event on each side. Here again split minimality is essential. If no visit left the strict descendants of the branch, we could move that entire group past the outer ray, removing splits. Choose a visit that leaves and the child containing its first gate. Some other child is on one side of it. The same insertion argument for a consecutive slice supplies a second visit leaving that side. The strand comparisons force it either to leave the strict descendants or to reach the first child. The two visits share one direction ([PackedBranchEvent.lean](MapFolding/PackedBranchEvent.lean)).

On at least one side a nonempty label occurs exactly once among these branches. To see this, suppose there are $b>0$ branches and no such singleton. Across both sides there are at most $b$ nonempty label classes, since each contains at least two of the $2b$ occurrences. Give each branch a variable over $\mathbb{F}_2$ and require zero sum in each class. Fewer than $b$ equations give a nonzero solution. In the equality case every class has size two and assigning one to every branch works.

Now weight each step by the sum of the selected branches at or below it. The weight vanishes off the cut and is nonzero at a deepest selected branch. The class equations imply equal weights at the two gates of each visit. Following the word toward $u$, which is in neither band, forces each weight to vanish. This contradiction proves the singleton claim ([PackedCutParity.lean](MapFolding/PackedCutParity.lean)).

At this unique occurrence, choose a pair of visits witnessing an event. The same event must occur again at the same label. Its second occurrence has to be at an exterior branching gate. Such a gate either reaches $u$, excluded by Statement 1, or passes outside $u$, excluded by the induction hypothesis. This proves Statement 2. Any ray with a fork lies inside one outermost tunnel and joins different children of its least common container. Statement 2 there rules it out. $\square$

### 6.3 Getting coordinates from a fork-free stack

**Exit chains.** Call a page *loose* at a tunnel if its junction there goes to a larger containing tunnel or is absent. Every tunnel has a non-loose page. Two outward turns would be consecutive EW, and the word endpoints meet rays. On the page opposite a loose page, every nonempty prefix or suffix of the children in rank order has a link leaving the block. Otherwise exchange that block with the adjacent wall region. The move deletes containments without adding any, contradicting the second minimum. Induction from the leaves upward now makes the exits on each page a chain. At a ray this uses absence of forks. At an inward turn the exits pass through the inner tunnel. At a loose page the block argument prevents siblings on either side of the child carrying the opposite exit. See [PackedSqueeze.lean](MapFolding/PackedSqueeze.lean) and [PackedChildren.lean](MapFolding/PackedChildren.lean).

**Levels.** For a group of sibling subtrees, project each link between two subtrees to their roots. Exit chains and noncrossing allow at most one destination per page. We need to rule out a closed alternating chain of siblings. Equivalently, in every nonempty subset of siblings some vertex has a page with no link to the subset. The proof splits into two cases.

- **Outermost tunnels.** Their subtrees partition the word. Walk along it with an integer counter $c$ starting at zero. Keep $c$ fixed on steps within a subtree. On a step between subtrees on page $p$, replace $c$ by $p-c$. Within each subtree sort the walls by the counter at their word position, breaking ties by old rank. Internal links stay within one copy. Crossing links reverse the order of the copies, so they remain noncrossing. The new stack keeps exactly the old containments with equal counters. Inclusion-minimality forces a constant counter on each subtree. In a proposed closed chain, start at a maximum counter. Following page $0$ then page $1$ raises the counter by one, a contradiction ([PackedUnroll.lean](MapFolding/PackedUnroll.lean)).
- **Children of a parent $g$.** Take any nonempty subset of the children. Their subtrees omit $g$ itself, so the connected word has a step leaving their union. It reaches another child outside the subset or leaves the strict interior of $g$. In either case the same page at the departing child cannot also link to a child in the subset ([PackedProjected.lean](MapFolding/PackedProjected.lean)).

A link from lower to higher rank requires a level increase of one on page $0$ or a decrease of one on page $1$. Represent the exterior of a parent by one extra vertex of rank zero. Links to it require equal levels. To solve the equations, remove positive-rank vertices with a missing page and restore them after solving the smaller system. A cycle through the exterior can remain. With at least two children left, a shortest page-$0$ link between children joins neighbors in the remaining rank order. Indeed, a child strictly between them would need a partner inside, giving a shorter link. Splice the two incident page-$1$ links into one. Noncrossing makes the new level change equal to the sum along the three old links. Repeat until only the exterior and at most one child remain. Adding the resulting local offsets down the forest gives each exit the level of its container ([SweepPotential.lean](MapFolding/SweepPotential.lean), [PackedBalance.lean](MapFolding/PackedBalance.lean)).

**Widths.** A leaf tunnel contains no smaller tunnel. Give each gap width equal to the number of leaves in its subtree, including itself for a leaf. Start rightward and reverse at each turn. The resulting *leaf walk* satisfies five conditions ([PackedSpans.lean](MapFolding/PackedSpans.lean)).

1. Each gap has positive length in its prescribed direction.
2. Gaps whose interiors overlap have nested tunnels.
3. Tunnel containment implies containment of horizontal spans.
4. Tunnels strictly between the incident tunnels of a turn have the level of the turn.
5. If two nested spans share a left or right endpoint and the inner gap has a ray there, their levels agree.

The chain and level results first give a recursive placement with these properties. In that placement two leaves have disjoint interiors. Replace a coordinate by the number of leaf spans starting strictly to its left. The width of a tunnel is now the number of leaves starting in its half-open span. Each such leaf overlaps the tunnel and must lie inside it or equal it. Every descendant leaf starts there, so this is exactly the desired count.

Compression could create ties. However, a ray strictly inside a containing span stays strictly inside. Its two incident gaps overlap the span on opposite sides of the ray. Neither can contain the span, since each ends at the ray. Each therefore supplies at least one leaf on its own side. This prevents new endpoint coincidences of the kind tested by condition 5. The compressed widths determine the walk up to translation ([PackedLeaves.lean](MapFolding/PackedLeaves.lean)). This proves `spans_of_minimum` in [PackedCompleteness.lean](MapFolding/PackedCompleteness.lean).

**Separating stations.** Scale up the coordinates. At each tie keep ray markers in the center. Move stations at geometric right ends leftward, and stations at geometric left ends rightward. On each side, order stations from the center outward by increasing lower-wall rank of the outermost incident tunnel. This only shrinks spans. The scale preserves every strict inequality.

### 6.4 Why the coordinates work

It remains to check that separating stations clears the connectors, that we can assign heights, and that the resulting drawing meets the ray and balance conditions.

**Connector clearance.** At a turn, a tunnel strictly between its two incident tunnels must reach the same coarse endpoint by span containment. By condition 4 it has the same level there, so its attachment uses the same page. The links on that page force its partner, if present, to be intermediate too. Thus this intervening tunnel ends at a turn or a path endpoint. Its station moves farther from the center, clearing the connector. The same argument, together with condition 5 at ray endpoints, shows that in the first and last unit intervals of any refined gap, its nearest inner live tunnel, if present, has the same level as the gap ([PackedSpans.lean](MapFolding/PackedSpans.lean)).

**Heights and matching.** In each unit interval order the active runs by containment of their tunnels. A pair cannot reverse order in the next interval. If only one run changes gap, a reversal would nest its two disjoint incident tunnels. If both change, the two rays are on the same page by level parity, so noncrossing keeps the inner pair inside the outer pair. These orders agree on every overlap. Assign heights by extending the order as runs start, inserting each among its live neighbors. No old pair ever needs to be swapped ([SweepRunOrder.lean](MapFolding/SweepRunOrder.lean)).

At a ray the incident tunnels are disjoint. Any active descendant that continued across the ray would be disjoint from the new tunnel despite overlapping it. Thus every lower run present must also change gaps there. The endpoint levels agree all the way down the moving suffix on both sides. The rightward change in level is the sign of the ray, so all these markers have the same letter.

**Visible balance by telescoping.** Fix a covered gap $g$ spanning $[a,b]$. In the unit interval $(t,t+1)$ let $L_t$ be the word level of the nearest run below it. Coverage ensures such a run exists throughout. The endpoint property gives $L_a=L_{b-1}=\lambda(g)$. At an interior station a change of neighbor preserves the level. At an interior ray column the level changes exactly when the highest marker there is visible to $g$, in which case it changes by the sign of that marker. Consequently
$$
\sum_{\text{markers visible to }g}\mathrm{turn}(\tau)
=\sum_{t=a+1}^{b-1}(L_t-L_{t-1})
=L_{b-1}-L_a=0.
$$
This is the local-to-global step in [SweepLevels.lean](MapFolding/SweepLevels.lean). On an uncovered gap $L_t$ may be undefined, which explains why no balance equation is imposed there. Together these arguments give `drawing_of_minimum` in [PackedCompleteness.lean](MapFolding/PackedCompleteness.lean).

### 6.5 A six-column example

Return to the $\mathrm{NENWS}$ ranking from Section 4. Its tunnel intervals in word order are
$$[3,6],\ [7,10],\ [8,9],\ [4,5],\ [2,11],\ [0,1].$$
The leaves are $2,3,5$. Tunnel $4$ contains two leaves, so gap $4$ has width two. Every other gap has width one.

![Leaf counts give the step lengths. Traversal changes direction at E and W. The walk is translated to start at zero. The final row ranks the distinct refined coordinates from left to right.](figures/walk.svg)

The W moves less far right than the start because tunnel $4$ has lower wall rank $2$ and tunnel $0$ has lower wall rank $3$. The E moves left of the S, while the two N markers stay aligned. Lean starts at $6$ to avoid negative coordinates and obtains $(166,187,204,187,165,212,236)$ after separation. Replacing these by their ranks gives $(1,2,3,2,0,4,5)$. With run heights $(1,0,2)$ this is exactly the drawing in Section 4. [NenwsWalk.lean](MapFolding/NenwsWalk.lean) checks the walk, the five conditions, the refinement, the drawing and its agreement with the original stack.

For this example the levels of the six gaps are $(0,1,1,0,0,-1)$. Under the top gap $[0,4]$ the nearest lower level is $0$ on $(0,1)$ and $(1,2)$, then $1$ on $(2,3)$. The two aligned N markers contribute only once. There is no lower neighbor on $(3,4)$, so the sum need not return to zero. This is exactly the exposed gap encountered by the dynamic program in the [algorithm description](Algorithm.md).

For the general word, undo the reductions of Section 6.1. Together with the sweep this proves both directions of Theorem 1, part 1.

## 7. How the decision algorithm uses the proof

The converse guarantees a drawing for a foldable map. The algorithm can therefore search for **any** valid drawing of the reduced word. It has no need to find the minimizing stack.

### 7.1 Linear preprocessing

```text
function SolveAssignmentFast(mv, m):
    dec <- DecodeJunctions(mv, m)
    if dec == NONE: return false
    w <- Trim(Cancel(value(dec)))
    if w contains consecutive EW: return false
    if no E occurs before a W in w: return true
    return SolveWordCached(w)
```

A right-to-left stack pass cancels adjacent EE and WW, including pairs exposed by earlier cancellations. Trim all turns before the first ray and after the last. These two operations preserve foldability ([FastCorrectness.lean](MapFolding/FastCorrectness.lean)). The rejection test relies on the reduction. In particular, an EW found before trimming need not be an obstruction. The acceptance test works because when all W turns precede all E turns, the word admits a peak drawing. Every nonempty reduced core has rays at both ends, so at length at most four any E before a W must be adjacent to it.

### 7.2 Why a tree search suffices

Cut the exterior of a drawing open below its leftmost station. At each station consider the first run above and below, or an unbounded contact on either side. These contacts and the station divide the boundary into three arcs. Each arc either closes locally or leads to a neighboring cut. The active arcs give a tree. Two stations joined by an edge bound a strip. Checking the strip requires the two wall slices, the running balance at each end and the coverage bits. The [algorithm description](Algorithm.md) gives every test, including the six-column example in which one cut carries balance $+1$.

For one opening there are $O((k+1)^4)$ candidates. A station, two contact codes and a signed offset vary with $k$. A coverage bit and a three-bit mask select among sixteen variants. Each table entry asks whether a branch fills one port of a candidate. Child regions have fewer candidates, so fill entries by increasing region size.

Each entry tries $O((k+1)^4)$ neighbors. To avoid a linear scan for every edge, tabulate strip tests for four wall endpoints and two boundary states in $O((k+1)^7)$ time. Constant-time lookups then give $O((k+1)^8)$ per opening and $O((k+1)^9)$ over all $k+2$ openings.

### 7.3 Why local checks give a global drawing

**From a drawing to a tree.** Between consecutive stations the runs have a fixed vertical order. Trace each space between successive runs, including the two unbounded spaces, until a station changes one of its walls. The space either closes at a turn or connects two station ports. Slit the lower exterior at the leftmost station. The two sides of the slit are now caps. The remaining connections form a tree. One way to see why the slit is needed is to walk around the centerline. Before the cut the outer face wraps around the path. After the cut, following the boundary traverses the two sides of each retained strip. The order of this walk gives the separating arcs used in the recurrence. The measured prefix balances and coverage flags pass each transition, so the tree is accepted ([DiagramCompleteness.lean](MapFolding/DiagramCompleteness.lean)).

**From a tree to coordinates.** A tree has to supply more than individually legal strips. All the inequalities for their endpoints must hold simultaneously. Walk around the tree in its port order, starting at the slit. This orders repeated contacts even when several land in the same gap. Mark which occurrences the strip tests match. A match imposes equality of horizontal coordinates. A station and its two contacts must also have equal coordinates. Orient the remaining wall intervals from left to right.

Draw the equality chords on two sides of the boundary. They are noncrossing on each side. Contract the equalities and retain the strict inequalities. This gives a planar directed graph. The two sides of each strip and the cap checks give oppositely directed boundary steps on every face. The possible sources and sinks lie on a common face. A directed cycle would enclose a region away from that face in which every vertex has both an incoming and an outgoing edge. Counting orientation changes around vertices and faces using Euler's formula would require two consistently directed faces in this region. Only the new outside face could be consistently directed, a contradiction. This is the key acyclicity argument in [PlanarAcyclicity.lean](MapFolding/PlanarAcyclicity.lean) and [BoundaryFiniteCaps.lean](MapFolding/BoundaryFiniteCaps.lean).

A topological ordering now assigns horizontal coordinates to the equality classes. Sweeping the resulting intervals gives compatible local height orders and hence one global height order. Matched occurrences line up on the first run below, and repeating this step handles all lower runs. The states carried across successive wall pieces recover each whole gap's coverage and visible balance. The diagram therefore satisfies all three conditions ([AcceptedGapSweep.lean](MapFolding/AcceptedGapSweep.lean), [AcceptedBalance.lean](MapFolding/AcceptedBalance.lean)). This argument explains why simply sorting exterior ranks is unnecessary.

### 7.4 What the work bound measures

CSLib's `TimeM` counts word operations, indexed reads, branches and allocations. For $n=m-1$, the fast solver uses at most $65n+12$ units when the linear tests decide the map. Otherwise it uses at most $65n+12+4{,}000{,}000{,}000(k+1)^9$. See [FastCost.lean](MapFolding/FastCost.lean).

The bound covers the Boolean decision. It assumes constant-time word operations and indexed reads. The constants are coarse, and the degree-six strip table can be large even for modest inputs. The [algorithm description](Algorithm.md) gives the exact cost model and the bound for each stage.
