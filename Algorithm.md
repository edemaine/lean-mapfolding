# The polynomial-time decision algorithm

## Overview

A $2 \times m$ map is a grid of $2$ rows and $m \ge 1$ columns of unit squares with $m$ horizontal seam creases and $2(m - 1)$ vertical creases, each labeled mountain or valley. The decision problem asks whether all creases can be folded through $180^\circ$ in their assigned directions to form a static stack without crossings ([Morgan, Section 1.1.3](https://erikdemaine.org/theses/tmorgan.pdf#page=10)).

Let $m \ge 1$ be the column count, $n = m - 1$ the interior vertex count, and $k \le n$ the reduced word length. The procedure [`solveAssignmentFast`](MapFolding/FastSearch.lean) runs four stages.

1. Decode the $n$ interior vertices into a compass word $w_0 \in \{\mathsf{N}, \mathsf{S}, \mathsf{E}, \mathsf{W}\}^n$, rejecting at the first even vertex.
2. Cancel adjacent equal turns ($\mathsf{E}\mathsf{E}$, $\mathsf{W}\mathsf{W}$) and trim outer turns in linear time to obtain the core $w$ of length $k \le n$.
3. Scan $w$ in linear time. Return `false` on consecutive $\mathsf{E}\mathsf{W}$, and return `true` when no $\mathsf{E}$ precedes any $\mathsf{W}$.
4. Otherwise use Horn inference to decide whether the strips of a drawing fit together. This takes $O(k^9)$ word-RAM time. The [verified solver](MapFolding/SearchCost.lean) evaluates the same rules in a different order.

The solver returns one bit. The [proof of correctness](Proof.md) turns acceptance into a valid layer order and proves that every valid layer order implies acceptance.

The key to the running time is to describe the interface between two pieces of a drawing with a constant number of indices. For a fixed opening, there are $O(k^4)$ possible descriptions. For each description we infer which of its three regions can be completed. A pair of descriptions can be tested in constant time after precomputation, so each opening costs $O(k^8)$. Trying the $O(k)$ openings accounts for the ninth power.

The pseudocode uses zero-based arrays, inclusive loop bounds and short-circuit Boolean operators. An ascending loop stops when the index exceeds the upper bound. A descending loop stops when it falls below the lower bound. `NONE` denotes an absent value, while `SOME([])` denotes a present wall with no rays. Names such as `GoingRight` and $\mathrm{goingRight}$ refer to the same function.

## Input encoding and compass normalization

An `Assignment m` ([Stack.lean](MapFolding/Stack.lean)) with $m = n + 1$ columns stores `seam[0..n]` (horizontal crease between squares $(0, j)$ and $(1, j)$) and `vert[0..1][0..n-1]` (vertical crease between $(r, j)$ and $(r, j + 1)$), with `true` for mountain and `false` for valley.

In the layer-order model ([Stack.lean](MapFolding/Stack.lean)), a valid stack is a bijection $\rho \colon \{0, 1\} \times \{0, \dots, n\} \to \{0, \dots, 2m - 1\}$. For each crease $e$ joining adjacent squares $c_1, c_2$ ($c_1$ above $c_2$ on a seam, left of $c_2$ on a vertical cut), $\rho(c_1) < \rho(c_2)$ holds if and only if $e$'s label equals $((c_{1,0} + c_{1,1}) \bmod 2 = 0)$. No two creases on the same folded side (bottom for seams, right for even $j$, left for odd $j$) have strictly alternating rank intervals, where $(a, b)$ and $(c, d)$ alternate when $\min(a, b) < \min(c, d) < \max(a, b) < \max(c, d)$ or symmetrically.

At interior vertex $j \in \{0, \dots, n - 1\}$, read $n_j = \mathrm{vert}[0][j]$, $s_j = \mathrm{vert}[1][j]$, $e_j = \mathrm{seam}[j + 1]$, and $w_j = \mathrm{seam}[j]$ ([Morgan, §1.1.1](https://erikdemaine.org/theses/tmorgan.pdf#page=8), [Junction.lean](MapFolding/Junction.lean)). Maekawa's condition requires $(n_j \oplus s_j) \oplus (e_j \oplus w_j) = 1$, leaving one minority crease that defines $w_0[j]$.

| $n_j = w_j$ | $s_j = w_j$ | Minority crease | Letter $w_0[j]$ |
| --- | --- | --- | --- |
| `true` | `true` | East ($e_j$) | $\mathsf{E}$ |
| `true` | `false` | South ($s_j$) | $\mathsf{S}$ |
| `false` | `true` | North ($n_j$) | $\mathsf{N}$ |
| `false` | `false` | West ($w_j$) | $\mathsf{W}$ |

Given the first seam bit, the minority letter fixes the other three incident bits at each step. Complementing all crease bits leaves the word unchanged and reverses the stack order. Thus the word alone determines foldability ([Junction.lean](MapFolding/Junction.lean), `flatFoldable_iff_word`). For $m = 1$ ($n = 0$), `DecodeJunctions` returns `SOME([])`.

```text
function DecodeJunctions(mv, m):
    n <- m - 1
    w0 <- empty array of length n
    for j = 0 to n - 1:
        nBit <- mv.vert[0][j]
        sBit <- mv.vert[1][j]
        eBit <- mv.seam[j + 1]
        wBit <- mv.seam[j]
        if not ((nBit xor sBit) xor (eBit xor wBit)):
            return NONE
        if nBit == wBit:
            w0[j] <- "E" if sBit == wBit else "S"
        else:
            w0[j] <- "N" if sBit == wBit else "W"
    return SOME(w0)
```

## Linear preprocessing and fast shortcuts

Let `IsRay(j)` (`Junction.switchWalls` in [TunnelWalls.lean](MapFolding/TunnelWalls.lean)) be `true` for `"N"`, `"S"` and `false` for `"E"`, `"W"`. Three linear passes simplify $w_0$ ([FastSearch.lean](MapFolding/FastSearch.lean)).

1. **Equal-turn cancellation (`Cancel`)**. Scan $w_0$ right to left with a stack, popping equal adjacent turns and pushing everything else. The output `cancel(w0)` has length at most $n$, satisfies `NoEqualTurnPair`, and preserves flat foldability ([FastCancel.lean](MapFolding/FastCancel.lean)).
2. **Terminal-turn trimming (`Trim`)**. Strip leading and trailing turns from `cancel(w0)`. The core $w = \mathrm{core}(w_0)$ has length $k \le n$, preserves `NoEqualTurnPair` and flat foldability, and is empty or starts and ends with a ray ([FastTrim.lean](MapFolding/FastTrim.lean)).
3. **Four-bit suffix scan**. Scan $w$ right to left updating `startsWest`, `hasWest`, `adjacent` (detects consecutive $\mathsf{E}\mathsf{W}$), and `valley` (detects $\mathsf{E}$ before $\mathsf{W}$, [FastScan.lean](MapFolding/FastScan.lean)). Return `false` if `adjacent` holds (obstruction on a ray-ended reduced core), return `true` if `valley` is `false` (peak construction), and otherwise call `InferWord(w)` ([FastCorrectness.lean](MapFolding/FastCorrectness.lean)).

When $k \le 4$ (including every map with $m \le 5$ columns), a nonempty core with ray ends has at most two interior letters, so any $\mathsf{E}$ before $\mathsf{W}$ is consecutive and one shortcut decides the map ([FastScan.lean](MapFolding/FastScan.lean), `scan_short`).

```text
function Cancel(w0):
    st <- empty stack
    for idx = length(w0) - 1 down to 0:
        j <- w0[idx]
        if not isEmpty(st) and not IsRay(j) and top(st) == j:
            pop(st)
        else:
            push(st, j)
    return list of st from top to bottom

function Trim(u):
    lo <- 0
    while lo < length(u) and not IsRay(u[lo]): lo <- lo + 1
    hi <- length(u)
    while hi > lo and not IsRay(u[hi - 1]): hi <- hi - 1
    return u[lo .. hi - 1]

function SolveAssignmentFast(mv, m):
    dec <- DecodeJunctions(mv, m)
    if dec == NONE: return false
    w <- Trim(Cancel(value(dec)))
    startsWest <- false; hasWest <- false
    adjacent <- false; valley <- false
    for idx = length(w) - 1 down to 0:
        j <- w[idx]
        adjacent <- (j == "E" and startsWest) or adjacent
        valley <- (j == "E" and hasWest) or valley
        hasWest <- (j == "W") or hasWest
        startsWest <- (j == "W")
    if adjacent: return false
    if not valley: return true
    return InferWord(w)
```

## Geometry of runs, stations, and the opened boundary

Fix a compass word $w = w[0]\cdots w[k - 1]$ of length $k$. In a ray diagram ([Morgan, Section 2.2](https://erikdemaine.org/theses/tmorgan.pdf#page=16)), the seam alternates rightward and leftward horizontal runs separated by $180^\circ$ turns ($\mathsf{E}$ downward, $\mathsf{W}$ upward), with $\mathsf{N}$ and $\mathsf{S}$ rays placed along runs.

### Gaps, word points, and stations

Index gaps by $g \in \{0, \dots, k\}$ and word points by $q \in \{0, \dots, k + 1\}$, where $0$ and $k + 1$ are endpoints and $j + 1$ marks letter $w[j]$. Gap $g$ joins points $g$ and $g+1$. Define its run index and direction ([GluingOracle.lean](MapFolding/GluingOracle.lean), [GluingCandidate.lean](MapFolding/GluingCandidate.lean)).

$$\mathrm{runNumber}(w, g) = |\{i < g : w[i] \in \{\mathsf{E}, \mathsf{W}\}\}|, \qquad \mathrm{goingRight}(w, g) = \bigl(\mathrm{runNumber}(w, g) \bmod 2 = 0\bigr).$$

A word point $q$ is a *station* (`IsStation`) when $q = 0$, $q = k + 1$, or $w[q - 1] \in \{\mathsf{E}, \mathsf{W}\}$. Every word has at least the two endpoint stations $0$ and $k + 1$.

### Doubled centerline and opening

The doubled centerline perimeter has period $P = 4(k + 1)$. Position $x \in \{0, \dots, 2(k + 1)\}$ maps onto the forward or return face by $\mathrm{onFace}(k, x, \mathrm{true}) = x$ and $\mathrm{onFace}(k, x, \mathrm{false}) = P - x$. Even coordinates $2q$ mark word points and odd coordinates $2g + 1$ mark gaps. With $d_q = \mathrm{goingRight}(w, q - 1)$ for $1 \le q \le k$, each station has an incident-gap triple `(side, gUp, gDown)` and an even boundary coordinate ([GluingCandidate.lean](MapFolding/GluingCandidate.lean), [GluingOracle.lean](MapFolding/GluingOracle.lean)).

| Word point $q$ | `IncidentGaps(w, q)` | `StationOnBoundary(w, q)` |
| --- | --- | --- |
| $q = 0$ | `SOME(true, 0, 0)` | `SOME(0)` |
| $q = k + 1$ | `SOME(not goingRight(w, k), k, k)` | `SOME(2 * (k + 1))` |
| $1 \le q \le k$, $w[q - 1] = \mathsf{E}$ | `SOME(not d_q, q - 1, q)` | `SOME(onFace(k, 2 * q, d_q))` |
| $1 \le q \le k$, $w[q - 1] = \mathsf{W}$ | `SOME(not d_q, q, q - 1)` | `SOME(onFace(k, 2 * q, not d_q))` |
| $1 \le q \le k$, $w[q - 1] \in \{\mathsf{N}, \mathsf{S}\}$ | `NONE` | `NONE` |

Define `StationFacesRight(w, q)` to be `side` when `IncidentGaps(w, q) = SOME(side, _, _)`, and `false` otherwise.

We cut the outside face at the leftmost station $e$ and start the drawing there. Both its incident gaps extend rightwards. At an endpoint they are the same gap. See [Morgan, §4.2.1](https://erikdemaine.org/theses/tmorgan.pdf#page=36). The solver tries each $e \in \{0, \dots, k + 1\}$. An invalid ray opening (`StationOnBoundary(w, e) = NONE`) leaves no candidate for this trial. Continue to the next opening.

For a valid opening with `StationOnBoundary(w, e) = SOME(o)`, rotate every $x \in \{0, \dots, P - 1\}$ into $\{1, \dots, P\}$ by $\mathrm{rotated}(P, o, x) = (P - o + x + 1)$ if $x < o$ and $(x - o + 1)$ if $x \ge o$. Set `OpenStation(w, e, q) = SOME(rotated(P, o, x))` when `StationOnBoundary(w, q) = SOME(x)` (and `NONE` otherwise), placing $e$ at $1$ and all other stations in $\{2, \dots, P\}$.

Store each pair $(s, x)$ with `OpenStation(w, e, s) = SOME(x)` in `stationEntries(w, e)` and let $L = \max \{x : (s, x) \in \mathrm{stationEntries}(w, e)\}$ (or $0$ if empty). `StationCounts` ([BoundaryCut.lean](MapFolding/BoundaryCut.lean)) stores `total = length(stationEntries(w, e))` and `prefixCounts[0..L]`, where `prefixCounts[x]` counts entries with coordinate strictly below $x$. Query `before(x)` returns `prefixCounts[x]` for $x \le L$ and `total` for $x > L$.

## Finite state space and prepared candidates

A vertical gluing line through station $s$ meets an upper contact and a lower contact ([Morgan, Section 4.2.1](https://erikdemaine.org/theses/tmorgan.pdf#page=36)), each landing on either a finite gap or the unbounded exterior.

### Raw exterior candidates

An `ExteriorCandidate k` ([GluingCandidate.lean](MapFolding/GluingCandidate.lean)) is a 4-tuple $(s, c_{\mathrm{top}}, c_{\mathrm{bot}}, d_{\mathrm{code}})$ with exact finite domains.

| Field | Range | Count | Decoded value |
| --- | --- | --- | --- |
| `station` $s$ | $\{0, \dots, k + 1\}$ | $k + 2$ | Word point index |
| `top` $c_{\mathrm{top}}$ | $\{0, \dots, 2k + 2\}$ | $2k + 3$ | Gap $c_{\mathrm{top}}$ if $< k + 1$, else rank $c_{\mathrm{top}} - (k + 1)$ |
| `bottom` $c_{\mathrm{bot}}$ | $\{0, \dots, 2k + 2\}$ | $2k + 3$ | Gap $c_{\mathrm{bot}}$ if $< k + 1$, else rank $c_{\mathrm{bot}} - (k + 1)$ |
| `offset` $d_{\mathrm{code}}$ | $\{0, \dots, 2k\}$ | $2k + 1$ | Signed upper-gap balance $\delta = d_{\mathrm{code}} - k \in [-k, k]$ |

There are $(k + 2)(2k + 3)^2(2k + 1) \le 36(k + 1)^4$ raw tuples. Set `TopGap(g) = SOME(cTop)` if $c_{\mathrm{top}} < k + 1$ and `NONE` otherwise, and similarly `BottomGap(g)`. Set `rank?(g)` to `SOME(cTop - (k + 1))` if $c_{\mathrm{top}} \ge k + 1$, else `SOME(cBot - (k + 1))` if $c_{\mathrm{bot}} \ge k + 1$, else `NONE`.

The rank tags $r \in \{0, \dots, k + 1\}$ are combinatorial boundary labels that separate unbounded rays along the opened exterior. They enforce local ordering along exterior strips. Reconstructing the drawing may change the order of unrelated tags. The [WNWW example](MapFolding/ThesisExamples.lean) shows why a global sort of the tags could fail.

### Opened boundary coordinates and prepared vertices

Extend $[1, P]$ by a bottom exterior segment $[P + 1, P + k + 2]$ (left to right), a top exterior segment $[P + k + 3, M]$ (right to left) with $M = P + 2(k + 2) = 6k + 8$, and sentinel $0$ for the omitted lower ray at $e$. Function `ContactCoord` maps finite upper gap $c$ to its lower centerline face, finite lower gap $c$ to its upper face, unbounded upper rank $r$ to $M - r$, and unbounded lower rank $r$ to $P + 1 + r$ ([GluingCandidate.lean](MapFolding/GluingCandidate.lean)).

At $s = e$, both contacts must be unbounded with rank $0$, yielding `(1, M, 0)`. At $s \ne e$, any unbounded contact requires rank $r \ge 1$, and two unbounded contacts must share one rank. Sort `(st, up, lo)` strictly into `BoundaryCut(first, middle, last)` (`first < middle < last`), rejecting duplicates. Arcs $0, 1, 2$ span `(first, middle)`, `(middle, last)`, and `(last, first)`, and map to ports ([GluingSearch.lean](MapFolding/GluingSearch.lean)).

| Endpoints $(a, b)$ of arc $i$ | `Port(v, i)` |
| --- | --- |
| `st` $\in \{a, b\}$ and `up` $\in \{a, b\}$ | `"upper"` |
| `st` $\in \{a, b\}$ and `up` $\notin \{a, b\}$ | `"lower"` |
| `st` $\notin \{a, b\}$ | `"opposite"` |

Expand each valid cut into $16$ prepared vertices (`Prepared.all`) over `covered` $\in \{\mathrm{false}, \mathrm{true}\}$ (the upper gap has been covered from its left end to this cut) and `mask` $\in \{0, \dots, 7\}$, with `Active(v, i) = ((mask >> i) & 1 == 1)`. A set bit demands a neighboring tree vertex. An unset bit demands a local closure, called a cap. This yields $N \le 16 \cdot 36(k + 1)^4 = 576(k + 1)^4$ prepared vertices.

In the pseudocode, `v.contacts` stores the unsorted triple `(st, up, lo)` and `v.cut` stores its sorted version. The field `v.state.gluing` retains the station, the two optional finite gaps and the offset. The state pairs these with `covered`. The exterior candidate retains the original contact codes for `rank?(v)`.

```text
function ContactCoord(w, origin, P, M, c, isTop):
    k <- length(w)
    if c < k + 1:
        fwd <- (not GoingRight(w, c)) if isTop else GoingRight(w, c)
        pos <- (2 * c + 1) if fwd else (P - (2 * c + 1))
        return Rotated(P, origin, pos)
    r <- c - (k + 1)
    return (M - r) if isTop else (P + 1 + r)

function PrepareCandidates(w, e):
    originOpt <- StationOnBoundary(w, e)
    if originOpt == NONE: return empty array
    origin <- value(originOpt)
    k <- length(w); P <- 4 * (k + 1); M <- P + 2 * (k + 2)
    V <- empty list
    for s = 0 to k + 1:
        stOpt <- OpenStation(w, e, s)
        if stOpt == NONE: continue
        st <- value(stOpt)
        for cTop = 0 to 2 * k + 2:
            for cBot = 0 to 2 * k + 2:
                if s == e:
                    if cTop != k + 1 or cBot != k + 1: continue
                    up <- M; lo <- 0
                else:
                    if cTop == k + 1 or cBot == k + 1: continue
                    if cTop > k + 1 and cBot > k + 1 and cTop != cBot:
                        continue
                    up <- ContactCoord(w, origin, P, M, cTop, true)
                    lo <- ContactCoord(w, origin, P, M, cBot, false)
                cutOpt <- SortStrict(st, up, lo)
                if cutOpt == NONE: continue
                cut <- value(cutOpt)
                for dCode = 0 to 2 * k:
                    for cov in [false, true]:
                        for mask = 0 to 7:
                            append Prepared(s, cTop, cBot, dCode,
                                cov, (st, up, lo), cut, mask) to V
    return ToArray(V)
```

## Ray matching, gap exposure, and local strip checks

### Greedy annotated-subsequence ray matcher

Set $\mathrm{Turn}(\text{"N"}) = +1$, $\mathrm{Turn}(\text{"S"}) = -1$, and $\mathrm{Balance}(xs) = \sum_{r \in xs} \mathrm{Turn}(r)$ ([RayMatching.lean](MapFolding/RayMatching.lean)). Given boundary imbalances $L, R \in \mathbb{Z}$ and ray words `top`, `bottom`, $\mathrm{Arrangable}(L, R, \mathrm{top}, \mathrm{bottom})$ means `top` matches an equal subsequence of `bottom` with leading unmatched balance $L$, internal unmatched balances $0$, and trailing unmatched balance $R$ (or $\mathrm{Balance}(\mathrm{bottom}) = L + R$ when `top` is empty).

Annotate a ray list from starting balance $b_0$ by pairing each ray with the prefix balance before it. `RayMatch(L, R, top, bottom)` ([RayMatching.lean](MapFolding/RayMatching.lean), `check_iff`, [Morgan, Appendix A](https://erikdemaine.org/theses/tmorgan.pdf#page=55)) checks $\mathrm{Balance}(\mathrm{bottom}) = L + \mathrm{Balance}(\mathrm{top}) + R$ and scans whether `annotate(L, top)` is a subsequence of `annotate(0, bottom)`. On a match `aTop[i] == aBot[j]`, both indices `i` and `j` advance by $1$. On a mismatch, only `j` advances by $1$.

To see why the test works, subtract the two matched prefix balances at successive pairs. The matched letters contribute equally, leaving zero net turn in the intervening unmatched bottom block. The first equality imposes $L$ and the total-balance test imposes $R$. Conversely, those gap balances give equality at every matched position. An earlier occurrence of the same annotated letter leaves every later choice available, which proves the greedy scan.

```text
function RayMatch(L, R, top, bottom):
    aTop <- empty list; acc <- L
    for r in top:
        append (acc, r) to aTop; acc <- acc + Turn(r)
    balTop <- acc - L
    aBot <- empty list; acc <- 0
    for r in bottom:
        append (acc, r) to aBot; acc <- acc + Turn(r)
    balBot <- acc
    if balBot != L + balTop + R: return false
    i <- 0; j <- 0
    while i < length(aTop) and j < length(aBot):
        if aTop[i] == aBot[j]:
            i <- i + 1; j <- j + 1
        else:
            j <- j + 1
    return (i == length(aTop))
```

### Gap exposure and strip transitions

Only completely covered gaps must have visible balance $0$ ([Morgan, Section 2.2.1](https://erikdemaine.org/theses/tmorgan.pdf#page=18)). Across artificial cuts on an upper wall, track `GapState(cov, net)` ([GapTransition.lean](MapFolding/GapTransition.lean)) with initial state $(\mathrm{true}, 0)$, validity $\mathrm{valid}(c, x) = (\neg c \lor x = 0)$, and associative composition $(c_1, x_1) \star (c_2, x_2) = (c_1 \land c_2, x_1 + x_2)$.

Given `IncidentGaps(w, g.station) = SOME(side, gUp, gDown)` and $\delta = g.\mathrm{offset} - k$, each port yields a `Mouth(rightward, upper, lower, offset)` and an optional `GapState` ([GluingOracle.lean](MapFolding/GluingOracle.lean)).

| Port $p$ | `Mouth(w, g, p)` | `EndpointState(v, p)` |
| --- | --- | --- |
| `"upper"` | `(side, TopGap(g), SOME(gUp), delta)` | `SOME(v.covered, delta)` |
| `"lower"` | `(side, SOME(gDown), BottomGap(g), 0)` | `NONE` |
| `"opposite"` | `(not side, TopGap(g), BottomGap(g), delta)` | `SOME(v.covered, delta)` |

With a covered prefix $(\mathrm{true},d)$, a leading unmatched block of balance $L$ closes the gap only if $L=-d$. Once part of that gap has been exposed, the test $\mathrm{valid}((\mathrm{false},d)\star(\mathrm{true},L))$ succeeds for any $L$.

In `CheckFacing`, a missing incoming state means a fresh gap $(\mathrm{true},0)$. A missing outgoing state means there is no cut within the final upper gap ([GapTransition.lean](MapFolding/GapTransition.lean)).

| Upper wall | Lower wall | Outgoing state | Acceptance condition |
| --- | --- | --- | --- |
| Absent | Any | Any | Accept |
| Present | Absent | None | Accept |
| Present | Absent | $a$ | $a$ equals the exposed state |
| Present | Present | None | Close the final gap |
| Present | Present | $a$ | Finite transition to $a$ |

If the incoming state is $(c,x)$ and the lower wall is absent, the exposed state is $(\mathrm{false},x)$ when the upper slice has no markers and $(\mathrm{false},0)$ otherwise. For two finite walls, `CheckFacing` below describes the final gap check and the transition explicitly.

![An exposed prefix persists across a cut. The upper S matches the lower S. The extra N contributes to the visible sum but the whole upper gap is exempt from the balance test.](figures/exposure.svg)

For example, the first gap in the figure enters the finite strip at $x=2$ with state $(\mathrm{false},0)$. The upper and lower lists, in left-to-right order, are `S` and `NS`. For outgoing state $(\mathrm{true},0)$ the leading balance is $1$. The N is allowed because the incoming gap was exposed. Replacing its state by $(\mathrm{true},0)$ would wrongly reject this strip. See [`exposedGap_boundary_check`](MapFolding/ThesisExamples.lean).

### Wall slices and inactive-port caps

For gaps $a, b \in \{0, \dots, k\}$, `RunSlice(w, a, b)` sets $\mathrm{lo} = \min(a, b)$, $\mathrm{hi} = \max(a, b)$, and $\mathrm{lr} = \mathrm{GoingRight}(w, \mathrm{lo})$. It checks $a \le b$ if $\mathrm{lr}$ (else $b \le a$) and that $w[\mathrm{lo}..\mathrm{hi} - 1]$ contains only rays, returning that slice if $\mathrm{lr}$ or its reversal otherwise. `BoundarySlice(w, a, b)` returns `SOME(NONE)` if both are `NONE`, `SOME(SOME(rays))` if both are `SOME` and `RunSlice` succeeds, and `NONE` otherwise. `ReadStrip(w, L, R)` requires `L.rightward` and `not R.rightward`, then applies `BoundarySlice` separately to the upper and lower gap pairs. If either call fails, return `NONE`. Otherwise return `SOME((topOpt, botOpt))`, keeping each inner option. `CheckPortsWithCoverage` puts the rightward mouth on the left and the leftward mouth on the right, rejects equal directions, and calls `CheckFacing` with their respective endpoint states.

Each inactive port (`Active(v, i) = false`) must pass `CheckCap` ([GluingOracle.lean](MapFolding/GluingOracle.lean)), which accepts three closures.

1. **Finite turn cap (`CheckFiniteCap`)**. Scan both finite wall runs in direction `m.rightward` via `RunEnd(w, gap, dir)` (advancing forward over $t$ consecutive rays to station $\mathrm{gap} + t + 1$ and gap $\mathrm{gap} + t$ when `dir == GoingRight(w, gap)`, or scanning backward over $t$ rays to station and gap $\mathrm{gap} - t$ otherwise). Require both scans to reach a common interior turn $q \in \{1, \dots, k\}$ matching the upper and lower gap order, and verify the strip to that turn with `NONE` at the turn.
2. **Empty exterior cap.** Require both contacts to be unbounded. The port must be `"opposite"`, or it must be `"lower"` at the opening station.
3. **Opening-slit cap**. `IncidentGaps(w, e) = SOME(true, _, gLow)`, `m.lower = NONE`, and the strip from `(true, SOME(gLow), NONE, 0)` to `m` passes `CheckFacing`.

```text
function CheckFiniteTransition(before, after, top, bottom):
    if isEmpty(top):
        return after == (before.cov, before.net + Balance(bottom))
    L <- Balance(bottom) - Balance(top) - after.net
    leadOK <- (not before.cov) or (before.net + L == 0)
    return after.cov and leadOK and RayMatch(L, after.net, top, bottom)

function CheckFacing(w, L, R, beforeOpt, afterOpt):
    strip <- ReadStrip(w, L, R)
    if strip == NONE: return false
    (topOpt, botOpt) <- value(strip)
    if topOpt == NONE: return true
    before <- (true, 0) if beforeOpt == NONE else value(beforeOpt)
    top <- value(topOpt)
    if botOpt == NONE:
        fin <- (false, before.net) if isEmpty(top) else (false, 0)
        if afterOpt == NONE: return (not fin.cov) or (fin.net == 0)
        return fin == value(afterOpt)
    bot <- value(botOpt)
    if afterOpt == NONE:
        if isEmpty(top):
            return (not before.cov) or (before.net + Balance(bot) == 0)
        return CheckFiniteTransition(before, (true, 0), top, bot)
    return CheckFiniteTransition(before, value(afterOpt), top, bot)

function CheckFiniteCap(w, state, p):
    mOpt <- Mouth(w, state.gluing, p)
    if mOpt == NONE: return false
    m <- value(mOpt)
    if m.upper == NONE or m.lower == NONE: return false
    (qU, gU) <- RunEnd(w, value(m.upper), m.rightward)
    (qL, gL) <- RunEnd(w, value(m.lower), m.rightward)
    if qU != qL or qU == 0 or qU > length(w): return false
    turn <- w[qU - 1]
    okE <- (turn == "E" and gU + 1 == qU and gL == qU)
    okW <- (turn == "W" and gL + 1 == qU and gU == qU)
    if not (okE or okW): return false
    endM <- (not m.rightward, SOME(gU), SOME(gL), 0)
    st <- EndpointState(state, p)
    if m.rightward: return CheckFacing(w, m, endM, st, NONE)
    return CheckFacing(w, endM, m, NONE, st)

function CheckCap(w, e, state, p):
    if CheckFiniteCap(w, state, p): return true
    g <- state.gluing
    if TopGap(g) == NONE and BottomGap(g) == NONE:
        if p == "opposite" or (p == "lower" and g.station == e):
            return true
    inc <- IncidentGaps(w, e)
    mOpt <- Mouth(w, g, p)
    if inc != NONE and mOpt != NONE:
        (side, _, gLow) <- value(inc)
        m <- value(mOpt)
        if side and m.lower == NONE:
            slit <- (true, SOME(gLow), NONE, 0)
            return CheckFacing(w, slit, m, NONE, EndpointState(state, p))
    return false
```

## Separation oracle, gluing compatibility, and station accounting

### Circular-arc separation

For `BoundaryCut` $c = (\mathrm{first}, \mathrm{middle}, \mathrm{last})$ and arc $p \in \{0, 1, 2\}$, define the closed arc, open arc, and $O(1)$ open-arc station count `InteriorCount(counts, c, p)` ([BoundaryCut.lean](MapFolding/BoundaryCut.lean)).

| Arc $p$ | `Arc(c, p, x)` | `Interior(c, p, x)` | `InteriorCount` |
| --- | --- | --- | --- |
| $0$ | `first <= x <= middle` | `first < x < middle` | `before(middle) - before(first + 1)` |
| $1$ | `middle <= x <= last` | `middle < x < last` | `before(last) - before(middle + 1)` |
| $2$ | `last <= x` or `x <= first` | `last < x` or `x < first` | `total - before(last + 1) + before(first)` |

Cut $c_u$ lies in port $p$ of $c_v$ (`InPort(c_v, p, c_u)`) when all three endpoints of $c_u$ satisfy `Arc(c_v, p, ·)`. The separation oracle `stationSeparation` ([BoundaryCut.lean](MapFolding/BoundaryCut.lean), [GluingSearch.lean](MapFolding/GluingSearch.lean)) sets `PortOf(v, u) = SOME(p)` if `InPort(v.cut, p, u.cut)` and `Interior(v.cut, p, u.contacts.st)` hold, and `NONE` otherwise.

Requiring `u.contacts.st` in the open arc forces `PortOf(v, v) = NONE` and keeps all stations distinct in any successful derivation (`separation_distinguishes`). Across mutual edges `PortOf(v, u) = SOME(p)` and `PortOf(u, v) = SOME(q)`, every $z$ with `PortOf(u, z) = SOME(r)` ($r \ne q$) satisfies `PortOf(v, z) = SOME(p)` ([Morgan, Section 4.1.2](https://erikdemaine.org/theses/tmorgan.pdf#page=33), [Section 4.2.3](https://erikdemaine.org/theses/tmorgan.pdf#page=41)).

### Compatibility, rank guard, and station accounting

Local compatibility of prepared vertices $v, u \in V$ uses six predicates ([GluingSearch.lean](MapFolding/GluingSearch.lean)).

1. `VertexOK(v)` holds when each $p \in \{0, 1, 2\}$ satisfies `Active(v, p)` or `CheckCap(w, e, v.state, Port(v, p))`.
2. `RankComparison(rV, rU, mOpt)` returns `i < j` if `m.rightward` and `j < i` if `not m.rightward` whenever `rV = SOME(i)`, `rU = SOME(j)`, and `mOpt = SOME(m)`, and returns `true` otherwise.
3. `Edge(v, u)` requires mutual ports $p,q$. Compare the two exterior ranks using the mouth at $p$ of $v$. Apply `CheckPortsWithCoverage` to the states of $v,u$ and the port names `Port(v,p)`, `Port(u,q)`. Both tests must pass.
4. `EdgeAccounts(v, u)` requires mutual ports $(p, q)$ and verifies
   $$\mathrm{InteriorCount}(\mathrm{counts}, v.\mathrm{cut}, p) = 1 + \sum_{\substack{r \in \{0, 1, 2\} \\ r \ne q,\ \mathrm{Active}(u, r)}} \mathrm{InteriorCount}(\mathrm{counts}, u.\mathrm{cut}, r).$$
   By arc nesting, $u$ and the stations inside $u$'s other active ports form disjoint subsets of the stations inside $(v, p)$, so count equality is equivalent to exact station coverage (`edgeAccounts_coverage_iff`).
5. `Join(v, u)` is `VertexOK(v) and VertexOK(u) and Edge(v, u) and EdgeAccounts(v, u)`, used for both leaf edges and internal edges.
6. `RootOK(v)` checks `v.station == e`, `StationFacesRight(w, e)`, `VertexOK(v)`, and that each $(s, x) \in \mathrm{stationEntries}(w, e)$ satisfies $s = v.\mathrm{station}$ or `Interior(v.cut, p, x)` for some active port $p$ of $v$.

## Deciding foldability by Horn inference

### Two rules for one opening

Fix $e$. For each of the $N$ candidates $v$ and each port $p$, the proposition $B(v,p)$ says that we can complete the region beyond that port. One more proposition, $\mathsf{Accept}$, says that we can complete the drawing at this opening.

**Attach a strip.** For each ordered pair $v,u$ passing `Join(v, u)`, let $p,q$ be the mutual ports at $v,u$. If $q$ is active at $u$, include the Horn rule

$$
\bigwedge_{\substack{r\ne q\\\mathrm{Active}(u,r)}} B(u,r)
\quad\Longrightarrow\quad B(v,p).
$$

The strip uses port $q$. Only the other active ports of $u$ need further strips. There are at most two. If there are none, the rule has no premises and establishes a fact. Different neighbors can give different rules for the same conclusion.

**Close the opening.** For each candidate $v$ passing `RootOK(v)`, include the rule

$$
\bigwedge_{p:\,\mathrm{Active}(v,p)} B(v,p)
\quad\Longrightarrow\quad \mathsf{Accept}.
$$

Start with no marks. Whenever every premise of a rule is marked, mark its conclusion. Stop when no new mark is possible. Every model of the rules must include all the marked propositions, by induction on the order of marking. Conversely, setting just the marked propositions to true satisfies every rule. Thus the marks form the least model. Adding $\neg\mathsf{Accept}$ makes the formula unsatisfiable exactly when this opening succeeds.

Try each opening with fresh marks. The word succeeds if any opening succeeds. The [comparison with Morgan](Morgan.md) explains how these rules repair the original recurrence.

### Word-level and per-opening caches

Separation takes a constant number of comparisons. Two tables make the strip and cap checks constant-time lookups during inference ([FacingCache.lean](MapFolding/FacingCache.lean), [SearchCost.lean](MapFolding/SearchCost.lean)).

1. **Shared strip cache `FacingCache k` (once per reduced word $w$)**. Encode optional gaps in $\{0, \dots, k + 1\}$ (`GapCode`), mouth pairs in radix $B_M = (k + 2)^2$, and optional states in radix $B_S = 4k + 3$ (`StateCode`). Mixed-radix `FacingIndex` indexes a Boolean vector of size $B_M^2 B_S^2 = (k + 2)^4 (4k + 3)^2 \le 256(k + 1)^6$, filled once in $O(k^7)$ time.
2. **Per-opening candidate cache `CandidateCheck k` (once per opening $e$)**. For each $v < N$, cache `mouths[0..2]`, `validCaps = VertexOK(v)`, `state = v.state`, and `rank = rank?(v)` in $O(k N) = O(k^5)$ time.

With both tables, a separation query costs at most 64 units and an edge query at most 400. The final `RootOK` test scans `stationEntries(w, e)` in $O(k)$ time per vertex ($\le 615(k + 1)$ units, $O(k^5)$ total per opening).

### Inferring the marks in one pass

Let $C(v,p)$ count the stations in the open arc of port $p$. The station check gives $C(v,p)=1+\sum_r C(u,r)$, summing over the premises of an attachment rule. Every premise therefore has strictly smaller count than the conclusion. An entry with count zero stays false.

Bucket the pairs $(v,p)$ by this count. Visit the buckets in increasing order. For each pair try each neighbor $u$ and, if the join passes, inspect its premises. These have already been decided. Store the result at index $3v+p$. Test the root rules last. This computes the marks without storing the rules themselves.

### Cost of inference

There are $3N+1$ propositions, at most $N^2$ attachment rules and at most $N$ root rules per opening. Explicit Horn inference takes linear time in that description. Keep a counter of unmet premises per rule and list rules under each premise. Enqueue conclusions of rules with no premises. On the first visit to a proposition, decrement the counters on its list and enqueue each conclusion whose counter reaches zero. Each premise occurrence causes at most one decrement.

The bucket implementation instead scans at most $3N^2$ pairs of a port and a neighbor. It spends $O(kN)$ time on the root tests and uses $O(k+N)$ additional words beyond the strip cache. With $N=O(k^4)$, the $O(k)$ openings cost $O(k^9)$ in all, including the shared $O(k^7)$ preprocessing.

### Building the lookup tables

```text
function BuildStationCounts(w, e):
    entries <- empty list
    limit <- 0
    for s = 0 to length(w) + 1:
        xOpt <- OpenStation(w, e, s)
        if xOpt != NONE:
            x <- value(xOpt)
            append (s, x) to entries
            limit <- max(limit, x)
    pref <- array of size limit + 1
    for j = 0 to limit:
        pref[j] <- count of (s, x) in entries with x < j
    return (entries, StationCounts(pref, length(entries)))

function CandidateCheck(w, e, v):
    mouths <- array of size 3
    validCaps <- true
    for p = 0 to 2:
        name <- Port(v, p)
        mouths[p] <- Mouth(w, v.state.gluing, name)
        if not Active(v, p) and not CheckCap(w, e, v.state, name):
            validCaps <- false
    return record(mouths, validCaps, state=v.state, rank=rank?(v))

function GapCode(gOpt):
    return 0 if gOpt == NONE else (value(gOpt) + 1)

function StateCode(k, sOpt):
    if sOpt == NONE: return 0
    (cov, net) <- value(sOpt)
    return 1 + 2 * (net + k) + (1 if cov else 0)

function FacingIndex(k, uL, lL, uR, lR, sL, sR):
    bM <- (k + 2) * (k + 2); bS <- 4 * k + 3
    mL <- GapCode(uL) * (k + 2) + GapCode(lL)
    mR <- GapCode(uR) * (k + 2) + GapCode(lR)
    mIdx <- mL * bM + mR
    sIdx <- StateCode(k, sL) * bS + StateCode(k, sR)
    return mIdx * (bS * bS) + sIdx

function BuildFacingCache(w):
    k <- length(w)
    bM <- (k + 2) * (k + 2); bS <- 4 * k + 3
    cache <- Boolean array of size bM * bM * bS * bS
    for each (uL, lL, uR, lR) in ({NONE} union SOME({0..k}))^4:
        for each (sL, sR) in ({NONE} union SOME({false,true} x {-k..k}))^2:
            idx <- FacingIndex(k, uL, lL, uR, lR, sL, sR)
            cache[idx] <- CheckFacing(w, (true, uL, lL, 0),
                                         (false, uR, lR, 0), sL, sR)
    return cache

```

### Checking a root or a joining edge

```text
function PortOf(v, u):
    for p = 0 to 2:
        if InPort(v.cut, p, u.cut) and Interior(v.cut, p, u.contacts.st):
            return SOME(p)
    return NONE

function RootOK(w, e, entries, check, v):
    if v.station != e or not StationFacesRight(w, e): return false
    if not check.validCaps: return false
    for (s, x) in entries:
        if s == e: continue
        found <- false
        for p = 0 to 2:
            if Active(v, p) and Interior(v.cut, p, x): found <- true
        if not found: return false
    return true

function CachedJoin(k, V, counts, checks, cache, v, u):
    if not checks[v].validCaps or not checks[u].validCaps:
        return false
    pOpt <- PortOf(V[v], V[u]); qOpt <- PortOf(V[u], V[v])
    if pOpt == NONE or qOpt == NONE: return false
    p <- value(pOpt); q <- value(qOpt)
    mVOpt <- checks[v].mouths[p]; mUOpt <- checks[u].mouths[q]
    if not RankComparison(checks[v].rank, checks[u].rank, mVOpt):
        return false
    if mVOpt == NONE or mUOpt == NONE: return false
    mV <- value(mVOpt); mU <- value(mUOpt)
    stV <- EndpointState(checks[v].state, Port(V[v], p))
    stU <- EndpointState(checks[u].state, Port(V[u], q))
    if mV.rightward:
        if mU.rightward: return false
        idx <- FacingIndex(k, mV.upper, mV.lower,
                              mU.upper, mU.lower, stV, stU)
    else:
        if not mU.rightward: return false
        idx <- FacingIndex(k, mU.upper, mU.lower,
                              mV.upper, mV.lower, stU, stV)
    if not cache[idx]: return false
    acc <- 1
    for r = 0 to 2:
        if r != q and Active(V[u], r):
            acc <- acc + InteriorCount(counts, V[u].cut, r)
    return InteriorCount(counts, V[v].cut, p) == acc

```

### Filling the table and trying each opening

```text
function InferAt(w, e, cache):
    if StationOnBoundary(w, e) == NONE: return false
    k <- length(w)
    V <- PrepareCandidates(w, e); N <- length(V)
    (entries, counts) <- BuildStationCounts(w, e)
    checks <- array of CandidateCheck(w, e, V[v]) for v = 0..N-1
    buckets <- array of k + 3 empty lists
    for v = 0 to N - 1:
        for p = 0 to 2:
            c <- InteriorCount(counts, V[v].cut, p)
            if c > 0: append (v, p) to buckets[c]
    sched <- concatenate buckets in increasing order of index
    T <- Boolean array of size 3 * N, initialized to false
    for (v, p) in sched:
        found <- false
        for u = 0 to N - 1:
            if PortOf(V[v], V[u]) != SOME(p): continue
            qOpt <- PortOf(V[u], V[v])
            if qOpt == NONE: continue
            q <- value(qOpt)
            if not Active(V[u], q): continue
            if not CachedJoin(k, V, counts, checks, cache, v, u):
                continue
            ok <- true
            for r = 0 to 2:
                if r != q and Active(V[u], r) and not T[3 * u + r]:
                    ok <- false
            if ok: found <- true; break
        T[3 * v + p] <- found
    for v = 0 to N - 1:
        if RootOK(w, e, entries, checks[v], V[v]):
            allOK <- true
            for p = 0 to 2:
                if Active(V[v], p) and not T[3 * v + p]: allOK <- false
            if allOK: return true
    return false

function InferWord(w):
    cache <- BuildFacingCache(w)
    for e = 0 to length(w) + 1:
        if InferAt(w, e, cache): return true
    return false
```

## Worked example

### Why the fast tests leave this case open

Take the six-column map with left seam valley and word `NENWS`. This is a shortest example that reaches the cached search. Cancellation and trimming leave all five letters. The E precedes the W, but a north ray separates them. Both ends must be rays after trimming, so these two turns, the separating letter and the two ends already require five letters.

[Section 6.5 of the proof](Proof.md) and [NenwsWalk.lean](MapFolding/NenwsWalk.lean) give a drawing with successive point coordinates $(1,2,3,2,0,4,5)$. The three runs have heights $1,0,2$. Both N markers lie at $x=2$, and the S lies at $x=4$. The four stations in left-to-right order are the west turn at point $4$, the start at $0$, the east turn at $2$ and the finish at $6$.

![The dashed lines cut the drawing at the four stations. The tree labels are word points. Each edge records the two facing port numbers.](figures/gluing.svg)

### Four inferences for NENWS

Open at $e=4$, the leftmost station. We have $k=5$, $P=24$, origin $8$ and $M=38$. In opened boundary order, points $4,6,0,2$ have coordinates $1,5,17,21$. Finite contacts use gap codes $0$ through $5$. An unbounded contact with rank $r$ uses code $6+r$. It lands at $38-r$ above and $25+r$ below, except that the lower contact at the opening lands at $0$. The candidate column lists the station, top code, bottom code and offset in that order.

| Station | Candidate $(s,t,b,d)$ | Sorted cut | $\delta$ | Mask | Active ports |
| --- | --- | --- | --- | --- | --- |
| $4$ W | $(4,6,6,5)$ | $(0,1,38)$ | $0$ | $2$ | $1$ |
| $6$ finish | $(6,9,9,5)$ | $(5,28,35)$ | $0$ | $5$ | $0,2$ |
| $2$ E | $(2,4,8,6)$ | $(8,21,27)$ | $+1$ | $5$ | $0,2$ |
| $0$ start | $(0,4,3,5)$ | $(8,10,17)$ | $0$ | $4$ | $2$ |

The offset stores $5+\delta$. All four rows have `covered = true`. The two finite upper contacts are on gap $4$, whose prefix is covered up to each of the two cuts. The other two have no finite upper gap.

First check the six inactive ports. At $4$, ports $0,2$ close against the opening. At $6$, port $1$ closes on the right exterior. At $2$, port $1$ runs left along the middle run to the slit with no lower wall. At $0$, port $0$ meets the W with two empty finite slices. Port $1$ meets the E with one N on each wall. The two N markers match, leaving zero balance.

Write $v_s$ for the row at station $s$. Reading the figure from the bottom up gives four inferences.

$$
\begin{aligned}
\top &\Longrightarrow B(v_2,0), & B(v_2,0)&\Longrightarrow B(v_6,0),\\
B(v_6,0)&\Longrightarrow B(v_4,1), & B(v_4,1)&\Longrightarrow\mathsf{Accept}.
\end{aligned}
$$

Here is why the first three rules apply. Each pair lists the parent's port first.

1. **East to start $(0,2)$.** The cuts share coordinate $8$, which is allowed. The start's coordinate $17$ lies strictly between $8$ and $21$. Read left to right from the start. The upper wall has no markers and the lower wall has one N. This raises the balance under gap $4$ from $0$ to $+1$. The start needs no other strip, so $B(v_2,0)$ is a fact accounting for one station.
2. **Finish to east $(0,2)$.** Read from the E toward the finish. The lower wall is absent, exposing gap $4$ between $x=3$ and $x=4$. The S at $x=4$ therefore closes the gap without requiring its balance to vanish. The new gap has state $(\mathrm{false},0)$. The only premise is $B(v_2,0)$. We infer $B(v_6,0)$, accounting for $1+1=2$ stations.
3. **West to finish $(1,2)$.** The upper wall is absent. The lower slice contains S, with no upper marker to match. The exterior ranks increase from $0$ to $3$ to the right. From $B(v_6,0)$ we infer $B(v_4,1)$, accounting for $1+2=3$ stations.

The root at $4$ thus accounts for every other station through port $1$. The root rule gives $\mathsf{Accept}$. In [NenwsGluing.lean](MapFolding/NenwsGluing.lean), `nenwsCandidates_checked` verifies this tree using only the four rows. The theorem `nenws_gluing` lifts that witness to the full search at opening $4$.

## Why the rules are exact

### From a derivation to a tree

For each mark remember a rule that first produced it. Starting with $\mathsf{Accept}$, follow these rules back to their premises, making a fresh copy at each use. Premises were marked earlier, so this gives a finite tree. Label the root by the candidate in its root rule. A rule concluding $B(v,p)$ introduces its neighbor $u$ as a child of $v$, using ports $p,q$. Every other active port of $u$ contributes one premise and hence one child. Conversely such a tree yields a derivation by marking from the leaves upward.

**Why branches combine.** By arc nesting, two different child branches occupy disjoint open regions. A station has a fixed boundary coordinate, so it cannot appear in both, even with different candidate labels. A parent's station lies on its own cut and cannot reappear strictly inside either branch. The count equation at a join leaves no missing station, and `RootOK` accounts for the full boundary. This gives a tree with exactly one occurrence of every station. See `solve_iff_validTree` in [HiddenTreeWitness.lean](MapFolding/HiddenTreeWitness.lean) and `accepted_distinct_stations` in [GluingSearch.lean](MapFolding/GluingSearch.lean).

### From trees to maps

The geometric argument of [Section 7.3](Proof.md) proves that a tree exists exactly when there is a checked ray diagram. Interpreting a tree involves ordering repeated cut contacts, aligning matched rays, solving the resulting coordinate inequalities, and realizing one height order for the runs. The local tests were chosen so those simultaneous constraints are consistent. The formal equivalence is `solveWordCached_iff_indexed_diagram` in [BoundaryFiniteCaps.lean](MapFolding/BoundaryFiniteCaps.lean).

The sweep of a checked drawing produces a valid stack. Conversely, minimization of splits and the leaf walk give a drawing after reducing a foldable word. The reduction lemmas restore the original word. Composing the equivalences proves [`solveAssignmentFast_correct`](MapFolding/FastCorrectness.lean).

The executable solvers return a Boolean and discard the witnesses. To recover a tree, one could store the first successful neighbor of each true entry and the accepting root. Recovering a stack also requires realizing the diagram, undoing the reductions and running the sweep. The time bound below covers the decision alone.

## Word-RAM cost model and degree-nine bound

Lean's implementation sorts by candidate count. It pairs each result with a work count using `TimeM Nat` from `cslib-frontier`. The following bounds apply to this implementation.

### Word-RAM assumptions

The proofs bound the total charge for indexed reads and writes, arithmetic, comparisons, branches and list operations, and identify the returned Boolean with the executable's answer. We assume a constant number of $O(\log(m+1))$-bit words suffices for each index and balance, and each charged operation takes constant time. This machine assumption is outside the Lean proofs.

### Component bounds and end-to-end complexity

Let $m = n + 1$, $n = m - 1$, and $k \le n$. Per opening $e$, `stationTableWork` ([PreparationCost.lean](MapFolding/PreparationCost.lean)) takes at most $(k + 2)(32(k + 1) + 3) + (4(k + 1) + 1)(2(k + 3)) \le 100(k + 1)^2$ units, `candidateTableWork` takes at most $36(k + 1)^4(160(k + 1) + 8) + 576(k + 1)^4 \le 6{,}624(k + 1)^5$ units, `cacheCandidatesWork` takes at most $571 N(k + 1)$ units ($O(k^5)$), and `rootWork` takes at most $615(k + 1)$ units per vertex ($O(k^5)$ total). With cached separation and edge queries bounded by $400$ units, `cacheCandidatesWork`, `scheduleWork`, and `solveDriverWork` together take at most $(5000 \cdot 577^2 + 1300 \cdot 577)(k + 1)^8$ units per opening ([SearchCost.lean](MapFolding/SearchCost.lean)).

| Stage | Proven `TimeM Nat` bound | Source |
| --- | --- | --- |
| `decodeJunctionsWork` | $19n + 1$ | [AssignmentCost.lean](MapFolding/AssignmentCost.lean) |
| `coreWork` (`cancel` + `trim`) | $30n + 6$ | [FastCost.lean](MapFolding/FastCost.lean) |
| `solveAssignmentFastWork` (shortcut or $k \le 4$) | $65n + 12$ | [FastCorrectness.lean](MapFolding/FastCorrectness.lean) |
| `buildFacingCacheWork` (shared) | $28{,}672(k + 1)^7$ | [FacingCache.lean](MapFolding/FacingCache.lean) |
| `solveWordCachedWork` ($k + 2$ openings) | $4{,}000{,}000{,}000 (k + 1)^9$ | [SearchCost.lean](MapFolding/SearchCost.lean) |
| `solveAssignmentWork` (direct) | $4{,}000{,}000{,}020\, m^9$ | [AssignmentCost.lean](MapFolding/AssignmentCost.lean) |
| `solveAssignmentFastWork` (reduced $k$) | $65n + 12 + 4{,}000{,}000{,}000 (k + 1)^9$ | [FastCost.lean](MapFolding/FastCost.lean) |
| `solveAssignmentFastWork` (worst case) | $4{,}000{,}000{,}065\, m^9$ | [FastCorrectness.lean](MapFolding/FastCorrectness.lean) |

Uncached edge queries take $O(k)$ time across $O(N^2) = O(k^8)$ queries per opening and $k + 2$ openings, giving the degree-$10$ bound $10^{10}(k + 1)^{10}$ (`solveWordWork_polynomial` in [SearchCost.lean](MapFolding/SearchCost.lean)). Precomputing `FacingCache` in $O(k^7)$ time and `CandidateCheck` in $O(k^5)$ time per opening brings each opening to $O(k^8)$ and total time to $O(m + k^9) \subseteq O(m^9)$, matching [Morgan, Section 4.2.6](https://erikdemaine.org/theses/tmorgan.pdf#page=45).

For $m\ge 1$ columns, [FastCorrectness.lean](MapFolding/FastCorrectness.lean) proves the following specification.

$$
\begin{aligned}
R &= \mathrm{solveAssignmentFastWork}(mv), \\
R.\mathrm{ret}=\mathrm{true} &\iff \mathrm{FlatFoldable}(mv), \\
R.\mathrm{time} &\le 4{,}000{,}000{,}065\,m^9.
\end{aligned}
$$
