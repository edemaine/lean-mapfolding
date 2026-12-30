# Comparison with Morgan’s algorithm

[Morgan’s thesis, Chapter 4](https://erikdemaine.org/theses/tmorgan.pdf#page=31) asks how to select vertices from a set of candidates and connect them into a tree subject to local constraints. In the two-row problem the vertices are vertical cuts and the edges are strips. The [algorithm](Algorithm.md) expresses each permissible attachment as a Horn rule. An accepting derivation tells us which cuts to select and how to join them.

There are two separate questions here. Do ray diagrams characterize foldability? [Sections 4–6 of the proof](Proof.md) give counterexamples to two motivating claims and prove the characterization in both directions. How do we decide whether a diagram exists? The corrections below address this second question.

## Three changes to the search

**The internal edge test.** The disjunction in [equation (4.1)](https://erikdemaine.org/theses/tmorgan.pdf#page=34) permits an internal neighbor with at least two branches to bypass the validity check on the joining edge. The proof on [page 35](https://erikdemaine.org/theses/tmorgan.pdf#page=35) uses a conjunction. In [HiddenTree.lean](MapFolding/HiddenTree.lean), both a leaf and an internal neighbor must pass the edge test. An internal neighbor must also fill its remaining active ports.

**Consuming a match.** In [Appendix A, Algorithm 2](https://erikdemaine.org/theses/tmorgan.pdf#page=55), the printed scan advances the lower index $b$ on skips but omits the increment after a match. With both boundary differences zero, try two tiny strips.

| Upper rays | Lower rays | Literal scan | Correct result |
| --- | --- | --- | --- |
| N | N | Counts the matched N again in the suffix and rejects | Accept the single pair |
| NN | NS | Uses the first N twice, then counts the balanced suffix NS and accepts | Reject because the second N has no partner |

The intended injection in Lemma A.0.1 consumes each matched ray. The corrected matcher records the signed prefix sum with each letter, matches this annotated sequence greedily, and checks the total balance. If there are no upper markers there is a single gap, so only the sum of the two boundary contributions matters. See [RayMatching.lean](MapFolding/RayMatching.lean) and [ThesisDiagnostics.lean](MapFolding/ThesisDiagnostics.lean).

**A balance needs a coverage flag.** In [§4.2.4](https://erikdemaine.org/theses/tmorgan.pdf#page=43) a strip may see only part of an upper gap. A nonzero visible balance on a covered piece may be legal because some earlier piece of that same gap was exposed. Store one bit with the running sum. Closing a gap requires zero balance only if the bit says the whole gap was covered. The worked strip in the [algorithm description](Algorithm.md) shows a case that fails without the bit.

## The corrected recurrence

Fix an opening. Let $D(v,p)$ consist of the pairs $(u,q)$ for which $u$ lies in port $p$ of $v$, $v$ lies in port $q$ of $u$, and $q$ is active at $u$. The table entry $T[v,p]$ says whether we can complete the region beyond $p$. In the notation of the [algorithm](Algorithm.md), the corrected recurrence is

$$
T[v,p] = \bigvee_{(u,q)\in D(v,p)}
  \left(\mathrm{Join}(v,u) \land
  \bigwedge_{\substack{r\ne q\\\mathrm{Active}(u,r)}} T[u,r]\right).
$$

At a leaf the inner conjunction is empty, hence true. At an internal cut we must verify both the joining edge and all remaining active ports. An opening succeeds if some $v$ passes $\mathrm{RootOK}$ and all its active entries are true.

**Why this gives exactly the Horn consequences.** Discard the terms with a failed join. Each surviving term is the body of one rule concluding $B(v,p)$. Let $C(v,p)$ count the stations in the open arc. A successful join satisfies

$$
C(v,p)=1+\sum_{\substack{r\ne q\\\mathrm{Active}(u,r)}} C(u,r).
$$

So every premise has strictly smaller count. At count zero no join can pass. At each higher count the smaller entries have already been determined. A disjunct is true exactly when all premises of its rule have been marked. This proves by induction that the unique table solution is the least set of marks. The final test is the rule for $\mathsf{Accept}$.

## What the implementation checks

The [verified solver](MapFolding/HiddenTree.lean) sorts entries by the number of **candidate rows** in the port region. Even several descriptions of one station count separately. The region of a child lies in the parent region by arc nesting, and the parent region also contains $u$ itself. This gives another strictly increasing evaluation order. The [algorithm](Algorithm.md) uses buckets of **station counts** instead. Both orders give the same answer.

The generic solver distinguishes leaf and internal edge tests. The [map oracles](MapFolding/GluingSearch.lean) supply the same join test for both. The [Horn proof](MapFolding/Horn.lean) relates the two constructors of `Branch` to rules with zero or more premises and shows that the solver accepts exactly when every model satisfies $\mathsf{Accept}$. The [map theorem](MapFolding/HornCorrectness.lean) applies this result to the reduced word. The verified running-time bound is for the existing sorted implementation.

**Recovering the order of stations.** Exterior ranks used to label boundary contacts enforce local strip order. They need not agree globally with the order forced by finite contacts. The checked $\mathrm{WNWW}$ example in [ThesisExamples.lean](MapFolding/ThesisExamples.lean) illustrates the conflict. Reconstruction must derive a consistent order from the tree. Sorting all stations by their guessed ranks can fail.
