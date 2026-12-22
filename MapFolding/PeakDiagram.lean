import MapFolding.EndpointReduction

/-! Ascending and descending cones can meet at a highest run.
This gives checked diagrams when no east turn precedes a west turn. -/

namespace MapFolding.RayDiagram

open RayMatching

private def diagramRight (runs : List Run) : Nat :=
  (runs.map Run.right).toFinset.sup id

private theorem diagramRight_bound {runs : List Run} {r : Run} (mem : r ∈ runs) :
    r.right ≤ diagramRight runs :=
  Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem mem))

private def reheight (pivot cap offset h : Nat) : Nat :=
  if h < pivot then 2 * h + offset else if h = pivot then cap else cap + 2 * (h - pivot) + offset

private theorem reheight_strict (pivot cap : Nat) (offset : Nat) (room : 2 * pivot + offset ≤ cap) :
    StrictMono (reheight pivot cap offset) := by
  intro a b order
  unfold reheight
  split_ifs <;> omega

private theorem reheight_distinct {a b cap x y : Nat} (rangeA : 2 * a + 1 ≤ cap)
    (rangeB : 2 * b + 1 ≤ cap) (neA : x ≠ a) (neB : y ≠ b) :
    reheight a cap 0 x ≠ reheight b cap 1 y := by
  unfold reheight
  split_ifs <;> omega

private theorem shifted_edges (r : Run) (dx : Nat) (f : Nat → Nat) :
    ((r.reindex (fun x => x + dx) f).left, (r.reindex (fun x => x + dx) f).right) =
      (r.left + dx, r.right + dx) := by
  rcases le_total r.start r.finish with hl | hr
  · have order := Nat.add_le_add_right hl dx
    simp [Run.reindex, Run.left, Run.right, min_eq_left hl, max_eq_right hl, min_eq_left order, max_eq_right order]
  · have order := Nat.add_le_add_right hr dx
    simp [Run.reindex, Run.left, Run.right, min_eq_right hr, max_eq_left hr, min_eq_right order, max_eq_left order]

/-- The endpoint can extend through the rest of its diagram without
entering the span of a higher run. -/
def ClearFinish (pre : List Run) (last : Run) : Prop :=
  ∀ s ∈ pre, last.height < s.height →
    if last.forward then s.right ≤ last.right else last.left ≤ s.left

theorem ClearFinish.of_highest {pre : List Run} {last : Run}
    (highest : ∀ s ∈ pre, s.height < last.height) : ClearFinish pre last :=
  fun s sm higher => ((highest s sm).not_gt higher).elim

theorem ClearFinish.of_extreme {pre : List Run} {last : Run}
    (extreme : ∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left) :
    ClearFinish pre last := by
  intro s sm _
  have bound := extreme s sm
  cases dir : last.forward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at bound ⊢
  · exact (min_le_right _ _).trans bound
  · exact bound.trans (le_max_right _ _)

theorem ClearFinish.of_strict_extreme {pre : List Run} {last : Run}
    (extreme : ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) :
    ClearFinish pre last := by
  apply ClearFinish.of_extreme
  intro s sm
  have bound := extreme s sm
  cases dir : last.forward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at bound ⊢ <;> exact bound.le

/-- A word admits a checked drawing whose endpoint clears all higher runs. -/
def HasClearFinish (w : List Junction) : Prop :=
  ∃ pre last, check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧ ClearFinish pre last

private theorem exists_check_splice_at_final_runs {as bs : List Run} {a b : Run}
    (validA : check (as ++ [a]) = true) (validB : check (bs ++ [b]) = true)
    (clearA : ClearFinish as a) (clearB : ClearFinish bs b) :
    ∃ runs, check runs = true ∧ word runs = word (as ++ [a]) ++ reverseWord (word (bs ++ [b])) ∧
      (a.forward = true →
        (∃ head tail, as ++ [a] = head :: tail ∧ ∀ s ∈ tail, head.start < s.left) →
        ∃ head tail, runs = head :: tail ∧ ∀ s ∈ tail, head.start < s.left) := by
  let ar := diagramRight (as ++ [a])
  let br := diagramRight (bs ++ [b])
  let heading := a.forward
  let mirror : Bool := decide (b.forward = heading)
  let cut := if heading then ar else br
  let dxA := if heading then 0 else br + 1
  let dxB := if heading && !mirror then ar + 1 else 0
  let bound := if heading && mirror then ar + 1 + br else dxB + br
  let cap := 2 * (a.height + b.height + 1)
  let adjustA := Run.reindex (· + dxA) (reheight a.height cap 0)
  let adjustB := Run.reindex (· + dxB) (reheight b.height cap 1)
  let pre := as.map adjustA
  let ma := adjustA a
  let old := bs.map adjustB
  let mb := adjustB b
  have rangeA : 2 * a.height + 1 ≤ cap := by dsimp [cap]; omega
  have rangeB : 2 * b.height + 1 ≤ cap := by dsimp [cap]; omega
  have monoA := reheight_strict a.height cap 0 (by omega)
  have monoB := reheight_strict b.height cap 1 rangeB
  have aOrder : CoordinateOrder (as ++ [a]) (· + dxA) (reheight a.height cap 0) :=
    ⟨fun _ _ => Nat.add_lt_add_iff_right, fun _ _ => monoA.lt_iff_lt⟩
  have bOrder : CoordinateOrder (bs ++ [b]) (· + dxB) (reheight b.height cap 1) :=
    ⟨fun _ _ => Nat.add_lt_add_iff_right, fun _ _ => monoB.lt_iff_lt⟩
  have checkA : check (pre ++ [ma]) = true := by
    simpa only [List.map_append, List.map_cons, List.map_nil, pre, ma, adjustA] using aOrder.check_reindex.trans validA
  have checkB : check (old ++ [mb]) = true := by
    simpa only [List.map_append, List.map_cons, List.map_nil, old, mb, adjustB] using bOrder.check_reindex.trans validB
  have maHeight : ma.height = cap := by simp [ma, adjustA, Run.reindex, reheight]
  have mbHeight : mb.height = cap := by simp [mb, adjustB, Run.reindex, reheight]
  have maDir : ma.forward = heading := by simp [ma, adjustA, Run.reindex, Run.forward, heading]
  have mbDir : mb.forward = b.forward := by simp [mb, adjustB, Run.reindex, Run.forward]
  have spanB (r : Run) (mem : r ∈ old ++ [mb]) : dxB ≤ r.left ∧ r.right ≤ dxB + br := by
    have mapped : r ∈ (bs ++ [b]).map adjustB := by simpa only [List.map_append, List.map_cons, List.map_nil] using mem
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mapped
    have eq := shifted_edges s dxB (reheight b.height cap 1)
    have lo := congrArg Prod.fst eq
    have hi := congrArg Prod.snd eq
    have bd := diagramRight_bound hs
    change (adjustB s).left = s.left + dxB at lo
    change (adjustB s).right = s.right + dxB at hi
    exact ⟨by rw [lo]; omega, by rw [hi]; omega⟩
  have within (r : Run) (mem : r ∈ old ++ [mb]) (x : Nat) (atX : x ∈ r.points) : x ≤ bound := by
    have w := List.all_eq_true.mp (ordered_of_check checkB) r mem
    have le := (r.point_between_edges w atX).2.trans (spanB r mem).2
    by_cases h : (heading && mirror) = true
    · have z : dxB = 0 := by cases heading <;> cases mirror <;> simp_all [dxB]
      rw [z, Nat.zero_add] at le
      simpa [bound, h] using le.trans (Nat.le_add_left br (ar + 1))
    · simpa [bound, h] using le
  obtain ⟨first, after, reads, path, conditions, headHeight, headDir, tailHeights, spans⟩ :=
    exists_reverse_oriented bound mirror checkB within
  have firstDir : first.forward = ma.forward := by
    rw [headDir, mbDir, maDir]
    cases aH : heading <;> cases bH : b.forward <;> simp [mirror, aH, bH]
  have firstHeight : first.height = ma.height := headHeight.trans (mbHeight.trans maHeight.symm)
  have sideA (r : Run) (mem : r ∈ pre ++ [ma]) :
      if ma.forward then r.right ≤ cut else cut < r.left := by
    have mapped : r ∈ (as ++ [a]).map adjustA := by simpa only [List.map_append, List.map_cons, List.map_nil] using mem
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mapped
    have bd := diagramRight_bound hs
    have eq := shifted_edges s dxA (reheight a.height cap 0)
    have lo := congrArg Prod.fst eq
    have hi := congrArg Prod.snd eq
    change (adjustA s).left = s.left + dxA at lo
    change (adjustA s).right = s.right + dxA at hi
    rw [maDir, lo, hi]
    cases f : heading <;> simp [cut, dxA, f] <;> omega
  have sideB (r : Run) (mem : r ∈ first :: after) :
      if ma.forward then cut < r.left else r.right ≤ cut := by
    obtain ⟨s, hs, _, eq⟩ := spans r mem
    obtain ⟨sl, sr⟩ := spanB s hs
    have lo := congrArg Prod.fst eq
    have hi := congrArg Prod.snd eq
    rw [maDir]
    cases f : heading <;> cases mf : mirror <;>
      simp [cut, bound, dxB, f, mf] at lo hi sl sr ⊢ <;> omega
  have neOriginalA (s : Run) (sm : s ∈ as) : s.height ≠ a.height := by
    have nd := List.nodup_append.mp (by simpa only [List.map_append, List.map_singleton] using heights_nodup_of_check validA)
    exact nd.2.2 _ (List.mem_map_of_mem sm) _ List.mem_cons_self
  have neOriginalB (s : Run) (sm : s ∈ bs) : s.height ≠ b.height := by
    have nd := List.nodup_append.mp (by simpa only [List.map_append, List.map_singleton] using heights_nodup_of_check validB)
    exact nd.2.2 _ (List.mem_map_of_mem sm) _ List.mem_cons_self
  have distinct (r : Run) (hr : r ∈ pre) (s : Run) (hs : s ∈ after) : r.height ≠ s.height := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨q, hq, eq⟩ := tailHeights s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    rw [eq]
    exact reheight_distinct rangeA rangeB (neOriginalA p hp) (neOriginalB t ht)
  have readA : word (pre ++ [ma]) = word (as ++ [a]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil, pre, ma, adjustA] using aOrder.word_reindex
  have readB : word (old ++ [mb]) = word (bs ++ [b]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil, old, mb, adjustB] using bOrder.word_reindex
  have finishA (s : Run) (sm : s ∈ pre) (higher : ma.height < s.height) :
      if ma.forward then s.right ≤ ma.right else ma.left ≤ s.left := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp sm
    have input := clearA p hp (monoA.lt_iff_lt.mp higher)
    have edges := shifted_edges p dxA (reheight a.height cap 0)
    have capEdges := shifted_edges a dxA (reheight a.height cap 0)
    rw [maDir]
    cases hd : a.forward
    · simp only [heading, hd, Bool.false_eq_true, ↓reduceIte] at input ⊢
      exact (congrArg Prod.fst capEdges).trans_le (Nat.add_le_add_right input _)
        |>.trans_eq (congrArg Prod.fst edges).symm
    · simp only [heading, hd, ↓reduceIte] at input ⊢
      exact (congrArg Prod.snd edges).trans_le (Nat.add_le_add_right input _)
        |>.trans_eq (congrArg Prod.snd capEdges).symm
  have firstEdges : (first.left,first.right) =
      if mirror then (bound - mb.right,bound - mb.left) else (mb.left,mb.right) := by
    obtain ⟨s, sm, eq, edges⟩ := spans first (by simp)
    have same := List.inj_on_of_nodup_map (heights_nodup_of_check checkB)
      sm (by simp : mb ∈ old ++ [mb]) (eq.symm.trans headHeight)
    simpa only [same] using edges
  have finishB (s : Run) (sm : s ∈ after) (higher : first.height < s.height) :
      if ma.forward then first.left ≤ s.left else s.right ≤ first.right := by
    obtain ⟨q, qm, level, edges⟩ := spans s (List.mem_cons_of_mem _ sm)
    have higherB : mb.height < q.height := by rwa [← headHeight, ← level]
    have input : if mb.forward then q.right ≤ mb.right else mb.left ≤ q.left := by
      rcases List.mem_append.mp qm with older | same
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp older
        have src := clearB p hp (monoB.lt_iff_lt.mp higherB)
        have pEdges := shifted_edges p dxB (reheight b.height cap 1)
        have bEdges := shifted_edges b dxB (reheight b.height cap 1)
        rw [mbDir]
        cases hd : b.forward
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at src ⊢
          exact (congrArg Prod.fst bEdges).trans_le (Nat.add_le_add_right src _)
            |>.trans_eq (congrArg Prod.fst pEdges).symm
        · simp only [hd, ↓reduceIte] at src ⊢
          exact (congrArg Prod.snd pEdges).trans_le (Nat.add_le_add_right src _)
            |>.trans_eq (congrArg Prod.snd bEdges).symm
      · obtain rfl := List.mem_singleton.mp same
        exact (lt_irrefl _ higherB).elim
    have qLeft := congrArg Prod.fst edges
    have qRight := congrArg Prod.snd edges
    have capLeft := congrArg Prod.fst firstEdges
    have capRight := congrArg Prod.snd firstEdges
    rw [mbDir] at input
    rw [maDir]
    cases aH : heading <;> cases bH : b.forward <;>
      simp [mirror, aH, bH] at input qLeft qRight capLeft capRight ⊢ <;> omega
  have splice := check_splice_at_clear_ends checkA conditions path firstDir.symm firstHeight.symm
    sideA sideB finishA finishB distinct
  refine ⟨pre ++ ma.splice first :: after, splice,
    (word_splice pre after firstHeight.symm).trans (by rw [readA, reads, readB]), ?_⟩
  intro forward ⟨head, tail, original, extreme⟩
  have maForward : ma.forward = true := maDir.trans forward
  have maRight : ma.right ≤ cut := by simpa only [maForward, ite_true] using sideA ma (by simp)
  have beyond (s : Run) (mem : s ∈ after) : cut < s.left := by
    simpa only [maForward, ite_true] using sideB s (by simp [mem])
  have firstBeyond : cut < first.left := by
    simpa only [maForward, ite_true] using sideB first (by simp)
  have sep : ma.right < first.left := maRight.trans_lt firstBeyond
  have maStart : ma.left = ma.start := min_eq_left (of_decide_eq_true maForward).le
  have joinedLeft : (ma.splice first).left = ma.left := by
    have width : ma.start ≤ first.finish :=
      maStart ▸ ((min_le_max : ma.left ≤ ma.right).trans (sep.le.trans (min_le_right _ _)))
    change min ma.start first.finish = ma.left
    rw [min_eq_left width, maStart]
  have headDx : ∀ s, (adjustA s).start = s.start + dxA := fun _ => rfl
  have newLeft (s : Run) : (adjustA s).left = s.left + dxA := (congrArg Prod.fst (shifted_edges s dxA _))
  cases as with
  | nil =>
    refine ⟨ma.splice first, after, rfl, fun s mem => ?_⟩
    have left : (ma.splice first).start = ma.start := rfl
    rw [left, ← maStart]
    exact ((min_le_max : ma.left ≤ ma.right).trans maRight).trans_lt (beyond s mem)
  | cons h rest =>
    have eq : h = head ∧ rest ++ [a] = tail := List.cons.inj original
    refine ⟨adjustA h, rest.map adjustA ++ ma.splice first :: after, rfl, fun s mem => ?_⟩
    have lastBeyond : (adjustA h).start < ma.left := by
      have old := extreme a (by rw [← eq.2]; simp)
      rw [← eq.1] at old
      rw [headDx, show ma.left = a.left + dxA from newLeft a]
      exact Nat.add_lt_add_right old _
    rcases List.mem_append.mp mem with stays | other
    · obtain ⟨t, tm, rfl⟩ := List.mem_map.mp stays
      have old := extreme t (by rw [← eq.2]; exact List.mem_append_left _ tm)
      rw [← eq.1] at old
      rw [headDx, newLeft]
      exact Nat.add_lt_add_right old _
    · rcases List.mem_cons.mp other with rfl | appended
      · exact joinedLeft.symm ▸ lastBeyond
      · exact lastBeyond.trans (((min_le_max : ma.left ≤ ma.right).trans maRight).trans_lt (beyond s appended))

/-- Two diagrams can be separated and joined, reading the second
backwards, if both final runs clear their higher runs. -/
theorem exists_check_splice_at_clear_finish {as bs : List Run} {a b : Run}
    (validA : check (as ++ [a]) = true) (validB : check (bs ++ [b]) = true)
    (clearA : ClearFinish as a) (clearB : ClearFinish bs b) :
    ∃ runs, check runs = true ∧ word runs = word (as ++ [a]) ++ reverseWord (word (bs ++ [b])) := by
  obtain ⟨runs, valid, read, _⟩ := exists_check_splice_at_final_runs validA validB clearA clearB
  exact ⟨runs, valid, read⟩

/-- Two checked diagrams ending at highest runs can be placed apart
and spliced after reversing one of them. -/
theorem exists_check_splice_at_highest_finish {as bs : List Run} {a b : Run}
    (validA : check (as ++ [a]) = true) (validB : check (bs ++ [b]) = true)
    (highA : ∀ r ∈ as, r.height < a.height) (highB : ∀ r ∈ bs, r.height < b.height) :
    ∃ runs, check runs = true ∧ word runs = word (as ++ [a]) ++ reverseWord (word (bs ++ [b])) := by
  exact exists_check_splice_at_clear_finish validA validB (.of_highest highA) (.of_highest highB)

/-- Checked diagrams ending at horizontal extremes can be placed
apart and joined along their final runs, regardless of their heights. -/
theorem exists_check_splice_at_extreme_finish {as bs : List Run} {a b : Run}
    (validA : check (as ++ [a]) = true) (validB : check (bs ++ [b]) = true)
    (extremeA : ∀ r ∈ as, if a.forward then r.right ≤ a.finish else a.finish ≤ r.left)
    (extremeB : ∀ r ∈ bs, if b.forward then r.right ≤ b.finish else b.finish ≤ r.left) :
    ∃ runs, check runs = true ∧ word runs = word (as ++ [a]) ++ reverseWord (word (bs ++ [b])) := by
  exact exists_check_splice_at_clear_finish validA validB (.of_extreme extremeA) (.of_extreme extremeB)

/-- A bridge is read backwards from a checked drawing whose start is
left of all later spans and whose forward finish is right of all
earlier spans. -/
def HasExtremeBridge (w : List Junction) : Prop :=
  ∃ (head last : Run) (tail pre : List Run),
    head :: tail = pre ++ [last] ∧ check (head :: tail) = true ∧
    word (head :: tail) = reverseWord w ∧ last.forward = true ∧
    (∀ s ∈ tail, head.start < s.left) ∧ (∀ s ∈ pre, s.right < last.finish)

/-- Joining a clear finish to a bridge produces an extreme finish at
the bridge's far end. -/
theorem HasExtremeBridge.extend_clear_finish {w : List Junction} (bridge : HasExtremeBridge w)
    {pre : List Run} {last : Run} (valid : check (pre ++ [last]) = true)
    (clear : ClearFinish pre last) :
    ∃ before ending, check (before ++ [ending]) = true ∧
      word (before ++ [ending]) = word (pre ++ [last]) ++ w ∧
      ∀ s ∈ before, if ending.forward then s.right < ending.finish else ending.finish < s.left := by
  obtain ⟨head, cap, tail, past, shape, checked, read, forward, start, finish⟩ := bridge
  have endA (s : Run) (mem : s ∈ past) :
      if cap.forward then s.right ≤ cap.finish else cap.finish ≤ s.left := by
    simpa only [forward, ite_true] using (finish s mem).le
  obtain ⟨runs, joined, tag, preserves⟩ :=
    exists_check_splice_at_final_runs (shape ▸ checked) valid (.of_extreme endA) clear
  obtain ⟨first, rest, rfl, separated⟩ := preserves forward ⟨head, tail, shape.symm, start⟩
  have heading : first.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1
    simp only [simpleCenterline, Bool.and_eq_true, List.head?_cons, Option.map_some, Option.getD_some] at simple
    exact simple.1.1.1.1.1.2
  obtain ⟨before, ending, valid', read', outside⟩ := exists_check_reverseWord_of_extreme_start
    (RunConnections.of_check joined) (RunConditions.of_check joined)
    (by simpa only [heading, ite_true] using separated)
  refine ⟨before, ending, valid', ?_, outside⟩
  rw [read', tag, ← shape, read, reverseWord_append, reverseWord_reverseWord, reverseWord_reverseWord]

/-- Joining an extreme finish to a bridge preserves an extreme finish. -/
theorem HasExtremeBridge.extend_finish {w : List Junction} (bridge : HasExtremeBridge w)
    {pre : List Run} {last : Run} (valid : check (pre ++ [last]) = true)
    (extreme : ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) :
    ∃ before ending, check (before ++ [ending]) = true ∧
      word (before ++ [ending]) = word (pre ++ [last]) ++ w ∧
      ∀ s ∈ before, if ending.forward then s.right < ending.finish else ending.finish < s.left :=
  bridge.extend_clear_finish valid (.of_strict_extreme extreme)

/-- Two extreme finishes can be extended towards one another through
rays and west turns on each side, then joined along their final runs. -/
theorem exists_check_splice_extreme_finishes_with_suffixes {as bs : List Run} {a b : Run}
    (validA : check (as ++ [a]) = true) (validB : check (bs ++ [b]) = true)
    (extremeA : ∀ r ∈ as, if a.forward then r.right ≤ a.finish else a.finish ≤ r.left)
    (extremeB : ∀ r ∈ bs, if b.forward then r.right ≤ b.finish else b.finish ≤ r.left)
    (u v : List Junction) (left : .east ∉ u) (right : .east ∉ v) :
    ∃ runs, check runs = true ∧ word runs =
      word (as ++ [a]) ++ u ++ reverseWord v ++ reverseWord (word (bs ++ [b])) := by
  obtain ⟨pre,x,checkedA,readA,outA⟩ := check_append_no_east_of_extreme_finish validA
    (extreme_finish_strict_of_check validA extremeA) u left
  obtain ⟨post,y,checkedB,readB,outB⟩ := check_append_no_east_of_extreme_finish validB
    (extreme_finish_strict_of_check validB extremeB) v right
  have weak {runs : List Run} {last : Run}
      (bound : ∀ s ∈ runs, if last.forward then s.right < last.finish else last.finish < s.left)
      (s : Run) (mem : s ∈ runs) :
      if last.forward then s.right ≤ last.finish else last.finish ≤ s.left := by
    have h := bound s mem
    cases dir : last.forward <;> simp [dir] at h ⊢ <;> exact h.le
  obtain ⟨runs,checked,read⟩ := exists_check_splice_at_extreme_finish checkedA checkedB (weak outA) (weak outB)
  exact ⟨runs,checked,by simpa only [readA,readB,reverseWord_append,List.append_assoc] using read⟩

/-- Attach any suffix without a west turn to a diagram whose final run
is highest, by splicing to the highest run of a reversed ascending cone. -/
theorem exists_check_append_no_west_of_highest_finish {pre : List Run} {last : Run}
    (validA : check (pre ++ [last]) = true) (highA : ∀ r ∈ pre, r.height < last.height)
    (v : List Junction) (noWest : .west ∉ v) :
    ∃ runs, check runs = true ∧ word runs = word (pre ++ [last]) ++ v := by
  have reversed : .east ∉ reverseWord v := by
    intro mem
    obtain ⟨letter, hr, eq⟩ := List.mem_map.mp mem
    have hw : letter = .west := by cases letter <;> simp_all [Junction.reverseTurn]
    exact noWest (hw ▸ List.mem_reverse.mp hr)
  obtain ⟨bs, b, readB, validB, highB⟩ := exists_of_no_east_with_highest_finish (reverseWord v) reversed
  obtain ⟨runs, checked, reads⟩ := exists_check_splice_at_highest_finish validA validB highA highB
  exact ⟨runs, checked, by simpa [readB] using reads⟩

/-- Attaching a descending cone on the right of a highest run keeps a
leftmost start extreme. -/
theorem exists_check_append_no_west_of_highest_forward_preserving_start {pre : List Run} {last : Run}
    (valid : check (pre ++ [last]) = true) (highest : ∀ s ∈ pre, s.height < last.height)
    (forward : last.forward = true)
    (extreme : ∃ head tail, pre ++ [last] = head :: tail ∧ ∀ s ∈ tail, head.start < s.left)
    (v : List Junction) (noWest : .west ∉ v) :
    ∃ first rest, check (first :: rest) = true ∧ word (first :: rest) = word (pre ++ [last]) ++ v ∧
      ∀ s ∈ rest, if first.forward then first.start < s.left else s.right < first.start := by
  have reversed : .east ∉ reverseWord v := by
    intro mem
    obtain ⟨letter, hr, eq⟩ := List.mem_map.mp mem
    have hw : letter = .west := by cases letter <;> simp_all [Junction.reverseTurn]
    exact noWest (hw ▸ List.mem_reverse.mp hr)
  obtain ⟨before, ending, read, checked, high⟩ := exists_of_no_east_with_highest_finish (reverseWord v) reversed
  obtain ⟨runs, valid', tag, preserves⟩ :=
    exists_check_splice_at_final_runs valid checked (.of_highest highest) (.of_highest high)
  obtain ⟨first, rest, rfl, separated⟩ := preserves forward extreme
  have heading : first.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid').1).1
    simp only [simpleCenterline, Bool.and_eq_true, List.head?_cons, Option.map_some, Option.getD_some] at simple
    exact simple.1.1.1.1.1.2
  exact ⟨first, rest, valid', by simpa only [read, reverseWord_reverseWord] using tag, by
    simpa only [heading, ite_true] using separated⟩

/-- Every word with all west turns before all east turns admits a
checked diagram. The two cones are joined at their highest runs. -/
theorem exists_check_west_then_east (u v : List Junction) (noEast : .east ∉ u) (noWest : .west ∉ v) :
    ∃ runs, word runs = u ++ v ∧ check runs = true := by
  obtain ⟨as, a, readA, validA, highA⟩ := exists_of_no_east_with_highest_finish u noEast
  obtain ⟨runs, checked, reads⟩ := exists_check_append_no_west_of_highest_finish validA highA v noWest
  exact ⟨runs, by simpa [readA] using reads, checked⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open List

/-- If no east turn precedes a west turn, the word splits into an
ascending cone word followed by a descending cone word. -/
theorem split_west_then_east {w : List Junction} (noValley : ¬ [.east, .west] <+ w) :
    ∃ u v : List Junction, w = u ++ v ∧ .east ∉ u ∧ .west ∉ v := by
  induction w with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons k w ih =>
    by_cases east : k = .east
    · subst k
      refine ⟨[], .east :: w, rfl, by simp, ?_⟩
      intro west
      have mem : .west ∈ w := by simpa using west
      exact noValley (List.Sublist.cons_cons _ (List.singleton_sublist.mpr mem))
    · obtain ⟨u, v, wordEq, noEast, noWest⟩ := ih (fun bad => noValley (bad.cons k))
      exact ⟨k :: u, v, by simp [wordEq], by simp [Ne.symm east, noEast], noWest⟩

open RayDiagram in
/-- Connect two checked diagrams ending at highest runs by any middle
word whose west turns all precede its east turns. The right diagram is
read in reverse. -/
theorem _root_.MapFolding.RayDiagram.exists_check_splice_over_peak {as bs : List Run} {a b : Run}
    (validA : check (as ++ [a]) = true) (validB : check (bs ++ [b]) = true)
    (highA : ∀ r ∈ as, r.height < a.height) (highB : ∀ r ∈ bs, r.height < b.height)
    {middle : List Junction} (noValley : ¬ [.east, .west] <+ middle) :
    ∃ runs, check runs = true ∧
      word runs = word (as ++ [a]) ++ middle ++ reverseWord (word (bs ++ [b])) := by
  obtain ⟨up,down,split,noEast,noWest⟩ := GluingCandidate.split_west_then_east noValley
  have back : .east ∉ reverseWord down := by
    intro mem
    obtain ⟨j,hj,atEast⟩ := List.mem_map.mp mem
    have west : j = .west := by cases j <;> simp_all [Junction.reverseTurn]
    exact noWest (west ▸ List.mem_reverse.mp hj)
  obtain ⟨beforeA,peakA,checkA,readA,topA⟩ :=
    check_append_no_east_of_highest_finish validA highA up noEast
  obtain ⟨beforeB,peakB,checkB,readB,topB⟩ :=
    check_append_no_east_of_highest_finish validB highB (reverseWord down) back
  obtain ⟨runs,valid,reads⟩ := exists_check_splice_at_highest_finish checkA checkB topA topB
  refine ⟨runs,valid,?_⟩
  simp only [reads,readA,readB,reverseWord_append,reverseWord_reverseWord,split,List.append_assoc]

/-- A word with no east turn before a west turn is accepted. -/
theorem solveWordCached_of_no_east_before_west {w : List Junction}
    (noValley : ¬ [.east, .west] <+ w) : solveWordCached w = true := by
  obtain ⟨u, v, rfl, noEast, noWest⟩ := split_west_then_east noValley
  obtain ⟨runs, reads, valid⟩ := RayDiagram.exists_check_west_then_east u v noEast noWest
  rw [← reads, GluingCandidate.solveWordCached_eq]
  exact RayDiagram.solveWord_of_diagram valid

/-- Completeness can restrict to words with ray endpoints and an east
turn preceding a west turn. -/
theorem solveAssignment_complete_iff_ray_endpoints_with_east_before_west :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
    (∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → [.east, .west] <+ w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  rw [solveAssignment_complete_iff_ray_endpoints]
  constructor
  · intro complete w left right valley folded
    exact complete w left right (valley.subset (by simp)) (valley.subset (by simp)) folded
  · intro complete w left right _ _ folded
    classical
    by_cases valley : [.east, .west] <+ w
    · exact complete w left right valley folded
    · exact solveWordCached_of_no_east_before_west valley

end MapFolding.GluingCandidate
