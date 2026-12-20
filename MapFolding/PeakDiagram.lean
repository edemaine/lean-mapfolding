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

private def reheight (top base cap h : Nat) : Nat :=
  if h = top then cap else base + h

private theorem reheight_order {runs : List Run} (top base cap dx : Nat)
    (maximal : ∀ r ∈ runs, r.height ≤ top) (room : base + top ≤ cap) :
    CoordinateOrder runs (fun x => x + dx) (reheight top base cap) := by
  refine ⟨fun _ _ => Nat.add_lt_add_iff_right, ?_⟩
  intro a b ha hb
  have leTop (h : Nat) (mem : h ∈ heights runs) : h ≤ top := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact maximal r hr
  have aTop := leTop a ha
  have bTop := leTop b hb
  by_cases ea : a = top <;> by_cases eb : b = top <;> simp [reheight, ea, eb] <;> omega

private theorem shifted_edges (r : Run) (dx : Nat) (f : Nat → Nat) :
    ((r.reindex (fun x => x + dx) f).left, (r.reindex (fun x => x + dx) f).right) =
      (r.left + dx, r.right + dx) := by
  rcases le_total r.start r.finish with hl | hr
  · have order := Nat.add_le_add_right hl dx
    simp [Run.reindex, Run.left, Run.right, min_eq_left hl, max_eq_right hl, min_eq_left order, max_eq_right order]
  · have order := Nat.add_le_add_right hr dx
    simp [Run.reindex, Run.left, Run.right, min_eq_right hr, max_eq_left hr, min_eq_right order, max_eq_left order]

/-- Two checked diagrams ending at highest runs can be placed apart
and spliced after reversing one of them. -/
theorem exists_check_splice_at_highest_finish {as bs : List Run} {a b : Run}
    (validA : check (as ++ [a]) = true) (validB : check (bs ++ [b]) = true)
    (highA : ∀ r ∈ as, r.height < a.height) (highB : ∀ r ∈ bs, r.height < b.height) :
    ∃ runs, check runs = true ∧ word runs = word (as ++ [a]) ++ reverseWord (word (bs ++ [b])) := by
  let ar := diagramRight (as ++ [a])
  let br := diagramRight (bs ++ [b])
  let heading := a.forward
  let mirror : Bool := decide (b.forward = heading)
  let cut := if heading then ar else br
  let dxA := if heading then 0 else br + 1
  let dxB := if heading && !mirror then ar + 1 else 0
  let bound := if heading && mirror then ar + 1 + br else dxB + br
  let cap := a.height + b.height + 1
  let adjustA := Run.reindex (· + dxA) (reheight a.height 0 cap)
  let adjustB := Run.reindex (· + dxB) (reheight b.height a.height cap)
  let pre := as.map adjustA
  let ma := adjustA a
  let old := bs.map adjustB
  let mb := adjustB b
  have aOrder := reheight_order (runs := as ++ [a]) a.height 0 cap dxA (by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (highA r hr).le
    · obtain rfl := List.mem_singleton.mp hr
      rfl) (by dsimp [cap]; omega)
  have bOrder := reheight_order (runs := bs ++ [b]) b.height a.height cap dxB (by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (highB r hr).le
    · obtain rfl := List.mem_singleton.mp hr
      rfl) (by dsimp [cap]; omega)
  have checkA : check (pre ++ [ma]) = true := by
    simpa only [List.map_append, List.map_cons, List.map_nil, pre, ma, adjustA] using aOrder.check_reindex.trans validA
  have checkB : check (old ++ [mb]) = true := by
    simpa only [List.map_append, List.map_cons, List.map_nil, old, mb, adjustB] using bOrder.check_reindex.trans validB
  have maHeight : ma.height = cap := by simp [ma, adjustA, Run.reindex, reheight]
  have mbHeight : mb.height = cap := by simp [mb, adjustB, Run.reindex, reheight]
  have maDir : ma.forward = heading := by simp [ma, adjustA, Run.reindex, Run.forward, heading]
  have mbDir : mb.forward = b.forward := by simp [mb, adjustB, Run.reindex, Run.forward]
  have beforeHigh (r : Run) (mem : r ∈ pre) : r.height < a.height := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
    have lo := highA s hs
    simpa [adjustA, Run.reindex, reheight, lo.ne] using lo
  have oldHeight (r : Run) (mem : r ∈ old) : a.height ≤ r.height ∧ r.height < cap := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
    have lo := highB s hs
    change a.height ≤ reheight b.height a.height cap s.height ∧ reheight b.height a.height cap s.height < cap
    simp only [reheight, lo.ne, ↓reduceIte, cap]
    omega
  have spanB (r : Run) (mem : r ∈ old ++ [mb]) : dxB ≤ r.left ∧ r.right ≤ dxB + br := by
    have mapped : r ∈ (bs ++ [b]).map adjustB := by simpa only [List.map_append, List.map_cons, List.map_nil] using mem
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mapped
    have eq := shifted_edges s dxB (reheight b.height a.height cap)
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
    have eq := shifted_edges s dxA (reheight a.height 0 cap)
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
  have preHigh (r : Run) (hr : r ∈ pre) : r.height < ma.height := by
    rw [maHeight]
    exact (beforeHigh r hr).trans_le (by dsimp [cap]; omega)
  have tailHigh (r : Run) (hr : r ∈ after) : r.height < first.height := by
    obtain ⟨s, hs, eq⟩ := tailHeights r hr
    rw [eq, firstHeight, maHeight]
    exact (oldHeight s hs).2
  have distinct (r : Run) (hr : r ∈ pre) (s : Run) (hs : s ∈ after) : r.height ≠ s.height := by
    obtain ⟨t, ht, eq⟩ := tailHeights s hs
    rw [eq]
    exact ((beforeHigh r hr).trans_le (oldHeight t ht).1).ne
  have readA : word (pre ++ [ma]) = word (as ++ [a]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil, pre, ma, adjustA] using aOrder.word_reindex
  have readB : word (old ++ [mb]) = word (bs ++ [b]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil, old, mb, adjustB] using bOrder.word_reindex
  exact ⟨pre ++ ma.splice first :: after, check_splice_highest checkA conditions path firstDir.symm firstHeight.symm
    sideA sideB preHigh tailHigh distinct,
    (word_splice pre after firstHeight.symm).trans (by rw [readA, reads, readB])⟩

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
