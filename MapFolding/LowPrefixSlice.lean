import MapFolding.SingleCrossingSlice
import MapFolding.HeightCut

/-! Cutting out a prefix after excluding the high runs of the remainder. -/

namespace MapFolding.RayDiagram

private theorem left_mem_of_prefix_join {pre : List Run} {r u v : Run}
    (pair : (u, v) ∈ (pre ++ [r]).zip (pre ++ [r]).tail) : u ∈ pre := by
  induction pre with
  | nil => simp at pair
  | cons a tail ih =>
    cases tail with
    | nil => simp_all
    | cons next tail =>
      rcases List.mem_cons.mp pair with head | rest
      · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst head))
      · exact List.mem_cons_of_mem _ (ih rest)

/-- Below the height bound, a fresh cut crosses only the last run of
the retained prefix. The window on its start side is checked in either
direction of traversal. -/
theorem checked_low_prefix_at_isolated_cut {pre post : List Run} {r : Run} {lo line hi ceiling : Nat}
    (checked : check (pre ++ r :: post) = true)
    (cross : r.left < line ∧ line < r.right) (startWindow : lo ≤ r.start ∧ r.start ≤ hi)
    (window : lo < line ∧ line < hi)
    (before : ∀ s ∈ pre, s.height < ceiling ∧ if r.start < line then
      lo ≤ s.left ∧ s.right < line else line < s.left ∧ s.right ≤ hi)
    (rLow : r.height < ceiling)
    (after : ∀ s ∈ post, s.height < ceiling → if r.start < line then
      s.right ≤ lo ∨ line < s.left else s.right < line ∨ hi ≤ s.left)
    (lowerSeparator : IsSeparator (belowHeight (pre ++ r :: post) ceiling) lo)
    (upperSeparator : IsSeparator (belowHeight (pre ++ r :: post) ceiling) hi)
    (fresh : line ∉ stationAbscissas (pre ++ r :: post))
    (clear : ClearCut (pre ++ r :: post) line) :
    let a := if r.start < line then lo else line
    let b := if r.start < line then line else hi
    let retained := pre ++ [r.clipped a b]
    slice (belowHeight (pre ++ r :: post) ceiling) a b = retained ∧ check retained = true := by
  let runs := pre ++ r :: post
  let low := belowHeight runs ceiling
  let a := if r.start < line then lo else line
  let b := if r.start < line then line else hi
  let trimmed := r.clipped a b
  let retained := pre ++ [trimmed]
  have original := RunConditions.of_check checked
  have path := RunConnections.of_check checked
  have rMem : r ∈ runs := List.mem_append_right _ List.mem_cons_self
  have rPositive : max a r.left < min b r.right := by
    by_cases start : r.start < line <;> simp [a, b, start] <;> omega
  have trimEnds : trimmed.start = r.start ∧ trimmed.finish = line := by
    have span := cross
    unfold Run.left Run.right at span
    by_cases start : r.start < line
    · have dir : r.start < r.finish := by omega
      simp [trimmed, a, b, start, Run.clipped, Run.forward, dir, Run.left, Run.right,
        Nat.min_eq_left dir.le, Nat.max_eq_right dir.le, Nat.max_eq_right startWindow.1,
        Nat.min_eq_left (show line ≤ r.finish by omega)]
    · have dir : r.finish < r.start := by omega
      simp [trimmed, a, b, start, Run.clipped, Run.forward, dir.not_gt, Run.left, Run.right,
        Nat.min_eq_right dir.le, Nat.max_eq_left dir.le, Nat.min_eq_right startWindow.2,
        Nat.max_eq_left (show r.finish ≤ line by omega)]
  have preMem (s : Run) (sm : s ∈ pre) : s ∈ runs := List.mem_append_left _ sm
  have preBounds (s : Run) (sm : s ∈ pre) : a ≤ s.left ∧ s.right ≤ b := by
    have side := (before s sm).2
    by_cases start : r.start < line <;> simp [a, b, start] at side ⊢ <;> omega
  have preOrdered (s : Run) (sm : s ∈ pre) : s.wellOrdered = true :=
    List.all_eq_true.mp original.ordered s (preMem s sm)
  have prePositive (s : Run) (sm : s ∈ pre) : max a s.left < min b s.right := by
    have width := s.start_ne_finish (preOrdered s sm)
    have atS := preBounds s sm
    rw [Nat.max_eq_right atS.1, Nat.min_eq_right atS.2]
    unfold Run.left Run.right
    omega
  have preMap : pre.map (fun s => s.clipped a b) = pre := by
    calc
      _ = pre.map id := List.map_congr_left (fun s sm =>
        Run.clipped_eq_self_of_bounds (preOrdered s sm) (preBounds s sm))
      _ = pre := List.map_id _
  have identifies : slice low a b = retained := by
    have keep : (pre.filter (fun s : Run => s.height < ceiling)).filter
        (fun s => max a s.left < min b s.right) = pre := by
      rw [List.filter_eq_self.mpr (fun s sm => decide_eq_true (before s sm).1)]
      exact List.filter_eq_self.mpr (fun s sm => decide_eq_true (prePositive s sm))
    have removed : (post.filter (fun s : Run => s.height < ceiling)).filter
        (fun s => max a s.left < min b s.right) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s mem
      have hs := List.mem_filter.mp mem
      have apart := after s hs.1 (of_decide_eq_true hs.2)
      intro hit
      have positive := of_decide_eq_true hit
      by_cases start : r.start < line <;> simp [a, b, start] at apart positive <;> omega
    simp only [slice, low, belowHeight, runs, List.filter_append, List.filter_cons, rLow, rPositive,
      decide_true, ↓reduceIte, keep, removed, List.map_append, List.map_cons, List.map_nil, preMap, retained, trimmed]
  have lowMem {s : Run} (sm : s ∈ low) : s ∈ runs ∧ s.height < ceiling := mem_belowHeight.mp sm
  have apart {s : Run} (sm : s ∈ low) (ne : s ≠ r) : s.right < line ∨ line < s.left := by
    obtain ⟨mem, height⟩ := lowMem sm
    rcases List.mem_append.mp mem with preS | postS
    · have side := (before s preS).2
      by_cases start : r.start < line
      · exact Or.inl (ite_eq_left start ▸ side).2
      · exact Or.inr (ite_eq_right start ▸ side).1
    · have side := after s ((List.mem_cons.mp postS).resolve_left ne) height
      by_cases start : r.start < line
      · exact (ite_eq_left start ▸ side).imp_left (fun hs : s.right ≤ lo => hs.trans_lt window.1)
      · exact (ite_eq_right start ▸ side).imp_right (fun hs : hi ≤ s.left => window.2.trans_le hs)
  have both := (original.belowHeight ceiling).slice_at_isolated_cut window.1 window.2 lowerSeparator upperSeparator
      (by
        intro s sm a b seg lo hi t tm below
        have order := List.all_eq_true.mp original.ordered s (lowMem sm).1
        obtain ⟨aMem, bMem⟩ := s.segment_endpoints_mem seg
        have l := (s.point_between_edges order aMem).1
        have u := (s.point_between_edges order bMem).2
        have eq : s = r := by
          by_contra ne
          rcases apart sm ne with right | left <;> omega
        have ne : t ≠ r := fun tEq => by
          rw [tEq, eq] at below
          exact below.false
        rcases apart tm ne with right | left <;> omega)
  have conditions : RunConditions retained := identifies ▸ (by
    by_cases start : r.start < line
    · simpa only [a, b, start, ite_true] using both.1
    · simpa only [a, b, start, ite_false] using both.2)
  have mapClipped : retained = (pre ++ [r]).map (fun s => s.clipped a b) := by
    simp [retained, preMap, trimmed]
  have stations : stationAbscissas retained = (stationAbscissas runs).take (pre.length + 1) ++ [line] := by
    cases pre <;> simp [stationAbscissas, retained, runs, trimEnds.1, trimEnds.2]
  have connections : RunConnections retained := by
    constructor
    · rw [stations]
      exact List.nodup_append.mpr ⟨(List.take_sublist _ _).nodup path.stations, by simp,
        fun _ a _ b eq => fresh ((eq.trans (List.mem_singleton.mp b)) ▸ List.mem_of_mem_take a)⟩
    · intro left right pair
      rw [mapClipped, ← List.map_tail, List.zip_map] at pair
      obtain ⟨⟨u, v⟩, old, eq⟩ := List.mem_map.mp pair
      change (u.clipped a b, v.clipped a b) = (left, right) at eq
      obtain ⟨ha, hb⟩ := Prod.mk.inj eq
      subst left
      subst right
      have inRuns : (u, v) ∈ runs.zip runs.tail := by
        rw [show runs = pre ++ r :: post from rfl, zip_tail_at_crossing]
        exact List.mem_append_left _ old
      have uIn := left_mem_of_prefix_join old
      have vIn : v ∈ pre ∨ v = r :=
        (List.mem_append.mp (List.mem_of_mem_tail (List.of_mem_zip old).2)).imp_right List.mem_singleton.mp
      have uLeft : a ≤ u.finish := (preBounds u uIn).1.trans (min_le_right _ _)
      have uFinish : u.finish ≤ b := (Nat.le_max_right _ _).trans (preBounds u uIn).2
      rw [← identifies]
      have joinLow : joins low u v = true := by
        change joins (belowHeight runs ceiling) u v = true
        rw [joins_belowHeight (before u uIn).1 (vIn.elim (fun hv => (before v hv).1) (fun eq => eq ▸ rLow))]
        exact joins_of_check checked inRuns
      apply joins_slice_of_join joinLow uLeft uFinish (prePositive u uIn)
      exact vIn.elim (prePositive v) (fun eq => eq ▸ rPositive)
    · intro s sm m mm atStation
      obtain ⟨old, inLow, _, rfl⟩ := mem_slice.mp (identifies.symm ▸ sm)
      have previous := List.mem_of_mem_filter ((Run.clipped_marks old a b) ▸ mm)
      rw [stations] at atStation
      rcases List.mem_append.mp atStation with earlier | ending
      · exact path.marks old (lowMem inLow).1 m previous (List.mem_of_mem_take earlier)
      · exact clear old (lowMem inLow).1 m previous (List.mem_singleton.mp ending)
  refine ⟨identifies, connections.check conditions ?_⟩
  cases pre with
  | nil =>
    have dir := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at dir
    have start : r.start < r.finish := of_decide_eq_true dir.1.1.1.1.1.2
    have heading : r.start < line := by simpa [Run.left, min_eq_left start.le] using cross.1
    simpa [retained, Run.forward, trimEnds.1, trimEnds.2] using heading
  | cons a tail =>
    have dir := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at dir
    simpa [retained] using dir.1.1.1.1.1.2

/-- Keep the left window when the last run of the clipped prefix
points right. -/
theorem checked_low_prefix_window {pre post : List Run} {r : Run} {lo line bound ceiling : Nat}
    (checked : check (pre ++ r :: post) = true)
    (cross : r.start < line ∧ line < r.finish)
    (before : ∀ s ∈ pre, s.height < ceiling ∧ lo ≤ s.left ∧ s.right < line)
    (rLow : r.height < ceiling) (rLeft : lo ≤ r.start)
    (after : ∀ s ∈ post, s.height < ceiling → s.right ≤ lo ∨ line < s.left)
    (within : ∀ s ∈ pre ++ r :: post, s.right ≤ bound)
    (lowerSeparator : IsSeparator (belowHeight (pre ++ r :: post) ceiling) lo)
    (fresh : line ∉ stationAbscissas (pre ++ r :: post))
    (clear : ClearCut (pre ++ r :: post) line) :
    let retained := pre ++ [r.clipped lo line]
    slice (belowHeight (pre ++ r :: post) ceiling) lo line = retained ∧ check retained = true := by
  have walk := cross.1.trans cross.2
  have physical : r.left < line ∧ line < r.right := by
    simpa [Run.left, Run.right, min_eq_left walk.le, max_eq_right walk.le] using cross
  have rBound := within r (List.mem_append_right _ List.mem_cons_self)
  have upperSeparator : IsSeparator (belowHeight (pre ++ r :: post) ceiling) bound := by
    intro s sm a b seg split
    have mem := (mem_belowHeight.mp sm).1
    have ordered := List.all_eq_true.mp (ordered_of_check checked) s mem
    exact split.2.not_ge (((s.point_between_edges ordered (s.segment_endpoints_mem seg).2).2).trans (within s mem))
  simpa only [cross.1, ite_true] using checked_low_prefix_at_isolated_cut checked physical
    ⟨rLeft, (Nat.le_max_left _ _).trans rBound⟩ ⟨rLeft.trans_lt cross.1, physical.2.trans_le rBound⟩
    (fun s sm => ⟨(before s sm).1, by simpa only [cross.1, ite_true] using (before s sm).2⟩) rLow
    (fun s sm low => by simpa only [cross.1, ite_true] using after s sm low)
    lowerSeparator upperSeparator fresh clear

/-- The low-prefix window starting at zero. -/
theorem checked_low_prefix_slice {pre post : List Run} {r : Run} {line bound ceiling : Nat}
    (checked : check (pre ++ r :: post) = true)
    (cross : r.start < line ∧ line < r.finish)
    (before : ∀ s ∈ pre, s.height < ceiling ∧ s.right < line)
    (rLow : r.height < ceiling)
    (after : ∀ s ∈ post, s.height < ceiling → line < s.left)
    (within : ∀ s ∈ pre ++ r :: post, s.right ≤ bound)
    (fresh : line ∉ stationAbscissas (pre ++ r :: post))
    (clear : ClearCut (pre ++ r :: post) line) :
    let retained := pre ++ [r.clipped 0 line]
    slice (belowHeight (pre ++ r :: post) ceiling) 0 line = retained ∧ check retained = true :=
  checked_low_prefix_window checked cross
    (fun s sm => ⟨(before s sm).1, Nat.zero_le _, (before s sm).2⟩) rLow (Nat.zero_le _)
    (fun s sm low => Or.inr (after s sm low)) within
    (fun _ _ _ _ _ pass => (Nat.not_lt_zero _) pass.1) fresh clear

/-- The part of a crossing run visited before the cut. -/
def Run.clipBefore (r : Run) (lo line hi : Nat) : Run :=
  if r.start < line then r.clipped lo line else r.clipped line hi

/-- The part of a crossing run visited after the cut. -/
def Run.clipAfter (r : Run) (lo line hi : Nat) : Run :=
  if r.start < line then r.clipped line hi else r.clipped lo line

private theorem clip_heights (r : Run) (lo line hi : Nat) :
    (r.clipBefore lo line hi).height = r.height ∧ (r.clipAfter lo line hi).height = r.height := by
  by_cases start : r.start < line <;> simp [Run.clipBefore, Run.clipAfter, start]

private theorem forward_clip_crosses {r : Run} {line : Nat}
    (cross : r.start < line ∧ line < r.finish) : r.left < line ∧ line < r.right := by
  have direction := cross.1.trans cross.2
  simpa only [Run.left, Run.right, Nat.min_eq_left direction.le, Nat.max_eq_right direction.le] using cross

/-- The words of the clipped prefix and the remainder recombine without
inserting a junction at the cut. -/
theorem word_clip_at_crossing {pre post : List Run} {r : Run} {lo line hi : Nat}
    (ordered : r.wellOrdered = true) (cross : r.left < line ∧ line < r.right)
    (bounded : lo ≤ r.left ∧ r.right ≤ hi) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    word (pre ++ r :: post) = word (pre ++ [r.clipBefore lo line hi]) ++ word (r.clipAfter lo line hi :: post) := by
  obtain ⟨front, rear⟩ := clip_heights r lo line hi
  have words := word_splice pre post (front.trans rear.symm)
  have splice : (r.clipBefore lo line hi).splice (r.clipAfter lo line hi) = r :=
    r.splice_clipped_in_traversal_order ordered cross bounded clear
  rwa [splice] at words

theorem word_clip_prefix_window {pre post : List Run} {r : Run} {lo line bound : Nat}
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : lo ≤ r.left ∧ r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    word (pre ++ r :: post) = word (pre ++ [r.clipped lo line]) ++ word (r.clipped line bound :: post) := by
  simpa only [Run.clipBefore, Run.clipAfter, cross.1, ↓reduceIte] using
    word_clip_at_crossing (pre := pre) (post := post) ordered (forward_clip_crosses cross) bounded clear

theorem word_clip_prefix {pre post : List Run} {r : Run} {line bound : Nat}
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    word (pre ++ r :: post) = word (pre ++ [r.clipped 0 line]) ++ word (r.clipped line bound :: post) :=
  word_clip_prefix_window ordered cross ⟨Nat.zero_le _, bounded⟩ clear

private theorem junction_abscissas_splice (pre post : List Run) (a b : Run) :
    junctionAbscissas (pre ++ a.splice b :: post) =
      junctionAbscissas (pre ++ [a]) ++ junctionAbscissas (b :: post) := by
  have cons (r : Run) {tail : List Run} (nonempty : tail ≠ []) :
      junctionAbscissas (r :: tail) = r.marks.map Prod.fst ++ [r.finish] ++ junctionAbscissas tail := by
    cases tail <;> simp_all [junctionAbscissas]
  induction pre with
  | nil => cases post <;> simp [junctionAbscissas, Run.splice, List.append_assoc]
  | cons r pre ih =>
    simp only [List.cons_append, cons r (by simp : pre ++ a.splice b :: post ≠ []),
      cons r (by simp : pre ++ [a] ≠ []), ih, List.append_assoc]

/-- The clipped prefix and the remainder retain the original junction
abscissas in traversal order. -/
theorem junction_abscissas_clip_at_crossing {pre post : List Run} {r : Run} {lo line hi : Nat}
    (ordered : r.wellOrdered = true) (cross : r.left < line ∧ line < r.right)
    (bounded : lo ≤ r.left ∧ r.right ≤ hi) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    junctionAbscissas (pre ++ r :: post) =
      junctionAbscissas (pre ++ [r.clipBefore lo line hi]) ++ junctionAbscissas (r.clipAfter lo line hi :: post) := by
  have splice : (r.clipBefore lo line hi).splice (r.clipAfter lo line hi) = r :=
    r.splice_clipped_in_traversal_order ordered cross bounded clear
  have coordinates := junction_abscissas_splice pre post (r.clipBefore lo line hi) (r.clipAfter lo line hi)
  rwa [splice] at coordinates

theorem junction_abscissas_clip_prefix {pre post : List Run} {r : Run} {lo line bound : Nat}
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : lo ≤ r.left ∧ r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    junctionAbscissas (pre ++ r :: post) =
      junctionAbscissas (pre ++ [r.clipped lo line]) ++ junctionAbscissas (r.clipped line bound :: post) := by
  simpa only [Run.clipBefore, Run.clipAfter, cross.1, ↓reduceIte] using
    junction_abscissas_clip_at_crossing (pre := pre) (post := post) ordered (forward_clip_crosses cross) bounded clear

/-- All complete gaps in the clipped prefix retain their original
heights and endpoints. The final gap of the prefix ends at the cut. -/
theorem traversal_data_clip_at_crossing {pre post : List Run} {r : Run} {lo line hi : Nat}
    (ordered : r.wellOrdered = true) (cross : r.left < line ∧ line < r.right)
    (bounded : lo ≤ r.left ∧ r.right ≤ hi) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    let data := fun (runs : List Run) => (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))
    ∃ (prefixData suffixData : List (Nat × Nat × Nat)) (start finish : Nat),
      data (pre ++ r :: post) = prefixData ++ (r.height, start, finish) :: suffixData ∧
      data (pre ++ [r.clipBefore lo line hi]) = prefixData ++ [(r.height, start, line)] := by
  have meet : (r.clipBefore lo line hi).finish = line ∧ (r.clipAfter lo line hi).start = line := by
    have span := cross
    unfold Run.left Run.right at span
    by_cases start : r.start < line
    · have forward : r.forward = true := by simp [Run.forward]; omega
      simp [Run.clipBefore, Run.clipAfter, start, Run.clipped, forward,
        Nat.min_eq_left cross.2.le, Nat.max_eq_left cross.1.le]
    · have forward : r.forward = false := by simp [Run.forward]; omega
      simp [Run.clipBefore, Run.clipAfter, start, Run.clipped, forward,
        Nat.min_eq_left cross.2.le, Nat.max_eq_left cross.1.le]
  obtain ⟨front, rear⟩ := clip_heights r lo line hi
  obtain ⟨prefixData, suffixData, start, finish, original, trimmed, _⟩ :=
    traversal_data_of_splice pre post (front.trans rear.symm) meet
  have splice : (r.clipBefore lo line hi).splice (r.clipAfter lo line hi) = r :=
    r.splice_clipped_in_traversal_order ordered cross bounded clear
  rw [splice, front] at original
  rw [front] at trimmed
  exact ⟨prefixData, suffixData, start, finish, original, trimmed⟩

theorem traversal_data_clip_prefix_window {pre post : List Run} {r : Run} {lo line bound : Nat}
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : lo ≤ r.left ∧ r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    let data := fun (runs : List Run) => (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))
    ∃ (prefixData suffixData : List (Nat × Nat × Nat)) (start finish : Nat),
      data (pre ++ r :: post) = prefixData ++ (r.height, start, finish) :: suffixData ∧
      data (pre ++ [r.clipped lo line]) = prefixData ++ [(r.height, start, line)] := by
  let data := fun (runs : List Run) => (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))
  obtain ⟨prefixData, suffixData, start, finish, original, trimmed⟩ :=
    traversal_data_clip_at_crossing (pre := pre) (post := post) ordered (forward_clip_crosses cross) bounded clear
  change data (pre ++ [r.clipBefore lo line bound]) = _ at trimmed
  rw [Run.clipBefore, ite_eq_left cross.1] at trimmed
  exact ⟨prefixData, suffixData, start, finish, original, trimmed⟩

theorem traversal_data_clip_prefix {pre post : List Run} {r : Run} {line bound : Nat}
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    let data := fun (runs : List Run) => (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))
    ∃ (prefixData suffixData : List (Nat × Nat × Nat)) (start finish : Nat),
      data (pre ++ r :: post) = prefixData ++ (r.height, start, finish) :: suffixData ∧
      data (pre ++ [r.clipped 0 line]) = prefixData ++ [(r.height, start, line)] :=
  traversal_data_clip_prefix_window ordered cross ⟨Nat.zero_le _, bounded⟩ clear

end MapFolding.RayDiagram
