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

/-- A fresh cut crosses just the last run of the retained prefix below
the height bound. The front slice is connected and retains the ray
conditions, even when excluded higher runs also cross the cut. -/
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
    slice (belowHeight (pre ++ r :: post) ceiling) 0 line = retained ∧ check retained = true := by
  let runs := pre ++ r :: post
  let low := belowHeight runs ceiling
  let trimmed := r.clipped 0 line
  let retained := pre ++ [trimmed]
  have original := RunConditions.of_check checked
  have path := RunConnections.of_check checked
  have rMem : r ∈ runs := List.mem_append_right _ List.mem_cons_self
  have rBounds : r.left = r.start ∧ r.right = r.finish := by
    have direction := cross.1.trans cross.2
    exact ⟨Nat.min_eq_left direction.le, Nat.max_eq_right direction.le⟩
  have rPositive : max 0 r.left < min line r.right := by
    simp [rBounds.1, rBounds.2, cross.1, cross.2.le]
  have trimStart : trimmed.start = r.start := by
    have dir : r.forward = true := decide_eq_true (cross.1.trans cross.2)
    simp [trimmed, Run.clipped, dir, rBounds.1]
  have trimFinish : trimmed.finish = line := by
    have dir : r.forward = true := decide_eq_true (cross.1.trans cross.2)
    simp [trimmed, Run.clipped, dir, rBounds.2, cross.2.le]
  have preMem (s : Run) (sm : s ∈ pre) : s ∈ runs := List.mem_append_left _ sm
  have preBounds (s : Run) (sm : s ∈ pre) : 0 ≤ s.left ∧ s.right ≤ line :=
    ⟨Nat.zero_le _, (before s sm).2.le⟩
  have preOrdered (s : Run) (sm : s ∈ pre) : s.wellOrdered = true :=
    List.all_eq_true.mp original.ordered s (preMem s sm)
  have prePositive (s : Run) (sm : s ∈ pre) : max 0 s.left < min line s.right := by
    have width := s.start_ne_finish (preOrdered s sm)
    have atS := preBounds s sm
    rw [Nat.zero_max, Nat.min_eq_right atS.2]
    unfold Run.left Run.right
    omega
  have preMap : pre.map (fun s => s.clipped 0 line) = pre := by
    calc
      _ = pre.map id := List.map_congr_left (fun s sm =>
        Run.clipped_eq_self_of_bounds (preOrdered s sm) (preBounds s sm))
      _ = pre := List.map_id _
  have identifies : slice low 0 line = retained := by
    have keep : (pre.filter (fun s : Run => s.height < ceiling)).filter
        (fun s => max 0 s.left < min line s.right) = pre := by
      rw [List.filter_eq_self.mpr (fun s sm => decide_eq_true (before s sm).1)]
      exact List.filter_eq_self.mpr (fun s sm => decide_eq_true (prePositive s sm))
    have removed : (post.filter (fun s : Run => s.height < ceiling)).filter
        (fun s => max 0 s.left < min line s.right) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s mem
      have hs := List.mem_filter.mp mem
      have apart := after s hs.1 (of_decide_eq_true hs.2)
      intro hit
      have positive := of_decide_eq_true hit
      omega
    simp only [slice, low, belowHeight, runs, List.filter_append, List.filter_cons, rLow, rPositive,
      decide_true, ↓reduceIte, keep, removed, List.map_append, List.map_cons, List.map_nil, preMap, retained, trimmed]
  have hi : line < bound := cross.2.trans_le (rBounds.2 ▸ within r rMem)
  have lowMem {s : Run} (sm : s ∈ low) : s ∈ runs ∧ s.height < ceiling := mem_belowHeight.mp sm
  have noZero : IsSeparator low 0 := by
    intro _ _ _ _ _ split
    exact Nat.not_lt_zero _ split.1
  have noBound : IsSeparator low bound := by
    intro s sm a b seg split
    have order := List.all_eq_true.mp original.ordered s (lowMem sm).1
    have bMem := (s.segment_endpoints_mem seg).2
    exact split.2.not_ge (((s.point_between_edges order bMem).2).trans (within s (lowMem sm).1))
  have apart {s : Run} (sm : s ∈ low) (ne : s ≠ r) : s.right < line ∨ line < s.left := by
    obtain ⟨mem, height⟩ := lowMem sm
    rcases List.mem_append.mp mem with preS | postS
    · exact Or.inl (before s preS).2
    · exact Or.inr (after s ((List.mem_cons.mp postS).resolve_left ne) height)
  have conditions : RunConditions retained := identifies ▸
    ((original.belowHeight ceiling).slice_at_isolated_cut (Nat.zero_lt_of_lt cross.1) hi noZero noBound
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
        rcases apart tm ne with right | left <;> omega)).1
  have mapClipped : retained = (pre ++ [r]).map (fun s => s.clipped 0 line) := by
    simp [retained, preMap, trimmed]
  have stations : stationAbscissas retained = (stationAbscissas runs).take (pre.length + 1) ++ [line] := by
    cases pre <;> simp [stationAbscissas, retained, runs, trimStart, trimFinish]
  have connections : RunConnections retained := by
    constructor
    · rw [stations]
      exact List.nodup_append.mpr ⟨(List.take_sublist _ _).nodup path.stations, by simp,
        fun _ a _ b eq => fresh ((eq.trans (List.mem_singleton.mp b)) ▸ List.mem_of_mem_take a)⟩
    · intro a b pair
      rw [mapClipped, ← List.map_tail, List.zip_map] at pair
      obtain ⟨⟨u, v⟩, old, eq⟩ := List.mem_map.mp pair
      change (u.clipped 0 line, v.clipped 0 line) = (a, b) at eq
      obtain ⟨ha, hb⟩ := Prod.mk.inj eq
      subst a
      subst b
      have inRuns : (u, v) ∈ runs.zip runs.tail := by
        rw [show runs = pre ++ r :: post from rfl, zip_tail_at_crossing]
        exact List.mem_append_left _ old
      have uIn := left_mem_of_prefix_join old
      have vIn : v ∈ pre ∨ v = r :=
        (List.mem_append.mp (List.mem_of_mem_tail (List.of_mem_zip old).2)).imp_right List.mem_singleton.mp
      have uFinish : u.finish ≤ line := (Nat.le_max_right _ _).trans (preBounds u uIn).2
      rw [← identifies]
      have joinLow : joins low u v = true := by
        change joins (belowHeight runs ceiling) u v = true
        rw [joins_belowHeight (before u uIn).1 (vIn.elim (fun hv => (before v hv).1) (fun eq => eq ▸ rLow))]
        exact joins_of_check checked inRuns
      apply joins_slice_of_join joinLow (Nat.zero_le _) uFinish (prePositive u uIn)
      exact vIn.elim (prePositive v) (fun eq => eq ▸ rPositive)
    · intro s sm m mm atStation
      obtain ⟨old, inLow, _, rfl⟩ := mem_slice.mp (identifies.symm ▸ sm)
      have previous := List.mem_of_mem_filter ((Run.clipped_marks old 0 line) ▸ mm)
      rw [stations] at atStation
      rcases List.mem_append.mp atStation with earlier | ending
      · exact path.marks old (lowMem inLow).1 m previous (List.mem_of_mem_take earlier)
      · exact clear old (lowMem inLow).1 m previous (List.mem_singleton.mp ending)
  refine ⟨identifies, connections.check conditions ?_⟩
  cases pre with
  | nil => simpa [retained, Run.forward, trimStart, trimFinish] using cross.1
  | cons a tail =>
    have dir := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at dir
    simpa [retained] using dir.1.1.1.1.1.2

private theorem splice_forward_clips {r : Run} {line bound : Nat}
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    (r.clipped 0 line).splice (r.clipped line bound) = r := by
  have direction := cross.1.trans cross.2
  have atLine : r.left < line ∧ line < r.right := by
    simpa only [Run.left, Run.right, Nat.min_eq_left direction.le, Nat.max_eq_right direction.le] using cross
  simpa only [cross.1, ↓reduceIte] using
    r.splice_clipped_in_traversal_order ordered atLine ⟨Nat.zero_le _, bounded⟩ clear

/-- The words of the clipped prefix and the remainder recombine without
inserting a junction at the cut. -/
theorem word_clip_prefix {pre post : List Run} {r : Run} {line bound : Nat}
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    word (pre ++ r :: post) = word (pre ++ [r.clipped 0 line]) ++ word (r.clipped line bound :: post) := by
  have heights : (r.clipped 0 line).height = (r.clipped line bound).height := by
    simp only [Run.clipped_height]
  have words := word_splice pre post heights
  rwa [splice_forward_clips ordered cross bounded clear] at words

/-- All complete gaps in the clipped prefix retain their original
heights and endpoints. The final gap of the prefix ends at the cut. -/
theorem traversal_data_clip_prefix {pre post : List Run} {r : Run} {line bound : Nat}
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    let data := fun (runs : List Run) => (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))
    ∃ (prefixData suffixData : List (Nat × Nat × Nat)) (start finish : Nat),
      data (pre ++ r :: post) = prefixData ++ (r.height, start, finish) :: suffixData ∧
      data (pre ++ [r.clipped 0 line]) = prefixData ++ [(r.height, start, line)] := by
  have direction : r.forward = true := decide_eq_true (cross.1.trans cross.2)
  have left : r.left = r.start := Nat.min_eq_left (cross.1.trans cross.2).le
  have right : r.right = r.finish := Nat.max_eq_right (cross.1.trans cross.2).le
  have meet : (r.clipped 0 line).finish = line ∧ (r.clipped line bound).start = line := by
    simp [Run.clipped, direction, left, right, cross.1.le, cross.2.le]
  have heights : (r.clipped 0 line).height = (r.clipped line bound).height := by
    simp only [Run.clipped_height]
  obtain ⟨prefixData, suffixData, start, finish, original, trimmed, _⟩ := traversal_data_of_splice pre post heights meet
  rw [splice_forward_clips ordered cross bounded clear] at original
  exact ⟨prefixData, suffixData, start, finish, by simpa only [Run.clipped_height] using original,
    by simpa only [Run.clipped_height] using trimmed⟩

end MapFolding.RayDiagram
