import MapFolding.ValleyArrangement
import MapFolding.ThreeRayOrders
import MapFolding.BoundaryCapTraversal

/-! Transport wall orders through a capped separator slice. -/


namespace MapFolding.DiagramSeparator

/-- The retained columns of a word in traversal order. -/
def retainedPositions {n : Nat} (keep : Fin (n + 1) → Bool) : List (Fin (n + 1)) :=
  (List.finRange (n + 1)).filter keep

@[simp] theorem mem_retainedPositions {n : Nat} {keep : Fin (n + 1) → Bool} {g : Fin (n + 1)} :
    g ∈ retainedPositions keep ↔ keep g = true := by simp [retainedPositions]

theorem retainedPositions_ordered {n : Nat} (keep : Fin (n + 1) → Bool) :
    (retainedPositions keep).Pairwise (· < ·) := by
  unfold retainedPositions
  apply List.Pairwise.filter
  rw [List.pairwise_iff_getElem]
  intro i j iBound jBound before
  simpa only [Fin.lt_def, List.getElem_finRange, Fin.val_cast] using before

private theorem retainedPositions_no_between {n : Nat} {keep : Fin (n + 1) → Bool}
    {i : Nat} (hi : i + 1 < (retainedPositions keep).length) {g : Fin (n + 1)}
    (left : (retainedPositions keep)[i] < g) (right : g < (retainedPositions keep)[i + 1]) :
    keep g = false := by
  by_contra! mem
  have gm := mem_retainedPositions.mpr (Bool.eq_true_of_not_eq_false mem)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp gm
  have ordered := List.pairwise_iff_getElem.mp (retainedPositions_ordered keep)
  rcases Nat.le_or_ge j i with early | late
  · rcases lt_or_eq_of_le early with before | same
    · exact lt_asymm left (ordered j i hj (by omega) before)
    · subst j
      exact lt_irrefl _ left
  · rcases lt_or_eq_of_le (show i ≤ j from late) with after | same
    · rcases lt_or_eq_of_le (show i + 1 ≤ j from after) with farther | next
      · exact lt_asymm right (ordered (i+1) j hi hj farther)
      · subst j
        exact lt_irrefl _ right
    · subst j
      exact lt_irrefl _ left

/-- Consecutive retained gaps have opposite parity if each omitted
excursion leaves and returns on the same page. -/
theorem retainedPositions_alternate_parity_of_excursions {n : Nat} (keep : Fin (n + 1) → Bool)
    (cuts : ∀ j k : Fin n, j < k →
      keep j.castSucc = true → keep k.succ = true →
      (∀ p : Fin (n + 1), j.castSucc < p → p < k.succ → keep p = false) →
      j.val % 2 = k.val % 2) :
    (retainedPositions keep).IsChain (fun a b => a.val % 2 ≠ b.val % 2) := by
  apply List.isChain_iff_getElem.mpr
  intro i bound
  let a := (retainedPositions keep)[i]'(by omega)
  let b := (retainedPositions keep)[i+1]'bound
  have before : a < b := List.pairwise_iff_getElem.mp (retainedPositions_ordered keep) _ _ (by omega) bound (by omega)
  have ordered : a.val < b.val := before
  have aBound := a.isLt
  have bBound := b.isLt
  change a.val % 2 ≠ b.val % 2
  by_cases step : a.val + 1 = b.val
  · omega
  let j : Fin n := ⟨a.val, by omega⟩
  let k : Fin n := ⟨b.val - 1, by omega⟩
  have jRead : j.castSucc = a := Fin.ext rfl
  have kRead : k.succ = b := Fin.ext (by change b.val - 1 + 1 = b.val; omega)
  have jRetained : keep j.castSucc = true := by
    rw [jRead]
    exact mem_retainedPositions.mp (List.getElem_mem (by omega))
  have kRetained : keep k.succ = true := by
    rw [kRead]
    exact mem_retainedPositions.mp (List.getElem_mem bound)
  have missed (p : Fin (n + 1)) (left : j.castSucc < p) (right : p < k.succ) : keep p = false :=
    by
      apply retainedPositions_no_between bound
      · change a < p
        exact jRead ▸ left
      · change p < b
        exact kRead ▸ right
  have eq := cuts j k (by change a.val < b.val - 1; omega) jRetained kRetained missed
  change a.val % 2 = (b.val - 1) % 2 at eq
  omega


/-- If all transitions into and out of the retained side occur on the
same parity of cut, consecutive retained columns have opposite parity. -/
theorem retainedPositions_alternate_parity {n : Nat} (keep : Fin (n + 1) → Bool)
    (cuts : ∀ j k : Fin n, keep j.castSucc ≠ keep j.succ → keep k.castSucc ≠ keep k.succ →
      j.val % 2 = k.val % 2) :
    (retainedPositions keep).IsChain (fun a b => a.val % 2 ≠ b.val % 2) := by
  apply retainedPositions_alternate_parity_of_excursions keep
  intro j k before jRetained kRetained missed
  have order : j.val < k.val := before
  have jOutside : keep j.succ = false := missed j.succ Fin.castSucc_lt_succ (by
    change j.val + 1 < k.val + 1
    omega)
  have kOutside : keep k.castSucc = false := missed k.castSucc (by
    change j.val < k.val
    exact order) Fin.castSucc_lt_succ
  exact cuts j k (by simp [jRetained, jOutside]) (by simp [kOutside, kRetained])

private theorem parity_of_alternating_index {n : Nat} {xs : List (Fin (n + 1))}
    (alternates : xs.IsChain (fun a b => a.val % 2 ≠ b.val % 2)) (nonempty : 0 < xs.length)
    (i : Nat) (bound : i < xs.length) :
    xs[i].val % 2 = (xs[0].val + i) % 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have previous := ih (by omega)
    have different := List.isChain_iff_getElem.mp alternates i bound
    omega

/-- Two traversals whose retained positions alternate parity have one
uniform parity shift when matched in traversal order. -/
theorem parity_shift_of_matching_retained_positions {n m : Nat}
    {xs : List (Fin (n + 1))} {ys : List (Fin (m + 1))}
    (old : xs.IsChain (fun a b => a.val % 2 ≠ b.val % 2))
    (new : ys.IsChain (fun a b => a.val % 2 ≠ b.val % 2)) (length : xs.length = ys.length) :
    ∃ shift ≤ 1, ∀ (i : Nat) (hi : i < xs.length) (hj : i < ys.length),
      (xs[i].val + shift) % 2 = ys[i].val % 2 := by
  by_cases positive : 0 < xs.length
  · have newPos : 0 < ys.length := length ▸ positive
    let shift := if xs[0].val % 2 = ys[0].val % 2 then 0 else 1
    refine ⟨shift, by dsimp [shift]; split <;> omega, ?_⟩
    intro i hi hj
    have oldParity := parity_of_alternating_index old positive i hi
    have newParity := parity_of_alternating_index new newPos i hj
    dsimp [shift]
    split <;> omega
  · exact ⟨0, by omega, fun _ hi _ => False.elim (by omega)⟩

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

private noncomputable def positionEnum {n : Nat} (keep : Fin (n + 1) → Bool) :
    Fin (retainedPositions keep).length ≃ {g : Fin (n + 1) // keep g = true} := by
  classical
  apply Equiv.ofBijective (fun i => ⟨(retainedPositions keep).get i,
    mem_retainedPositions.mp (List.get_mem _ _)⟩)
  refine ⟨?_, ?_⟩
  · intro i k equal
    have distinct : (retainedPositions keep).Nodup :=
      (retainedPositions_ordered keep).imp (fun h => ne_of_lt h)
    exact distinct.injective_get (congrArg Subtype.val equal)
  · intro ⟨g, mem⟩
    obtain ⟨i, read⟩ := List.mem_iff_get.mp (mem_retainedPositions.mpr mem)
    exact ⟨i, Subtype.ext read⟩

private theorem positionEnum_comparison {n : Nat} (keep : Fin (n + 1) → Bool)
    (i j : Fin (retainedPositions keep).length) : (positionEnum keep i).val < (positionEnum keep j).val ↔ i < j := by
  have ordered := List.pairwise_iff_get.mp (retainedPositions_ordered keep)
  change (retainedPositions keep).get i < (retainedPositions keep).get j ↔ i < j
  refine ⟨fun lt => ?_, ordered i j⟩
  rcases lt_trichotomy i j with before | equal | after
  · exact before
  · exact (lt_irrefl _ (equal ▸ lt)).elim
  · exact (lt_asymm lt (ordered j i after)).elim

/-- Matching the filtered column lists yields a bijection between
retained indices, preserving traversal order and the datum relation. -/
theorem exists_retainedPositionEquiv {n m : Nat} {α β : Type}
    {keep : Fin (n + 1) → Bool} {kept : Fin (m + 1) → Bool}
    {f : Fin (n + 1) → α} {g : Fin (m + 1) → β} {rel : α → β → Prop}
    (same : List.Forall₂ rel ((retainedPositions keep).map f) ((retainedPositions kept).map g)) :
    ∃ e : {i : Fin (n + 1) // keep i = true} ≃ {j : Fin (m + 1) // kept j = true},
      (∀ i j, (e i).val < (e j).val ↔ i.val < j.val) ∧
      ∀ i, rel (f i.val) (g (e i).val) := by
  have length : (retainedPositions keep).length = (retainedPositions kept).length := by
    simpa only [List.length_map] using same.length_eq
  let e := ((positionEnum keep).symm.trans (finCongr length)).trans (positionEnum kept)
  refine ⟨e, ?_, ?_⟩
  · intro i j
    obtain ⟨a, rfl⟩ := (positionEnum keep).surjective i
    obtain ⟨b, rfl⟩ := (positionEnum keep).surjective j
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, positionEnum_comparison]
    rfl
  · intro i
    obtain ⟨k, rfl⟩ := (positionEnum keep).surjective i
    have oldBound : k.val < ((retainedPositions keep).map f).length := by
      simpa only [List.length_map] using k.isLt
    have newBound : k.val < ((retainedPositions kept).map g).length := by
      simpa only [List.length_map, ← length] using k.isLt
    have eq := same.get oldBound newBound
    change rel (((retainedPositions keep).map f)[k.val]'oldBound)
      (((retainedPositions kept).map g)[k.val]'newBound) at eq
    rw [List.getElem_map, List.getElem_map] at eq
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact eq

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayDiagram.Segment ComponentAssembly StackAssembly

/-- The retained columns on either side of a checked separator
alternate in parity when read in traversal order. -/
theorem retainedPositions_separator_alternate {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (side : Bool) :
    (retainedPositions (fun g => rightBlock x line g == side)).IsChain (fun a b => a.val % 2 ≠ b.val % 2) := by
  apply retainedPositions_alternate_parity
  intro j k jToggle kToggle
  have jJoins : joinsBlocks (rightBlock x line) j := fun equal => jToggle (by rw [equal])
  have kJoins : joinsBlocks (rightBlock x line) k := fun equal => kToggle (by rw [equal])
  obtain ⟨jRay, jLine⟩ := separator.joinsBlocks_iff.mp jJoins
  obtain ⟨kRay, kLine⟩ := separator.joinsBlocks_iff.mp kJoins
  exact (RayStationStack.aligned_agree order injective (fun {_ _} => stations) checked jRay kRay
    (jLine.trans kLine.symm)).2

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment RayMatching

private theorem columnData_append (a b : List Run) :
    columnData (a ++ b) = columnData a ++ columnData b := by
  simp only [columnData, Segment.height, all_traversalData, List.flatMap_append]

private theorem columnData_singleton_bounds {r : Run} (order : r.wellOrdered = true)
    {d : Nat × Nat × Nat} (mem : d ∈ columnData [r]) :
    r.left ≤ min d.2.1 d.2.2 ∧ min d.2.1 d.2.2 < max d.2.1 d.2.2 ∧ max d.2.1 d.2.2 ≤ r.right := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
  have source := List.mem_singleton.mp s.runMem
  have ordered : [r].all Run.wellOrdered = true := by simp [order]
  obtain ⟨left, right⟩ := traversalEndpoints_extrema_of_ordered ordered s
  change r.left ≤ min s.traversalEndpoints.1 s.traversalEndpoints.2 ∧
    min s.traversalEndpoints.1 s.traversalEndpoints.2 < max s.traversalEndpoints.1 s.traversalEndpoints.2 ∧
    max s.traversalEndpoints.1 s.traversalEndpoints.2 ≤ r.right
  rw [left, right]
  have ends := s.run.segment_endpoints_mem s.segmentMem
  have ord : s.run.wellOrdered = true := source.symm ▸ order
  have lo := (s.run.point_between_edges ord ends.1).1
  have hi := (s.run.point_between_edges ord ends.2).2
  rw [source] at lo hi
  exact ⟨lo, s.run.segment_lt ord s.segmentMem, hi⟩

/-- The left slice retains exactly the column data of the old gaps on
the left of the separator, in their original traversal order. -/
theorem columnData_leftSlice {runs : List Run} {line : Nat}
    (ordered : runs.all Run.wellOrdered = true) (separator : IsSeparator runs line) :
    columnData (slice runs 0 line) =
      (columnData runs).filter (fun d => max d.2.1 d.2.2 ≤ line) := by
  let keep (d : Nat × Nat × Nat) : Bool := max d.2.1 d.2.2 ≤ line
  change columnData (slice runs 0 line) = (columnData runs).filter keep
  induction runs with
  | nil => rfl
  | cons r rest ih =>
    have ord := List.all_eq_true.mp ordered r List.mem_cons_self
    have tail := ih (List.all_eq_true.mpr fun s sm => List.all_eq_true.mp ordered s (List.mem_cons_of_mem _ sm))
      (fun s sm => separator s (List.mem_cons_of_mem _ sm))
    have splitSlice : slice (r :: rest) 0 line = slice [r] 0 line ++ slice rest 0 line := by
      change slice ([r] ++ rest) 0 line = _
      simp only [slice, List.filter_append, List.map_append]
    have orig : columnData (r :: rest) = columnData [r] ++ columnData rest := columnData_append [r] rest
    rw [splitSlice, columnData_append, orig, List.filter_append, tail]
    congr 1
    by_cases left : r.left < line
    · have width : r.left < r.right := by
        have nonempty := r.start_ne_finish ord
        unfold Run.left Run.right
        omega
      have positive : max 0 r.left < min line r.right := by omega
      have clipped : slice [r] 0 line = [r.clipped 0 line] := by
        simp only [slice, List.filter_cons, positive, decide_true, ite_true, List.filter_nil, List.map_cons, List.map_nil]
      rw [clipped]
      by_cases inside : r.right ≤ line
      · rw [r.clipped_eq_self_of_bounds ord ⟨Nat.zero_le _, inside⟩]
        symm
        exact List.filter_eq_self.mpr (fun d dm =>
          decide_eq_true ((columnData_singleton_bounds ord dm).2.2.trans inside))
      · have cross : r.left < line ∧ line < r.right := ⟨left, Nat.lt_of_not_ge inside⟩
        obtain ⟨color, marking⟩ := markAt_of_separator_crossing separator List.mem_cons_self cross
        have ⟨_, read⟩ := read_of_crossing_marker (pre := []) (post := []) ord (le_refl r.right) cross marking
        have trimmed (d : Nat × Nat × Nat) (mem : d ∈ columnData [r.clipped 0 line]) : keep d = true :=
          decide_eq_true ((columnData_singleton_bounds (r.clipped_ordered ord positive) mem).2.2.trans
            ((r.clipped_bounds positive).2.1.trans_le (min_le_left _ _)))
        have otherPositive : max line r.left < min r.right r.right := by omega
        have outside (d : Nat × Nat × Nat) (mem : d ∈ columnData [r.clipped line r.right]) : keep d = false := by
          obtain ⟨lower, strict, _⟩ := columnData_singleton_bounds (r.clipped_ordered ord otherPositive) mem
          have lower := ((r.clipped_bounds otherPositive).1 ▸ lower)
          have strictRight := ((le_max_left line r.left).trans lower).trans_lt strict
          exact decide_eq_false strictRight.not_ge
        change columnData [r] =
          columnData [r.clipped (if r.forward then 0 else line) (if r.forward then line else r.right)] ++
          columnData [r.clipped (if r.forward then line else 0) (if r.forward then r.right else line)] at read
        cases heading : r.forward
        · simp only [heading, Bool.false_eq_true, ite_false] at read
          change columnData [r] = columnData [r.clipped line r.right] ++ columnData [r.clipped 0 line] at read
          rw [read, List.filter_append, List.filter_eq_nil_iff.mpr (fun d dm yes => Bool.false_ne_true ((outside d dm).symm.trans yes)),
            List.filter_eq_self.mpr trimmed, List.nil_append]
        · simp only [heading, ite_true] at read
          change columnData [r] = columnData [r.clipped 0 line] ++ columnData [r.clipped line r.right] at read
          rw [read, List.filter_append, List.filter_eq_nil_iff.mpr (fun d dm yes => Bool.false_ne_true ((outside d dm).symm.trans yes)),
            List.filter_eq_self.mpr trimmed, List.append_nil]
    · have rejected : ¬ max 0 r.left < min line r.right := by omega
      have none : slice [r] 0 line = [] := by
        simp only [slice, List.filter_cons, rejected, decide_false, Bool.false_eq_true, ite_false, List.filter_nil, List.map_nil]
      rw [none]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro d dm kept
      have ⟨lower, strict, _⟩ := columnData_singleton_bounds ord dm
      have bound : max d.2.1 d.2.2 ≤ line := of_decide_eq_true kept
      omega

/-- Clip the right endpoints of an oriented column datum. -/
def clipDatumRight (line : Nat) (d : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (d.1, min line d.2.1, min line d.2.2)

/-- When a cut shortens only unmarked runs, the retained columns
meet the open left half, with endpoints clipped at the cut. -/
theorem columnData_leftSlice_of_unmarked_crossings {runs : List Run} {line : Nat}
    (ordered : runs.all Run.wellOrdered = true)
    (separated : ∀ r ∈ runs, r.marks ≠ [] → ∀ a b, (a, b) ∈ r.segments → ¬ (a < line ∧ line < b)) :
    columnData (slice runs 0 line) =
      ((columnData runs).filter (fun d => min d.2.1 d.2.2 < line)).map (clipDatumRight line) := by
  induction runs with
  | nil => rfl
  | cons r tail ih =>
    have ord := List.all_eq_true.mp ordered r List.mem_cons_self
    have tailOrder := List.all_eq_true.mpr
      (fun s sm => List.all_eq_true.mp ordered s (List.mem_cons_of_mem r sm))
    have tailData := ih tailOrder (fun s sm => separated s (List.mem_cons_of_mem r sm))
    have splitSlice : slice (r :: tail) 0 line = slice [r] 0 line ++ slice tail 0 line := by
      change slice ([r] ++ tail) 0 line = _
      simp only [slice, List.filter_append, List.map_append]
    have orig : columnData (r :: tail) = columnData [r] ++ columnData tail := columnData_append [r] tail
    rw [splitSlice, columnData_append, orig, List.filter_append, List.map_append, tailData]
    congr 1
    by_cases marks : r.marks = []
    · have data : columnData [r] = [(r.height, r.start, r.finish)] := by
        simp [columnData, Segment.height, all_traversalData, Run.points, marks]
      have width : r.left < r.right := by
        have ne := r.start_ne_finish ord
        unfold Run.left Run.right
        omega
      rw [data]
      by_cases left : r.left < line
      · have positive : max 0 r.left < min line r.right := by omega
        have kept : slice [r] 0 line = [r.clipped 0 line] := by
          simp only [slice, List.filter_cons, positive, decide_true, ite_true, List.filter_nil,
            List.map_cons, List.map_nil]
        have trimmed : columnData [r.clipped 0 line] =
            [(r.height, (r.clipped 0 line).start, (r.clipped 0 line).finish)] := by
          simp [columnData, Segment.height, all_traversalData, Run.points, marks]
        have atLeft : decide (min r.start r.finish < line) = true := decide_eq_true left
        rw [kept, trimmed]
        simp only [List.filter_cons, atLeft, ite_true, List.filter_nil, List.map_cons, List.map_nil]
        cases dir : r.forward
        · have down : r.finish ≤ r.start := by simpa [Run.forward, Nat.not_lt] using dir
          have bound : r.finish ≤ line := by
            simpa only [Run.left, min_eq_right down] using left.le
          simp [Run.clipped, clipDatumRight, dir, Run.left, Run.right, min_eq_right down,
            max_eq_left down, bound]
        · have up : r.start ≤ r.finish := (of_decide_eq_true dir : r.start < r.finish).le
          have bound : r.start ≤ line := by
            simpa only [Run.left, min_eq_left up] using left.le
          simp [Run.clipped, clipDatumRight, dir, Run.left, Run.right, min_eq_left up,
            max_eq_right up, bound]
      · have rejected : ¬ max 0 r.left < min line r.right := by omega
        have atRight : decide (min r.start r.finish < line) = false := decide_eq_false left
        have empty : slice [r] 0 line = [] := by
          simp only [slice, List.filter_cons, rejected, decide_false, Bool.false_eq_true,
            ite_false, List.filter_nil, List.map_nil]
        simp only [empty, List.filter_cons, atRight, Bool.false_eq_true, ite_false,
          List.filter_nil, List.map_nil]
        rfl
    · have separator : IsSeparator [r] line := by
        intro s sm a b seg
        rw [List.mem_singleton.mp sm] at seg
        exact separated r List.mem_cons_self marks a b seg
      have test (d : Nat × Nat × Nat) (dm : d ∈ columnData [r]) :
          min d.2.1 d.2.2 < line ↔ max d.2.1 d.2.2 ≤ line := by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp dm
        have endpoints := traversalEndpoints_extrema_of_ordered (show [r].all Run.wellOrdered = true by simp [ord]) s
        have sOrd : s.run.wellOrdered = true := by rw [List.mem_singleton.mp s.runMem]; exact ord
        change min s.traversalEndpoints.1 s.traversalEndpoints.2 < line ↔
          max s.traversalEndpoints.1 s.traversalEndpoints.2 ≤ line
        rw [endpoints.1, endpoints.2]
        exact ⟨fun before => Nat.not_lt.mp (fun after =>
          separator s.run s.runMem s.left s.right s.segmentMem ⟨before, after⟩),
          fun after => (s.run.segment_lt sOrd s.segmentMem).trans_le after⟩
      have filters : ((columnData [r]).filter fun d => min d.2.1 d.2.2 < line) =
          ((columnData [r]).filter fun d => max d.2.1 d.2.2 ≤ line) := by
        apply List.filter_congr
        intro d dm
        exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using test d dm)
      rw [columnData_leftSlice (by simp [ord]) separator, filters]
      symm
      conv_rhs => rw [← List.map_id ((columnData [r]).filter fun d => max d.2.1 d.2.2 ≤ line)]
      apply List.map_congr_left
      rintro ⟨h, a, b⟩ mem
      have bound : max a b ≤ line := of_decide_eq_true (List.mem_filter.mp mem).2
      simp [clipDatumRight, min_eq_right ((le_max_left a b).trans bound),
        min_eq_right ((le_max_right a b).trans bound)]


/-- At a cut that can shorten one unmarked run, retain exactly the
columns that meet the open left half. Their retained endpoints are
clipped at the cut. -/
theorem columnData_leftSlice_of_one_unmarked {runs : List Run} {line : Nat} {root : Run}
    (ordered : runs.all Run.wellOrdered = true) (unmarked : root.marks = [])
    (separated : ∀ r ∈ runs, r ≠ root → ∀ a b, (a, b) ∈ r.segments → ¬ (a < line ∧ line < b)) :
    columnData (slice runs 0 line) =
      ((columnData runs).filter (fun d => min d.2.1 d.2.2 < line)).map (clipDatumRight line) :=
  columnData_leftSlice_of_unmarked_crossings ordered
    (fun r rm marks => separated r rm fun same => marks (same.symm ▸ unmarked))


end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

/-- Omitting all cap columns from the capped drawing gives exactly the
same column sequence as staggering the original slice. -/
theorem columnData_insertBoundaryCaps_filter {core : List Run} {line top : Nat}
    (bound : ∀ r ∈ core, r.height ≤ top) (far : Run → Nat) :
    (columnData (insertBoundaryCaps line top far core)).filter (fun d => d.1 ≤ top) =
      columnData (core.map (fun r => r.moveRightBoundary line (boundaryPortX line top r))) := by
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let cap (r : Run) := boundaryCap line top (far r) r
  let keep (d : Nat × Nat × Nat) : Bool := d.1 ≤ top
  change (columnData (insertBoundaryCaps line top far core)).filter keep = columnData (core.map move)
  have stays (r : Run) (height : r.height ≤ top) :
      (columnData [move r]).filter keep = columnData [move r] := by
    apply List.filter_eq_self.mpr
    intro d dm
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp dm
    have same := List.mem_singleton.mp s.runMem
    change decide (s.run.height ≤ top) = true
    rw [same]
    exact decide_eq_true height
  have removed (r : Run) :
      (columnData [cap r]).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d dm yes
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp dm
    have same := List.mem_singleton.mp s.runMem
    have below : s.run.height ≤ top := of_decide_eq_true yes
    have capHeight : (cap r).height = boundaryCapHeight top r := by
      unfold cap boundaryCap
      split <;> rfl
    rw [same, capHeight] at below
    unfold boundaryCapHeight at below
    omega
  induction core with
  | nil => rfl
  | cons r tail ih =>
    have rest := ih (fun s sm => bound s (List.mem_cons_of_mem _ sm))
    have expanded : insertBoundaryCaps line top far (r :: tail) =
        expandBoundaryRun line top far r ++ insertBoundaryCaps line top far tail := rfl
    rw [expanded, columnData_append, List.filter_append, rest]
    change _ = columnData ([move r] ++ tail.map move)
    rw [columnData_append]
    congr 1
    have staysR := stays r (bound r List.mem_cons_self)
    have removesR := removed r
    by_cases touch : r.right = line
    · cases heading : r.forward
      · have eq : expandBoundaryRun line top far r = [cap r] ++ [move r] := by
          simp [expandBoundaryRun, touch, heading, cap, move]
        rw [eq, columnData_append, List.filter_append, removesR, staysR, List.nil_append]
      · have eq : expandBoundaryRun line top far r = [move r] ++ [cap r] := by
          simp [expandBoundaryRun, touch, heading, cap, move]
        rw [eq, columnData_append, List.filter_append, staysR, removesR, List.append_nil]
    · have eq : expandBoundaryRun line top far r = [move r] := by simp [expandBoundaryRun, touch, move]
      exact eq.symm ▸ staysR

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayDiagram.Segment ComponentAssembly

/-- Capping the left slice preserves the order of the retained columns
and extends only their clipped boundary endpoints. -/
theorem columnData_capLeftSlice_retained {runs : List Run} {line top : Nat}
    (checked : check runs = true) (separator : IsSeparator runs line)
    (bounded : ∀ r ∈ runs, r.height ≤ top) :
    List.Forall₂ StaggeredColumnData ((columnData runs).filter fun d => max d.2.1 d.2.2 ≤ line)
      ((columnData (capLeftSlice runs line top)).filter fun d => d.1 ≤ top) := by
  let core := slice runs 0 line
  have heights (r : Run) (rm : r ∈ core) : r.height ≤ top := by
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    simpa only [Run.clipped_height] using bounded s sm
  unfold capLeftSlice
  rw [columnData_insertBoundaryCaps_filter heights, ← columnData_leftSlice (ordered_of_check checked) separator]
  have zero : IsSeparator runs 0 := by intro r rm a b seg cross; omega
  have valid := (RunConditions.of_check checked).slice zero separator
  apply staggeredColumnData_of_move valid.ordered
  · intro r rm
    obtain ⟨s, _, positive, rfl⟩ := mem_slice.mp rm
    exact (Run.clipped_bounds positive).2.1.trans_le (min_le_left _ _)
  · intro r _
    unfold boundaryPortX
    omega

def gapDatum {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Gap w) :
    Nat × Nat × Nat := (h (gapRun w g), x g.castSucc, x g.succ)

private theorem indexed_columnData {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) :
    columnData (drawWord x h) = (List.finRange (w.length + 1)).map (gapDatum x h) :=
  (Segment.all_traversalData _).trans (drawWord_traversalData order)

private theorem datum_right_endpoint {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (g : Gap w) :
    max (gapDatum x h g).2.1 (gapDatum x h g).2.2 = x (gapRight w g) := by
  have width := order.gaps g
  cases heading : goingRight w g.val <;>
    simp only [gapDatum, gapLeft, gapRight, heading, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · exact max_eq_left width.le
  · exact max_eq_right width.le

private theorem datum_left_endpoint {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (g : Gap w) :
    min (gapDatum x h g).2.1 (gapDatum x h g).2.2 = x (gapLeft w g) := by
  have width := order.gaps g
  cases heading : goingRight w g.val <;>
    simp only [gapDatum, gapLeft, gapRight, heading, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · exact min_eq_right width.le
  · exact min_eq_left width.le

private theorem retained_columnData {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {line : Nat} (separator : DiagramSeparator x line) :
    (columnData (drawWord x h)).filter (fun d => max d.2.1 d.2.2 ≤ line) =
      (retainedPositions (fun g => !rightBlock x line g)).map (gapDatum x h) := by
  rw [indexed_columnData order, List.filter_map]
  unfold retainedPositions
  congr 1
  apply List.filter_congr
  intro g _
  change decide (max (gapDatum x h g).2.1 (gapDatum x h g).2.2 ≤ line) = !rightBlock x line g
  rw [datum_right_endpoint order]
  have together := separator.separated g
  have width := order.gaps g
  apply Bool.eq_iff_iff.mpr
  simp only [rightBlock, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Read the clipped left slice in the original word's traversal order. -/
theorem indexed_columnData_leftSlice_of_one_unmarked {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat} {root : Run}
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    (unmarked : root.marks = [])
    (separated : ∀ r ∈ drawWord x h, r ≠ root → ∀ a b, (a, b) ∈ r.segments → ¬ (a < line ∧ line < b)) :
    columnData (slice (drawWord x h) 0 line) =
      (retainedPositions (fun p => !rightBlock x line p)).map (clipDatumRight line ∘ gapDatum x h) := by
  rw [columnData_leftSlice_of_one_unmarked (ordered_of_check checked) unmarked separated,
    indexed_columnData order, List.filter_map, List.map_map]
  unfold retainedPositions
  congr 1
  apply List.filter_congr
  intro p _
  change decide (min (gapDatum x h p).2.1 (gapDatum x h p).2.2 < line) = !rightBlock x line p
  rw [datum_left_endpoint order, rightBlock]
  apply Bool.eq_iff_iff.mpr
  simp

/-- Reflecting the traversal to normalize its initial heading changes
the two endpoints of each indexed datum by the same coordinate map. -/
def normalizeDatum (raw : List Run) (bound : Nat) (d : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if (raw.head?.map Run.forward).getD false then d else (d.1, bound - d.2.1, bound - d.2.2)

private theorem normalizeDatum_involutive_on {raw : List Run} {bound : Nat}
    (within : ∀ r ∈ raw, ∀ x ∈ r.points, x ≤ bound) {d : Nat × Nat × Nat} (mem : d ∈ columnData raw) :
    normalizeDatum raw bound (normalizeDatum raw bound d) = d := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
  obtain ⟨start, finish⟩ := s.run.segment_endpoints_mem s.segmentMem
  have lo := within s.run s.runMem s.left start
  have hi := within s.run s.runMem s.right finish
  have p : s.traversalEndpoints.1 ≤ bound := by cases heading : s.run.forward <;> simp [traversalEndpoints, heading, lo, hi]
  have q : s.traversalEndpoints.2 ≤ bound := by cases heading : s.run.forward <;> simp [traversalEndpoints, heading, lo, hi]
  unfold normalizeDatum
  split
  · rfl
  · change (s.height, bound - (bound - s.traversalEndpoints.1),
      bound - (bound - s.traversalEndpoints.2)) = (s.height, s.traversalEndpoints)
    rw [show bound - (bound - s.traversalEndpoints.1) = s.traversalEndpoints.1 by omega,
      show bound - (bound - s.traversalEndpoints.2) = s.traversalEndpoints.2 by omega]

private theorem columnData_before_normalize {raw : List Run} {bound : Nat}
    (within : ∀ r ∈ raw, ∀ x ∈ r.points, x ≤ bound) {v : List Junction} {xs : WordPoint v → Nat}
    {hs : RunIndex v → Nat} (order : WordDrawingOrder xs hs) (draw : drawWord xs hs = orientRight raw bound) :
    columnData raw = (List.finRange (v.length + 1)).map (normalizeDatum raw bound ∘ gapDatum xs hs) := by
  have norm : columnData (drawWord xs hs) = (columnData raw).map (normalizeDatum raw bound) := by
    rw [draw]
    let coord := if (raw.head?.map Run.forward).getD false then id else (fun x => bound - x)
    calc
      _ = (columnData raw).map (fun (h,p,q) => (h,coord p,coord q)) := orientRight_traversalData raw bound
      _ = _ := by
        apply List.map_congr_left
        rintro ⟨h,p,q⟩ _
        by_cases heads : (raw.head?.map Run.forward).getD false = true <;>
          simp [coord, normalizeDatum, heads]
  rw [← List.map_map, ← indexed_columnData order, norm, List.map_map]
  conv_lhs => rw [← List.map_id (columnData raw)]
  apply List.map_congr_left
  intro d dm
  exact (normalizeDatum_involutive_on within dm).symm

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayDiagram.Segment ComponentAssembly

@[simp] theorem normalizeDatum_height (raw : List Run) (bound : Nat) (d : Nat × Nat × Nat) :
    (normalizeDatum raw bound d).1 = d.1 := by
  unfold normalizeDatum
  split <;> rfl

/-- Match the original left gaps to the retained gaps of the
normalized capped drawing, preserving traversal order and geometry. -/
theorem exists_capLeftSlice_columnMatch {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line top bound : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (separator : DiagramSeparator x line)
    (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (ord : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight (capLeftSlice (drawWord x h) line top) bound)
    (within : ∀ r ∈ capLeftSlice (drawWord x h) line top, ∀ t ∈ r.points, t ≤ bound) :
    let raw := capLeftSlice (drawWord x h) line top
    ∃ map : {g : Gap w // !rightBlock x line g = true} ≃
      {g : Gap v // decide (hs (gapRun v g) ≤ top) = true},
      (∀ g k, (map g).val < (map k).val ↔ g.val < k.val) ∧
      ∀ g, StaggeredColumnData (gapDatum x h g.val)
        (normalizeDatum raw bound (gapDatum xs hs (map g).val)) := by
  have data := columnData_capLeftSlice_retained checked (separator.isSeparator order injective) bounded
  rw [retained_columnData order separator, columnData_before_normalize within ord draw, List.filter_map] at data
  let raw := capLeftSlice (drawWord x h) line top
  have target : ((List.finRange (v.length+1)).filter
      ((fun d : Nat × Nat × Nat => decide (d.1 ≤ top)) ∘ (normalizeDatum raw bound ∘ gapDatum xs hs))) =
      retainedPositions (fun g => decide (hs (gapRun v g) ≤ top)) := by
    unfold retainedPositions
    apply List.filter_congr
    intro g _
    simp [Function.comp_apply, gapDatum]
  change List.Forall₂ StaggeredColumnData _ (((List.finRange (v.length+1)).filter
    ((fun d : Nat × Nat × Nat => decide (d.1 ≤ top)) ∘ (normalizeDatum raw bound ∘ gapDatum xs hs))).map _) at data
  rw [target] at data
  exact exists_retainedPositionEquiv data

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate StackAssembly TunnelInsertion ComponentAssembly

/-- The correspondence needed to transfer the order of a capped slice.
Retained junctions keep their letters and can shift parity uniformly.
Each old port meets a cap that encloses the retained tunnels. -/
structure CappedSideCorrespondence {w v : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (line : Nat) (side : Bool) (xs : WordPoint v → Nat) (hs : RunIndex v → Nat) where
  image : Gap w → Gap v
  columns : Finset (Gap v)
  inSide : ∀ g ∈ sideColumns x line side, image g ∈ columns
  injective : Set.InjOn image (sideColumns x line side : Set (Gap w))
  parityShift : Nat
  headingFlip : Bool
  parity : ∀ g ∈ sideColumns x line side, (g.val + parityShift) % 2 = (image g).val % 2
  direction : ∀ g ∈ sideColumns x line side, goingRight w g.val = (goingRight v (image g).val ^^ headingFlip)
  overlap : ∀ g k, g ∈ sideColumns x line side → k ∈ sideColumns x line side → GapOverlap x g k →
    GapOverlap xs (image g) (image k)
  height : ∀ g ∈ sideColumns x line side, hs (gapRun v (image g)) = h (gapRun w g)
  retained : ∀ j, RetainedCut (sideColumns x line side) j →
    ∃ k : Fin v.length, image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ w.get j = v.get k
  port : ∀ j, joinsBlocks (rightBlock x line) j →
    ∀ p ∈ sideColumns x line side, (p = j.castSucc ∨ p = j.succ) →
      ∃ (k : Fin v.length) (cap : Gap v),
        cap ∉ columns ∧ IncidentCut columns cap k ∧ portColumn cap k = image p ∧
        (j.val + parityShift) % 2 = k.val % 2 ∧
        ∀ q ∈ columns, GapOverlap xs q cap ∧ hs (gapRun v q) < hs (gapRun v cap)

namespace CappedSideCorrespondence

variable {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
  {line : Nat} {side : Bool} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}

def cappedFirst (c : CappedSideCorrespondence x h line side xs hs) (first : Bool) : Bool :=
  first ^^ decide (c.parityShift % 2 = 1) ^^ c.headingFlip

private theorem phase (c : CappedSideCorrespondence x h line side xs hs) (first : Bool)
    (g : Gap w) (mem : g ∈ sideColumns x line side) :
    tunnelPhase first w.get g = tunnelPhase (c.cappedFirst first) v.get (c.image g) := by
  rw [tunnelPhase_eq_ray_direction, tunnelPhase_eq_ray_direction, c.direction g mem]
  have parity := c.parity g mem
  have even : decide (g.val % 2 = 0) =
      (decide ((c.image g).val % 2 = 0) ^^ decide (c.parityShift % 2 = 1)) := by
    by_cases a : g.val % 2 = 0 <;> by_cases b : (c.image g).val % 2 = 0 <;>
      by_cases t : c.parityShift % 2 = 1 <;> simp [a,b,t] <;> omega
  rw [even]
  simp [cappedFirst, Bool.xor_comm, Bool.xor_left_comm]

/-- A compatible order for the normalized capped word supplies an
exposed partial order on the corresponding side of the original cut. -/
theorem exists_sideWallOrder (c : CappedSideCorrespondence x h line side xs hs) (first : Bool)
    (layout : TunnelWallOrder (c.cappedFirst first) v.get) (nesting : RespectsTunnelNesting layout xs hs) :
    Nonempty (SideWallOrder x line h first side) := by
  let restricted := PartialWallOrder.restrict layout c.columns
  refine ⟨transferSideWallOrderWithParity restricted c.parityShift c.image c.inSide c.injective ?_ ?_ ?_⟩
  · intro g k gm km overlap below
    have inside := nesting (c.image g) (c.image k) (by rwa [c.height g gm, c.height k km])
      (c.overlap g k gm km overlap)
    exact inside
  · intro j kept
    obtain ⟨k, left, right, label⟩ := c.retained j kept
    refine ⟨k,left,right,label,?_,?_⟩
    · have page := c.parity j.castSucc kept.1
      rwa [left] at page
    · have same := c.phase first j.castSucc kept.1
      rwa [left] at same
  · intro j crosses p mem neighbor a
    obtain ⟨k, cap, absent, incident, endpoint, parity, overlap⟩ := c.port j crosses p mem neighbor
    rw [parity, ← endpoint]
    exact PartialWallOrder.exposed_of_link_to_enclosing_tunnel layout absent incident
      (fun q qm => (overlap q qm).elim (fun ov lo => nesting q cap lo ov)) a

end CappedSideCorrespondence

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

private def selectedIndices (start : Nat) : List Bool → List Nat
  | [] => []
  | bit :: more => if bit then start :: selectedIndices (start + 1) more else selectedIndices (start + 1) more

private theorem selectedIndices_append (start : Nat) (as bs : List Bool) :
    selectedIndices start (as ++ bs) =
      selectedIndices start as ++ selectedIndices (start + as.length) bs := by
  induction as generalizing start with
  | nil => simp [selectedIndices]
  | cons a as ih =>
    cases a <;> simp [selectedIndices, ih, Nat.add_left_comm, Nat.add_comm]

private theorem selectedIndices_replicate (start n : Nat) (value : Bool) :
    selectedIndices start (List.replicate n value) = if value then List.range' start n else [] := by
  induction n generalizing start with
  | zero => cases value <;> rfl
  | succ n ih =>
    cases value <;> simp [List.replicate_succ, selectedIndices, ih, List.range'_succ]

private theorem selectedIndices_head_range' (start n : Nat) :
    (List.range' start (n+1)).head? = some start := by simp [List.range'_succ]

private theorem selectedIndices_last_range' (start n : Nat) :
    (List.range' start (n+1)).getLast? = some (start+n) := by
  induction n generalizing start with
  | zero => simp [List.range'_succ]
  | succ n ih =>
    rw [List.range'_succ]
    have mem : (start + 1) + n ∈ (List.range' (start+1) (n+1)).getLast? := by simp [ih]
    have last := List.mem_getLast?_cons (y := start) mem
    rw [show start + (n+1) = (start+1) + n by omega]
    simpa using last

/-- A positive block of retained columns and its optional cap columns. -/
private structure CapBlock where
  leading : Bool
  marks : Nat
  trailing : Bool

private def CapBlock.mask (b : CapBlock) : List Bool :=
  List.replicate b.leading.toNat false ++ List.replicate (b.marks + 1) true ++ List.replicate b.trailing.toNat false

private theorem selectedIndices_capBlock (base : Nat) (b : CapBlock) :
    selectedIndices base b.mask = List.range' (base + b.leading.toNat) (b.marks + 1) := by
  simp [CapBlock.mask, selectedIndices_append, selectedIndices_replicate]

private theorem capBlock_selected_head (base : Nat) (b : CapBlock) (rest : List CapBlock) :
    (selectedIndices base ((b :: rest).flatMap CapBlock.mask)).head? = some (base + b.leading.toNat) := by
  rw [List.flatMap_cons, selectedIndices_append, selectedIndices_capBlock, List.range'_succ]
  rfl

private theorem capBlock_mask_parity (blocks : List CapBlock)
    (connects : blocks.IsChain (fun a b => a.trailing = b.leading)) (base : Nat) :
    (selectedIndices base (blocks.flatMap CapBlock.mask)).IsChain (fun a b => a % 2 ≠ b % 2) := by
  induction blocks generalizing base with
  | nil => simp [selectedIndices]
  | cons b rest ih =>
    have tail := ih connects.tail (base + b.mask.length)
    rw [List.flatMap_cons, selectedIndices_append, selectedIndices_capBlock]
    refine List.IsChain.append ?_ tail ?_
    · apply List.isChain_iff_getElem.mpr
      intro i valid
      simp only [List.getElem_range'_1]
      omega
    · intro x xm y ym
      rw [selectedIndices_last_range'] at xm
      have firstEnd : x = base + b.leading.toNat + b.marks := by simpa [eq_comm] using xm
      cases rest with
      | nil => simp [selectedIndices] at ym
      | cons c tail =>
        rw [capBlock_selected_head] at ym
        have secondStart : y = (base + b.mask.length) + c.leading.toNat := by simpa [eq_comm] using ym
        have same := (List.isChain_cons_cons.mp connects).1
        have size : b.mask.length = b.leading.toNat + b.marks + 1 + b.trailing.toNat := by
          simp [CapBlock.mask, Nat.add_assoc]
        rw [firstEnd,secondStart,size, ← same]
        omega

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

private theorem selectedIndices_finRange {n : Nat} (keep : Fin n → Bool) (offset : Nat) :
    selectedIndices offset ((List.finRange n).map keep) =
      ((List.finRange n).filter keep).map (fun g => offset + g.val) := by
  induction n generalizing offset with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ]
    have tail := ih (keep ∘ Fin.succ) (offset + 1)
    have same :
        (((List.finRange n).map Fin.succ).filter keep).map (fun g => offset + g.val) =
          ((List.finRange n).filter (keep ∘ Fin.succ)).map (fun g => offset + 1 + g.val) := by
      rw [List.filter_map, List.map_map]
      apply List.map_congr_left
      intro g _
      change offset + (g.val + 1) = offset + 1 + g.val
      omega
    cases head : keep 0 <;>
      simp only [List.map_cons, List.map_map, selectedIndices, head, List.filter_cons,
        Bool.false_eq_true, ite_false, ite_true, same, Fin.val_zero, Nat.add_zero, tail]

private theorem mask_singleton {r : Run} (top : Nat) :
    (columnData [r]).map (fun d => decide (d.1 ≤ top)) =
      List.replicate (r.marks.length + 1) (decide (r.height ≤ top)) := by
  simp only [columnData, Segment.height, all_traversalData, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_map]
  show ((r.points.zip r.points.tail).map (Function.const _ (decide (r.height ≤ top)))) = _
  rw [List.map_const, List.length_zip]
  simp [Run.points]

private def boundaryBlock (line : Nat) (r : Run) : CapBlock :=
  ⟨decide (r.start = line), r.marks.length, decide (r.finish = line)⟩

/-- The high and low column pattern consists of the original positive
blocks with the cap columns added at the ports. -/
private theorem capMask_of_core {core : List Run} {line top : Nat}
    (ord : core.all Run.wellOrdered = true) (levels : ∀ r ∈ core, r.height ≤ top)
    (within : ∀ r ∈ core, r.right ≤ line) (far : Run → Nat) :
    (columnData (insertBoundaryCaps line top far core)).map (fun d => decide (d.1 ≤ top)) =
      (core.map (boundaryBlock line)).flatMap CapBlock.mask := by
  let low (d : Nat × Nat × Nat) := decide (d.1 ≤ top)
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let cap (r : Run) := boundaryCap line top (far r) r
  change (columnData (insertBoundaryCaps line top far core)).map low = _
  have caps (r : Run) : (columnData [cap r]).map low = [false] := by
    rw [mask_singleton]
    have ht : (cap r).height = boundaryCapHeight top r := by unfold cap boundaryCap; split <;> rfl
    have high : top < (cap r).height := by rw [ht]; unfold boundaryCapHeight; omega
    simp [cap, high.not_ge]
  induction core with
  | nil => rfl
  | cons r rest ih =>
    have sorted := List.all_eq_true.mp ord r List.mem_cons_self
    have tail := ih (List.all_eq_true.mpr fun s sm => List.all_eq_true.mp ord s (List.mem_cons_of_mem _ sm))
      (fun r rm => levels r (List.mem_cons_of_mem _ rm)) (fun r rm => within r (List.mem_cons_of_mem _ rm))
    have rPos : line ≤ boundaryPortX line top r := by unfold boundaryPortX; omega
    have marks := (moveRightBoundary_data sorted (within r List.mem_cons_self) rPos).2.2.1
    have lowMark : (columnData [move r]).map low = List.replicate (r.marks.length+1) true := by
      change (columnData [r.moveRightBoundary line (boundaryPortX line top r)]).map _ = _
      rw [mask_singleton, marks]
      exact congrArg (List.replicate (r.marks.length+1)) (decide_eq_true (levels r List.mem_cons_self))
    have expand : insertBoundaryCaps line top far (r :: rest) =
        expandBoundaryRun line top far r ++ insertBoundaryCaps line top far rest := rfl
    rw [expand, columnData_append, List.map_append, tail, List.map_cons, List.flatMap_cons]
    congr 1
    have distinct := r.start_ne_finish sorted
    by_cases hit : r.right = line
    · cases dir : r.forward
      · have before : r.finish < r.start := lt_of_le_of_ne (Nat.le_of_not_gt (of_decide_eq_false dir)) distinct.symm
        have start : r.start = line := (max_eq_left before.le).symm.trans hit
        have finish := before.trans_eq start
        have read : expandBoundaryRun line top far r = [cap r] ++ [move r] := by
          simp [expandBoundaryRun, hit, dir, cap, move]
        rw [read, columnData_append, List.map_append, caps, lowMark]
        simp [boundaryBlock, CapBlock.mask, start, finish.ne]
      · have before : r.start < r.finish := of_decide_eq_true dir
        have finish : r.finish = line := (max_eq_right before.le).symm.trans hit
        have start := before.trans_eq finish
        have read : expandBoundaryRun line top far r = [move r] ++ [cap r] := by
          simp [expandBoundaryRun, hit, dir, cap, move]
        rw [read, columnData_append, List.map_append, caps, lowMark]
        simp [boundaryBlock, CapBlock.mask, finish, start.ne]
    · have right := lt_of_le_of_ne (within r List.mem_cons_self) hit
      have start := (le_max_left _ _).trans_lt right
      have finish := (le_max_right _ _).trans_lt right
      have read : expandBoundaryRun line top far r = [move r] := by simp [expandBoundaryRun, hit, move]
      rw [read, lowMark]
      simp [boundaryBlock, CapBlock.mask, start.ne, finish.ne]

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayDiagram.Segment

private theorem capLeftSlice_mask_alternate {runs : List Run} {line top : Nat}
    (path : RunConnections runs) (ordered : runs.all Run.wellOrdered = true)
    (ordCore : (slice runs 0 line).all Run.wellOrdered = true)
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (levels : ∀ r ∈ runs, r.height ≤ top) :
    (selectedIndices 0 ((columnData (capLeftSlice runs line top)).map
      (fun d => decide (d.1 ≤ top)))).IsChain (fun a b => a % 2 ≠ b % 2) := by
  let core := slice runs 0 line
  let block := boundaryBlock line
  have heights (r : Run) (rm : r ∈ core) : r.height ≤ top := by
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    simpa only [Run.clipped_height] using levels s sm
  have within (r : Run) (rm : r ∈ core) : r.right ≤ line := by
    obtain ⟨s, _, positive, rfl⟩ := mem_slice.mp rm
    exact (Run.clipped_bounds positive).2.1.trans_le (min_le_left _ _)
  have connects : (core.map block).IsChain (fun a b => a.trailing = b.leading) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have hiCore : i+1 < core.length := by simpa only [List.length_map] using hi
    have zipIdx : i < (core.zip core.tail).length := by simp [List.length_zip, List.length_tail]; omega
    have edge : (core[i], core[i+1]) ∈ core.zip core.tail := by
      have mem := List.getElem_mem zipIdx
      rwa [List.getElem_zip, List.getElem_tail] at mem
    rw [List.getElem_map, List.getElem_map]
    rcases adjacent_left_slice_of_conditions path ordered fresh noLeft edge with ⟨left,right,_⟩ | ⟨left,right,_⟩
    · simp [block, boundaryBlock, left.ne, right.ne]
    · simp [block, boundaryBlock, left, right]
  have mask : (columnData (capLeftSlice runs line top)).map (fun d => decide (d.1 ≤ top)) =
      (core.map block).flatMap CapBlock.mask :=
    capMask_of_core ordCore heights within _
  rw [mask]
  exact capBlock_mask_parity (core.map block) connects 0

/-- Matched boundary caps occur in pairs between retained blocks.
Thus the retained gaps of the normalized capped slice alternate parity. -/
theorem capLeftSlice_retained_alternate_of_ordered_slice {runs : List Run} {line top bound : Nat}
    (checked : check runs = true) (ordCore : (slice runs 0 line).all Run.wellOrdered = true) (fresh : line ∉ stationAbscissas runs)
    (noLeft : ∀ r ∈ runs, r.left ≠ line) (levels : ∀ r ∈ runs, r.height ≤ top)
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (ord : WordDrawingOrder xs hs) (draw : drawWord xs hs = orientRight (capLeftSlice runs line top) bound) :
    (retainedPositions (fun g => decide (hs (gapRun v g) ≤ top))).IsChain
      (fun a b => a.val % 2 ≠ b.val % 2) := by
  have parity := capLeftSlice_mask_alternate (RunConnections.of_check checked)
    (ordered_of_check checked) ordCore fresh noLeft levels
  have data : columnData (drawWord xs hs) =
      (columnData (capLeftSlice runs line top)).map (normalizeDatum (capLeftSlice runs line top) bound) := by
    rw [draw]
    let raw := capLeftSlice runs line top
    let coord := if (raw.head?.map Run.forward).getD false then id else (fun x => bound - x)
    calc
      _ = (columnData raw).map (fun (h,p,q) => (h,coord p,coord q)) := orientRight_traversalData raw bound
      _ = _ := by
        apply List.map_congr_left
        rintro ⟨h,p,q⟩ _
        change (h,coord p,coord q) = normalizeDatum raw bound (h,p,q)
        by_cases heads : (raw.head?.map Run.forward).getD false = true <;> simp [coord, normalizeDatum, heads]
  have targetMask : (columnData (drawWord xs hs)).map (fun d => decide (d.1 ≤ top)) =
      (columnData (capLeftSlice runs line top)).map (fun d => decide (d.1 ≤ top)) := by
    rw [data, List.map_map]
    change List.map (fun d => decide ((normalizeDatum (capLeftSlice runs line top) bound d).1 ≤ top)) _ = _
    simp only [normalizeDatum_height]
  have enumerated := selectedIndices_finRange (fun g => decide (hs (gapRun v g) ≤ top)) 0
  change selectedIndices 0 _ = (retainedPositions _).map (fun g => 0+g.val) at enumerated
  have same : ((List.finRange (v.length+1)).map fun g => decide (hs (gapRun v g) ≤ top)) =
      (columnData (drawWord xs hs)).map (fun d => decide (d.1 ≤ top)) := by
    rw [indexed_columnData ord, List.map_map]
    rfl
  rw [same, targetMask] at enumerated
  have odd := enumerated ▸ parity
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have bound' : i+1 < ((retainedPositions (fun g => decide (hs (gapRun v g) ≤ top))).map
      (fun g => 0 + g.val)).length := by simpa only [List.length_map] using hi
  simpa only [List.getElem_map, Nat.zero_add] using (List.isChain_iff_getElem.mp odd i bound')

/-- A checked separator gives the order condition on the slice automatically. -/
theorem capLeftSlice_retained_alternate {runs : List Run} {line top bound : Nat}
    (checked : check runs = true) (separator : IsSeparator runs line) (fresh : line ∉ stationAbscissas runs)
    (noLeft : ∀ r ∈ runs, r.left ≠ line) (levels : ∀ r ∈ runs, r.height ≤ top)
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (ord : WordDrawingOrder xs hs) (draw : drawWord xs hs = orientRight (capLeftSlice runs line top) bound) :
    (retainedPositions (fun g => decide (hs (gapRun v g) ≤ top))).IsChain
      (fun a b => a.val % 2 ≠ b.val % 2) := by
  have zero : IsSeparator runs 0 := by intro r rm a b seg cross; omega
  exact capLeftSlice_retained_alternate_of_ordered_slice checked
    ((RunConditions.of_check checked).slice zero separator).ordered fresh noLeft levels ord draw

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

private theorem strictMono_fin_index_le {n m : Nat} (f : Fin n → Fin m) (monotone : StrictMono f)
    (i : Fin n) : i.val ≤ (f i).val := by
  have solve (k : Nat) (bound : k < n) : k ≤ (f ⟨k,bound⟩).val := by
    induction k with
    | zero => omega
    | succ k ih =>
      have early : k < n := by omega
      have increases := monotone (show (⟨k,early⟩ : Fin n) < ⟨k+1,bound⟩ from Nat.lt_succ_self k)
      change (f ⟨k,early⟩).val < (f ⟨k+1,bound⟩).val at increases
      have prev := ih early
      omega
  exact solve i.val i.isLt

/-- Any traversal-order bijection of two retained sets with alternating
parity has a constant parity shift. -/
theorem parity_shift_of_retainedPositionEquiv {n m : Nat}
    {keep : Fin (n + 1) → Bool} {kept : Fin (m + 1) → Bool}
    (e : {i : Fin (n + 1) // keep i = true} ≃ {j : Fin (m + 1) // kept j = true})
    (ordered : ∀ i j, (e i).val < (e j).val ↔ i.val < j.val)
    (old : (retainedPositions keep).IsChain (fun a b => a.val % 2 ≠ b.val % 2))
    (new : (retainedPositions kept).IsChain (fun a b => a.val % 2 ≠ b.val % 2)) :
    ∃ shift ≤ 1, ∀ i, (i.val.val + shift) % 2 = (e i).val.val % 2 := by
  let orig := positionEnum keep
  let cap := positionEnum kept
  let ranks := (orig.trans e).trans cap.symm
  have increasing : StrictMono ranks := by
    intro i j lt
    have before := (positionEnum_comparison keep i j).mpr lt
    have target := (ordered (orig i) (orig j)).mpr before
    have forward := (positionEnum_comparison kept (ranks i) (ranks j)).mp (by simpa [ranks, cap] using target)
    exact forward
  have inverse : StrictMono ranks.symm := by
    intro a b lt
    by_contra! le
    have violates := increasing.monotone le
    simp only [Equiv.apply_symm_apply] at violates
    exact (not_le_of_gt lt) violates
  have index (i : Fin (retainedPositions keep).length) : (ranks i).val = i.val := by
    exact Nat.le_antisymm (by simpa using strictMono_fin_index_le ranks.symm inverse (ranks i))
      (strictMono_fin_index_le ranks increasing i)
  have length : (retainedPositions keep).length = (retainedPositions kept).length := by
    simpa using Fintype.card_congr ranks
  obtain ⟨shift, small, agrees⟩ := parity_shift_of_matching_retained_positions old new length
  refine ⟨shift,small,?_⟩
  intro i
  obtain ⟨k,rfl⟩ := orig.surjective i
  have atNew : cap (ranks k) = e (orig k) := by simp [cap, ranks]
  rw [← atNew]
  change (((retainedPositions keep)[k.val]'k.isLt).val + shift) % 2 =
    ((retainedPositions kept)[(ranks k).val]'(ranks k).isLt).val % 2
  simpa only [index] using (agrees k.val k.isLt (length ▸ k.isLt))

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

private def staggerDatum (line top : Nat) (d : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let move (x : Nat) := if x = line then line + 1 + (top - d.1) else x
  (d.1, move d.2.1, move d.2.2)

private theorem columnData_moveRightBoundary (line top : Nat) (runs : List Run) :
    columnData (runs.map (fun r => r.moveRightBoundary line (boundaryPortX line top r))) =
      (columnData runs).map (staggerDatum line top) := by
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let f (r : Run) (p : Nat) := if p = line then line + 1 + (top - r.height) else p
  simp only [columnData, Segment.height, all_traversalData, List.flatMap_map, List.map_flatMap]
  congr 1
  funext r
  change ((move r).points.zip (move r).points.tail).map ((move r).height, ·) =
    ((r.points.zip r.points.tail).map (r.height, ·)).map (staggerDatum line top)
  have coords : (move r).points = r.points.map (f r) := by
    simp [move, f, Run.moveRightBoundary, Run.reindex, boundaryPortX, Run.points, List.map_map, Function.comp_def]
    intros
    rfl
  rw [coords, ← List.map_tail, List.zip_map, List.map_map, List.map_map]
  rfl

/-- The cap construction moves only the boundary endpoints of the
retained columns. -/
theorem columnData_capLeftSlice_exact_of_slice {runs : List Run} {line top : Nat}
    (bounded : ∀ r ∈ runs, r.height ≤ top) :
    ((columnData (capLeftSlice runs line top)).filter fun d => d.1 ≤ top) =
      (columnData (slice runs 0 line)).map (staggerDatum line top) := by
  have heights (r : Run) (rm : r ∈ slice runs 0 line) : r.height ≤ top := by
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    simpa only [Run.clipped_height] using bounded s sm
  unfold capLeftSlice
  rw [columnData_insertBoundaryCaps_filter heights, columnData_moveRightBoundary]

/-- The exact coordinates of each retained column in the capped left
slice are obtained by moving only its endpoints on the separator. -/
theorem columnData_capLeftSlice_exact {runs : List Run} {line top : Nat}
    (checked : check runs = true) (separator : IsSeparator runs line)
    (bounded : ∀ r ∈ runs, r.height ≤ top) :
    ((columnData (capLeftSlice runs line top)).filter fun d => d.1 ≤ top) =
      ((columnData runs).filter fun d => max d.2.1 d.2.2 ≤ line).map (staggerDatum line top) := by
  rw [columnData_capLeftSlice_exact_of_slice bounded, columnData_leftSlice (ordered_of_check checked) separator]

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram

/-- Explicit data and alternating parity for a clipped slice determine
the matching indexed columns in its normalized cap traversal. -/
theorem exists_capLeftSlice_columnMatch_of_slice {w v : List Junction}
    {runs : List Run} {line top bound : Nat} {keep : Gap w → Bool}
    {datum : Gap w → Nat × Nat × Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (checked : check runs = true)
    (sliceOrder : (slice runs 0 line).all Run.wellOrdered = true)
    (sliceData : columnData (slice runs 0 line) = (retainedPositions keep).map datum)
    (oldParity : (retainedPositions keep).IsChain (fun a b => a.val % 2 ≠ b.val % 2))
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (ord : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight (capLeftSlice runs line top) bound)
    (within : ∀ r ∈ capLeftSlice runs line top, ∀ t ∈ r.points, t ≤ bound) :
    let raw := capLeftSlice runs line top
    ∃ e : {g : Gap w // keep g = true} ≃ {g : Gap v // decide (hs (gapRun v g) ≤ top) = true},
      (∀ g k, (e g).val < (e k).val ↔ g.val < k.val) ∧
      ∃ shift ≤ 1, ∀ g,
        (g.val.val + shift) % 2 = (e g).val.val % 2 ∧
        staggerDatum line top (datum g.val) = normalizeDatum raw bound (gapDatum xs hs (e g).val) := by
  let raw := capLeftSlice runs line top
  let kept (g : Gap v) := decide (hs (gapRun v g) ≤ top)
  let new (g : Gap v) := normalizeDatum raw bound (gapDatum xs hs g)
  have data := columnData_capLeftSlice_exact_of_slice (line := line) bounded
  rw [sliceData, columnData_before_normalize within ord draw, List.filter_map] at data
  have target : ((List.finRange (v.length+1)).filter ((fun d : Nat × Nat × Nat => decide (d.1 ≤ top)) ∘ new)) =
      retainedPositions kept := by
    unfold retainedPositions
    apply List.filter_congr
    intro g _
    simp [kept, new, Function.comp_apply, gapDatum]
  change (((List.finRange (v.length+1)).filter ((fun d : Nat × Nat × Nat => decide (d.1 ≤ top)) ∘ new)).map new) =
    ((retainedPositions keep).map datum).map (staggerDatum line top) at data
  rw [target] at data
  have mapped (L : List (Nat × Nat × Nat)) :
      List.Forall₂ (fun a b => staggerDatum line top a = b) L (L.map (staggerDatum line top)) := by
    induction L with
    | nil => exact List.Forall₂.nil
    | cons a tail ih => exact List.Forall₂.cons rfl ih
  have relation : List.Forall₂ (fun a b => staggerDatum line top a = b)
      ((retainedPositions keep).map datum) ((retainedPositions kept).map new) := data.symm ▸ mapped _
  obtain ⟨e, traversal, geometry⟩ := exists_retainedPositionEquiv relation
  have newParity := capLeftSlice_retained_alternate_of_ordered_slice checked sliceOrder
    fresh noLeft bounded ord draw
  obtain ⟨shift,small,parity⟩ := parity_shift_of_retainedPositionEquiv e traversal oldParity newParity
  exact ⟨e,traversal,shift,small,fun g => ⟨parity g,geometry g⟩⟩

/-- The indexed capped geometry has an order-preserving bijection of
retained columns, an exact endpoint map, and a uniform parity shift. -/
theorem exists_capLeftSlice_exact_columnMatch {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line top bound : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (separator : DiagramSeparator x line)
    (fresh : line ∉ stationAbscissas (drawWord x h)) (noLeft : ∀ r ∈ drawWord x h, r.left ≠ line)
    (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (ord : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight (capLeftSlice (drawWord x h) line top) bound)
    (within : ∀ r ∈ capLeftSlice (drawWord x h) line top, ∀ t ∈ r.points, t ≤ bound) :
    let raw := capLeftSlice (drawWord x h) line top
    ∃ e : {g : Gap w // !rightBlock x line g = true} ≃ {g : Gap v // decide (hs (gapRun v g) ≤ top) = true},
      (∀ g k, (e g).val < (e k).val ↔ g.val < k.val) ∧
      ∃ shift ≤ 1, ∀ g,
        (g.val.val + shift) % 2 = (e g).val.val % 2 ∧
        staggerDatum line top (gapDatum x h g.val) = normalizeDatum raw bound (gapDatum xs hs (e g).val) := by
  let keep (g : Gap w) := !rightBlock x line g
  have zero : IsSeparator (drawWord x h) 0 := by intro r rm a b seg cross; omega
  have rawSeparator := separator.isSeparator order injective
  have validSlice := (RunConditions.of_check checked).slice zero rawSeparator
  have sliceData := (columnData_leftSlice (ordered_of_check checked) rawSeparator).trans
    (retained_columnData order separator)
  have test : (fun g => rightBlock x line g == false) = keep := by
    funext g
    cases value : rightBlock x line g <;> simp [keep,value]
  have parity := retainedPositions_separator_alternate separator order injective (fun {_ _} => stations) checked false
  rw [test] at parity
  exact exists_capLeftSlice_columnMatch_of_slice checked validSlice.ordered sliceData parity fresh noLeft bounded ord draw within

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayDiagram.Segment RayMatching

private def runData (r : Run) : List (Nat × Nat × Nat) :=
  (r.points.zip r.points.tail).map (r.height, ·)

private theorem columnData_flatMap (runs : List Run) : columnData runs = runs.flatMap runData :=
  Segment.all_traversalData runs

private theorem runData_nonempty (r : Run) : runData r ≠ [] := by
  have len : (runData r).length = r.marks.length + 1 := by
    simp [runData, Run.points, List.length_zip]
  exact List.ne_nil_of_length_pos (by omega)

private theorem runData_head (r : Run) {d : Nat × Nat × Nat} (head : (runData r).head? = some d) :
    d.1 = r.height ∧ d.2.1 = r.start := by
  cases marks : r.marks with
  | nil =>
    rw [show runData r = [(r.height,r.start,r.finish)] by simp [runData, Run.points, marks]] at head
    obtain rfl := Option.some.inj head
    exact ⟨rfl,rfl⟩
  | cons m ms =>
    have data : (runData r).head? = some (r.height,r.start,m.1) := by simp [runData, Run.points, marks]
    rw [data] at head
    obtain rfl := Option.some.inj head
    exact ⟨rfl,rfl⟩

private theorem runData_last (r : Run) {d : Nat × Nat × Nat} (last : (runData r).getLast? = some d) :
    d.1 = r.height ∧ d.2.2 = r.finish := by
  let initial := r.start :: r.marks.map Prod.fst
  have read : r.points = initial ++ [r.finish] := rfl
  have nonempty : initial ≠ [] := List.cons_ne_nil _ _
  have data : runData r = (initial.zip initial.tail).map (r.height, ·) ++
      [(r.height, initial.getLast nonempty, r.finish)] := by
    rw [runData, read, zip_adjacent_snoc initial r.finish nonempty, List.map_append]
    rfl
  rw [data, List.getLast?_append_of_ne_nil _ (by simp)] at last
  obtain rfl := Option.some.inj last
  exact ⟨rfl,rfl⟩

private theorem runData_adjacent {r : Run} {a b : Nat × Nat × Nat}
    (edge : (a,b) ∈ (runData r).zip (runData r).tail) :
    a.1 = r.height ∧ b.1 = r.height ∧ ∃ m ∈ r.marks, a.2.2 = m.1 ∧ b.2.1 = m.1 := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp edge
  have iBound : i+1 < (runData r).length := by
    simp only [List.length_zip, List.length_tail] at hi
    omega
  rw [List.getElem_zip, List.getElem_tail] at eq
  let points := r.points
  have len : (runData r).length = points.length - 1 := by simp [runData, points, List.length_zip]
  have pointBound : i+2 < points.length := by omega
  have first : (runData r)[i]'(by omega) = (r.height,points[i]'(by omega),points[i+1]'(by omega)) := by
    unfold runData
    rw [List.getElem_map, List.getElem_zip, List.getElem_tail]
  have second : (runData r)[i+1]'iBound = (r.height,points[i+1]'(by omega),points[i+2]'pointBound) := by
    have idx : i+1 < ((r.points.zip r.points.tail).map (r.height, ·)).length := iBound
    change ((r.points.zip r.points.tail).map (r.height, ·))[i+1]'idx = _
    rw [List.getElem_map, List.getElem_zip, List.getElem_tail]
  rw [first, second] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have mBound : i < r.marks.length := by
    change i + 2 < (r.start :: r.marks.map Prod.fst ++ [r.finish]).length at pointBound
    simp only [List.length_cons, List.length_append, List.length_map, List.length_nil] at pointBound
    omega
  have middle : points[i+1]'(by omega) = (r.marks[i]'mBound).1 := by
    have before : i < (r.marks.map Prod.fst).length := by simpa only [List.length_map] using mBound
    have idx : i < (r.marks.map Prod.fst ++ [r.finish]).length := before.trans_le (by simp)
    change (r.marks.map Prod.fst ++ [r.finish])[i]'idx = _
    rw [List.getElem_append_left before, List.getElem_map]
  exact ⟨rfl,rfl,r.marks[i],List.getElem_mem mBound,middle,middle⟩

/-- Two consecutive data entries either meet at a ray marker on one run
or are the last and first data entries of adjacent runs. -/
theorem columnData_adjacent_cases {runs : List Run} {a b : Nat × Nat × Nat}
    (edge : (a,b) ∈ (columnData runs).zip (columnData runs).tail) :
    (∃ r ∈ runs, a.1 = r.height ∧ b.1 = r.height ∧ ∃ m ∈ r.marks, a.2.2 = m.1 ∧ b.2.1 = m.1)
    ∨ ∃ r s, (r,s) ∈ runs.zip runs.tail ∧ a.1 = r.height ∧ b.1 = s.height ∧ a.2.2 = r.finish ∧ b.2.1 = s.start := by
  rw [columnData_flatMap] at edge
  rcases adjacent_flatMap runData (fun r _ => runData_nonempty r) edge with
    ⟨r, rm, adjacent⟩ | ⟨r,s,rs,last,head⟩
  · exact Or.inl ⟨r,rm,runData_adjacent adjacent⟩
  · obtain ⟨rLevel, rFinish⟩ := runData_last r last
    obtain ⟨sLevel, sStart⟩ := runData_head s head
    exact Or.inr ⟨r,s,rs,rLevel,sLevel,rFinish,sStart⟩

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment RayMatching

set_option maxHeartbeats 650000 in
/-- At a retained column a connector crosses to a cap precisely when
its abscissa lies beyond the clipping line. -/
theorem insertBoundaryCaps_column_adjacency {core : List Run} {line top : Nat} (far : Run → Nat)
    (valid : RunConditions core) (within : ∀ r ∈ core, r.right ≤ line)
    (levels : ∀ r ∈ core, r.height ≤ top)
    (margin : ∀ r ∈ core, top + 1 + top < r.left) (farBound : ∀ r, far r ≤ top + 1 + top)
    (path : RunConnections (insertBoundaryCaps line top far core)) :
    let ds := columnData (insertBoundaryCaps line top far core)
    ∀ a b, (a,b) ∈ ds.zip ds.tail →
      a.2.2 = b.2.1 ∧
      (a.1 ≤ top → (line < a.2.2 ↔ top < b.1)) ∧
      (b.1 ≤ top → (line < b.2.1 ↔ top < a.1)) := by
  let result := insertBoundaryCaps line top far core
  let ds := columnData result
  let site (r : Run) := boundaryPortX line top r
  let move (r : Run) := r.moveRightBoundary line (site r)
  let cap (r : Run) := boundaryCap line top (far r) r
  let ports := core.filter fun r => r.right = line
  have perm : (core.map move ++ ports.map cap).Perm result :=
    insertBoundaryCaps_perm line top far core
  have siteBeyond (r : Run) : line < site r := by unfold site boundaryPortX; omega
  have data (r : Run) (rm : r ∈ core) :=
    moveRightBoundary_data (List.all_eq_true.mp valid.ordered r rm) (within r rm) (siteBeyond r).le
  have moveBeforeAfter (r : Run) (rm : r ∈ core) :
      ((move r).start ≤ line ∨ (move r).start = site r) ∧
      ((move r).finish ≤ line ∨ (move r).finish = site r) := by
    have left : r.start ≤ line := (le_max_left _ _).trans (within r rm)
    have right : r.finish ≤ line := (le_max_right _ _).trans (within r rm)
    change ((if r.start = line then site r else r.start) ≤ line ∨
        (if r.start = line then site r else r.start) = site r) ∧
      ((if r.finish = line then site r else r.finish) ≤ line ∨
        (if r.finish = line then site r else r.finish) = site r)
    constructor <;> split <;> simp [left,right]
  have capHeight (r : Run) : (cap r).height = boundaryCapHeight top r := by
    unfold cap boundaryCap
    split <;> rfl
  have capHigh (r : Run) : top < (cap r).height := by
    rw [capHeight]
    unfold boundaryCapHeight
    omega
  have capBeforeAfter (r : Run) :
      ((cap r).start ≤ top + 1 + top ∨ line < (cap r).start) ∧
      ((cap r).finish ≤ top + 1 + top ∨ line < (cap r).finish) := by
    unfold cap
    rw [boundaryCap_start, boundaryCap_finish]
    cases heading : r.forward <;> simp [farBound r, siteBeyond r, site]
  have moveLeft (r : Run) (rm : r ∈ core) :
      top + 1 + top < (move r).start ∧ top + 1 + top < (move r).finish := by
    have left : top + 1 + top < (move r).left := (data r rm).1.symm ▸ margin r rm
    exact ⟨left.trans_le (min_le_left _ _), left.trans_le (min_le_right _ _)⟩
  have classify (r : Run) (rm : r ∈ result) : (∃ s ∈ core, r = move s) ∨ ∃ s ∈ ports, r = cap s := by
    rcases List.mem_append.mp (perm.mem_iff.mpr rm) with inside | added
    · obtain ⟨s,sm,rfl⟩ := List.mem_map.mp inside
      exact Or.inl ⟨s,sm,rfl⟩
    · obtain ⟨s,sm,rfl⟩ := List.mem_map.mp added
      exact Or.inr ⟨s,sm,rfl⟩
  change ∀ a b, (a,b) ∈ ds.zip ds.tail → _
  intro a b edge
  rcases columnData_adjacent_cases edge with ⟨r,rm,ah,bh,m,mm,af,bs⟩ | ⟨r,s,rs,ah,bh,af,bs⟩
  · refine ⟨af.trans bs.symm, ?_⟩
    rcases classify r rm with ⟨t,tm,rfl⟩ | ⟨t,_,rfl⟩
    · have marks := (data t tm).2.2.1
      have inOriginal : m ∈ t.marks := marks ▸ mm
      have pos := t.mark_inside (List.all_eq_true.mp valid.ordered t tm) inOriginal
      have before : m.1 < line := pos.2.trans_le (within t tm)
      have low : (move t).height ≤ top := levels t tm
      rw [ah,bh,af,bs]
      exact ⟨fun _ => ⟨fun contrary => (lt_asymm before contrary).elim, fun high => (Nat.not_lt_of_ge low high).elim⟩,
        fun _ => ⟨fun contrary => (lt_asymm before contrary).elim, fun high => (Nat.not_lt_of_ge low high).elim⟩⟩
    · exact ⟨fun low => (Nat.not_lt_of_ge (ah ▸ low) (capHigh t)).elim,
        fun low => (Nat.not_lt_of_ge (bh ▸ low) (capHigh t)).elim⟩
  · have joined := path.connectors r s rs
    simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at joined
    obtain ⟨meet, opposite⟩ := joined.1
    refine ⟨af.trans (meet.trans bs.symm), ?_⟩
    rw [ah,bh,af,bs]
    have rm := (List.of_mem_zip rs).1
    have sm := List.mem_of_mem_tail (List.of_mem_zip rs).2
    rcases classify r rm with ⟨R,RM,rfl⟩ | ⟨R,_,rfl⟩ <;>
      rcases classify s sm with ⟨S,SM,rfl⟩ | ⟨S,_,rfl⟩
    · have left := (moveBeforeAfter R RM).2
      have right := (moveBeforeAfter S SM).1
      have no : ¬ line < (move R).finish := by
        intro after
        obtain sAt := left.resolve_left (Nat.not_le_of_gt after)
        obtain tAt := right.resolve_left (fun le => Nat.not_le_of_gt after (meet.symm ▸ le))
        have sites := sAt.symm.trans (meet.trans tAt)
        have hr := levels R RM
        have hs := levels S SM
        have eqHeight : R.height = S.height := by unfold site boundaryPortX at sites; omega
        have equal := List.inj_on_of_nodup_map valid.heights RM SM eqHeight
        exact opposite (congrArg (fun r => (move r).forward) equal)
      have no' : ¬ line < (move S).start := meet ▸ no
      have low : (move R).height ≤ top := levels R RM
      have low' : (move S).height ≤ top := levels S SM
      simp [no,no',low.not_gt,low'.not_gt]
    · have endAbove := (capBeforeAfter S).1.resolve_left
          (fun le => ((moveLeft R RM).2.not_ge (meet.symm ▸ le)))
      have atAbove : line < (move R).finish := meet.symm ▸ endAbove
      simp [atAbove, capHigh S, (capHigh S).not_ge]
    · have endAbove := (capBeforeAfter R).2.resolve_left
          (fun le => ((moveLeft S SM).1.not_ge (meet ▸ le)))
      have atAbove : line < (move S).start := meet ▸ endAbove
      simp [atAbove, capHigh R, (capHigh R).not_ge]
    · simp [(capHigh R).not_ge, (capHigh S).not_ge]

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

private theorem expand_nonempty (line top : Nat) (far : Run → Nat) (r : Run) :
    expandBoundaryRun line top far r ≠ [] := by
  unfold expandBoundaryRun
  split
  · split <;> simp
  · simp

private theorem insertBoundaryCaps_terminal_runs {core : List Run} {line top : Nat} (far : Run → Nat)
    (ordered : core.all Run.wellOrdered = true) (within : ∀ r ∈ core, r.right ≤ line) :
    (∀ r ∈ (insertBoundaryCaps line top far core).head?, r.height ≤ top → r.start ≤ line) ∧
      ∀ r ∈ (insertBoundaryCaps line top far core).getLast?, r.height ≤ top → r.finish ≤ line := by
  let result := insertBoundaryCaps line top far core
  let site (r : Run) := boundaryPortX line top r
  let move (r : Run) := r.moveRightBoundary line (site r)
  let cap (r : Run) := boundaryCap line top (far r) r
  have capHigh (r : Run) : top < (cap r).height := by
    have eq : (cap r).height = boundaryCapHeight top r := by unfold cap boundaryCap; split <;> rfl
    rw [eq]
    unfold boundaryCapHeight
    omega
  change (∀ r ∈ result.head?, r.height ≤ top → r.start ≤ line) ∧
    ∀ r ∈ result.getLast?, r.height ≤ top → r.finish ≤ line
  by_cases empty : core = []
  · simp [result, empty, insertBoundaryCaps]
  have ord (r : Run) (rm : r ∈ core) := List.all_eq_true.mp ordered r rm
  constructor
  · intro s sh low
    let r := core.head empty
    have member : r ∈ core := List.head_mem empty
    have read : core = r :: core.tail := (List.cons_head_tail empty).symm
    have first : result.head? = (expandBoundaryRun line top far r).head? := by
      unfold result insertBoundaryCaps
      rw [read]
      exact head_flatMap_of_nonempty (expand_nonempty line top far r)
    rw [first] at sh
    by_cases hit : r.right = line
    · cases heading : r.forward
      · have eq : expandBoundaryRun line top far r = [cap r, move r] := by simp [expandBoundaryRun, hit, heading, cap, move, site]
        rw [eq, List.head?_cons] at sh
        have eq : cap r = s := by simpa using sh
        exact ((eq ▸ capHigh r).not_ge low).elim
      · have eq : expandBoundaryRun line top far r = [move r, cap r] := by simp [expandBoundaryRun, hit, heading, cap, move, site]
        rw [eq, List.head?_cons] at sh
        have eq : move r = s := by simpa using sh
        have right : r.start < r.finish := of_decide_eq_true heading
        have before := right.trans_le ((le_max_right _ _).trans (within r member))
        exact eq ▸ (show (move r).start ≤ line by simp [move,Run.moveRightBoundary,Run.reindex,before.ne,before.le])
    · have eq : expandBoundaryRun line top far r = [move r] := by simp [expandBoundaryRun, hit, move, site]
      rw [eq, List.head?_cons] at sh
      have eq : move r = s := by simpa using sh
      have before := (le_max_left _ _).trans_lt (lt_of_le_of_ne (within r member) hit)
      exact eq ▸ (show (move r).start ≤ line by simp [move,Run.moveRightBoundary,Run.reindex,before.ne,before.le])
  · intro s sh low
    let r := core.getLast empty
    have member : r ∈ core := List.getLast_mem empty
    have read : core = core.dropLast ++ [r] := (List.dropLast_append_getLast empty).symm
    have last : result.getLast? = (expandBoundaryRun line top far r).getLast? := by
      unfold result insertBoundaryCaps
      rw [read, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.getLast?_append_of_ne_nil _ (expand_nonempty line top far r)]
    rw [last] at sh
    by_cases hit : r.right = line
    · cases heading : r.forward
      · have eq : expandBoundaryRun line top far r = [cap r, move r] := by simp [expandBoundaryRun, hit, heading, cap, move, site]
        rw [eq] at sh
        have eq : move r = s := by simpa using sh
        have le := Nat.le_of_not_gt (of_decide_eq_false heading)
        have left : r.finish < r.start := lt_of_le_of_ne le (r.start_ne_finish (ord r member)).symm
        have before := left.trans_le ((le_max_left _ _).trans (within r member))
        exact eq ▸ (show (move r).finish ≤ line by simp [move,Run.moveRightBoundary,Run.reindex,before.ne,before.le])
      · have eq : expandBoundaryRun line top far r = [move r, cap r] := by simp [expandBoundaryRun, hit, heading, cap, move, site]
        rw [eq] at sh
        have eq : cap r = s := by simpa using sh
        exact ((eq ▸ capHigh r).not_ge low).elim
    · have eq : expandBoundaryRun line top far r = [move r] := by simp [expandBoundaryRun, hit, move, site]
      rw [eq] at sh
      have eq : move r = s := by simpa using sh
      have before := (le_max_right _ _).trans_lt (lt_of_le_of_ne (within r member) hit)
      exact eq ▸ (show (move r).finish ≤ line by simp [move,Run.moveRightBoundary,Run.reindex,before.ne,before.le])

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

private theorem columnData_head_run {runs : List Run} {d : Nat × Nat × Nat}
    (head : (columnData runs).head? = some d) :
    ∃ r ∈ runs.head?, d.1 = r.height ∧ d.2.1 = r.start := by
  cases runs with
  | nil => simp [columnData_flatMap] at head
  | cons r rest =>
    have atHead : (columnData (r :: rest)).head? = (runData r).head? := by
      rw [columnData_flatMap]
      exact head_flatMap_of_nonempty (runData_nonempty r)
    exact ⟨r, by simp, runData_head r (atHead.symm.trans head)⟩

private theorem columnData_last_run {runs : List Run} {d : Nat × Nat × Nat}
    (last : (columnData runs).getLast? = some d) :
    ∃ r ∈ runs.getLast?, d.1 = r.height ∧ d.2.2 = r.finish := by
  have nonempty : runs ≠ [] := fun eq => by simp [eq,columnData_flatMap] at last
  let r := runs.getLast nonempty
  have atLast : (columnData runs).getLast? = (runData r).getLast? := by
    rw [columnData_flatMap, ← List.dropLast_append_getLast nonempty, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.getLast?_append_of_ne_nil _ (runData_nonempty r)
  exact ⟨r, by rw [List.getLast?_eq_some_getLast nonempty]; rfl, runData_last r (atLast.symm.trans last)⟩

/-- A retained column at either end of the capped drawing still has
its exposed terminal station on the retained side of the line. -/
theorem insertBoundaryCaps_terminal_data {core : List Run} {line top : Nat} (far : Run → Nat)
    (ordered : core.all Run.wellOrdered = true) (within : ∀ r ∈ core, r.right ≤ line) :
    let data := columnData (insertBoundaryCaps line top far core)
    (∀ d, data.head? = some d → d.1 ≤ top → d.2.1 ≤ line) ∧
      ∀ d, data.getLast? = some d → d.1 ≤ top → d.2.2 ≤ line := by
  obtain ⟨start, finish⟩ := insertBoundaryCaps_terminal_runs far ordered within
  constructor
  · intro d head ht
    obtain ⟨r, head, level, endpoint⟩ := columnData_head_run head
    exact endpoint.symm ▸ start r head (level ▸ ht)
  · intro d last ht
    obtain ⟨r, last, level, endpoint⟩ := columnData_last_run last
    exact endpoint.symm ▸ finish r last (level ▸ ht)

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram RayDiagram.Segment

/-- The normalized capped drawing still records which endpoints were
extended beyond the original boundary and meet a cap. -/
theorem capLeftSlice_indexed_connector_geometry_of_slice {runs : List Run} {line top bound : Nat}
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (checked : check runs = true) (valid : RunConditions (slice runs 0 line))
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top) (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line)
    (order : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight (capLeftSlice runs line top) bound)
    (within : ∀ r ∈ capLeftSlice runs line top, ∀ p ∈ r.points, p ≤ bound) :
    let raw := capLeftSlice runs line top
    let datum (c : Gap v) := normalizeDatum raw bound (gapDatum xs hs c)
    (∀ j : Fin v.length,
      (datum j.castSucc).2.2 = (datum j.succ).2.1 ∧
      (hs (gapRun v j.castSucc) ≤ top → (line < (datum j.castSucc).2.2 ↔ top < hs (gapRun v j.succ))) ∧
      (hs (gapRun v j.succ) ≤ top → (line < (datum j.succ).2.1 ↔ top < hs (gapRun v j.castSucc)))) ∧
    (hs (gapRun v 0) ≤ top → (datum 0).2.1 ≤ line) ∧
    (hs (gapRun v (Fin.last v.length)) ≤ top → (datum (Fin.last v.length)).2.2 ≤ line) := by
  let core := slice runs 0 line
  let pairs := (leftSlicePortEdges runs line).map
    (fun (a,b) => (boundaryCapHeight top a,boundaryCapHeight top b))
  let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
  let raw := capLeftSlice runs line top
  let datum (c : Gap v) := normalizeDatum raw bound (gapDatum xs hs c)
  let data := columnData raw
  obtain ⟨path, conditions⟩ := capLeftSlice_conditions_of_slice checked valid fresh noLeft bounded margin hasPort
  have limits (r : Run) (rm : r ∈ core) : r.right ≤ line := by
    obtain ⟨s, _, positive, rfl⟩ := mem_slice.mp rm
    exact (Run.clipped_bounds positive).2.1.trans_le (min_le_left _ _)
  have levels (r : Run) (rm : r ∈ core) : r.height ≤ top := by
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    simpa only [Run.clipped_height] using bounded s sm
  have farBound (r : Run) : far r ≤ top + 1 + top := by dsimp [far,boundaryCapHeight]; omega
  have checkAdj := insertBoundaryCaps_column_adjacency (top := top) far valid limits levels margin farBound path
  have ⟨head, last⟩ := insertBoundaryCaps_terminal_data (top := top) far valid.ordered limits
  have columns : data = (List.finRange (v.length+1)).map datum :=
    columnData_before_normalize within order draw
  have size : data.length = v.length+1 := by simp [columns]
  have atIndex (c : Gap v) (h : c.val < data.length) : data[c.val]'h = datum c := by
    have read := congrArg (fun list : List (Nat × Nat × Nat) => list[c.val]?) columns
    rw [List.getElem?_eq_getElem h, List.getElem?_map, List.getElem?_eq_getElem (by simpa using c.isLt)] at read
    have atC : (List.finRange (v.length+1))[c.val] = c := Fin.ext (by simp)
    rw [atC] at read
    exact Option.some.inj read
  change (∀ j : Fin v.length, _) ∧ _
  constructor
  · intro j
    have edgeBound : j.val < (data.zip data.tail).length := by
      simp [List.length_zip, List.length_tail, size]
    have member := List.getElem_mem edgeBound
    rw [List.getElem_zip, List.getElem_tail] at member
    change (data[j.castSucc.val], data[j.succ.val]) ∈ data.zip data.tail at member
    rw [atIndex, atIndex] at member
    have checked := checkAdj _ _ member
    simpa only [datum, normalizeDatum_height, gapDatum] using checked
  · have headAt : data.head? = some (datum 0) := by
      rw [columns, List.head?_map, List.finRange_succ]
      rfl
    have lastAt : data.getLast? = some (datum (Fin.last v.length)) := by
      have enough : data ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getLast?_eq_some_getLast enough, List.getLast_eq_getElem]
      apply congrArg some
      have idx : data.length - 1 = v.length := by omega
      simp only [idx]
      exact atIndex (Fin.last v.length) (by simp [size])
    exact ⟨fun lo => head _ headAt (by simpa [datum,gapDatum] using lo),
      fun lo => last _ lastAt (by simpa [datum,gapDatum] using lo)⟩

/-- The normalized capped drawing still records which endpoints were
extended beyond the original boundary and meet a cap. -/
theorem capLeftSlice_indexed_connector_geometry {runs : List Run} {line top bound : Nat}
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (checked : check runs = true) (separator : IsSeparator runs line)
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    (bounded : ∀ r ∈ runs, r.height ≤ top) (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    (hasPort : ∃ r ∈ slice runs 0 line, r.right = line)
    (order : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight (capLeftSlice runs line top) bound)
    (within : ∀ r ∈ capLeftSlice runs line top, ∀ p ∈ r.points, p ≤ bound) :
    let raw := capLeftSlice runs line top
    let datum (c : Gap v) := normalizeDatum raw bound (gapDatum xs hs c)
    (∀ j : Fin v.length,
      (datum j.castSucc).2.2 = (datum j.succ).2.1 ∧
      (hs (gapRun v j.castSucc) ≤ top → (line < (datum j.castSucc).2.2 ↔ top < hs (gapRun v j.succ))) ∧
      (hs (gapRun v j.succ) ≤ top → (line < (datum j.succ).2.1 ↔ top < hs (gapRun v j.castSucc)))) ∧
    (hs (gapRun v 0) ≤ top → (datum 0).2.1 ≤ line) ∧
    (hs (gapRun v (Fin.last v.length)) ≤ top → (datum (Fin.last v.length)).2.2 ≤ line) := by
  have zero : IsSeparator runs 0 := by intro r rm a b seg cross; omega
  exact capLeftSlice_indexed_connector_geometry_of_slice checked
    ((RunConditions.of_check checked).slice zero separator) fresh noLeft bounded margin hasPort order draw within

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram RayDiagram.Segment RayMatching

private theorem turn_or_ray_of_levels {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (j : Fin w.length) :
    (w.get j = .east ↔ h (gapRun w j.succ) < h (gapRun w j.castSucc)) ∧
    (w.get j = .west ↔ h (gapRun w j.castSucc) < h (gapRun w j.succ)) ∧
    ((w.get j).switchWalls = true ↔ h (gapRun w j.castSucc) = h (gapRun w j.succ)) := by
  cases letter : w.get j
  · have same := ray_same_run j (by simp only [letter]; rfl)
    simp [Junction.switchWalls, same]
  · have same := ray_same_run j (by simp only [letter]; rfl)
    simp [Junction.switchWalls, same]
  · have below := order.east j letter
    simp [Junction.switchWalls, below, below.not_gt, below.ne.symm]
  · have below := order.west j letter
    simp [Junction.switchWalls, below, below.not_gt, below.ne]

/-- If two retained neighboring gaps match neighboring gaps of the
capped drawing, their junction keeps its compass label. -/
theorem capLeftSlice_matched_letter {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line top bound : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (heightInj : Function.Injective h) (checked : check (drawWord x h) = true)
    (ord : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight (capLeftSlice (drawWord x h) line top) bound)
    (within : ∀ r ∈ capLeftSlice (drawWord x h) line top, ∀ t ∈ r.points, t ≤ bound)
    (j : Fin w.length) (k : Fin v.length)
    (prev : hs (gapRun v k.castSucc) = h (gapRun w j.castSucc))
    (next : hs (gapRun v k.succ) = h (gapRun w j.succ))
    (position : (normalizeDatum (capLeftSlice (drawWord x h) line top) bound (gapDatum xs hs k.castSucc)).2.2 =
      x (markerPoint j)) : w.get j = v.get k := by
  have geom := turn_or_ray_of_levels order j
  have geomCap := turn_or_ray_of_levels ord k
  rw [prev,next] at geomCap
  let raw := capLeftSlice (drawWord x h) line top
  have rayColor {color : Ray} (isRay : toRay (v.get k) = some color) : toRay (w.get j) = some color := by
    have isRayK : (v.get k).switchWalls = true := by
      rw [switchWalls_eq_isRay]
      rw [isRay]
      rfl
    have isRayJ : (w.get j).switchWalls = true := geom.2.2.mpr (geomCap.2.2.mp isRayK)
    obtain ⟨r, rm, ht, mark⟩ := drawWord_mark_of_order ord isRay
    obtain ⟨s, sm, heightEq, datum, dm, eq⟩ := orientRight_mark_origin (draw ▸ rm) mark
    obtain ⟨old, oldMem, oldHeight, source⟩ := capLeftSlice_mark_origin checked sm dm
    obtain ⟨j', color', found, lifted, place⟩ := drawWord_mark_origin_of_order order oldMem source
    have boundP : datum.1 ≤ bound := within s sm datum.1 (by simp [Run.points, List.mem_map_of_mem dm])
    have actualColor : color = color' := (congrArg Prod.snd eq).trans (congrArg Prod.snd place)
    have coordinate : datum.1 = x (markerPoint j) := by
      have ext := congrArg Prod.fst eq
      change xs (markerPoint k) = (if (raw.head?.map Run.forward).getD false then datum.1 else bound - datum.1) at ext
      have port : xs (k.castSucc.succ) = xs (markerPoint k) := rfl
      change (normalizeDatum raw bound (gapDatum xs hs k.castSucc)).2.2 = _ at position
      unfold normalizeDatum at position
      cases heading : (raw.head?.map Run.forward).getD false <;> simp [heading, gapDatum, port] at ext position
      · omega
      · exact ext.symm.trans position
    have level : h (gapRun w j'.castSucc) = h (gapRun w j.castSucc) :=
      lifted.symm.trans (oldHeight.symm.trans (heightEq.symm.trans (ht.trans prev)))
    have oldRay : (w.get j').switchWalls = true := (switchWalls_eq_isRay j').trans (by simp [found])
    have same := RayParity.ray_eq_of_same_height_and_x order.gaps heightInj oldRay isRayJ level
      ((congrArg Prod.fst place).symm.trans coordinate)
    exact same ▸ actualColor.symm ▸ found
  cases letter : v.get k
  · have color := rayColor (color := .north) (by rw [letter]; rfl)
    cases old : w.get j <;> rw [old] at color <;> simp [toRay] at color ⊢
  · have color := rayColor (color := .south) (by rw [letter]; rfl)
    cases old : w.get j <;> rw [old] at color <;> simp [toRay] at color ⊢
  · exact geom.1.mpr (geomCap.1.mp letter)
  · exact geom.2.1.mpr (geomCap.2.1.mp letter)

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram RayDiagram.Segment

/-- Each high column of the raw capped drawing spans from below the
left margin to beyond the separator. -/
theorem capLeftSlice_high_column_extent {runs : List Run} {line top : Nat}
    (bounded : ∀ r ∈ runs, r.height ≤ top) (margin : ∀ r ∈ slice runs 0 line, top+1+top < r.left)
    {d : Nat × Nat × Nat} (member : d ∈ columnData (capLeftSlice runs line top)) (high : top < d.1) :
    min d.2.1 d.2.2 ≤ top+1+top ∧ line < max d.2.1 d.2.2 := by
  let core := slice runs 0 line
  let pairs := (leftSlicePortEdges runs line).map
    (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let cap (r : Run) := boundaryCap line top (far r) r
  have perm : (core.map move ++ (core.filter fun r => r.right = line).map cap).Perm
      (capLeftSlice runs line top) := insertBoundaryCaps_perm line top far core
  obtain ⟨s, inAll, rfl⟩ := List.mem_map.mp member
  change top < s.run.height at high
  have present := perm.mem_iff.mpr s.runMem
  rcases List.mem_append.mp present with low | madeCap
  · obtain ⟨r, rm, read⟩ := List.mem_map.mp low
    obtain ⟨orig, origMem, _, rfl⟩ := mem_slice.mp rm
    have height : s.run.height = orig.height := (congrArg Run.height read).symm.trans (Run.clipped_height ..)
    exact ((height.symm ▸ bounded orig origMem).not_gt high).elim
  · obtain ⟨r, rm, read⟩ := List.mem_map.mp madeCap
    obtain ⟨inside, port⟩ := List.mem_filter.mp rm
    have farLimit : far r ≤ top+1+top := by dsimp [far,boundaryCapHeight]; omega
    have farSide : far r < line :=
      farLimit.trans_lt ((margin r inside).trans_le ((min_le_max : r.left ≤ r.right).trans (of_decide_eq_true port).le))
    have data := boundaryCap_bounds (top := top) r farSide
    have go (r : Run) (empty : r.marks = []) {l u : Nat} (one : (l,u) ∈ r.segments) :
        l = r.left ∧ u = r.right := by
      cases dir : r.forward
      · have down : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false dir)
        simpa [Run.segments, Run.points, empty, dir, Run.left, Run.right, min_eq_right down, max_eq_left down] using one
      · have up : r.start ≤ r.finish := (of_decide_eq_true dir).le
        simpa [Run.segments, Run.points, empty, dir, Run.left, Run.right, min_eq_left up, max_eq_right up] using one
    have segment : (s.left,s.right) ∈ (cap r).segments := read.symm ▸ s.segmentMem
    have atEdges := go (cap r) (boundaryCap_marks line top (far r) r) segment
    have capLeft : s.left ≤ top+1+top := atEdges.1.trans data.1 ▸ farLimit
    have capRight : line < s.right := by
      rw [atEdges.2, show (cap r).right = _ from data.2.1]
      unfold boundaryPortX
      omega
    have mid : top+1+top < line := (margin r inside).trans_le ((min_le_max : r.left ≤ r.right).trans (of_decide_eq_true port).le)
    have width : s.left ≤ s.right := capLeft.trans (mid.trans capRight).le
    cases dir : s.run.forward <;>
      simp [traversalEndpoints, dir, min_eq_right width, max_eq_left width,
        min_eq_left width, max_eq_right width, capLeft, capRight]

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram RayDiagram.Segment

private theorem normalize_columnData (raw : List Run) (bound : Nat) :
    columnData (orientRight raw bound) = (columnData raw).map (normalizeDatum raw bound) := by
  let coord := if (raw.head?.map Run.forward).getD false then id else (fun x => bound - x)
  calc
    _ = (columnData raw).map (fun (h,p,q) => (h,coord p,coord q)) := orientRight_traversalData raw bound
    _ = _ := by
      apply List.map_congr_left
      rintro ⟨h,p,q⟩ _
      by_cases heads : (raw.head?.map Run.forward).getD false = true <;> simp [coord, normalizeDatum, heads]

private theorem columnData_bounded {raw : List Run} {bound : Nat}
    (within : ∀ r ∈ raw, ∀ p ∈ r.points, p ≤ bound)
    {d : Nat × Nat × Nat} (mem : d ∈ columnData raw) :
    d.2.1 ≤ bound ∧ d.2.2 ≤ bound := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
  obtain ⟨lo, hi⟩ := s.run.segment_endpoints_mem s.segmentMem
  have left := within s.run s.runMem s.left lo
  have right := within s.run s.runMem s.right hi
  cases h : s.run.forward <;> simp [traversalEndpoints,h,left,right]

private theorem normalized_gapDatum_bounded {raw : List Run} {bound : Nat} {v : List Junction}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} (order : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight raw bound)
    (within : ∀ r ∈ raw, ∀ p ∈ r.points, p ≤ bound) (c : Gap v) :
    (gapDatum xs hs c).2.1 ≤ bound ∧ (gapDatum xs hs c).2.2 ≤ bound := by
  have member : gapDatum xs hs c ∈ columnData (drawWord xs hs) := by
    rw [indexed_columnData order]
    exact List.mem_map.mpr ⟨c, by simp, rfl⟩
  rw [draw, normalize_columnData] at member
  obtain ⟨d, dm, read⟩ := List.mem_map.mp member
  obtain ⟨a,b⟩ := columnData_bounded within dm
  rw [← read]
  unfold normalizeDatum
  split
  · exact ⟨a,b⟩
  · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩

private def DatumOverlap (a b : Nat × Nat × Nat) : Prop :=
  min a.2.1 a.2.2 < max b.2.1 b.2.2 ∧ min b.2.1 b.2.2 < max a.2.1 a.2.2

private theorem normalizeDatum_overlap_iff {raw : List Run} {bound : Nat} {a b : Nat × Nat × Nat}
    (aBound : a.2.1 ≤ bound ∧ a.2.2 ≤ bound) (bBound : b.2.1 ≤ bound ∧ b.2.2 ≤ bound) :
    DatumOverlap (normalizeDatum raw bound a) (normalizeDatum raw bound b) ↔ DatumOverlap a b := by
  unfold normalizeDatum DatumOverlap
  split
  · rfl
  · dsimp only
    omega

private theorem gapDatum_overlap_iff {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} (order : WordDrawingOrder x h) (p q : Gap w) :
    DatumOverlap (gapDatum x h p) (gapDatum x h q) ↔ GapOverlap x p q := by
  unfold DatumOverlap GapOverlap
  rw [datum_left_endpoint order, datum_left_endpoint order, datum_right_endpoint order, datum_right_endpoint order]

private theorem gapDatum_heading {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} (order : WordDrawingOrder x h) (g : Gap w) :
    (gapDatum x h g).2.1 < (gapDatum x h g).2.2 ↔ goingRight w g.val = true := by
  have width := order.gaps g
  cases heading : goingRight w g.val <;>
    simp only [gapDatum, gapLeft, gapRight, heading, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · simp [width.not_gt]
  · simp [width]

private theorem staggerDatum_relation {line top : Nat} {d : Nat × Nat × Nat}
    (leP : d.2.1 ≤ line) (leQ : d.2.2 ≤ line) (different : d.2.1 ≠ d.2.2) :
    StaggeredColumnData d (staggerDatum line top d) := by
  obtain ⟨h,p,q⟩ := d
  change p ≤ line at leP
  change q ≤ line at leQ
  change p ≠ q at different
  by_cases atP : p = line <;> by_cases atQ : q = line <;>
    simp [StaggeredColumnData, staggerDatum, atP, atQ] <;> omega


private theorem low_datum_left_margin_of_slice {runs : List Run} {line margin : Nat}
    (ordered : (slice runs 0 line).all Run.wellOrdered = true)
    (room : ∀ r ∈ slice runs 0 line, margin < r.left)
    {d : Nat × Nat × Nat} (inside : d ∈ columnData (slice runs 0 line)) :
    margin < min d.2.1 d.2.2 := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp inside
  have ord := List.all_eq_true.mp ordered s.run s.runMem
  have extrema := traversalEndpoints_extrema_of_ordered ordered s
  have point := s.run.segment_endpoints_mem s.segmentMem
  change margin < min s.traversalEndpoints.1 s.traversalEndpoints.2
  rw [extrema.1]
  exact (room s.run s.runMem).trans_le (s.run.point_between_edges ord point.1).1

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram RayDiagram.Segment StackAssembly TunnelInsertion

private theorem normalizeDatum_heading {raw : List Run} {bound : Nat} {d : Nat × Nat × Nat}
    (bounded : d.2.1 ≤ bound ∧ d.2.2 ≤ bound) (different : d.2.1 ≠ d.2.2) :
    (normalizeDatum raw bound d).2.1 < (normalizeDatum raw bound d).2.2 ↔
      (decide (d.2.1 < d.2.2) ^^ !(raw.head?.map Run.forward).getD false) = true := by
  obtain ⟨h,p,q⟩ := d
  change p ≤ bound ∧ q ≤ bound at bounded
  change p ≠ q at different
  cases heading : (raw.head?.map Run.forward).getD false
  · by_cases earlier : p < q <;> simp [normalizeDatum, heading, earlier] <;> omega
  · simp [normalizeDatum, heading]


set_option maxHeartbeats 950000 in
/-- The normalized capped left slice has the correspondence needed
to recover the retained links and expose each port at the cut. -/
theorem capLeftSlice_exists_correspondence_of_slice {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line top bound : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : RayDiagram.check (drawWord x h) = true)
    (valid : RunConditions (slice (drawWord x h) 0 line))
    (sliceData : columnData (slice (drawWord x h) 0 line) =
      (retainedPositions (fun p => !rightBlock x line p)).map (clipDatumRight line ∘ gapDatum x h))
    (alternate : (retainedPositions (fun p => !rightBlock x line p)).IsChain (fun a b => a.val % 2 ≠ b.val % 2))
    (markerBefore : ∀ j, RetainedCut (sideColumns x line false) j → x (markerPoint j) < line)
    (crossAtOrAfter : ∀ j, joinsBlocks (rightBlock x line) j → line ≤ x (markerPoint j))
    (fresh : line ∉ stationAbscissas (drawWord x h)) (noLeft : ∀ r ∈ drawWord x h, r.left ≠ line)
    (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (margin : ∀ r ∈ slice (drawWord x h) 0 line, top+1+top < r.left)
    (hasPort : ∃ r ∈ slice (drawWord x h) 0 line, r.right = line)
    (ord : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight (capLeftSlice (drawWord x h) line top) bound)
    (within : ∀ r ∈ capLeftSlice (drawWord x h) line top, ∀ t ∈ r.points, t ≤ bound) :
    Nonempty (CappedSideCorrespondence x h line false xs hs) := by
  classical
  let raw := capLeftSlice (drawWord x h) line top
  let datum (p : Gap v) := normalizeDatum raw bound (gapDatum xs hs p)
  obtain ⟨e,ordered,shift,_,reads⟩ :=
    exists_capLeftSlice_columnMatch_of_slice checked valid.ordered sliceData alternate
      fresh noLeft bounded ord draw within
  obtain ⟨adj, head, last⟩ := capLeftSlice_indexed_connector_geometry_of_slice checked valid
    fresh noLeft bounded margin hasPort ord draw within
  let image (p : Gap w) : Gap v := if keep : !rightBlock x line p = true then (e ⟨p, keep⟩).val else 0
  let columns : Finset (Gap v) := Finset.univ.filter (fun p => hs (gapRun v p) ≤ top)
  have low (p : Gap v) : p ∈ columns ↔ hs (gapRun v p) ≤ top := by simp [columns]
  have readLow (p : Gap w) (pm : p ∈ sideColumns x line false) : !rightBlock x line p = true := by
    simp [mem_sideColumns.mp pm]
  have mapped (p : Gap w) (pm : p ∈ sideColumns x line false) : image p = (e ⟨p, readLow p pm⟩).val := by
    exact dite_eq_left (readLow p pm)
  have inSide (p : Gap w) (pm : p ∈ sideColumns x line false) : image p ∈ columns := by
    rw [mapped p pm, low]
    exact of_decide_eq_true (e ⟨p, readLow p pm⟩).property
  have orderImage (a b : Gap w) (am : a ∈ sideColumns x line false) (bm : b ∈ sideColumns x line false) :
      image a < image b ↔ a < b := by rw [mapped a am, mapped b bm]; exact ordered _ _
  have surjective {p : Gap v} (mem : p ∈ columns) : ∃ g ∈ sideColumns x line false, image g = p := by
    obtain ⟨g, eq⟩ := e.surjective ⟨p,decide_eq_true ((low p).mp mem)⟩
    have atLeft : g.val ∈ sideColumns x line false := by
      apply mem_sideColumns.mpr
      cases eq : rightBlock x line g.val
      · rfl
      · have property := g.property
        simp [eq] at property
    exact ⟨g.val,atLeft,(mapped g.val atLeft).trans (congrArg Subtype.val eq)⟩
  have parity (g : Gap w) (gm : g ∈ sideColumns x line false) :
      (g.val + shift)%2 = (image g).val%2 := by
    rw [mapped g gm]
    exact (reads ⟨g, readLow g gm⟩).1
  let clipped := clipDatumRight line ∘ gapDatum x h
  have dataAt (g : Gap w) (gm : g ∈ sideColumns x line false) :
      staggerDatum line top (clipped g) = datum (image g) := by
    rw [mapped g gm]
    exact (reads ⟨g,readLow g gm⟩).2
  have height (g : Gap w) (gm : g ∈ sideColumns x line false) :
      hs (gapRun v (image g)) = h (gapRun w g) := by
    simpa only [staggerDatum, normalizeDatum_height, datum, clipped, clipDatumRight, Function.comp_apply, gapDatum] using (congrArg Prod.fst (dataAt g gm)).symm
  have inside (p : Gap w) (pm : p ∈ sideColumns x line false) : x (gapLeft w p) < line :=
    Nat.lt_of_not_ge (of_decide_eq_false (mem_sideColumns.mp pm))
  have clippedLeft (p : Gap w) (pm : p ∈ sideColumns x line false) :
      min (clipped p).2.1 (clipped p).2.2 = x (gapLeft w p) := by
    have ends := datum_left_endpoint order p
    have before := inside p pm
    change min (min line (x p.castSucc)) (min line (x p.succ)) = x (gapLeft w p)
    change min (x p.castSucc) (x p.succ) = x (gapLeft w p) at ends
    omega
  have clippedRight (p : Gap w) :
      max (clipped p).2.1 (clipped p).2.2 = min line (x (gapRight w p)) := by
    have ends := datum_right_endpoint order p
    change max (min line (x p.castSucc)) (min line (x p.succ)) = min line (x (gapRight w p))
    change max (x p.castSucc) (x p.succ) = x (gapRight w p) at ends
    omega
  have clipDir (p : Gap w) (pm : p ∈ sideColumns x line false) :
      ((clipped p).2.1 < (clipped p).2.2 ↔ (gapDatum x h p).2.1 < (gapDatum x h p).2.2) := by
    have near := inside p pm
    rw [← datum_left_endpoint order p] at near
    change min line (gapDatum x h p).2.1 < min line (gapDatum x h p).2.2 ↔ _
    omega
  have distinctEnds {u : List Junction} {ys : WordPoint u → Nat} {ysH : RunIndex u → Nat}
      (drawingOrder : WordDrawingOrder ys ysH) (g : Gap u) :
      (gapDatum ys ysH g).2.1 ≠ (gapDatum ys ysH g).2.2 := by
    intro eq
    change ys g.castSucc = ys g.succ at eq
    have width := drawingOrder.gaps g
    cases dir : goingRight u g.val <;>
      simp only [gapLeft,gapRight,dir,Bool.false_eq_true,ite_false,ite_true] at width <;> omega
  have geom (g : Gap w) (gm : g ∈ sideColumns x line false) : StaggeredColumnData (clipped g) (datum (image g)) := by
    have ends := clippedRight g
    have before := (min_le_left line (x (gapRight w g)))
    have width := order.gaps g
    have left := clippedLeft g gm
    have lt := inside g gm
    have distinct : (clipped g).2.1 ≠ (clipped g).2.2 := by omega
    exact dataAt g gm ▸ staggerDatum_relation (by omega) (by omega) distinct
  have capBound := normalized_gapDatum_bounded ord draw within
  have direction (g : Gap w) (gm : g ∈ sideColumns x line false) :
      goingRight w g.val = (goingRight v (image g).val ^^ !((raw.head?.map Run.forward).getD false)) := by
    have same := (geom g gm).2.2.2
    change (normalizeDatum raw bound (gapDatum xs hs (image g))).2.1 <
      (normalizeDatum raw bound (gapDatum xs hs (image g))).2.2 ↔
      (clipped g).2.1 < (clipped g).2.2 at same
    have flag : decide ((gapDatum xs hs (image g)).2.1 < (gapDatum xs hs (image g)).2.2) =
        goingRight v (image g).val := Bool.eq_iff_iff.mpr
      ((Iff.of_eq decide_eq_true_eq).trans (gapDatum_heading ord (image g)))
    have target := normalizeDatum_heading (raw := raw) (capBound (image g)) (distinctEnds ord (image g))
    rw [flag] at target
    exact Bool.eq_iff_iff.mpr ((gapDatum_heading order g).symm.trans ((clipDir g gm).symm.trans (same.symm.trans target)))
  have overlap (g k : Gap w) (gm : g ∈ sideColumns x line false) (km : k ∈ sideColumns x line false)
      (cross : GapOverlap x g k) : GapOverlap xs (image g) (image k) := by
    have bothG := geom g gm
    have bothK := geom k km
    have crosses : DatumOverlap (clipped g) (clipped k) := by
      change min (clipped g).2.1 (clipped g).2.2 < max (clipped k).2.1 (clipped k).2.2 ∧
        min (clipped k).2.1 (clipped k).2.2 < max (clipped g).2.1 (clipped g).2.2
      rw [clippedLeft g gm, clippedLeft k km, clippedRight g, clippedRight k]
      exact ⟨lt_min (inside g gm) cross.1, lt_min (inside k km) cross.2⟩
    have rawOverlap : DatumOverlap (datum (image g)) (datum (image k)) :=
      ⟨bothG.2.1 ▸ crosses.1.trans_le bothK.2.2.1, bothK.2.1 ▸ crosses.2.trans_le bothG.2.2.1⟩
    exact (gapDatum_overlap_iff ord _ _).mp ((normalizeDatum_overlap_iff
      (raw := raw) (capBound (image g)) (capBound (image k))).mp rawOverlap)
  have keptCut (j : Fin w.length) (kept : RetainedCut (sideColumns x line false) j) :
      ∃ k : Fin v.length, image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ w.get j = v.get k := by
    have orderImage' : image j.castSucc < image j.succ :=
      (orderImage j.castSucc j.succ kept.1 kept.2).mpr Fin.castSucc_lt_succ
    let k : Fin v.length := ⟨(image j.castSucc).val, by
      have upper := (image j.succ).isLt
      change (image j.castSucc).val < (image j.succ).val at orderImage'
      omega⟩
    have leftEq : image j.castSucc = k.castSucc := Fin.ext rfl
    have markerMoved : (datum k.castSucc).2.2 = x (markerPoint j) := by
      rw [← leftEq, ← dataAt j.castSucc kept.1]
      change (if min line (x (markerPoint j)) = line then line+1+(top-h (gapRun w j.castSucc))
        else min line (x (markerPoint j))) = x (markerPoint j)
      rw [min_eq_right (markerBefore j kept).le, ite_eq_right (markerBefore j kept).ne]
    have nextKept : k.succ ∈ columns := by
      apply (low k.succ).mpr
      have earlier := (markerMoved.symm ▸ (markerBefore j kept).le)
      have prior := (low (image j.castSucc)).mp (inSide j.castSucc kept.1)
      rw [leftEq] at prior
      exact le_of_not_gt fun high => Nat.not_lt_of_ge earlier ((adj k).2.1 prior |>.mpr high)
    have rightEq : image j.succ = k.succ := by
      by_contra different
      have less : k.succ < image j.succ := by
        have index : k.succ.val = (image j.castSucc).val + 1 := rfl
        have ne : (image j.succ).val ≠ k.succ.val := fun eq => different (Fin.ext eq)
        change (image j.castSucc).val < (image j.succ).val at orderImage'
        change k.succ.val < (image j.succ).val
        rw [index] at ne ⊢
        exact lt_of_le_of_ne (Nat.succ_le_of_lt orderImage') ne.symm
      obtain ⟨g,gm,eq⟩ := surjective nextKept
      have afterOld : j.castSucc < g := (orderImage j.castSucc g kept.1 gm).mp
        (by rw [leftEq,eq]; exact Fin.castSucc_lt_succ)
      have beforeOld : g < j.succ := (orderImage g j.succ gm kept.2).mp (eq.symm ▸ less)
      change j.val < g.val at afterOld
      change g.val < j.val+1 at beforeOld
      omega
    have aHeight := height j.castSucc kept.1
    have bHeight := height j.succ kept.2
    rw [leftEq] at aHeight
    rw [rightEq] at bHeight
    exact ⟨k,leftEq,rightEq,capLeftSlice_matched_letter order injective checked ord draw within j k aHeight bHeight markerMoved⟩
  have rawMem (q : Gap v) : datum q ∈ columnData raw := by
    rw [columnData_before_normalize within ord draw]
    exact List.mem_map.mpr ⟨q, by simp, rfl⟩
  have capCover (cap : Gap v) (high : top < hs (gapRun v cap)) (q : Gap v) (qm : q ∈ columns) :
      GapOverlap xs q cap ∧ hs (gapRun v q) < hs (gapRun v cap) := by
    have above : top < (datum cap).1 := by simpa [datum, gapDatum] using high
    obtain ⟨capLeft,capRight⟩ := capLeftSlice_high_column_extent bounded margin (rawMem cap) above
    obtain ⟨g,gm,eq⟩ := surjective qm
    have orderData := geom g gm
    have oldMem : clipped g ∈ columnData (slice (drawWord x h) 0 line) := by
      rw [sliceData]
      exact List.mem_map.mpr ⟨g, mem_retainedPositions.mpr (readLow g gm), rfl⟩
    have space := low_datum_left_margin_of_slice valid.ordered margin oldMem
    have rawOverlap : DatumOverlap (datum q) (datum cap) := by
      rw [← eq]
      have span : min (clipped g).2.1 (clipped g).2.2 ≤
          max (clipped g).2.1 (clipped g).2.2 := by omega
      have farSide := (space.trans_le span).trans_le orderData.2.2.1
      have leftG := (clippedLeft g gm).trans_lt ((inside g gm).trans capRight)
      exact ⟨orderData.2.1 ▸ leftG, capLeft.trans_lt farSide⟩
    exact ⟨(gapDatum_overlap_iff ord _ _).mp ((normalizeDatum_overlap_iff (raw := raw)
        (capBound q) (capBound cap)).mp rawOverlap), ((low q).mp qm).trans_lt high⟩
  refine ⟨⟨image,columns,inSide,?_,shift,!((raw.head?.map Run.forward).getD false),
    parity,direction,overlap,height,keptCut,?_⟩⟩
  · intro a am b bm eq
    have comparison := orderImage a b am bm
    have comparison' := orderImage b a bm am
    rcases lt_trichotomy a b with earlier | equal | later
    · exact (lt_irrefl _ (eq ▸ comparison.mpr earlier)).elim
    · exact equal
    · exact (lt_irrefl _ (eq.symm ▸ comparison'.mpr later)).elim
  · intro j crosses p pm incident
    have lineAt := crossAtOrAfter j crosses
    have oldParity := parity p pm
    have member := inSide p pm
    have lowHere := (low (image p)).mp member
    rcases incident with rfl | rfl
    · have portRight : line < (datum (image j.castSucc)).2.2 := by
        rw [← dataAt j.castSucc pm]
        change line < (if min line (x (markerPoint j)) = line then line+1+(top-h (gapRun w j.castSucc))
          else min line (x (markerPoint j)))
        rw [min_eq_left lineAt, ite_eq_left rfl]
        omega
      have beforeLast : (image j.castSucc).val < v.length := by
        by_contra! atEnd
        have same : image j.castSucc = Fin.last v.length := Fin.ext (by
          change (image j.castSucc).val = v.length
          exact Nat.le_antisymm (Nat.le_of_lt_succ (image j.castSucc).isLt) atEnd)
        rw [same] at lowHere portRight
        exact (last lowHere).not_gt portRight
      let k : Fin v.length := ⟨(image j.castSucc).val,beforeLast⟩
      have eq : image j.castSucc = k.castSucc := Fin.ext rfl
      rw [eq] at lowHere portRight member oldParity
      have above := ((adj k).2.1 lowHere).mp portRight
      have notLeft : k.castSucc ≠ k.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
      refine ⟨k,k.succ,fun mem => (((low k.succ).mp mem).not_gt above),Or.inr ⟨rfl,member⟩,?_,?_,capCover _ above⟩
      · simp only [portColumn, ite_eq_right notLeft, eq]
      · exact oldParity
    · have portLeft : line < (datum (image j.succ)).2.1 := by
        rw [← dataAt j.succ pm]
        change line < (if min line (x (markerPoint j)) = line then line+1+(top-h (gapRun w j.succ))
          else min line (x (markerPoint j)))
        rw [min_eq_left lineAt, ite_eq_left rfl]
        omega
      have afterFirst : 0 < (image j.succ).val := by
        by_contra! atBeginning
        have same : image j.succ = 0 := Fin.ext (by change (image j.succ).val = 0; exact Nat.eq_zero_of_le_zero atBeginning)
        rw [same] at lowHere portLeft
        exact (head lowHere).not_gt portLeft
      let k : Fin v.length := ⟨(image j.succ).val - 1, by have hi := (image j.succ).isLt; omega⟩
      have eq : image j.succ = k.succ := Fin.ext (by change _ = (image j.succ).val - 1 + 1; omega)
      rw [eq] at lowHere portLeft member oldParity
      have above := ((adj k).2.2 lowHere).mp portLeft
      refine ⟨k,k.castSucc,fun mem => (((low k.castSucc).mp mem).not_gt above),Or.inl ⟨rfl,member⟩,?_,?_,capCover _ above⟩
      · simp only [portColumn, ite_true, eq]
      · change (j.val+1+shift)%2 = (k.val+1)%2 at oldParity
        omega

set_option maxHeartbeats 950000 in
/-- The normalized capped left slice has the correspondence needed
to recover all original retained links and expose every ray port. -/
theorem capLeftSlice_exists_correspondence {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line top bound : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : RayDiagram.check (drawWord x h) = true) (separator : DiagramSeparator x line)
    (fresh : line ∉ stationAbscissas (drawWord x h)) (noLeft : ∀ r ∈ drawWord x h, r.left ≠ line)
    (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (margin : ∀ r ∈ slice (drawWord x h) 0 line, top+1+top < r.left)
    (hasPort : ∃ r ∈ slice (drawWord x h) 0 line, r.right = line)
    (ord : WordDrawingOrder xs hs)
    (draw : drawWord xs hs = orientRight (capLeftSlice (drawWord x h) line top) bound)
    (within : ∀ r ∈ capLeftSlice (drawWord x h) line top, ∀ t ∈ r.points, t ≤ bound) :
    Nonempty (CappedSideCorrespondence x h line false xs hs) := by
  let keep (p : Gap w) := !rightBlock x line p
  have zero : IsSeparator (drawWord x h) 0 := by intro r rm a b seg cross; omega
  have sep := separator.isSeparator order injective
  have valid := (RunConditions.of_check checked).slice zero sep
  have before (p : Gap w) (pm : p ∈ sideColumns x line false) :
      max (gapDatum x h p).2.1 (gapDatum x h p).2.2 ≤ line := by
    rw [datum_right_endpoint order]
    exact (separator.separated p).resolve_right (of_decide_eq_false (mem_sideColumns.mp pm))
  have markerBefore (j : Fin w.length) (kept : RetainedCut (sideColumns x line false) j) :
      x (markerPoint j) < line := by
    have le := (le_max_right (gapDatum x h j.castSucc).2.1 _).trans (before j.castSucc kept.1)
    change x (markerPoint j) ≤ line at le
    apply lt_of_le_of_ne le
    intro atLine
    cases ray : (w.get j).switchWalls
    · have station : IsStation w (markerPoint j) := station_of_turn ray
      apply fresh
      rw [drawWord_stations]
      exact List.mem_map.mpr ⟨markerPoint j,mem_stationIndices_iff.mpr station,atLine⟩
    · have crosses := separator.joinsBlocks_iff.mpr ⟨ray,atLine⟩
      exact crosses ((mem_sideColumns.mp kept.1).trans (mem_sideColumns.mp kept.2).symm)
  have sliceData : columnData (slice (drawWord x h) 0 line) =
      (retainedPositions keep).map (clipDatumRight line ∘ gapDatum x h) := by
    rw [columnData_leftSlice (ordered_of_check checked) sep, retained_columnData order separator]
    apply List.map_congr_left
    intro p pm
    have side := show keep p = true from mem_retainedPositions.mp pm
    have mem : p ∈ sideColumns x line false := by
      apply mem_sideColumns.mpr
      cases eq : rightBlock x line p <;> simp_all [keep]
    have le := before p mem
    simp only [Function.comp_apply, clipDatumRight, min_eq_right ((le_max_left _ _).trans le),
      min_eq_right ((le_max_right _ _).trans le), Prod.mk.eta]
  have test : (fun g => rightBlock x line g == false) = keep := by
    funext g
    cases value : rightBlock x line g <;> simp [keep,value]
  have alternate := retainedPositions_separator_alternate separator order injective (fun {_ _} => stations) checked false
  rw [test] at alternate
  exact capLeftSlice_exists_correspondence_of_slice order injective checked valid sliceData alternate markerBefore
    (fun j cross => (separator.joinsBlocks_iff.mp cross).2.ge) fresh noLeft bounded margin hasPort ord draw within

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

/-- Capping at the right separator leaves every segment crossing an
earlier separator at an artificial cap height. -/
theorem capLeftSlice_low_separated {runs : List Run} {left right top : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top)) :
    ∀ r ∈ capLeftSlice runs right top, r.height ≤ top → ∀ a b, (a, b) ∈ r.segments →
      ¬ (a < left ∧ left < b) := by
  let capped := capLeftSlice runs right top
  intro r rm low a b seg
  let s : Segment capped := ⟨r, a, b, rm, seg⟩
  let data := (s.height, s.traversalEndpoints)
  have mem : data ∈ columnData capped := List.mem_map.mpr ⟨s, mem_all s, rfl⟩
  have kept : data ∈ (columnData capped).filter fun d => d.1 ≤ top :=
    List.mem_filter.mpr ⟨mem, decide_eq_true low⟩
  rw [columnData_capLeftSlice_exact checked second bounded] at kept
  obtain ⟨datum, hit, eq⟩ := List.mem_map.mp kept
  obtain ⟨source, fits⟩ := List.mem_filter.mp hit
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp source
  have cuts := (first old.run old.runMem old.left old.right old.segmentMem)
  have rightEnd := of_decide_eq_true fits
  have oldOrder := ordered_of_check checked
  have oldEnds := traversalEndpoints_extrema_of_ordered oldOrder old
  have newEnds := traversalEndpoints_extrema_of_ordered valid.ordered s
  have different : old.traversalEndpoints.1 ≠ old.traversalEndpoints.2 := by
    have pos := old.nonempty checked
    rw [← oldEnds.1, ← oldEnds.2] at pos
    omega
  have geom := staggerDatum_relation (top := top) ((le_max_left _ _).trans rightEnd)
    ((le_max_right _ _).trans rightEnd) different
  have sameLeft : s.left = old.left := by
    have lo := geom.2.1
    change min (staggerDatum right top (old.height, old.traversalEndpoints)).2.1
      (staggerDatum right top (old.height, old.traversalEndpoints)).2.2 =
      min old.traversalEndpoints.1 old.traversalEndpoints.2 at lo
    rw [eq] at lo
    exact newEnds.1.symm.trans (lo.trans oldEnds.1)
  have lOrR : old.right ≤ left ∨ left ≤ old.left := by omega
  rcases lOrR with before | after
  · have lo : old.traversalEndpoints.1 ≠ right := by omega
    have hi : old.traversalEndpoints.2 ≠ right := by omega
    have same : (old.height, old.traversalEndpoints) = data := by
      simpa [staggerDatum, lo, hi] using eq
    have rightEq : s.right = old.right :=
      newEnds.2.symm.trans ((congrArg (fun d : Nat × Nat × Nat => max d.2.1 d.2.2) same).symm.trans oldEnds.2)
    have bound : s.right ≤ left := rightEq ▸ before
    exact fun cross => cross.2.not_ge bound
  · have bound : left ≤ s.left := sameLeft ▸ after
    exact fun cross => cross.1.not_ge bound

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

/-- Horizontal reflection preserves traversal order and maps the
endpoints of every column. -/
theorem columnData_reflect_horizontal (runs : List Run) (bound : Nat) :
    columnData (runs.map (Run.reindex (bound - ·) id)) =
      (columnData runs).map (fun (h, p, q) => (h, bound - p, bound - q)) := by
  simp only [columnData, Segment.height, all_traversalData, List.flatMap_map, List.map_flatMap]
  congr 1
  funext r
  let s := r.reindex (bound - ·) id
  change (s.points.zip s.points.tail).map (s.height, ·) =
    ((r.points.zip r.points.tail).map (r.height, ·)).map (fun (h, p, q) => (h, bound - p, bound - q))
  have points : s.points = r.points.map (bound - ·) := by
    simp [s, Run.reindex, Run.points, List.map_map, Function.comp_def]
    intros
    rfl
  rw [points, ← List.map_tail, List.zip_map, List.map_map, List.map_map]
  rfl

/-- Columns at or below a fixed height are unchanged by clipping at
a cut they do not cross. Unmarked columns above the height may cross. -/
theorem columnData_leftSlice_filter_height {runs : List Run} {line top : Nat}
    (ordered : runs.all Run.wellOrdered = true)
    (separated : ∀ r ∈ runs, r.height ≤ top ∨ r.marks ≠ [] →
      ∀ a b, (a, b) ∈ r.segments → ¬ (a < line ∧ line < b)) :
    ((columnData (slice runs 0 line)).filter fun d => d.1 ≤ top) =
      (columnData runs).filter (fun d => decide (d.1 ≤ top) && decide (max d.2.1 d.2.2 ≤ line)) := by
  rw [columnData_leftSlice_of_unmarked_crossings ordered
    (fun r rm marks => separated r rm (.inr marks)), List.filter_map]
  conv_rhs => rw [← List.map_id
    ((columnData runs).filter (fun d => decide (d.1 ≤ top) && decide (max d.2.1 d.2.2 ≤ line)))]
  have select :
      ((columnData runs).filter (fun d => min d.2.1 d.2.2 < line)).filter
        ((fun d => decide (d.1 ≤ top)) ∘ clipDatumRight line) =
      (columnData runs).filter (fun d => decide (d.1 ≤ top) && decide (max d.2.1 d.2.2 ≤ line)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro d inData
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp inData
    have endpoints := traversalEndpoints_extrema_of_ordered ordered s
    have sOrd := List.all_eq_true.mp ordered s.run s.runMem
    have positive := s.run.segment_lt sOrd s.segmentMem
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, clipDatumRight, Bool.and_eq_true, decide_eq_true_eq,
      endpoints.1, endpoints.2, Segment.height]
    exact and_congr_right fun low => ⟨fun before => Nat.not_lt.mp (fun after =>
      separated s.run s.runMem (.inl (of_decide_eq_true low)) s.left s.right s.segmentMem ⟨before, after⟩),
      fun after => positive.trans_le after⟩
  rw [select]
  apply List.map_congr_left
  intro d dm
  have hit := (List.mem_filter.mp dm).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  have endBound : max d.2.1 d.2.2 ≤ line := hit.2
  rcases d with ⟨h, p, q⟩
  simp [clipDatumRight, min_eq_right ((le_max_left p q).trans endBound),
    min_eq_right ((le_max_right p q).trans endBound)]

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

private theorem reflected_cap_separated {runs : List Run} {left right top bound : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top))
    (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound) :
    ∀ s ∈ (capLeftSlice runs right top).map (Run.reindex (bound - ·) id),
      s.height ≤ top ∨ s.marks ≠ [] → ∀ a b, (a, b) ∈ s.segments →
      ¬ (a < bound - left ∧ bound - left < b) := by
  let capped := capLeftSlice runs right top
  let mirror := Run.reindex (bound - ·) id
  let reflected := capped.map mirror
  let cut := bound - left
  have ord := (valid.reflect_horizontal within).ordered
  intro s sm real a b seg
  obtain ⟨r, rm, rfl⟩ := List.mem_map.mp sm
  have rLow : r.height ≤ top := by
    rcases real with low | marked
    · exact low
    obtain ⟨m, mm⟩ := List.exists_mem_of_ne_nil _ marked
    obtain ⟨oldMark, hit, _⟩ := List.mem_map.mp mm
    obtain ⟨old, oldMem, level, _⟩ := capLeftSlice_mark_origin checked rm hit
    exact level.trans_le (bounded old oldMem)
  intro cross
  have sOrd := List.all_eq_true.mp ord (mirror r) sm
  have ends := (mirror r).segment_endpoints_mem seg
  have lo := ((mirror r).point_between_edges sOrd ends.1).1.trans_lt cross.1
  have hi := cross.2.trans_le ((mirror r).point_between_edges sOrd ends.2).2
  have mleft : (mirror r).left = bound - r.right := by
    change min (bound - r.start) (bound - r.finish) = bound - max r.start r.finish
    omega
  have mright : (mirror r).right = bound - r.left := by
    change max (bound - r.start) (bound - r.finish) = bound - min r.start r.finish
    omega
  have rBound := within r rm r.right r.edge_points.2
  have oldCross : r.left < left ∧ left < r.right := by rw [mleft] at lo; rw [mright] at hi; change bound - r.right < bound - left at lo; change bound - left < bound - r.left at hi; omega
  have oldSep : IsSeparator [r] left := by
    intro s sm u v uv
    have same := List.mem_singleton.mp sm
    subst s
    exact capLeftSlice_low_separated checked first second apart bounded valid r rm rLow u v uv
  obtain ⟨color, ray⟩ := markAt_of_separator_crossing oldSep List.mem_cons_self oldCross
  have port : (cut, color) ∈ (mirror r).marks := List.mem_map.mpr ⟨(left, color), ray, rfl⟩
  have point : cut ∈ (mirror r).points := by
    simp [Run.points, List.mem_map.mpr ⟨(cut, color), port, rfl⟩]
  exact (mirror r).no_point_inside_segment sOrd seg point cross

/-- The low columns of the double cap are exactly the original
columns between the separators, in traversal order. Only endpoints
on the two cuts are staggered, in the reflected coordinates. -/
theorem columnData_middle_cap_exact {runs : List Run} {left right top bound capTop : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top))
    (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop) :
    let capped := capLeftSlice runs right top
    let reflected := capped.map (Run.reindex (bound - ·) id)
    let cut := bound - left
    ((columnData (capLeftSlice reflected cut capTop)).filter fun d => d.1 ≤ top) =
      ((columnData runs).filter fun d => decide (max d.2.1 d.2.2 ≤ right) &&
        decide (left ≤ min d.2.1 d.2.2)).map
        (staggerDatum cut capTop ∘ (fun (h, p, q) => (h, bound - p, bound - q)) ∘ staggerDatum right top) := by
  let capped := capLeftSlice runs right top
  let mirror := Run.reindex (bound - ·) id
  let reflected := capped.map mirror
  let cut := bound - left
  let reflectDatum (d : Nat × Nat × Nat) := (d.1, bound - d.2.1, bound - d.2.2)
  let kept (d : Nat × Nat × Nat) := decide (max d.2.1 d.2.2 ≤ cut)
  let low (d : Nat × Nat × Nat) := decide (d.1 ≤ top)
  have ord := (valid.reflect_horizontal within).ordered
  have tall' (s : Run) (sm : s ∈ reflected) : s.height ≤ capTop := by
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp sm
    exact tall r rm
  have separated := reflected_cap_separated checked first second apart bounded valid leftBound within
  change ((columnData (capLeftSlice reflected cut capTop)).filter low) = _
  have byHeight : ((columnData (capLeftSlice reflected cut capTop)).filter low) =
      ((columnData (slice reflected 0 cut)).filter low).map (staggerDatum cut capTop) := by
    have heights : ((columnData (capLeftSlice reflected cut capTop)).filter fun d => d.1 ≤ capTop).filter low =
        (columnData (capLeftSlice reflected cut capTop)).filter low := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro d _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, low, decide_eq_true_eq]
      exact ⟨And.left, fun small => ⟨small, small.trans topLe⟩⟩
    rw [← heights, columnData_capLeftSlice_exact_of_slice tall', List.filter_map]
    rfl
  rw [byHeight, columnData_leftSlice_filter_height ord separated]
  have reflectedLow : (columnData reflected).filter low =
      ((columnData capped).filter low).map reflectDatum := by
    rw [columnData_reflect_horizontal, List.filter_map]
    rfl
  have filters : (columnData reflected).filter
        (fun d => decide (d.1 ≤ top) && decide (max d.2.1 d.2.2 ≤ cut)) =
      ((columnData reflected).filter low).filter kept := by
    rw [List.filter_filter]
    simp only [low, kept, Bool.and_comm]
  rw [filters, reflectedLow, columnData_capLeftSlice_exact checked second bounded, List.map_map, List.filter_map,
    List.map_map, List.filter_filter]
  change _ = ((columnData runs).filter fun d => decide (max d.2.1 d.2.2 ≤ right) &&
    decide (left ≤ min d.2.1 d.2.2)).map (staggerDatum cut capTop ∘ reflectDatum ∘ staggerDatum right top)
  congr 1
  apply List.filter_congr
  rintro ⟨h, p, q⟩ _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, kept, reflectDatum, Function.comp_apply, staggerDatum]
  constructor
  · rintro ⟨endBound, fits⟩
    have pBound := (le_max_left p q).trans fits
    have qBound := (le_max_right p q).trans fits
    constructor
    · exact fits
    · split at endBound <;> split at endBound <;> omega
  · rintro ⟨fits, beginBound⟩
    refine ⟨?_, fits⟩
    split <;> split <;> omega

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment ComponentAssembly GluingCandidate

/-- Index the middle columns on both drawings in traversal order. -/
theorem exists_middle_cap_columnMatch {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {left right top bound capTop bound' : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (first : DiagramSeparator x left) (second : DiagramSeparator x right)
    (apart : left < right) (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (valid : RunConditions (capLeftSlice (drawWord x h) right top))
    (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice (drawWord x h) right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice (drawWord x h) right top, r.height ≤ capTop)
    (ord : WordDrawingOrder xs hs) :
    let capped := capLeftSlice (drawWord x h) right top
    let reflected := capped.map (Run.reindex (bound - ·) id)
    let cut := bound - left
    let raw := capLeftSlice reflected cut capTop
    (draw : drawWord xs hs = orientRight raw bound') →
    (inside : ∀ r ∈ raw, ∀ p ∈ r.points, p ≤ bound') →
    ∃ e : {g : Gap w // (rightBlock x left g && !rightBlock x right g) = true} ≃
          {g : Gap v // decide (hs (gapRun v g) ≤ top) = true},
      (∀ g k, (e g).val < (e k).val ↔ g.val < k.val) ∧
      ∀ g, (staggerDatum cut capTop ∘ (fun (level, p, q) => (level, bound - p, bound - q)) ∘
        staggerDatum right top) (gapDatum x h g.val) =
      normalizeDatum raw bound' (gapDatum xs hs (e g).val) := by
  dsimp only
  intro draw inside
  let runs := drawWord x h
  let raw := capLeftSlice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id)) (bound - left) capTop
  let keep (g : Gap w) := rightBlock x left g && !rightBlock x right g
  let kept (g : Gap v) := decide (hs (gapRun v g) ≤ top)
  let convert := staggerDatum (bound - left) capTop ∘
    (fun (level, p, q) => (level, bound - p, bound - q)) ∘ staggerDatum right top
  let datum (g : Gap v) := normalizeDatum raw bound' (gapDatum xs hs g)
  have data := columnData_middle_cap_exact checked (first.isSeparator order injective)
    (second.isSeparator order injective) apart bounded valid leftBound within topLe tall
  change ((columnData raw).filter fun d => d.1 ≤ top) = _ at data
  rw [columnData_before_normalize inside ord draw, List.filter_map, indexed_columnData order,
    List.filter_map, List.map_map] at data
  have source :
      ((List.finRange (w.length+1)).filter ((fun d : Nat × Nat × Nat =>
        decide (max d.2.1 d.2.2 ≤ right) && decide (left ≤ min d.2.1 d.2.2)) ∘ gapDatum x h)) =
      retainedPositions keep := by
    unfold retainedPositions
    apply List.filter_congr
    intro g _
    simp only [Function.comp_apply, datum_left_endpoint order, datum_right_endpoint order, keep]
    have sep := second.separated g
    have width := order.gaps g
    unfold rightBlock
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have target : ((List.finRange (v.length+1)).filter ((fun d : Nat × Nat × Nat => decide (d.1 ≤ top)) ∘
      datum)) = retainedPositions kept := by
    unfold retainedPositions
    apply List.filter_congr
    intro g _
    simp [kept, datum, Function.comp_apply, gapDatum]
  change (((List.finRange (v.length+1)).filter ((fun d : Nat × Nat × Nat =>
    decide (d.1 ≤ top)) ∘ datum)).map datum) = _ at data
  rw [target, source] at data
  have relation : List.Forall₂ (fun a b => convert a = b)
      ((retainedPositions keep).map (gapDatum x h)) ((retainedPositions kept).map datum) := by
    rw [data, ← List.map_map]
    induction (retainedPositions keep).map (gapDatum x h) with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih
  exact exists_retainedPositionEquiv relation

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

/-- Record the number of skipped positions before each retained
position. -/
private def skippedBefore (base : Nat) : List Bool → List Nat
  | [] => []
  | true :: more => base :: skippedBefore base more
  | false :: more => skippedBefore (base + 1) more

private theorem selectedIndices_eq_skippedBefore (mask : List Bool) (base rank : Nat) :
    selectedIndices (base + rank) mask =
      ((skippedBefore base mask).zipIdx rank).map (fun (a, i) => a + i) := by
  induction mask generalizing base rank with
  | nil => rfl
  | cons bit rest ih =>
    cases bit
    · simpa only [selectedIndices, Bool.false_eq_true, ite_false, skippedBefore,
        Nat.add_right_comm base rank 1] using ih (base + 1) rank
    · simp only [selectedIndices, ite_true, skippedBefore, List.zipIdx_cons, List.map_cons]
      rw [← ih, Nat.add_assoc]

private theorem selectedIndices_chain_iff (mask : List Bool) :
    (selectedIndices 0 mask).IsChain (fun a b => a % 2 ≠ b % 2) ↔
      (skippedBefore 0 mask).IsChain (fun a b => a % 2 = b % 2) := by
  have eq := selectedIndices_eq_skippedBefore mask 0 0
  rw [Nat.zero_add] at eq
  rw [eq, List.isChain_iff_getElem, List.isChain_iff_getElem]
  have test (i : Nat) (hi : i+1 < (skippedBefore 0 mask).length) :
      (((skippedBefore 0 mask).zipIdx 0).map (fun (a,j) => a+j))[i]'(by simpa using (Nat.lt_of_succ_lt hi)) % 2 ≠
      (((skippedBefore 0 mask).zipIdx 0).map (fun (a,j) => a+j))[i+1]'(by simpa using hi) % 2 ↔
      (skippedBefore 0 mask)[i] % 2 = (skippedBefore 0 mask)[i+1] % 2 := by
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    omega
  exact ⟨fun step i hi => (test i hi).mp (step i (by simpa using hi)),
    fun step i hi => (test i (by simpa using hi)).mpr (step i (by simpa using hi))⟩

private theorem skippedBefore_filter_sublist {α : Type} (xs : List α) (low keep : α → Bool)
    (preserve : ∀ a ∈ xs, low a = false → keep a = true) (base : Nat) :
    (skippedBefore base ((xs.filter keep).map low)).Sublist (skippedBefore base (xs.map low)) := by
  induction xs generalizing base with
  | nil => exact .slnil
  | cons a rest ih =>
    have tail := ih (fun b bm => preserve b (List.mem_cons_of_mem _ bm))
    cases level : low a
    · have held := preserve a List.mem_cons_self level
      simpa [List.filter_cons, held, level, skippedBefore] using tail (base+1)
    · cases held : keep a
      · simpa [List.filter_cons, held, level, skippedBefore] using (tail base).cons base
      · simpa [List.filter_cons, held, level, skippedBefore] using (tail base).cons_cons base

/-- Removing only retained positions preserves alternating parity
of the remaining retained positions, after renumbering. -/
private theorem selectedIndices_alternate_filter {α : Type} {xs : List α} {low keep : α → Bool}
    (preserve : ∀ a ∈ xs, low a = false → keep a = true)
    (parity : (selectedIndices 0 (xs.map low)).IsChain (fun a b => a % 2 ≠ b % 2)) :
    (selectedIndices 0 ((xs.filter keep).map low)).IsChain (fun a b => a % 2 ≠ b % 2) := by
  rw [selectedIndices_chain_iff] at parity ⊢
  exact parity.pairwise.sublist
    (skippedBefore_filter_sublist xs low keep preserve 0) |>.isChain

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

private theorem selectedIndices_length_map {α : Type} (xs : List α) (keep : α → Bool) (base : Nat) :
    (selectedIndices base (xs.map keep)).length = (xs.filter keep).length := by
  induction xs generalizing base with
  | nil => rfl
  | cons a tail ih =>
    cases read : keep a <;> simp [selectedIndices, read, ih]

private theorem forall₂_selectedIndices_of_filter {α : Type} {xs : List α} {small large : α → Bool}
    (included : ∀ a ∈ xs, small a = true → large a = true)
    (rel : Nat → Nat → Prop) {base rank : Nat}
    (aligned : List.Forall₂ rel (selectedIndices base (xs.map large))
      (List.range' rank (xs.filter large).length)) :
    List.Forall₂ rel (selectedIndices base (xs.map small)) (selectedIndices rank ((xs.filter large).map small)) := by
  induction xs generalizing base rank with
  | nil => exact .nil
  | cons a rest ih =>
    have subset := fun b bm => included b (List.mem_cons_of_mem _ bm)
    cases broad : large a
    · have narrow : small a = false := Bool.eq_false_iff.mpr (fun yes =>
        Bool.false_ne_true (broad.symm.trans (included a List.mem_cons_self yes)))
      simp only [List.map_cons, List.filter_cons, broad, narrow, Bool.false_eq_true, ite_false,
        selectedIndices] at aligned ⊢
      exact ih subset aligned
    · simp only [List.map_cons, List.filter_cons, broad, ite_true, selectedIndices, List.length_cons,
        List.range'_succ] at aligned
      cases aligned with
      | cons head tail =>
        cases narrow : small a
        · simpa only [List.filter_cons, broad, ite_true, List.map_cons, narrow, selectedIndices,
            Bool.false_eq_true, ite_false] using ih subset tail
        · simpa only [List.filter_cons, broad, ite_true, List.map_cons, narrow, selectedIndices] using
            List.Forall₂.cons head (ih subset tail)

private theorem parity_chain_range {xs : List Nat} {rank shift : Nat}
    (parity : xs.IsChain (fun a b => a % 2 ≠ b % 2))
    (head : ∀ a ∈ xs.head?, a % 2 = (rank + shift) % 2) :
    List.Forall₂ (fun a i => a % 2 = (i + shift) % 2) xs (List.range' rank xs.length) := by
  induction xs generalizing rank with
  | nil => exact .nil
  | cons a rest ih =>
    rw [List.length_cons, List.range'_succ]
    have current := head a (by simp)
    refine .cons current (ih parity.tail (fun b bm => ?_))
    have opposite := (List.isChain_cons.mp parity).1 b bm
    omega

private theorem parity_chain_of_forall₂ {xs ys : List Nat} {shift : Nat}
    (bridge : List.Forall₂ (fun a b => a % 2 = (b + shift) % 2) xs ys)
    (parity : ys.IsChain (fun a b => a % 2 ≠ b % 2)) :
    xs.IsChain (fun a b => a % 2 ≠ b % 2) := by
  induction bridge with
  | nil => exact .nil
  | cons head tail ih =>
    rw [List.isChain_cons] at parity ⊢
    refine ⟨?_, ih parity.2⟩
    cases tail with
    | nil => simp
    | @cons a b _ _ same _ =>
      intro p pm
      have read := Option.mem_def.mp pm
      have opposite := parity.1 b (by simp)
      simp only [List.head?_cons, Option.some.injEq] at read
      subst p
      omega

/-- Parity alternation through each of two successive selections
gives parity alternation through their composition. -/
private theorem selectedIndices_alternate_refine {α : Type} {xs : List α} {small large : α → Bool}
    (included : ∀ a ∈ xs, small a = true → large a = true)
    (outer : (selectedIndices 0 (xs.map large)).IsChain (fun a b => a % 2 ≠ b % 2))
    (inner : (selectedIndices 0 ((xs.filter large).map small)).IsChain (fun a b => a % 2 ≠ b % 2)) :
    (selectedIndices 0 (xs.map small)).IsChain (fun a b => a % 2 ≠ b % 2) := by
  let indices := selectedIndices 0 (xs.map large)
  let shift := indices.head?.getD 0 % 2
  have head (a : Nat) (am : a ∈ indices.head?) : a % 2 = (0 + shift) % 2 := by
    have read := Option.mem_def.mp am
    simp [shift, read]
  have aligned := parity_chain_range outer head
  rw [selectedIndices_length_map] at aligned
  exact parity_chain_of_forall₂
    (forall₂_selectedIndices_of_filter included (fun a i => a % 2 = (i + shift) % 2) aligned) inner

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment RayMatching ComponentAssembly GluingCandidate

/-- Every artificial run of the first cap crosses the second cut
and has no marks. -/
private theorem capLeftSlice_high_crosses {runs : List Run} {left right top : Nat}
    (apart : left < right) (room : top + 1 + top < left)
    (heights : ∀ r ∈ slice runs 0 right, r.height ≤ top)
    {r : Run} (rm : r ∈ capLeftSlice runs right top) (high : top < r.height) :
    r.left < left ∧ right < r.right ∧ r.marks = [] := by
  let core := slice runs 0 right
  let pairs := (leftSlicePortEdges runs right).map (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let far (s : Run) := min (boundaryCapHeight top s) (portMate pairs (boundaryCapHeight top s))
  let move (s : Run) := s.moveRightBoundary right (boundaryPortX right top s)
  let cap (s : Run) := boundaryCap right top (far s) s
  have perm : (core.map move ++ (core.filter fun s => s.right = right).map cap).Perm
      (capLeftSlice runs right top) := insertBoundaryCaps_perm right top far core
  rcases List.mem_append.mp (perm.mem_iff.mpr rm) with moved | artificial
  · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp moved
    exact (high.not_ge (heights s sm)).elim
  · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp artificial
    have ht := heights s (List.mem_of_mem_filter sm)
    have before : far s < left := by dsimp [far, boundaryCapHeight]; omega
    have bounds := boundaryCap_bounds (top := top) s (before.trans apart)
    have beyond : right < boundaryPortX right top s := by unfold boundaryPortX; omega
    exact ⟨bounds.1.trans_lt before, beyond.trans_le bounds.2.1.symm.le, bounds.2.2.2.2⟩

/-- The retained middle columns of the second cap alternate parity
in the double-cap traversal. -/
private theorem middle_cap_mask_alternate {runs : List Run} {left right top bound capTop : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (path : RunConnections (capLeftSlice runs right top))
    (valid : RunConditions (capLeftSlice runs right top))
    (room : top + 1 + top < left) (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop)
    (rightFresh : right ∉ stationAbscissas runs) (rightNoLeft : ∀ r ∈ runs, r.left ≠ right) :
    let capped := capLeftSlice runs right top
    let reflected := capped.map (Run.reindex (bound - ·) id)
    let cut := bound - left
    (fresh : cut ∉ stationAbscissas reflected) →
    (noLeft : ∀ r ∈ reflected, r.left ≠ cut) →
    ((slice reflected 0 cut).all Run.wellOrdered = true) →
    (selectedIndices 0 ((columnData (capLeftSlice reflected cut capTop)).map
      (fun d => decide (d.1 ≤ top)))).IsChain (fun a b => a % 2 ≠ b % 2) := by
  dsimp only
  intro fresh noLeft sliceOrder
  let capped := capLeftSlice runs right top
  let mirror := Run.reindex (bound - ·) id
  let reflected := capped.map mirror
  let cut := bound - left
  let core := slice reflected 0 cut
  let raw := capLeftSlice reflected cut capTop
  let low (d : Nat × Nat × Nat) := decide (d.1 ≤ top)
  let large (d : Nat × Nat × Nat) := decide (d.1 ≤ capTop)
  let keep (d : Nat × Nat × Nat) := decide (min d.2.1 d.2.2 < cut)
  have original := (RunConditions.of_check checked).slice (show IsSeparator runs 0 by
    intro r rm a b seg bad; omega) second
  have firstParity := capLeftSlice_mask_alternate (RunConnections.of_check checked)
    (ordered_of_check checked) original.ordered rightFresh rightNoLeft bounded
  have reflectedParity :
      (selectedIndices 0 ((columnData reflected).map low)).IsChain (fun a b => a % 2 ≠ b % 2) := by
    rw [columnData_reflect_horizontal, List.map_map]
    exact firstParity
  have firstHeights (r : Run) (rm : r ∈ slice runs 0 right) : r.height ≤ top := by
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    simpa only [Run.clipped_height] using bounded s sm
  have reflectedOrder := (valid.reflect_horizontal within).ordered
  have preserve (d : Nat × Nat × Nat) (dm : d ∈ columnData reflected) (hi : low d = false) : keep d = true := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp dm
    have high : top < s.run.height := Nat.lt_of_not_ge (of_decide_eq_false hi)
    obtain ⟨r, rm, eq⟩ := List.mem_map.mp s.runMem
    have level : s.run.height = r.height := by rw [← eq]; rfl
    obtain ⟨lo, after, empty⟩ := capLeftSlice_high_crosses apart room firstHeights rm (level ▸ high)
    have noMarks : s.run.marks = [] := by rw [← eq]; simp [mirror, Run.reindex, empty]
    have allSegs : s.run.segments = [(s.run.left, s.run.right)] := by
      unfold Run.segments
      cases dir : s.run.forward
      · have backwards : s.run.finish ≤ s.run.start := by simpa [Run.forward, Nat.not_lt] using dir
        simp [Run.points, noMarks, Run.left, Run.right, min_eq_right backwards, max_eq_left backwards]
      · have forwards : s.run.start ≤ s.run.finish := (of_decide_eq_true dir : s.run.start < s.run.finish).le
        simp [Run.points, noMarks, Run.left, Run.right, min_eq_left forwards, max_eq_right forwards]
    have atEdge : s.left = s.run.left := by
      have one := s.segmentMem
      rw [allSegs, List.mem_singleton] at one
      exact congrArg Prod.fst one
    have edgeX : s.run.left = bound - r.right := by
      rw [← eq]
      change min (bound - r.start) (bound - r.finish) = bound - max r.start r.finish
      omega
    change decide (min s.traversalEndpoints.1 s.traversalEndpoints.2 < cut) = true
    rw [(traversalEndpoints_extrema_of_ordered reflectedOrder s).1, atEdge, edgeX]
    dsimp only [cut]
    have rBound := within r rm r.right r.edge_points.2
    exact decide_eq_true (by omega)
  have separated := reflected_cap_separated checked first second apart bounded valid leftBound within
  have keepData := columnData_leftSlice_of_unmarked_crossings reflectedOrder
    (fun s sm mark => separated s sm (.inr mark))
  have coreParity : (selectedIndices 0 ((columnData core).map low)).IsChain (fun a b => a % 2 ≠ b % 2) := by
    rw [keepData, List.map_map]
    exact selectedIndices_alternate_filter preserve reflectedParity
  have tall' (r : Run) (rm : r ∈ reflected) : r.height ≤ capTop := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    exact tall s sm
  obtain ⟨path', _⟩ := reflect_horizontal_conditions within path valid
  have outer := capLeftSlice_mask_alternate path' reflectedOrder sliceOrder fresh noLeft tall'
  change (selectedIndices 0 ((columnData raw).map low)).IsChain _
  apply selectedIndices_alternate_refine (large := large) (fun d _ ok =>
    decide_eq_true ((of_decide_eq_true ok : d.1 ≤ top).trans topLe)) outer
  change (selectedIndices 0 (((columnData raw).filter fun d => d.1 ≤ capTop).map low)).IsChain _
  rw [columnData_capLeftSlice_exact_of_slice tall', List.map_map]
  exact coreParity

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram ComponentAssembly GluingCandidate

/-- Page alternation survives reindexing the normalized double cap. -/
theorem middle_cap_retained_alternate {runs : List Run} {left right top bound capTop bound' : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (path : RunConnections (capLeftSlice runs right top))
    (valid : RunConditions (capLeftSlice runs right top))
    (room : top + 1 + top < left) (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop)
    (rightFresh : right ∉ stationAbscissas runs) (rightNoLeft : ∀ r ∈ runs, r.left ≠ right)
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (ord : WordDrawingOrder xs hs) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    let cut := bound - left
    (fresh : cut ∉ stationAbscissas reflected) →
    (noLeft : ∀ r ∈ reflected, r.left ≠ cut) →
    ((slice reflected 0 cut).all Run.wellOrdered = true) →
    drawWord xs hs = orientRight (capLeftSlice reflected cut capTop) bound' →
    (retainedPositions (fun g => decide (hs (gapRun v g) ≤ top))).IsChain (fun a b => a.val % 2 ≠ b.val % 2) := by
  dsimp only
  intro fresh noLeft sliceOrder draw
  let raw := capLeftSlice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id)) (bound - left) capTop
  let keep (g : Gap v) := decide (hs (gapRun v g) ≤ top)
  have parity := middle_cap_mask_alternate checked first second apart bounded path valid room leftBound within
    topLe tall rightFresh rightNoLeft fresh noLeft sliceOrder
  have same : ((List.finRange (v.length+1)).map keep) =
      (columnData raw).map (fun d => decide (d.1 ≤ top)) := by
    calc
      _ = (columnData (drawWord xs hs)).map (fun d => decide (d.1 ≤ top)) := by
        rw [indexed_columnData ord, List.map_map]
        rfl
      _ = _ := by
        rw [draw, normalize_columnData, List.map_map]
        apply List.map_congr_left
        intro d _
        change decide ((normalizeDatum raw bound' d).1 ≤ top) = decide (d.1 ≤ top)
        rw [normalizeDatum_height]
  have enum := selectedIndices_finRange keep 0
  change selectedIndices 0 _ = (retainedPositions keep).map (fun g => 0 + g.val) at enum
  rw [same] at enum
  have odd := enum ▸ parity
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have there : i+1 < ((retainedPositions keep).map (fun g => 0 + g.val)).length := by simpa using hi
  simpa only [List.getElem_map, Nat.zero_add] using (List.isChain_iff_getElem.mp odd i there)

end MapFolding.DiagramSeparator


namespace MapFolding.DiagramSeparator

/-- The two side caps extend the endpoints on the separators; all
other middle coordinates are reflected across the same axis. -/
def middleCapCoordinate (left right top bound capTop level x : Nat) : Nat :=
  if x = left then bound - left + 1 + (capTop - level)
  else if x = right then bound - (right + 1 + (top - level))
  else bound - x

private theorem middle_cap_datum_endpoints {left right top bound capTop : Nat} {d : Nat × Nat × Nat}
    (apart : left < right) (boundRight : right < bound)
    (lo : left ≤ min d.2.1 d.2.2) (hi : max d.2.1 d.2.2 ≤ right) :
    (staggerDatum (bound - left) capTop ∘ (fun (h,p,q) => (h,bound-p,bound-q)) ∘
        staggerDatum right top) d =
      (d.1, middleCapCoordinate left right top bound capTop d.1 d.2.1,
        middleCapCoordinate left right top bound capTop d.1 d.2.2) := by
  have endpoint (x : Nat) (near : left ≤ x) (far : x ≤ right) :
      (if bound - (if x = right then right + 1 + (top - d.1) else x) = bound - left
        then bound - left + 1 + (capTop - d.1)
        else bound - (if x = right then right + 1 + (top - d.1) else x)) =
      middleCapCoordinate left right top bound capTop d.1 x := by
    unfold middleCapCoordinate
    by_cases isLeft : x = left
    · have ne : x ≠ right := by omega
      simp [isLeft, apart.ne]
    · by_cases isRight : x = right
      · have distinct : bound - (right + 1 + (top - d.1)) ≠ bound - left := by omega
        simp [isRight, apart.ne.symm, distinct]
      · have distinct : bound - x ≠ bound - left := by omega
        simp [isLeft, isRight, distinct]
  obtain ⟨level, a, b⟩ := d
  change left ≤ min a b at lo
  change max a b ≤ right at hi
  have p := endpoint a (lo.trans (min_le_left _ _)) ((le_max_left _ _).trans hi)
  have q := endpoint b (lo.trans (min_le_right _ _)) ((le_max_right _ _).trans hi)
  exact Prod.ext rfl (Prod.ext p q)

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment ComponentAssembly GluingCandidate

private theorem gapDatum_distinct {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (g : Gap w) : (gapDatum x h g).2.1 ≠ (gapDatum x h g).2.2 := by
  have width := order.gaps g
  rw [← datum_left_endpoint order, ← datum_right_endpoint order] at width
  omega

private theorem datum_overlap_stagger {line top : Nat} {a b : Nat × Nat × Nat}
    (aBounds : max a.2.1 a.2.2 ≤ line) (bBounds : max b.2.1 b.2.2 ≤ line)
    (aDistinct : a.2.1 ≠ a.2.2) (bDistinct : b.2.1 ≠ b.2.2) (overlap : DatumOverlap a b) :
    DatumOverlap (staggerDatum line top a) (staggerDatum line top b) := by
  have aGeom := staggerDatum_relation (top := top) ((le_max_left _ _).trans aBounds)
    ((le_max_right _ _).trans aBounds) aDistinct
  have bGeom := staggerDatum_relation (top := top) ((le_max_left _ _).trans bBounds)
    ((le_max_right _ _).trans bBounds) bDistinct
  exact ⟨aGeom.2.1 ▸ overlap.1.trans_le bGeom.2.2.1, bGeom.2.1 ▸ overlap.2.trans_le aGeom.2.2.1⟩

private theorem middle_cap_datum_geometry {runs : List Run} {left right top bound capTop : Nat}
    (checked : check runs = true) (second : IsSeparator runs right)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (leftBound : left ≤ bound) {a : Nat × Nat × Nat}
    (mem : a ∈ columnData runs) (lo : left ≤ min a.2.1 a.2.2) (hi : max a.2.1 a.2.2 ≤ right)
    (distinct : a.2.1 ≠ a.2.2) :
    let moved := staggerDatum right top a
    let reflected := (a.1, bound - moved.2.1, bound - moved.2.2)
    moved.2.1 ≤ bound ∧ moved.2.2 ≤ bound ∧
    max reflected.2.1 reflected.2.2 ≤ bound - left ∧
    reflected.2.1 ≠ reflected.2.2 ∧
    ((staggerDatum (bound - left) capTop reflected).2.1 < (staggerDatum (bound - left) capTop reflected).2.2 ↔
      a.2.2 < a.2.1) := by
  let moved := staggerDatum right top a
  let reflected := (a.1, bound - moved.2.1, bound - moved.2.2)
  have used : moved ∈ (columnData (capLeftSlice runs right top)).filter fun d => d.1 ≤ top := by
    rw [columnData_capLeftSlice_exact checked second bounded]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨mem, decide_eq_true hi⟩, rfl⟩
  have bounds : moved.2.1 ≤ bound ∧ moved.2.2 ≤ bound := columnData_bounded within (List.mem_of_mem_filter used)
  have first := staggerDatum_relation (top := top) ((le_max_left _ _).trans hi)
    ((le_max_right _ _).trans hi) distinct
  have minimum : min moved.2.1 moved.2.2 = min a.2.1 a.2.2 := first.2.1
  have maximum : max a.2.1 a.2.2 ≤ max moved.2.1 moved.2.2 := first.2.2.1
  have direction : moved.2.1 < moved.2.2 ↔ a.2.1 < a.2.2 := first.2.2.2
  have fit : max reflected.2.1 reflected.2.2 ≤ bound - left := by
    change max (bound - moved.2.1) (bound - moved.2.2) ≤ bound - left
    omega
  have notEq : moved.2.1 ≠ moved.2.2 := by
    intro same
    omega
  have different : reflected.2.1 ≠ reflected.2.2 := by
    change bound - moved.2.1 ≠ bound - moved.2.2
    omega
  have second := staggerDatum_relation (top := capTop) ((le_max_left _ _).trans fit)
    ((le_max_right _ _).trans fit) different
  refine ⟨bounds.1, bounds.2, fit, different, second.2.2.2.trans ?_⟩
  change bound - moved.2.1 < bound - moved.2.2 ↔ _
  omega

/-- Match the original middle columns to their positions in the
normalized double cap, with the phase and nesting data needed for
wall-order transport. -/
theorem exists_middle_cap_geometricMatch {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {left right top bound capTop bound' : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (first : DiagramSeparator x left) (second : DiagramSeparator x right)
    (apart : left < right) (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (valid : RunConditions (capLeftSlice (drawWord x h) right top))
    (boundRight : right < bound)
    (within : ∀ r ∈ capLeftSlice (drawWord x h) right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice (drawWord x h) right top, r.height ≤ capTop)
    (ord : WordDrawingOrder xs hs)
    (oldParity : (retainedPositions (fun g => rightBlock x left g && !rightBlock x right g)).IsChain
      (fun a b => a.val % 2 ≠ b.val % 2))
    (newParity : (retainedPositions (fun g => decide (hs (gapRun v g) ≤ top))).IsChain
      (fun a b => a.val % 2 ≠ b.val % 2)) :
    let raw := capLeftSlice ((capLeftSlice (drawWord x h) right top).map (Run.reindex (bound - ·) id))
      (bound - left) capTop
    (draw : drawWord xs hs = orientRight raw bound') →
    (inside : ∀ r ∈ raw, ∀ p ∈ r.points, p ≤ bound') →
    ∃ e : {g : Gap w // (rightBlock x left g && !rightBlock x right g) = true} ≃
          {g : Gap v // decide (hs (gapRun v g) ≤ top) = true},
      (∀ g k, (e g).val < (e k).val ↔ g.val < k.val) ∧
      ∃ shift ≤ 1, ∀ g,
        (g.val.val + shift) % 2 = (e g).val.val % 2 ∧
        hs (gapRun v (e g).val) = h (gapRun w g.val) ∧
        normalizeDatum raw bound' (gapDatum xs hs (e g).val) =
          (h (gapRun w g.val),
            middleCapCoordinate left right top bound capTop (h (gapRun w g.val)) (x g.val.castSucc),
            middleCapCoordinate left right top bound capTop (h (gapRun w g.val)) (x g.val.succ)) ∧
        goingRight w g.val.val = (goingRight v (e g).val.val ^^ (raw.head?.map Run.forward).getD false) ∧
        ∀ k, GapOverlap x g.val k.val → GapOverlap xs (e g).val (e k).val := by
  dsimp only
  intro draw inside
  let raw := capLeftSlice ((capLeftSlice (drawWord x h) right top).map (Run.reindex (bound - ·) id))
    (bound - left) capTop
  have leftBound := apart.le.trans boundRight.le
  obtain ⟨e, traversal, read⟩ := exists_middle_cap_columnMatch order injective checked first second apart
    bounded valid leftBound within topLe tall ord draw inside
  obtain ⟨shift, small, parity⟩ := parity_shift_of_retainedPositionEquiv e traversal oldParity newParity
  let old := gapDatum x h
  let new := gapDatum xs hs
  let step₁ := staggerDatum right top
  let step₂ (d : Nat × Nat × Nat) := (d.1, bound - d.2.1, bound - d.2.2)
  let step₃ := staggerDatum (bound - left) capTop
  have fromLow (g : _) : step₃ (step₂ (step₁ (old g.val))) = normalizeDatum raw bound' (new (e g).val) := read g
  let kept := {g : Gap w // (rightBlock x left g && !rightBlock x right g) = true}
  have one (g : kept) : left ≤ min (old g.val).2.1 (old g.val).2.2 ∧ max (old g.val).2.1 (old g.val).2.2 ≤ right := by
    have ⟨atLeft, notRight⟩ := Bool.and_eq_true_iff.mp g.property
    have side : rightBlock x right g.val = false := by simpa using notRight
    rw [datum_left_endpoint order, datum_right_endpoint order]
    exact ⟨of_decide_eq_true atLeft, (second.separated g.val).resolve_right (of_decide_eq_false side)⟩
  have mid (g : kept) := middle_cap_datum_geometry (capTop := capTop) checked
    (second.isSeparator order injective) bounded within leftBound
    (by rw [indexed_columnData order]; exact List.mem_map.mpr ⟨g.val, by simp, rfl⟩)
    (one g).1 (one g).2 (gapDatum_distinct order g.val)
  have capBound (g : _) := normalized_gapDatum_bounded ord draw inside (e g).val
  refine ⟨e, traversal, shift, small, fun g => ⟨parity g, ?_, ?_, ?_, ?_⟩⟩
  · have value := congrArg Prod.fst (fromLow g)
    simpa only [step₁, step₂, step₃, staggerDatum, normalizeDatum_height, old, new, gapDatum] using value.symm
  · exact (fromLow g).symm.trans (middle_cap_datum_endpoints apart boundRight (one g).1 (one g).2)
  · have direction := (mid g).2.2.2.2
    change (step₃ (step₂ (step₁ (old g.val)))).2.1 < (step₃ (step₂ (step₁ (old g.val)))).2.2 ↔
      (old g.val).2.2 < (old g.val).2.1 at direction
    rw [fromLow g] at direction
    have caption := normalizeDatum_heading (raw := raw) (capBound g) (gapDatum_distinct ord (e g).val)
    have oldHead := gapDatum_heading order g.val
    have newHead := gapDatum_heading ord (e g).val
    change (old g.val).2.1 < (old g.val).2.2 ↔ _ at oldHead
    change (new (e g).val).2.1 < (new (e g).val).2.2 ↔ _ at newHead
    change (normalizeDatum raw bound' (new (e g).val)).2.1 <
      (normalizeDatum raw bound' (new (e g).val)).2.2 ↔
      (decide ((new (e g).val).2.1 < (new (e g).val).2.2) ^^ !(raw.head?.map Run.forward).getD false) = true at caption
    change goingRight w g.val.val = (goingRight v (e g).val.val ^^ (raw.head?.map Run.forward).getD false)
    have distinct := gapDatum_distinct order g.val
    change (old g.val).2.1 ≠ (old g.val).2.2 at distinct
    cases gDir : goingRight w g.val.val <;> cases kDir : goingRight v (e g).val.val <;>
      cases flip : (raw.head?.map Run.forward).getD false <;>
      simp [gDir, kDir, flip] at oldHead newHead direction caption ⊢ <;> omega
  · intro k overlap
    have a := mid g
    have b := mid k
    have initial := (gapDatum_overlap_iff order g.val k.val).mpr overlap
    have outward := datum_overlap_stagger (top := top) (one g).2 (one k).2
      (gapDatum_distinct order g.val) (gapDatum_distinct order k.val) initial
    have reflected : DatumOverlap (step₂ (step₁ (old g.val))) (step₂ (step₁ (old k.val))) := by
      have ag : (step₁ (old g.val)).2.1 ≤ bound ∧ (step₁ (old g.val)).2.2 ≤ bound := ⟨a.1, a.2.1⟩
      have bg : (step₁ (old k.val)).2.1 ≤ bound ∧ (step₁ (old k.val)).2.2 ≤ bound := ⟨b.1, b.2.1⟩
      change DatumOverlap (step₁ (old g.val)) (step₁ (old k.val)) at outward
      clear a b
      unfold DatumOverlap at outward ⊢
      dsimp only [step₂]
      omega
    have expanded := datum_overlap_stagger (top := capTop) a.2.2.1 b.2.2.1 a.2.2.2.1 b.2.2.2.1 reflected
    change DatumOverlap (step₃ (step₂ (step₁ (old g.val)))) (step₃ (step₂ (step₁ (old k.val)))) at expanded
    rw [fromLow g, fromLow k] at expanded
    exact (gapDatum_overlap_iff ord _ _).mp ((normalizeDatum_overlap_iff
      (raw := raw) (capBound g) (capBound k)).mp expanded)

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

/-- At every artificial height the double cap spans the entire
open window between the original separators. -/
theorem middle_cap_high_column_extent {runs : List Run} {left right top bound capTop : Nat}
    (apart : left < right) (room : top + 1 + top < left)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top))
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (rightBound : right ≤ bound)
    (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop)
    (wide : capTop + 1 + capTop < bound - right) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    let cut := bound - left
    (margin : ∀ r ∈ slice reflected 0 cut, capTop + 1 + capTop < r.left) →
    ∀ {d}, d ∈ columnData (capLeftSlice reflected cut capTop) → top < d.1 →
      min d.2.1 d.2.2 < bound - right ∧ cut < max d.2.1 d.2.2 := by
  dsimp only
  intro margin d dm high
  let capped := capLeftSlice runs right top
  let mirror := Run.reindex (bound - ·) id
  let reflected := capped.map mirror
  let cut := bound - left
  have tall' (r : Run) (rm : r ∈ reflected) : r.height ≤ capTop := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    exact tall s sm
  by_cases above : capTop < d.1
  · obtain ⟨l, r⟩ := capLeftSlice_high_column_extent tall' margin dm above
    exact ⟨l.trans_lt wide, r⟩
  have lowData : d ∈ (columnData (capLeftSlice reflected cut capTop)).filter (fun q => q.1 ≤ capTop) :=
    List.mem_filter.mpr ⟨dm, decide_eq_true (Nat.le_of_not_gt above)⟩
  rw [columnData_capLeftSlice_exact_of_slice tall'] at lowData
  obtain ⟨data, used, rfl⟩ := List.mem_map.mp lowData
  obtain ⟨seg, _, rfl⟩ := List.mem_map.mp used
  let r := seg.run
  obtain ⟨s, sm, positive, read⟩ := mem_slice.mp seg.runMem
  have rRead : r = s.clipped 0 cut := read.symm
  obtain ⟨old, om, sEq⟩ := List.mem_map.mp sm
  have height : top < old.height := by
    change top < r.height at high
    rwa [rRead, Run.clipped_height, ← sEq] at high
  have levels (p : Run) (pm : p ∈ slice runs 0 right) : p.height ≤ top := by
    obtain ⟨source, sourceMem, _, rfl⟩ := mem_slice.mp pm
    simpa only [Run.clipped_height] using bounded source sourceMem
  obtain ⟨goesLeft, goesRight, unmarked⟩ := capLeftSlice_high_crosses apart room levels om height
  have lower : s.left = bound - old.right := by
    rw [← sEq]
    change min (bound - old.start) (bound - old.finish) = bound - max old.start old.finish
    omega
  have upper : s.right = bound - old.left := by
    rw [← sEq]
    change max (bound - old.start) (bound - old.finish) = bound - min old.start old.finish
    omega
  have before : s.left < bound - right := by
    rw [lower]
    have ends := within old om old.right old.edge_points.2
    omega
  have after : cut < s.right := by rw [upper]; dsimp only [cut]; omega
  have unmarked' : s.marks = [] := by rw [← sEq]; simp [mirror, Run.reindex, unmarked]
  have sOrd := List.all_eq_true.mp (valid.reflect_horizontal within).ordered s sm
  have rOrd : r.wellOrdered = true := rRead.symm ▸ s.clipped_ordered sOrd positive
  have rEmpty : r.marks = [] := by rw [rRead, Run.clipped_marks, unmarked']; rfl
  have rLeft : r.left = s.left := by rw [rRead, (Run.clipped_bounds positive).1, Nat.zero_max]
  have rRight : r.right = cut := by rw [rRead, (Run.clipped_bounds positive).2.1, min_eq_left after.le]
  have only : (seg.left, seg.right) = (r.left, r.right) := by
    have member := seg.segmentMem
    change (seg.left, seg.right) ∈ r.segments at member
    unfold Run.segments at member
    cases dir : r.forward
    · have down : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      simpa [Run.points, rEmpty, Run.left, Run.right, dir, min_eq_right down, max_eq_left down] using member
    · have up : r.start ≤ r.finish := (of_decide_eq_true dir : r.start < r.finish).le
      simpa [Run.points, rEmpty, Run.left, Run.right, dir, min_eq_left up, max_eq_right up] using member
  have sorted : (slice reflected 0 cut).all Run.wellOrdered = true := by
    apply List.all_eq_true.mpr
    intro a am
    obtain ⟨b, bm, width, rfl⟩ := mem_slice.mp am
    exact b.clipped_ordered (List.all_eq_true.mp (valid.reflect_horizontal within).ordered b bm) width
  obtain ⟨lo, hi⟩ := traversalEndpoints_extrema_of_ordered sorted seg
  have p := (congrArg Prod.fst only).trans rLeft
  have q := (congrArg Prod.snd only).trans rRight
  change seg.left = s.left at p
  change seg.right = cut at q
  have endAt : max seg.traversalEndpoints.1 seg.traversalEndpoints.2 = cut := hi.trans q
  have distinct : seg.traversalEndpoints.1 ≠ seg.traversalEndpoints.2 := by
    have strict := r.segment_lt rOrd seg.segmentMem
    omega
  have geom := staggerDatum_relation (top := capTop) (d := (seg.height, seg.traversalEndpoints)) ((le_max_left _ _).trans endAt.le)
    ((le_max_right _ _).trans endAt.le) distinct
  refine ⟨geom.2.1.trans_lt (lo.trans p ▸ before), ?_⟩
  let ends := seg.traversalEndpoints.1
  let points := seg.traversalEndpoints.2
  change max ends points = cut at endAt
  change cut < max (if ends = cut then cut + 1 + (capTop - seg.height) else ends)
    (if points = cut then cut + 1 + (capTop - seg.height) else points)
  by_cases a : ends = cut <;> by_cases b : points = cut <;> simp only [a, b, ite_true, ite_false] <;> omega

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment ComponentAssembly GluingCandidate

private theorem middle_cap_low_column_extent {runs : List Run} {left right top bound capTop : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top))
    (rightBound : right ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    let cut := bound - left
    ∀ {d}, d ∈ columnData (capLeftSlice reflected cut capTop) → d.1 ≤ top →
      min d.2.1 d.2.2 < cut ∧ bound - right < max d.2.1 d.2.2 := by
  dsimp only
  intro d dm low
  have leftBound := apart.le.trans rightBound
  have data := columnData_middle_cap_exact checked first second apart bounded valid leftBound within topLe tall
  let raw := capLeftSlice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id)) (bound - left) capTop
  have old : d ∈ (columnData raw).filter (fun q => q.1 ≤ top) := List.mem_filter.mpr ⟨dm, decide_eq_true low⟩
  rw [data] at old
  obtain ⟨q, qm, rfl⟩ := List.mem_map.mp old
  obtain ⟨inRuns, held⟩ := List.mem_filter.mp qm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at held
  obtain ⟨hi, lo⟩ := held
  have endpoints : min q.2.1 q.2.2 < max q.2.1 q.2.2 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp inRuns
    have extrema := traversalEndpoints_extrema_of_ordered (ordered_of_check checked) s
    change min s.traversalEndpoints.1 s.traversalEndpoints.2 < max s.traversalEndpoints.1 s.traversalEndpoints.2
    rw [extrema.1, extrema.2]
    exact s.nonempty checked
  have ne : q.2.1 ≠ q.2.2 := by omega
  let moved := staggerDatum right top q
  let reflected := (q.1, bound - moved.2.1, bound - moved.2.2)
  have geom₁ := staggerDatum_relation (d := q) (top := top)
    ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi) ne
  have sameMin : min moved.2.1 moved.2.2 = min q.2.1 q.2.2 := geom₁.2.1
  have maxGe : max q.2.1 q.2.2 ≤ max moved.2.1 moved.2.2 := geom₁.2.2.1
  have geom := middle_cap_datum_geometry (left := left) (capTop := capTop) checked second bounded
    within leftBound inRuns lo hi ne
  have bounds : moved.2.1 ≤ bound ∧ moved.2.2 ≤ bound := ⟨geom.1, geom.2.1⟩
  have fits : max reflected.2.1 reflected.2.2 ≤ bound - left := geom.2.2.1
  have different : reflected.2.1 ≠ reflected.2.2 := geom.2.2.2.1
  have geom₂ := staggerDatum_relation (top := capTop) ((le_max_left _ _).trans fits)
    ((le_max_right _ _).trans fits) different
  change min (staggerDatum (bound - left) capTop reflected).2.1
      (staggerDatum (bound - left) capTop reflected).2.2 < bound - left ∧
    bound - right < max (staggerDatum (bound - left) capTop reflected).2.1
      (staggerDatum (bound - left) capTop reflected).2.2
  rw [geom₂.2.1]
  have near : min reflected.2.1 reflected.2.2 < bound - left := by
    change min (bound - moved.2.1) (bound - moved.2.2) < bound - left
    omega
  have far : bound - right < max reflected.2.1 reflected.2.2 := by
    change bound - right < max (bound - moved.2.1) (bound - moved.2.2)
    omega
  exact ⟨near, far.trans_le geom₂.2.2.1⟩

/-- Every artificial tunnel overlaps every original column in the
double-capped drawing, so a compatible order places the artificial
tunnel around all of the original tunnels. -/
theorem middle_cap_high_overlaps_low {runs : List Run} {left right top bound capTop bound' : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (room : top + 1 + top < left)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top))
    (rightBound : right ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop)
    (wide : capTop + 1 + capTop < bound - right)
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} (ord : WordDrawingOrder xs hs) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    let cut := bound - left
    let raw := capLeftSlice reflected cut capTop
    (margin : ∀ r ∈ slice reflected 0 cut, capTop + 1 + capTop < r.left) →
    (draw : drawWord xs hs = orientRight raw bound') →
    (inside : ∀ r ∈ raw, ∀ p ∈ r.points, p ≤ bound') →
    ∀ p q : Gap v, hs (gapRun v p) ≤ top → top < hs (gapRun v q) → GapOverlap xs p q := by
  dsimp only
  intro margin draw inside p q low high
  let raw := capLeftSlice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id)) (bound - left) capTop
  let datum (g : Gap v) := normalizeDatum raw bound' (gapDatum xs hs g)
  have members (g : Gap v) : datum g ∈ columnData raw := by
    rw [columnData_before_normalize inside ord draw]
    exact List.mem_map.mpr ⟨g, by simp, rfl⟩
  have lo := middle_cap_low_column_extent checked first second apart bounded valid rightBound within topLe tall
    (members p) (by simpa [datum, gapDatum] using low)
  have hi := middle_cap_high_column_extent apart room bounded valid within rightBound tall wide margin
    (members q) (by simpa [datum, gapDatum] using high)
  have overlap : DatumOverlap (datum p) (datum q) := ⟨lo.1.trans hi.2, hi.1.trans lo.2⟩
  exact (gapDatum_overlap_iff ord _ _).mp ((normalizeDatum_overlap_iff (raw := raw)
      (normalized_gapDatum_bounded ord draw inside p) (normalized_gapDatum_bounded ord draw inside q)).mp overlap)

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

/-- An extended endpoint of a retained column is shared with the
artificial run attached to that port. -/
private theorem capLeftSlice_has_cap_at_extended_endpoint {runs : List Run} {line top q : Nat}
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (ordered : (slice runs 0 line).all Run.wellOrdered = true)
    (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left)
    {d : Nat × Nat × Nat} (dm : d ∈ columnData (capLeftSlice runs line top)) (low : d.1 ≤ top)
    (edge : q = d.2.1 ∨ q = d.2.2) (beyond : line < q) :
    ∃ r ∈ capLeftSlice runs line top, top < r.height ∧ r.right = q := by
  have kept : d ∈ (columnData (capLeftSlice runs line top)).filter (fun a => a.1 ≤ top) :=
    List.mem_filter.mpr ⟨dm, decide_eq_true low⟩
  rw [columnData_capLeftSlice_exact_of_slice bounded] at kept
  obtain ⟨old, haveOld, rfl⟩ := List.mem_map.mp kept
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp haveOld
  let r := s.run
  have rOrd := List.all_eq_true.mp ordered r s.runMem
  have bounds : r.right ≤ line := by
    obtain ⟨orig, _, width, read⟩ := mem_slice.mp s.runMem
    rw [show r = orig.clipped 0 line from read.symm]
    exact ((Run.clipped_bounds width).2.1.trans_le (min_le_left _ _))
  have ⟨lo, hi⟩ := traversalEndpoints_extrema_of_ordered ordered s
  have right := (r.point_between_edges rOrd (r.segment_endpoints_mem s.segmentMem).2).2
  have leftEnd : s.traversalEndpoints.1 ≤ r.right := (le_max_left _ _).trans (hi ▸ right)
  have rightEnd : s.traversalEndpoints.2 ≤ r.right := (le_max_right _ _).trans (hi ▸ right)
  have port (p : Nat) (inside : p ≤ r.right)
      (shifted : q = if p = line then line + 1 + (top - r.height) else p) :
      r.right = line ∧ q = boundaryPortX line top r := by
    by_cases eq : p = line
    · refine ⟨by omega, ?_⟩
      simpa only [ite_eq_left eq, boundaryPortX] using shifted
    · rw [ite_eq_right eq] at shifted
      omega
  have place : r.right = line ∧ q = boundaryPortX line top r := by
    rcases edge with a | b
    · exact port _ leftEnd a
    · exact port _ rightEnd b
  let core := slice runs 0 line
  let pairs := (leftSlicePortEdges runs line).map (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let far (s : Run) := min (boundaryCapHeight top s) (portMate pairs (boundaryCapHeight top s))
  let move (s : Run) := s.moveRightBoundary line (boundaryPortX line top s)
  let cap (s : Run) := boundaryCap line top (far s) s
  have perm : (core.map move ++ (core.filter fun s => s.right = line).map cap).Perm
      (capLeftSlice runs line top) := insertBoundaryCaps_perm line top far core
  have source : r ∈ core.filter (fun s => s.right = line) :=
    List.mem_filter.mpr ⟨s.runMem, decide_eq_true place.1⟩
  have farBound : far r ≤ top + 1 + top := by dsimp [far, boundaryCapHeight]; omega
  have farSide : far r < line :=
    farBound.trans_lt ((margin r s.runMem).trans_le ((min_le_max : r.left ≤ r.right).trans place.1.le))
  have extent := boundaryCap_bounds (top := top) r farSide
  refine ⟨cap r, perm.mem_iff.mp (List.mem_append_right _ (List.mem_map_of_mem source)), ?_,
    extent.2.1.trans place.2.symm⟩
  rw [show (cap r).height = boundaryCapHeight top r from extent.2.2.1]
  unfold boundaryCapHeight
  omega

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayDiagram.Segment

/-- Each retained endpoint outside the original window has a
higher run ending at the same abscissa. -/
theorem middle_cap_exterior_endpoint_has_high_run {runs : List Run} {left right top bound capTop : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (room : top + 1 + top < left) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top))
    (rightBound : right ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop)
    (firstMargin : ∀ r ∈ slice runs 0 right, top + 1 + top < r.left) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    let cut := bound - left
    let core := slice reflected 0 cut
    let raw := capLeftSlice reflected cut capTop
    (margin : ∀ r ∈ core, capTop + 1 + capTop < r.left) →
    ∀ {d q}, d ∈ columnData raw → d.1 ≤ top → (q = d.2.1 ∨ q = d.2.2) →
      q < bound - right ∨ cut < q →
      ∃ r ∈ raw, top < r.height ∧ (r.start = q ∨ r.finish = q) := by
  dsimp only
  intro margin d q dm low edge sits
  let capped := capLeftSlice runs right top
  let mirror := Run.reindex (bound - ·) id
  let reflected := capped.map mirror
  let cut := bound - left
  let core := slice reflected 0 cut
  let raw := capLeftSlice reflected cut capTop
  have leftBound := apart.le.trans rightBound
  have width : bound - right < cut := by dsimp [cut]; omega
  have reflectOrder := (valid.reflect_horizontal within).ordered
  have sliceOrder : core.all Run.wellOrdered = true := by
    apply List.all_eq_true.mpr
    intro r rm
    obtain ⟨orig, origMem, positive, rfl⟩ := mem_slice.mp rm
    exact orig.clipped_ordered (List.all_eq_true.mp reflectOrder orig origMem) positive
  rcases sits with atRight | atLeft
  · have formula := columnData_middle_cap_exact checked first second apart bounded valid leftBound within topLe tall
    have used : d ∈ (columnData raw).filter (fun a => a.1 ≤ top) :=
      List.mem_filter.mpr ⟨dm, decide_eq_true low⟩
    rw [formula] at used
    obtain ⟨datum, datumMem, rfl⟩ := List.mem_map.mp used
    let moved := staggerDatum right top datum
    have movedMem : moved ∈ (columnData capped).filter (fun a => a.1 ≤ top) := by
      rw [columnData_capLeftSlice_exact checked second bounded]
      exact List.mem_map.mpr ⟨datum, List.mem_filter.mpr
        ⟨List.mem_of_mem_filter datumMem, by
          have fit := (List.mem_filter.mp datumMem).2
          simp only [Bool.and_eq_true] at fit
          exact fit.1⟩, rfl⟩
    have shifted (p : Nat) (read : q = if bound - p = cut then cut + 1 + (capTop - moved.1) else bound - p) :
        right < p ∧ q = bound - p := by
      by_cases same : bound - p = cut
      · rw [ite_eq_left same] at read
        omega
      · rw [ite_eq_right same] at read
        exact ⟨by omega, read⟩
    have port : ∃ p, (p = moved.2.1 ∨ p = moved.2.2) ∧ right < p ∧ q = bound - p := by
      rcases edge with e | e
      · exact ⟨moved.2.1, Or.inl rfl, shifted _ e⟩
      · exact ⟨moved.2.2, Or.inr rfl, shifted _ e⟩
    obtain ⟨p, pEdge, after, pEq⟩ := port
    have firstValid := (RunConditions.of_check checked).slice (show IsSeparator runs 0 by
      intro r rm a b seg bad; omega) second
    have firstLow : moved.1 ≤ top := of_decide_eq_true (List.mem_filter.mp movedMem).2
    obtain ⟨r, rm, high, station⟩ := capLeftSlice_has_cap_at_extended_endpoint bounded firstValid.ordered
      firstMargin (List.mem_of_mem_filter movedMem) firstLow pEdge after
    have firstHeights (s : Run) (sm : s ∈ slice runs 0 right) : s.height ≤ top := by
      obtain ⟨orig, om, _, rfl⟩ := mem_slice.mp sm
      simpa only [Run.clipped_height] using bounded orig om
    have goesLeft := (capLeftSlice_high_crosses apart room firstHeights rm high).1
    let s := mirror r
    have sMem : s ∈ reflected := List.mem_map_of_mem rm
    have lo : s.left = q := by
      change min (bound - r.start) (bound - r.finish) = q
      rw [pEq, ← station]
      unfold Run.right
      omega
    have hi : cut < s.right := by
      change bound - left < max (bound - r.start) (bound - r.finish)
      unfold Run.left at goesLeft
      omega
    have positive : max 0 s.left < min cut s.right := by omega
    let c := s.clipped 0 cut
    let out := c.moveRightBoundary cut (boundaryPortX cut capTop c)
    have cMem : c ∈ core := mem_slice.mpr ⟨s, sMem, positive, rfl⟩
    let pairs := (leftSlicePortEdges reflected cut).map (fun (a,b) => (boundaryCapHeight capTop a, boundaryCapHeight capTop b))
    let far (b : Run) := min (boundaryCapHeight capTop b) (portMate pairs (boundaryCapHeight capTop b))
    let move (b : Run) := b.moveRightBoundary cut (boundaryPortX cut capTop b)
    let cap (b : Run) := boundaryCap cut capTop (far b) b
    have perm : (core.map move ++ (core.filter fun b => b.right = cut).map cap).Perm raw :=
      insertBoundaryCaps_perm cut capTop far core
    have outMem : out ∈ raw := perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem cMem))
    have outLeft : out.left = q := by
      have ord := List.all_eq_true.mp sliceOrder c cMem
      have fit := (Run.clipped_bounds positive).2.1.trans_le (min_le_left _ _)
      have outside : cut ≤ boundaryPortX cut capTop c := by unfold boundaryPortX; omega
      exact (moveRightBoundary_data ord fit outside).1.trans
        ((Run.clipped_bounds positive).1.trans ((Nat.zero_max _).trans lo))
    have outHigh : top < out.height := by
      change top < (s.clipped 0 cut).height
      rw [Run.clipped_height]
      exact high
    refine ⟨out, outMem, outHigh, ?_⟩
    unfold Run.left at outLeft
    omega
  · have tall' (r : Run) (rm : r ∈ reflected) : r.height ≤ capTop := by
      obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
      exact tall s sm
    obtain ⟨r, rm, high, station⟩ := capLeftSlice_has_cap_at_extended_endpoint tall' sliceOrder margin
      dm (low.trans topLe) edge atLeft
    refine ⟨r, rm, topLe.trans_lt high, ?_⟩
    unfold Run.right at station
    omega

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram ComponentAssembly GluingCandidate

private theorem high_run_at_end_of_gap {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (stations : ∀ {s t}, IsStation v s → xs s = xs t → s = t)
    {r : Run} (rm : r ∈ drawWord xs hs) {p : Gap v} (higher : hs (gapRun v p) < r.height) :
    ((r.start = xs p.castSucc ∨ r.finish = xs p.castSucc) →
      ∃ j : Fin v.length, p = j.succ ∧ hs (gapRun v j.castSucc) = r.height) ∧
    ((r.start = xs p.succ ∨ r.finish = xs p.succ) →
      ∃ j : Fin v.length, p = j.castSucc ∧ hs (gapRun v j.succ) = r.height) := by
  obtain ⟨g, height, start, finish⟩ := drawWord_run_endpoints rm
  have firstHeight : hs (gapRun v (firstRunGap g)) = r.height :=
    (congrArg hs (firstRunGap_same g)).trans height.symm
  have lastHeight : hs (gapRun v (lastRunGap g)) = r.height :=
    (congrArg hs (lastRunGap_same g)).trans height.symm
  constructor
  · rintro (atStart | atFinish)
    · have eq := stations (firstRunGap_isStation g) (start.symm.trans atStart)
      obtain rfl := Fin.castSucc_injective _ eq
      exact (higher.ne firstHeight).elim
    · have eq := stations (lastRunGap_isStation g) (finish.symm.trans atFinish)
      let j : Fin v.length := ⟨(lastRunGap g).val, by
        have bound := p.isLt
        have val := congrArg Fin.val eq
        simp only [Fin.val_succ, Fin.val_castSucc] at val
        omega⟩
      have left : j.castSucc = lastRunGap g := Fin.ext rfl
      have right : p = j.succ := Fin.ext ((congrArg Fin.val eq).symm)
      exact ⟨j, right, left.symm ▸ lastHeight⟩
  · rintro (atStart | atFinish)
    · have eq := stations (firstRunGap_isStation g) (start.symm.trans atStart)
      let j : Fin v.length := ⟨p.val, by
        have bound := (firstRunGap g).isLt
        have val := congrArg Fin.val eq
        simp only [Fin.val_succ, Fin.val_castSucc] at val
        omega⟩
      have left : p = j.castSucc := Fin.ext rfl
      have right : j.succ = firstRunGap g := Fin.ext ((congrArg Fin.val eq).symm)
      exact ⟨j, left, right.symm ▸ firstHeight⟩
    · have eq := stations (lastRunGap_isStation g) (finish.symm.trans atFinish)
      obtain rfl := Fin.succ_injective _ eq
      exact (higher.ne lastHeight).elim

/-- In the normalized cap, a retained exterior endpoint is
incident to a junction with a higher neighboring tunnel. -/
theorem middle_cap_exterior_ports {runs : List Run} {left right top bound capTop bound' : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (room : top + 1 + top < left) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top))
    (rightBound : right ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (topLe : top ≤ capTop) (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop)
    (firstMargin : ∀ r ∈ slice runs 0 right, top + 1 + top < r.left)
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} (ord : WordDrawingOrder xs hs)
    (stations : ∀ {s t}, IsStation v s → xs s = xs t → s = t) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    let cut := bound - left
    let core := slice reflected 0 cut
    let raw := capLeftSlice reflected cut capTop
    (margin : ∀ r ∈ core, capTop + 1 + capTop < r.left) →
    (draw : drawWord xs hs = orientRight raw bound') →
    (inside : ∀ r ∈ raw, ∀ p ∈ r.points, p ≤ bound') →
    let exterior (q : Nat) := q < bound - right ∨ cut < q
    ∀ p : Gap v, hs (gapRun v p) ≤ top →
      (exterior (normalizeDatum raw bound' (gapDatum xs hs p)).2.1 →
        ∃ j : Fin v.length, p = j.succ ∧ top < hs (gapRun v j.castSucc)) ∧
      (exterior (normalizeDatum raw bound' (gapDatum xs hs p)).2.2 →
        ∃ j : Fin v.length, p = j.castSucc ∧ top < hs (gapRun v j.succ)) := by
  dsimp only
  intro margin draw inside p low
  let raw := capLeftSlice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id)) (bound - left) capTop
  let d := normalizeDatum raw bound' (gapDatum xs hs p)
  have dm : d ∈ columnData raw := by
    rw [columnData_before_normalize inside ord draw]
    exact List.mem_map.mpr ⟨p, by simp, rfl⟩
  have dLow : d.1 ≤ top := by simpa [d, gapDatum] using low
  let move (x : Nat) := if (raw.head?.map Run.forward).getD false then x else bound' - x
  have reflectRun (x : Nat) (exterior : x < bound - right ∨ bound - left < x)
      (edge : x = d.2.1 ∨ x = d.2.2) :
      ∃ r ∈ drawWord xs hs, top < r.height ∧ (r.start = move x ∨ r.finish = move x) := by
    obtain ⟨r, rm, higher, port⟩ := middle_cap_exterior_endpoint_has_high_run checked first second apart room bounded
      valid rightBound within topLe tall firstMargin margin dm dLow edge exterior
    rw [draw]
    by_cases headings : (raw.head?.map Run.forward).getD false = true
    · exact ⟨r, by change r ∈ orientRight raw bound'; simpa [orientRight, headings] using rm, higher, by simpa [move, headings] using port⟩
    · let moved := r.reindex (bound' - ·) id
      refine ⟨moved, ?_, higher, ?_⟩
      · change moved ∈ orientRight raw bound'
        simpa [orientRight, headings, moved] using
          (List.mem_map_of_mem rm : moved ∈ raw.map (Run.reindex (bound' - ·) id))
      · change (bound' - r.start = move x ∨ bound' - r.finish = move x)
        rcases port with a | b
        · exact Or.inl (by simp [move, headings, a])
        · exact Or.inr (by simp [move, headings, b])
  have end₁ : move d.2.1 = xs p.castSucc := by
    have fit := normalized_gapDatum_bounded ord draw inside p
    by_cases headings : (raw.head?.map Run.forward).getD false = true
    · simp [move, d, normalizeDatum, headings, gapDatum]
    · have boundP : xs p.castSucc ≤ bound' := fit.1
      simp [move, d, normalizeDatum, headings, gapDatum]
      omega
  have end₂ : move d.2.2 = xs p.succ := by
    have fit := normalized_gapDatum_bounded ord draw inside p
    by_cases headings : (raw.head?.map Run.forward).getD false = true
    · simp [move, d, normalizeDatum, headings, gapDatum]
    · have boundP : xs p.succ ≤ bound' := fit.2
      simp [move, d, normalizeDatum, headings, gapDatum]
      omega
  constructor
  · intro atStart
    obtain ⟨r, rm, high, edge⟩ := reflectRun d.2.1 atStart (Or.inl rfl)
    rw [end₁] at edge
    obtain ⟨j, matchP, eq⟩ := (high_run_at_end_of_gap stations rm (low.trans_lt high)).1 edge
    exact ⟨j, matchP, eq.symm ▸ high⟩
  · intro atEnd
    obtain ⟨r, rm, high, edge⟩ := reflectRun d.2.2 atEnd (Or.inr rfl)
    rw [end₂] at edge
    obtain ⟨j, matchP, eq⟩ := (high_run_at_end_of_gap stations rm (low.trans_lt high)).2 edge
    exact ⟨j, matchP, eq.symm ▸ high⟩

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram RayMatching ComponentAssembly GluingCandidate

/-- Neighboring retained columns which meet inside the window
carry the same letter at their matched junction. -/
theorem middle_cap_matched_letter {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {left right top bound capTop bound' : Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (heightInj : Function.Injective h) (checked : check (drawWord x h) = true)
    (valid : RunConditions (capLeftSlice (drawWord x h) right top))
    (within : ∀ r ∈ capLeftSlice (drawWord x h) right top, ∀ p ∈ r.points, p ≤ bound)
    (ord : WordDrawingOrder xs hs) :
    let reflected := (capLeftSlice (drawWord x h) right top).map (Run.reindex (bound - ·) id)
    let raw := capLeftSlice reflected (bound - left) capTop
    (draw : drawWord xs hs = orientRight raw bound') →
    (inside : ∀ r ∈ raw, ∀ p ∈ r.points, p ≤ bound') →
    ∀ (j : Fin w.length) (k : Fin v.length),
    x (markerPoint j) ≤ bound →
    hs (gapRun v k.castSucc) = h (gapRun w j.castSucc) →
    hs (gapRun v k.succ) = h (gapRun w j.succ) →
    (normalizeDatum raw bound' (gapDatum xs hs k.castSucc)).2.2 = bound - x (markerPoint j) →
    w.get j = v.get k := by
  dsimp only
  intro draw inside j k xBound prev next pos
  let capped := capLeftSlice (drawWord x h) right top
  let reflected := capped.map (Run.reindex (bound - ·) id)
  let raw := capLeftSlice reflected (bound - left) capTop
  have geom := turn_or_ray_of_levels order j
  have geomCap := turn_or_ray_of_levels ord k
  rw [prev,next] at geomCap
  have rayColor {color : Ray} (isRay : toRay (v.get k) = some color) : toRay (w.get j) = some color := by
    have isRayK : (v.get k).switchWalls = true := by
      rw [switchWalls_eq_isRay, isRay]
      rfl
    have isRayJ : (w.get j).switchWalls = true := geom.2.2.mpr (geomCap.2.2.mp isRayK)
    obtain ⟨r, rm, ht, mark⟩ := drawWord_mark_of_order ord isRay
    obtain ⟨s, sm, heightEq, datum, dm, eq⟩ := orientRight_mark_origin (draw ▸ rm) mark
    obtain ⟨out, om, sliceHeight, seen⟩ :=
      capLeftSlice_mark_origin_of_ordered (valid.reflect_horizontal within).ordered sm dm
    obtain ⟨old, oldMem, reflectedRun⟩ := List.mem_map.mp om
    rw [← reflectedRun] at seen sliceHeight
    obtain ⟨oldMark, markMem, reflection⟩ := List.mem_map.mp seen
    obtain ⟨source, sourceMem, firstHeight, sourceMark⟩ := capLeftSlice_mark_origin checked oldMem markMem
    obtain ⟨j', color', found, lifted, place⟩ := drawWord_mark_origin_of_order order sourceMem sourceMark
    have boundP : datum.1 ≤ bound' := inside s sm datum.1 (by simp [Run.points, List.mem_map_of_mem dm])
    have actualColor : color = color' :=
      (congrArg Prod.snd eq).trans ((congrArg Prod.snd reflection).symm.trans (congrArg Prod.snd place))
    have coordinate : datum.1 = bound - x (markerPoint j) := by
      have ext := congrArg Prod.fst eq
      change xs (markerPoint k) = (if (raw.head?.map Run.forward).getD false then datum.1 else bound' - datum.1) at ext
      have atCap : xs (k.castSucc.succ) = xs (markerPoint k) := rfl
      change (normalizeDatum raw bound' (gapDatum xs hs k.castSucc)).2.2 = _ at pos
      have xHere : xs (markerPoint k) ≤ bound' := (normalized_gapDatum_bounded ord draw inside k.castSucc).2
      unfold normalizeDatum at pos
      cases heading : (raw.head?.map Run.forward).getD false <;>
        simp [heading, gapDatum, atCap] at ext pos
      · omega
      · exact ext.symm.trans pos
    have oldMarkBound : oldMark.1 ≤ bound :=
      within old oldMem oldMark.1 (by simp [Run.points, List.mem_map_of_mem markMem])
    have beforeReflect : bound - oldMark.1 = datum.1 := congrArg Prod.fst reflection
    have coordOld : oldMark.1 = x (markerPoint j) := by omega
    have reflectedHeight : s.height = old.height := sliceHeight
    have level : h (gapRun w j'.castSucc) = h (gapRun w j.castSucc) :=
      lifted.symm.trans (firstHeight.symm.trans (reflectedHeight.symm.trans
        (heightEq.symm.trans (ht.trans prev))))
    have oldRay : (w.get j').switchWalls = true := (switchWalls_eq_isRay j').trans (by simp [found])
    have same := RayParity.ray_eq_of_same_height_and_x order.gaps heightInj oldRay isRayJ level
      ((congrArg Prod.fst place).symm.trans coordOld)
    exact same ▸ actualColor.symm ▸ found
  cases letter : v.get k
  · have color := rayColor (color := .north) (by rw [letter]; rfl)
    cases old : w.get j <;> rw [old] at color <;> simp [toRay] at color ⊢
  · have color := rayColor (color := .south) (by rw [letter]; rfl)
    cases old : w.get j <;> rw [old] at color <;> simp [toRay] at color ⊢
  · exact geom.1.mpr (geomCap.1.mp letter)
  · exact geom.2.1.mpr (geomCap.2.1.mp letter)

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open RayDiagram ComponentAssembly GluingCandidate

/-- A low tunnel at an interior abscissa can only meet another low
tunnel at the same junction. -/
theorem middle_cap_interior_next_is_low {runs : List Run} {left right top bound capTop bound' : Nat}
    (apart : left < right) (room : top + 1 + top < left)
    (bounded : ∀ r ∈ runs, r.height ≤ top)
    (valid : RunConditions (capLeftSlice runs right top))
    (rightBound : right ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (tall : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop)
    (wide : capTop + 1 + capTop < bound - right)
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} (ord : WordDrawingOrder xs hs) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    let cut := bound - left
    let raw := capLeftSlice reflected cut capTop
    (margin : ∀ r ∈ slice reflected 0 cut, capTop + 1 + capTop < r.left) →
    (draw : drawWord xs hs = orientRight raw bound') →
    (inside : ∀ r ∈ raw, ∀ p ∈ r.points, p ≤ bound') →
    ∀ j : Fin v.length,
      bound - right < (normalizeDatum raw bound' (gapDatum xs hs j.castSucc)).2.2 →
      (normalizeDatum raw bound' (gapDatum xs hs j.castSucc)).2.2 < cut →
      hs (gapRun v j.succ) ≤ top := by
  dsimp only
  intro margin draw inside j lo hi
  let raw := capLeftSlice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id)) (bound - left) capTop
  let datum (p : Gap v) := normalizeDatum raw bound' (gapDatum xs hs p)
  have dm : datum j.succ ∈ columnData raw := by
    rw [columnData_before_normalize inside ord draw]
    exact List.mem_map.mpr ⟨j.succ, by simp, rfl⟩
  have same : (datum j.castSucc).2.2 = (datum j.succ).2.1 := by
    unfold datum normalizeDatum
    split <;> rfl
  by_contra! above
  have high : top < (datum j.succ).1 := by simpa [datum, gapDatum] using above
  obtain ⟨before, after⟩ := middle_cap_high_column_extent apart room bounded valid within rightBound tall
    wide margin dm high
  change bound - right < (datum j.castSucc).2.2 at lo
  change (datum j.castSucc).2.2 < bound - left at hi
  rw [same] at lo hi
  omega

end MapFolding.DiagramSeparator
