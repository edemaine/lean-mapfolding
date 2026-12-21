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

/-- If all transitions into and out of the retained side occur on the
same parity of cut, consecutive retained columns have opposite parity. -/
theorem retainedPositions_alternate_parity {n : Nat} (keep : Fin (n + 1) → Bool)
    (cuts : ∀ j k : Fin n, keep j.castSucc ≠ keep j.succ → keep k.castSucc ≠ keep k.succ →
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
  have jOutside : keep j.succ = false :=
    retainedPositions_no_between bound (g := j.succ)
      (show a.val < a.val + 1 by omega) (show a.val + 1 < b.val by omega)
  have kOutside : keep k.castSucc = false :=
    retainedPositions_no_between bound (g := k.castSucc)
      (show a.val < b.val - 1 by omega) (show b.val - 1 < b.val by omega)
  have eq := cuts j k (by rw [jRetained,jOutside]; decide) (by rw [kOutside,kRetained]; decide)
  change a.val % 2 = (b.val - 1) % 2 at eq
  omega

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

/-- Matched boundary caps occur in pairs between retained blocks.
Thus the retained gaps of the normalized capped slice alternate parity. -/
theorem capLeftSlice_retained_alternate {runs : List Run} {line top bound : Nat}
    (checked : check runs = true) (separator : IsSeparator runs line) (fresh : line ∉ stationAbscissas runs)
    (noLeft : ∀ r ∈ runs, r.left ≠ line) (levels : ∀ r ∈ runs, r.height ≤ top)
    {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (ord : WordDrawingOrder xs hs) (draw : drawWord xs hs = orientRight (capLeftSlice runs line top) bound) :
    (retainedPositions (fun g => decide (hs (gapRun v g) ≤ top))).IsChain
      (fun a b => a.val % 2 ≠ b.val % 2) := by
  let core := slice runs 0 line
  let block := boundaryBlock line
  have ordCore : core.all Run.wellOrdered = true := by
    have zero : IsSeparator runs 0 := by intro r rm a b seg cross; omega
    exact ((RunConditions.of_check checked).slice zero separator).ordered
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
    rcases adjacent_left_slice checked fresh noLeft edge with ⟨left,right,_⟩ | ⟨left,right,_⟩
    · simp [block, boundaryBlock, left.ne, right.ne]
    · simp [block, boundaryBlock, left, right]
  have parity := capBlock_mask_parity (core.map block) connects 0
  have mask : (columnData (capLeftSlice runs line top)).map (fun d => decide (d.1 ≤ top)) =
      (core.map block).flatMap CapBlock.mask :=
    capMask_of_core ordCore heights within _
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
      (core.map block).flatMap CapBlock.mask := by
    rw [data, List.map_map]
    change List.map (fun d => decide ((normalizeDatum (capLeftSlice runs line top) bound d).1 ≤ top)) _ = _
    simpa only [normalizeDatum_height] using mask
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

/-- The exact coordinates of each retained column in the capped left
slice are obtained by moving only its endpoints on the separator. -/
theorem columnData_capLeftSlice_exact {runs : List Run} {line top : Nat}
    (checked : check runs = true) (separator : IsSeparator runs line)
    (bounded : ∀ r ∈ runs, r.height ≤ top) :
    ((columnData (capLeftSlice runs line top)).filter fun d => d.1 ≤ top) =
      ((columnData runs).filter fun d => max d.2.1 d.2.2 ≤ line).map (staggerDatum line top) := by
  have heights (r : Run) (rm : r ∈ slice runs 0 line) : r.height ≤ top := by
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    simpa only [Run.clipped_height] using bounded s sm
  unfold capLeftSlice
  rw [columnData_insertBoundaryCaps_filter heights, columnData_moveRightBoundary,
    columnData_leftSlice (ordered_of_check checked) separator]

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram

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
  let raw := capLeftSlice (drawWord x h) line top
  let keep (g : Gap w) := !rightBlock x line g
  let kept (g : Gap v) := decide (hs (gapRun v g) ≤ top)
  let old (g : Gap w) := gapDatum x h g
  let new (g : Gap v) := normalizeDatum raw bound (gapDatum xs hs g)
  have data := columnData_capLeftSlice_exact checked (separator.isSeparator order injective) bounded
  rw [retained_columnData order separator, columnData_before_normalize within ord draw, List.filter_map] at data
  have target : ((List.finRange (v.length+1)).filter ((fun d : Nat × Nat × Nat => decide (d.1 ≤ top)) ∘ new)) =
      retainedPositions kept := by
    unfold retainedPositions
    apply List.filter_congr
    intro g _
    simp [kept, new, Function.comp_apply, gapDatum]
  change (((List.finRange (v.length+1)).filter ((fun d : Nat × Nat × Nat => decide (d.1 ≤ top)) ∘ new)).map new) =
    ((retainedPositions keep).map old).map (staggerDatum line top) at data
  rw [target] at data
  have mapped (L : List (Nat × Nat × Nat)) :
      List.Forall₂ (fun a b => staggerDatum line top a = b) L (L.map (staggerDatum line top)) := by
    induction L with
    | nil => exact List.Forall₂.nil
    | cons a tail ih => exact List.Forall₂.cons rfl ih
  have relation : List.Forall₂ (fun a b => staggerDatum line top a = b)
      ((retainedPositions keep).map old) ((retainedPositions kept).map new) := data.symm ▸ mapped _
  obtain ⟨e, traversal, geometry⟩ := exists_retainedPositionEquiv relation
  have test : (fun g => rightBlock x line g == false) = keep := by
    funext g
    cases value : rightBlock x line g <;> simp [keep,value]
  have oldParity := retainedPositions_separator_alternate separator order injective (fun {_ _} => stations) checked false
  rw [test] at oldParity
  have newParity := capLeftSlice_retained_alternate checked (separator.isSeparator order injective) fresh noLeft bounded ord draw
  obtain ⟨shift,small,parity⟩ := parity_shift_of_retainedPositionEquiv e traversal oldParity newParity
  exact ⟨e,traversal,shift,small,fun g => ⟨parity g,geometry g⟩⟩

end MapFolding.DiagramSeparator
