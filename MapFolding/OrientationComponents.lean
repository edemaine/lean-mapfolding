import MapFolding.RayReversal
import MapFolding.SliceOverlap

/-! Normalizing the first heading preserves the geometry of the
segments and their overlap components at every height. -/

namespace MapFolding.RayDiagram.Segment

variable {runs : List Run} {bound : Nat}

private def orientCoordinate (runs : List Run) (bound : Nat) : Nat → Nat :=
  if (runs.head?.map Run.forward).getD false then id else (fun x => bound - x)

private def orientationData (runs : List Run) (bound : Nat) (s : Segment runs) : Nat × Nat × Nat :=
  (s.height, orientCoordinate runs bound s.traversalEndpoints.1, orientCoordinate runs bound s.traversalEndpoints.2)

private theorem orientRight_get_traversalData {i : Nat}
    (old : i < (all runs).length) (new : i < (all (orientRight runs bound)).length) :
    let s := (all runs)[i]'old
    let t := (all (orientRight runs bound))[i]'new
    (t.height, t.traversalEndpoints) = orientationData runs bound s := by
  have eq := congrArg (fun data : List (Nat × Nat × Nat) => data[i]?) (orientRight_traversalData runs bound)
  change ((all (orientRight runs bound)).map (fun s => (s.height, s.traversalEndpoints)))[i]? =
    (((all runs).map (fun s => (s.height, s.traversalEndpoints))).map (fun (h, p, q) =>
      (h, orientCoordinate runs bound p, orientCoordinate runs bound q)))[i]? at eq
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem old,
    List.getElem?_eq_getElem new] at eq
  exact Option.some.inj eq

theorem orientRight_length (runs : List Run) (bound : Nat) :
    (all (orientRight runs bound)).length = (all runs).length := by
  simpa only [List.length_map] using congrArg List.length (orientRight_traversalData runs bound)

private theorem endpoints_bounded (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound) (s : Segment runs) :
    s.traversalEndpoints.1 ≤ bound ∧ s.traversalEndpoints.2 ≤ bound := by
  obtain ⟨left, right⟩ := Run.segment_endpoints_mem s.segmentMem
  have lo := within s.run s.runMem s.left left
  have hi := within s.run s.runMem s.right right
  cases direction : s.run.forward <;> simp [traversalEndpoints, direction, lo, hi]

private theorem orientData_injective (valid : RunConditions runs)
    (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound) :
    Function.Injective (orientationData runs bound) := by
  intro s t equal
  obtain ⟨sl, sr⟩ := endpoints_bounded within s
  obtain ⟨tl, tr⟩ := endpoints_bounded within t
  apply eq_of_traversalData valid (congrArg Prod.fst equal)
  have bounds := (Prod.mk.inj (Prod.mk.inj equal).2)
  simp only [orientCoordinate] at bounds
  split at bounds
  · exact Prod.ext bounds.1 bounds.2
  · dsimp only at bounds
    exact Prod.ext (by omega) (by omega)

/-- The normalized drawing has a segment at every original traversal
index, with the same height and reflected bounds if its heading changed. -/
theorem exists_orientRight_equiv_with_endpoints
    (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound)
    (path : RunConnections runs) (conditions : RunConditions runs) (nonempty : runs ≠ []) :
    ∃ e : Segment runs ≃ Segment (orientRight runs bound),
      (∀ s, (e s).height = s.height) ∧
      (∀ s t, (e s).Overlaps (e t) ↔ s.Overlaps t) ∧
      (∀ s t, (e s).Within (e t) ↔ s.Within t) ∧
      (∀ (i : Nat) (old : i < (all runs).length) (new : i < (all (orientRight runs bound)).length),
        e ((all runs)[i]'old) = (all (orientRight runs bound))[i]'new) ∧
      ∀ s, let point (t : Nat) := if (runs.head?.map Run.forward).getD false then t else bound - t
        (e s).traversalEndpoints = (point s.traversalEndpoints.1, point s.traversalEndpoints.2) := by
  have checked := check_orientRight within path conditions nonempty
  let oriented := RunConditions.of_check checked
  have length := orientRight_length runs bound
  have corresponds (s : Segment runs) :
      ∃ t : Segment (orientRight runs bound), (t.height, t.traversalEndpoints) = orientationData runs bound s := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp (mem_all s)
    have j : i < (all (orientRight runs bound)).length := length.symm ▸ hi
    exact ⟨(all (orientRight runs bound))[i]'j, eq ▸ orientRight_get_traversalData hi j⟩
  choose f data using corresponds
  have injective : Function.Injective f := by
    intro s t eq
    apply orientData_injective conditions within
    exact (data s).symm.trans (eq ▸ data t)
  have surjective : Function.Surjective f := by
    intro t
    obtain ⟨i, j, eq⟩ := List.mem_iff_getElem.mp (mem_all t)
    have hi : i < (all runs).length := length ▸ j
    refine ⟨(all runs)[i]'hi, ?_⟩
    have expected := (orientRight_get_traversalData hi j)
    rw [eq] at expected
    have same := (data ((all runs)[i]'hi)).trans expected.symm
    exact eq_of_traversalData oriented (congrArg Prod.fst same) (congrArg Prod.snd same)
  let e := Equiv.ofBijective f ⟨injective, surjective⟩
  have heights (s : Segment runs) : (e s).height = s.height := congrArg Prod.fst (data s)
  have overlaps (a b : Segment runs) : (e a).Overlaps (e b) ↔ a.Overlaps b := by
    have minmax {rs : List Run} (valid : RunConditions rs) (s : Segment rs) :
        min s.traversalEndpoints.1 s.traversalEndpoints.2 = s.left ∧
        max s.traversalEndpoints.1 s.traversalEndpoints.2 = s.right := by
      have ordered := List.all_eq_true.mp valid.ordered s.run s.runMem
      have width := Run.segment_lt ordered s.segmentMem
      cases direction : s.run.forward <;>
        simp [traversalEndpoints, direction, Nat.min_eq_left width.le, Nat.min_eq_right width.le,
          Nat.max_eq_left width.le, Nat.max_eq_right width.le]
    have sa := (Prod.mk.inj (data a)).2
    have sb := (Prod.mk.inj (data b)).2
    have alo := (minmax oriented (f a)).1
    have ahi := (minmax oriented (f a)).2
    have blo := (minmax oriented (f b)).1
    have bhi := (minmax oriented (f b)).2
    change (f a).Overlaps (f b) ↔ a.Overlaps b
    rw [sa] at alo ahi
    rw [sb] at blo bhi
    obtain ⟨al, ar⟩ := minmax conditions a
    obtain ⟨bl, br⟩ := minmax conditions b
    obtain ⟨alBound, arBound⟩ := endpoints_bounded within a
    obtain ⟨blBound, brBound⟩ := endpoints_bounded within b
    by_cases forward : (runs.head?.map Run.forward).getD false = true
    · simp [orientCoordinate, forward] at alo ahi blo bhi
      unfold Overlaps
      omega
    · simp [orientCoordinate, forward] at alo ahi blo bhi
      unfold Overlaps
      omega
  refine ⟨e, heights, overlaps, ?_, ?_, ?_⟩
  rotate_left
  rotate_left
  · intro s
    have h := congrArg Prod.snd (data s)
    change (f s).traversalEndpoints = _
    by_cases dir : (runs.head?.map Run.forward).getD false = true <;>
      simpa [orientationData,orientCoordinate,dir] using h
  · intro a b
    have edge (h : Nat) (s t : Segment runs) :
        (e s).OverlapsBelow h (e t) ↔ s.OverlapsBelow h t := by
      simp only [OverlapsBelow, heights, overlaps]
    simp only [Within, ConnectedBelow, heights]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · intro path
      have back (s t : Segment (orientRight runs bound))
          (step : s.OverlapsBelow b.height t) : (e.symm s).OverlapsBelow b.height (e.symm t) :=
        (edge b.height _ _).mp (by simpa only [Equiv.apply_symm_apply] using step)
      simpa only [Function.onFun, Equiv.symm_apply_apply] using
        Relation.ReflTransGen.lift e.symm (fun {_ _} step => back _ _ step) (e a) (e b) path
    · intro path
      exact Relation.ReflTransGen.lift e (fun {_ _} h => (edge b.height _ _).mpr h) a b path
  · intro i old new
    have expected := orientRight_get_traversalData old new
    have same := (data ((all runs)[i]'old)).trans expected.symm
    exact eq_of_traversalData oriented (congrArg Prod.fst same) (congrArg Prod.snd same)

theorem exists_orientRight_equiv
    (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound)
    (path : RunConnections runs) (conditions : RunConditions runs) (nonempty : runs ≠ []) :
    ∃ e : Segment runs ≃ Segment (orientRight runs bound),
      (∀ s, (e s).height = s.height) ∧
      (∀ s t, (e s).Overlaps (e t) ↔ s.Overlaps t) ∧
      (∀ s t, (e s).Within (e t) ↔ s.Within t) ∧
      ∀ (i : Nat) (old : i < (all runs).length) (new : i < (all (orientRight runs bound)).length),
        e ((all runs)[i]'old) = (all (orientRight runs bound))[i]'new := by
  obtain ⟨e, heights, overlaps, within', indices, _⟩ :=
    exists_orientRight_equiv_with_endpoints within path conditions nonempty
  exact ⟨e, heights, overlaps, within', indices⟩

end MapFolding.RayDiagram.Segment
