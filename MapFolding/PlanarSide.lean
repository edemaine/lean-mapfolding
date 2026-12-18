import MapFolding.PlanarCycle
import MapFolding.RotationRestriction

/-! Restricting a planar graph to one side of a simple cycle keeps the
faces on that side. The reverse side of its boundary becomes one face. -/

namespace MapFolding.PlanarOrientation

open Equiv Cslib.Complexity Graph RotationCertificate

variable {G : Graph} (r : RotationSystem G) (color : r.Face → Bool)

/-- Retain the edges incident to a face of the chosen color. -/
def sideEdge (i : Fin G.edges.length) : Prop :=
  color (faceOf r (i, false)) = true ∨ color (faceOf r (i, true)) = true

theorem sideEdge_iff (d : Dart G) :
    sideEdge r color d.1 ↔ color (faceOf r d) = true ∨ color (faceOf r d.reverse) = true := by
  rcases d with ⟨i, b⟩
  cases b
  · rfl
  · exact or_comm

namespace RotationRestriction

variable {r color} (h : RotationRestriction r (sideEdge r color))

theorem lift_faceNext (d : Dart h.graph) (inside : color (faceOf r (h.lift d)) = true) :
    h.lift (h.rotation.faceNext d) = r.faceNext (h.lift d) := by
  have keeps : sideEdge r color (r.faceNext (h.lift d)).1 := by
    apply (sideEdge_iff r color _).mpr
    left
    exact (congrArg color (r.face_eq_next (h.lift d))).trans inside
  obtain ⟨e, eq⟩ := h.exists_of_kept keeps
  rw [h.face_step d e eq.symm, eq]

private theorem faceOf_pow {K : Graph} (s : RotationSystem K) (d : Dart K) (n : Nat) :
    faceOf s ((s.faceNext ^ n) d) = faceOf s d :=
  Quotient.sound (Perm.SameCycle.rfl.pow_left (n := n))

theorem lift_faceNext_pow (d : Dart h.graph) (inside : color (faceOf r (h.lift d)) = true) (n : Nat) :
    h.lift ((h.rotation.faceNext ^ n) d) = (r.faceNext ^ n) (h.lift d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Perm.mul_apply]
    have nextInside : color (faceOf r (h.lift ((h.rotation.faceNext ^ n) d))) = true := by
      rw [ih, faceOf_pow]
      exact inside
    rw [h.lift_faceNext _ nextInside, ih]

/-- Every chosen face survives in its entirety, with its original
face equality relation on darts. -/
theorem face_eq_iff_of_inside {d e : Dart h.graph} (inside : color (faceOf r (h.lift d)) = true) :
    faceOf h.rotation d = faceOf h.rotation e ↔ faceOf r (h.lift d) = faceOf r (h.lift e) := by
  constructor
  · intro same
    obtain ⟨n, eq⟩ := (Quotient.exact same : h.rotation.faceNext.SameCycle d e).exists_nat_pow_eq
    exact (faceOf_pow r (h.lift d) n).symm.trans (by rw [← h.lift_faceNext_pow d inside, eq])
  · intro same
    obtain ⟨n, eq⟩ := (Quotient.exact same : r.faceNext.SameCycle (h.lift d) (h.lift e)).exists_nat_pow_eq
    have lifted : (h.rotation.faceNext ^ n) d = e := h.lift.injective ((h.lift_faceNext_pow d inside n).trans eq)
    exact (faceOf_pow h.rotation d n).symm.trans (congrArg (faceOf h.rotation) lifted)

theorem faceNext_outside (d : Dart h.graph) (outside : color (faceOf r (h.lift d)) = false) :
    color (faceOf r (h.lift (h.rotation.faceNext d))) = false := by
  cases value : color (faceOf r (h.lift (h.rotation.faceNext d)))
  · rfl
  · have same : faceOf h.rotation (h.rotation.faceNext d) = faceOf h.rotation d := h.rotation.face_eq_next d
    have old := (h.face_eq_iff_of_inside value).mp same
    rw [old, outside] at value
    contradiction

end RotationRestriction

namespace SimpleDartCycle

variable (cycle : SimpleDartCycle G) {r color}
variable (boundary : r.faceBoundary color = cycle.support)

include boundary in
private theorem support_of_outside_retained (h : RotationRestriction r (sideEdge r color))
    {d : Dart h.graph} (outside : color (faceOf r (h.lift d)) = false) :
    cycle.support (h.lift d).1 = true := by
  rcases (sideEdge_iff r color _).mp (h.kept d) with front | back
  · rw [outside] at front
    contradiction
  · rw [← boundary, r.faceBoundary_dart color, ← faceOf, ← faceOf, outside, back]
    rfl

private def firstIndex : Fin cycle.length := ⟨0, cycle.positive⟩

private def exteriorDart (q : r.Face → Bool) (i : Fin cycle.length) : Dart G :=
  if q (faceOf r (cycle.dart cycle.firstIndex)) then (cycle.dart i).reverse else cycle.dart i

include boundary in
private theorem dart_flipped_color (i : Fin cycle.length) :
    color (faceOf r (cycle.dart i).reverse) = !(color (faceOf r (cycle.dart i))) := by
  have chosen : cycle.support (cycle.dart i).1 = true := cycle.support_iff.mpr ⟨i, rfl⟩
  rw [← boundary, r.faceBoundary_dart color, ← faceOf, ← faceOf] at chosen
  cases first : color (faceOf r (cycle.dart i)) <;>
    cases second : color (faceOf r (cycle.dart i).reverse) <;> simp_all

include boundary in
private theorem exteriorDart_colors (i : Fin cycle.length) :
    color (faceOf r (cycle.exteriorDart color i)) = false ∧
      color (faceOf r (cycle.exteriorDart color i).reverse) = true := by
  have same := cycle.forward_color_constant r color boundary i cycle.firstIndex
  have reverse := cycle.dart_flipped_color boundary i
  unfold exteriorDart
  cases c : color (faceOf r (cycle.dart cycle.firstIndex))
  · simp only [c, Bool.false_eq_true, ↓reduceIte, same, reverse, Bool.not_false, and_self]
  · simp only [c, ↓reduceIte, Dart.reverse_reverse, same, reverse, Bool.not_true, and_self]

include boundary in
private theorem exists_exteriorDart_index (h : RotationRestriction r (sideEdge r color))
    {d : Dart h.graph} (outside : color (faceOf r (h.lift d)) = false) :
    ∃ i, h.lift d = cycle.exteriorDart color i := by
  obtain ⟨i, ei⟩ := cycle.support_iff.mp (cycle.support_of_outside_retained boundary h outside)
  have side := cycle.forward_color_constant r color boundary i cycle.firstIndex
  have flip := cycle.dart_flipped_color boundary i
  refine ⟨i, ?_⟩
  rcases Dart.eq_or_eq_reverse_of_edge_eq ei.symm with forward | backward
  · have zero := side.symm.trans ((congrArg (fun d => color (faceOf r d)) forward).symm.trans outside)
    simpa only [exteriorDart, zero, Bool.false_eq_true, ↓reduceIte] using forward
  · rw [backward, flip, side] at outside
    have one : color (faceOf r (cycle.dart cycle.firstIndex)) = true := by
      cases c : color (faceOf r (cycle.dart cycle.firstIndex))
      · rw [c, Bool.not_false] at outside
        contradiction
      · rfl
    simpa only [exteriorDart, one, ↓reduceIte] using backward

open Classical in
private noncomputable def liftedExteriorDart (h : RotationRestriction r (sideEdge r color))
    (i : Fin cycle.length) : Dart h.graph :=
  (h.exists_of_kept ((sideEdge_iff r color _).mpr (Or.inr (cycle.exteriorDart_colors boundary i).2))).choose

private theorem lift_liftedExteriorDart (h : RotationRestriction r (sideEdge r color)) (i : Fin cycle.length) :
    h.lift (cycle.liftedExteriorDart boundary h i) = cycle.exteriorDart color i :=
  (h.exists_of_kept ((sideEdge_iff r color _).mpr (Or.inr (cycle.exteriorDart_colors boundary i).2))).choose_spec

private def exteriorNext (q : r.Face → Bool) : Perm (Fin cycle.length) :=
  if q (faceOf r (cycle.dart cycle.firstIndex)) then (finRotate cycle.length).symm else finRotate cycle.length

private theorem exteriorDart_next (i : Fin cycle.length) :
    (cycle.exteriorDart color i).reverse.vertex = (cycle.exteriorDart color (cycle.exteriorNext color i)).vertex := by
  unfold exteriorDart exteriorNext
  split
  · rw [Dart.reverse_reverse]
    have prev : (cycle.dart ((finRotate cycle.length).symm i)).reverse.vertex = (cycle.dart i).vertex := by
      simpa only [Equiv.apply_symm_apply] using cycle.next ((finRotate cycle.length).symm i)
    exact prev.symm
  · exact cycle.next i

private theorem exteriorDart_vertex_injective :
    Function.Injective (fun i => (cycle.exteriorDart color i).vertex) := by
  intro i j eq
  unfold exteriorDart at eq
  split at eq
  · change (cycle.dart i).reverse.vertex = (cycle.dart j).reverse.vertex at eq
    rw [cycle.next, cycle.next] at eq
    exact (finRotate cycle.length).injective (cycle.vertex_injective eq)
  · exact cycle.vertex_injective eq

private theorem liftedExteriorDart_next (h : RotationRestriction r (sideEdge r color)) (i : Fin cycle.length) :
    h.rotation.faceNext (cycle.liftedExteriorDart boundary h i) =
      cycle.liftedExteriorDart boundary h (cycle.exteriorNext color i) := by
  let a := cycle.liftedExteriorDart boundary h i
  have atA := cycle.lift_liftedExteriorDart boundary h i
  have outside : color (faceOf r (h.lift a)) = false := (congrArg (fun d => color (faceOf r d)) atA).trans
    (cycle.exteriorDart_colors boundary i).1
  obtain ⟨j, atNext⟩ := cycle.exists_exteriorDart_index boundary h (h.faceNext_outside a outside)
  have vertex : (cycle.exteriorDart color j).vertex = (cycle.exteriorDart color (cycle.exteriorNext color i)).vertex := by
    rw [← atNext, h.vertex, ← cycle.exteriorDart_next, ← atA, ← h.reverse, h.vertex]
    exact h.rotation.vertex_rotate_symm a.reverse
  rw [cycle.exteriorDart_vertex_injective vertex] at atNext
  exact h.lift.injective (atNext.trans (cycle.lift_liftedExteriorDart boundary h _).symm)

include cycle boundary in
/-- Only one face of the restricted rotation is outside the chosen
side. Its darts run once around the cycle in their induced order. -/
theorem exterior_face_unique (h : RotationRestriction r (sideEdge r color)) {a b : Dart h.graph}
    (outsideA : color (faceOf r (h.lift a)) = false) (outsideB : color (faceOf r (h.lift b)) = false) :
    faceOf h.rotation a = faceOf h.rotation b := by
  obtain ⟨i, ai⟩ := cycle.exists_exteriorDart_index boundary h outsideA
  obtain ⟨j, bj⟩ := cycle.exists_exteriorDart_index boundary h outsideB
  rw [h.lift.injective (ai.trans (cycle.lift_liftedExteriorDart boundary h i).symm),
    h.lift.injective (bj.trans (cycle.lift_liftedExteriorDart boundary h j).symm)]
  have around : (cycle.exteriorNext color).SameCycle i j := by
    unfold exteriorNext
    split
    · exact Perm.sameCycle_inv.mpr (Perm.sameCycle_finRotate i j)
    · exact Perm.sameCycle_finRotate i j
  obtain ⟨k, arrives⟩ := around.exists_nat_pow_eq
  have walk (m : Nat) :
      (h.rotation.faceNext ^ m) (cycle.liftedExteriorDart boundary h i) =
        cycle.liftedExteriorDart boundary h (((cycle.exteriorNext color) ^ m) i) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [pow_succ', Perm.mul_apply, ih, cycle.liftedExteriorDart_next boundary h]
  apply Quotient.sound
  refine ⟨(k : ℤ), ?_⟩
  simpa only [zpow_natCast, arrives] using walk k

end SimpleDartCycle

namespace RotationRestriction

variable {r color} (h : RotationRestriction r (sideEdge r color))

/-- A coherently directed face of the restricted graph must be a
boundary face when all the original faces have both signs. -/
theorem coherent_face_outside (sign : Dart G → Bool) (mixed : ∀ f, ¬ CoherentFace r sign f)
    {d : Dart h.graph} (coherent : CoherentFace h.rotation (fun a => sign (h.lift a)) (faceOf h.rotation d)) :
    color (faceOf r (h.lift d)) = false := by
  cases inside : color (faceOf r (h.lift d))
  · rfl
  · obtain ⟨direction, follows⟩ := coherent
    refine (mixed (faceOf r (h.lift d)) ⟨direction, fun a same => ?_⟩).elim
    have retained : sideEdge r color a.1 :=
      (sideEdge_iff r color a).mpr (Or.inl ((congrArg color same).trans inside))
    obtain ⟨a', eq⟩ := h.exists_of_kept retained
    have onFace : faceOf h.rotation a' = faceOf h.rotation d :=
      ((h.face_eq_iff_of_inside inside).mpr (by rw [eq]; exact same.symm)).symm
    exact (congrArg sign eq).symm.trans (follows a' onFace)

end RotationRestriction
end MapFolding.PlanarOrientation
