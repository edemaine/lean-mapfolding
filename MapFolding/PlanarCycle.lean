import MapFolding.PlanarOrientation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntersectionParity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-! A simple cycle in a genus-zero rotation separates its incident
faces into two sides. The face color on the forward darts is constant
around the cycle. -/

namespace MapFolding.PlanarOrientation

open Equiv Cslib.Complexity Graph

/-- A nonempty cycle of indexed darts with distinct edge occurrences
and distinct starting vertices, allowing a loop or a parallel pair. -/
structure SimpleDartCycle (G : Graph) where
  length : Nat
  positive : 0 < length
  dart : Fin length → Dart G
  edge_injective : Function.Injective (fun i => (dart i).1)
  vertex_injective : Function.Injective (fun i => (dart i).vertex)
  next : ∀ i, (dart i).reverse.vertex = (dart (finRotate length i)).vertex

namespace SimpleDartCycle

variable {G : Graph} (cycle : SimpleDartCycle G)

open Classical in
noncomputable def support (e : Fin G.edges.length) : Bool :=
  decide (∃ i, (cycle.dart i).1 = e)

theorem support_iff {e : Fin G.edges.length} :
    cycle.support e = true ↔ ∃ i, (cycle.dart i).1 = e := by
  classical
  simp [support]

theorem vertexEven : G.VertexEven cycle.support := by
  classical
  let edge (i : Fin cycle.length) : {e : Fin G.edges.length // cycle.support e = true} :=
    ⟨(cycle.dart i).1, cycle.support_iff.mpr ⟨i, rfl⟩⟩
  let enumeration := Equiv.ofBijective edge
    ⟨fun _ _ h => cycle.edge_injective (congrArg Subtype.val h),
      fun e => by
        obtain ⟨i, eq⟩ := cycle.support_iff.mp e.property
        exact ⟨i, Subtype.ext eq⟩⟩
  exact (ClosedPassages.ofCyclicEdges enumeration (fun i => (cycle.dart i).2) cycle.next).vertexEven

/-- At a vertex of the cycle the only supported darts are its
outgoing dart and the reverse of its incoming dart. -/
theorem support_at_vertex {d : Dart G} {i : Fin cycle.length}
    (onCycle : cycle.support d.1 = true) (atVertex : d.vertex = (cycle.dart i).vertex) :
    d = cycle.dart i ∨ d = (cycle.dart ((finRotate cycle.length).symm i)).reverse := by
  obtain ⟨j, edge⟩ := cycle.support_iff.mp onCycle
  rcases Dart.eq_or_eq_reverse_of_edge_eq edge.symm with forward | back
  · have same := cycle.vertex_injective ((congrArg Dart.vertex forward).symm.trans atVertex)
    exact Or.inl (same ▸ forward)
  · have same := cycle.vertex_injective ((cycle.next j).symm.trans ((congrArg Dart.vertex back).symm.trans atVertex))
    have previous := (finRotate cycle.length).symm_apply_eq.mpr same.symm
    exact Or.inr (previous ▸ back)

/-- Every edge incident at a vertex off the cycle is outside its
edge support. -/
theorem unsupported_at_vertex {d : Dart G} (away : ∀ i, d.vertex ≠ (cycle.dart i).vertex) :
    cycle.support d.1 = false := by
  cases support : cycle.support d.1
  · rfl
  obtain ⟨i, edge⟩ := cycle.support_iff.mp support
  rcases Dart.eq_or_eq_reverse_of_edge_eq edge.symm with forward | back
  · exact (away i (congrArg Dart.vertex forward)).elim
  · exact (away (finRotate cycle.length i) ((congrArg Dart.vertex back).trans (cycle.next i))).elim

/-- At a vertex away from the cycle, all the incident faces are on
the same side of the cycle. -/
theorem color_constant_at_vertex (r : RotationSystem G) (color : r.Face → Bool)
    (boundary : r.faceBoundary color = cycle.support) {a b : Dart G}
    (away : ∀ i, a.vertex ≠ (cycle.dart i).vertex) (same : a.vertex = b.vertex) :
    color (faceOf r a) = color (faceOf r b) := by
  have step (d : Dart G) (atVertex : d.vertex = a.vertex) :
      color (faceOf r (r.rotate d)) = color (faceOf r d) := by
    have off : cycle.support (r.rotate d).1 = false :=
      cycle.unsupported_at_vertex (fun i eq => away i (((r.vertex_rotate d).trans atVertex).symm.trans eq))
    have changeAt := r.faceBoundary_rotate color (r.rotate d)
    rw [Equiv.symm_apply_apply, boundary, off] at changeAt
    change false = color (faceOf r (r.rotate d)) + color (faceOf r d) at changeAt
    cases first : color (faceOf r (r.rotate d)) <;> cases second : color (faceOf r d) <;>
      rw [first, second] at changeAt <;> contradiction
  obtain ⟨n, reaches⟩ := ((r.sameCycle_iff a b).mpr same).exists_nat_pow_eq
  have constant (k : Nat) : color (faceOf r a) = color (faceOf r ((r.rotate ^ k) a)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have here : ((r.rotate ^ k) a).vertex = a.vertex :=
        (r.sameCycle_iff _ _).mp (Perm.SameCycle.rfl.pow_left)
      exact ih.trans (step _ here).symm
  exact (constant n).trans (congrArg (fun d => color (faceOf r d)) reaches)

private theorem interval_first_not_mem (r : RotationSystem G) {a b : Dart G} (atVertex : a.vertex = b.vertex) :
    a ∉ r.rotationInterval a b := by
  classical
  intro mem
  obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp mem
  have within := Finset.mem_range.mp hk
  let distance := r.rotationDistance a b
  have sum : distance - (k + 1) + (k + 1) = distance := by omega
  have eqBefore : (r.rotate ^ (distance - (k + 1))) a = b := by
    rw [← eq, ← Equiv.Perm.mul_apply, ← pow_add, sum, r.pow_rotationDistance a b atVertex]
  exact r.pow_ne_of_lt_rotationDistance a b atVertex (show distance - (k + 1) < distance by omega) eqBefore

private theorem interval_last_mem (r : RotationSystem G) {a b : Dart G}
    (atVertex : a.vertex = b.vertex) (different : a ≠ b) : b ∈ r.rotationInterval a b := by
  classical
  have positive := r.rotationDistance_pos_of_ne a b atVertex different.symm
  apply Finset.mem_image.mpr
  refine ⟨r.rotationDistance a b - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel positive, r.pow_rotationDistance a b atVertex]

theorem forward_color_constant (r : RotationSystem G) (color : r.Face → Bool)
    (boundary : r.faceBoundary color = cycle.support) (i j : Fin cycle.length) :
    color (faceOf r (cycle.dart i)) = color (faceOf r (cycle.dart j)) := by
  classical
  have step (i : Fin cycle.length) :
      color (faceOf r (cycle.dart (finRotate cycle.length i))) = color (faceOf r (cycle.dart i)) := by
    let a := cycle.dart (finRotate cycle.length i)
    let b := (cycle.dart i).reverse
    have same : a.vertex = b.vertex := (cycle.next i).symm
    have distinct : a ≠ b := by
      intro eq
      have sameEdge : a.1 = b.1 := congrArg Prod.fst eq
      have fixed := cycle.edge_injective sameEdge
      exact (cycle.dart i).reverse_ne (by simpa [a, b, fixed] using eq.symm)
    have chosen : cycle.support b.1 = true := cycle.support_iff.mpr ⟨i, rfl⟩
    have total : (∑ d ∈ r.rotationInterval a b, cycle.support d.1) = true := by
      rw [Finset.sum_eq_single b]
      · exact chosen
      · intro d mem hne
        cases marked : cycle.support d.1
        · rfl
        · have here := r.vertex_of_mem_rotationInterval a b d mem
          rcases cycle.support_at_vertex marked here with outgoing | incoming
          · have da : d = a := outgoing
            rw [da] at mem
            exact (interval_first_not_mem r same mem).elim
          · have db : d = b := by simpa only [Equiv.symm_apply_apply, b] using incoming
            exact (hne db).elim
      · exact fun absent => (absent (interval_last_mem r same distinct)).elim
    have interval := r.sum_faceBoundary_rotationInterval color a b same
    rw [boundary, total] at interval
    have across := r.faceBoundary_dart color b
    rw [boundary, chosen, Dart.reverse_reverse, ← Bool.add_eq_xor] at across
    change true = color (faceOf r b) + color (faceOf r a) at interval
    change true = color (faceOf r b) + color (faceOf r (cycle.dart i)) at across
    exact add_left_cancel (interval.symm.trans across)
  have reach := (Perm.sameCycle_finRotate i j).exists_nat_pow_eq
  obtain ⟨k, reached⟩ := reach
  have constant (n : Nat) :
      color (faceOf r (cycle.dart (((finRotate cycle.length) ^ n) i))) = color (faceOf r (cycle.dart i)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (step _).trans ih
  exact (constant k).symm.trans (congrArg (fun j => color (faceOf r (cycle.dart j))) reached)

/-- A simple cycle is the cut between two collections of faces. The
same collection stays on its forward side for the whole traversal. -/
theorem exists_side_coloring (r : RotationSystem G)
    (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (planar : r.NumericalGenusZero)
    (outside : r.Face) :
    ∃ color : r.Face → Bool, color outside = false ∧ r.faceBoundary color = cycle.support ∧
      ∀ i j, color (faceOf r (cycle.dart i)) = color (faceOf r (cycle.dart j)) := by
  obtain ⟨color, boundary⟩ := (r.vertexEven_iff_exists_faceColors declared planar cycle.support).mp cycle.vertexEven
  cases outsideColor : color outside
  · exact ⟨color, outsideColor, boundary, cycle.forward_color_constant r color boundary⟩
  · let complement := fun f => !(color f)
    have applies : r.faceBoundary complement = cycle.support := by
      rw [← boundary]
      funext i
      simp only [RotationSystem.faceBoundary, complement]
      cases color (Quotient.mk _ (i, false)) <;> cases color (Quotient.mk _ (i, true)) <;> decide
    exact ⟨complement, by simp [complement, outsideColor], applies, cycle.forward_color_constant r complement applies⟩

end SimpleDartCycle
end MapFolding.PlanarOrientation
