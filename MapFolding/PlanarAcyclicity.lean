import MapFolding.PlanarSide
import CslibFrontier.Foundations.Relation.Acyclic

/-! A planar orientation with mixed faces and all monochromatic
vertices incident to one face has no directed cycle. -/

namespace MapFolding.PlanarOrientation

open Equiv Cslib.Complexity Graph

variable {G : Graph} (r : RotationSystem G)

private theorem keep_cycle_edge (cycle : SimpleDartCycle G) {color : r.Face → Bool}
    (boundary : r.faceBoundary color = cycle.support) {d : Dart G} (onCycle : cycle.support d.1 = true) :
    sideEdge r color d.1 := by
  have different := (r.faceBoundary_dart color d).symm.trans ((congrFun boundary d.1).trans onCycle)
  apply (sideEdge_iff r color d).mpr
  change (color (faceOf r d) ^^ color (faceOf r d.reverse)) = true at different
  cases near : color (faceOf r d) <;> cases far : color (faceOf r d.reverse) <;>
    simp [near, far] at different ⊢

private theorem color_reverse_off_cycle (cycle : SimpleDartCycle G) {color : r.Face → Bool}
    (boundary : r.faceBoundary color = cycle.support) {d : Dart G} (offCycle : cycle.support d.1 = false) :
    color (faceOf r d.reverse) = color (faceOf r d) := by
  have equal := (r.faceBoundary_dart color d).symm.trans ((congrFun boundary d.1).trans offCycle)
  change (color (faceOf r d) ^^ color (faceOf r d.reverse)) = false at equal
  cases near : color (faceOf r d) <;> cases far : color (faceOf r d.reverse) <;>
    simp [near, far] at equal ⊢

/-- A directed cycle would enclose a restricted orientation with
mixed vertices and at most one coherently directed face. -/
theorem no_directed_simple_cycle (sign : Dart G → Bool)
    (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (planar : r.NumericalGenusZero) (opposite : ∀ d, sign d.reverse = !(sign d))
    (mixed_faces : ∀ f, ¬ CoherentFace r sign f) (outside : r.Face)
    (pure_vertices : ∀ v : Vertex G, Monochromatic (vertexOf declared) sign v →
      ∃ d, vertexOf declared d = v ∧ faceOf r d = outside)
    (cycle : SimpleDartCycle G) : ¬ ∀ i, sign (cycle.dart i) = true := by
  intro directed
  obtain ⟨color, outside_color, boundary, _⟩ := cycle.exists_side_coloring r declared planar outside
  obtain ⟨h⟩ := exists_rotation_restriction r (sideEdge r color) declared planar
  let innerSign : Dart h.graph → Bool := fun d => sign (h.lift d)
  have opp (d : Dart h.graph) : innerSign d.reverse = !(innerSign d) :=
    (congrArg sign (h.reverse d)).trans (opposite (h.lift d))
  have keeps (i : Fin cycle.length) : sideEdge r color (cycle.dart i).1 :=
    keep_cycle_edge r cycle boundary (cycle.support_iff.mpr ⟨i, rfl⟩ : cycle.support (cycle.dart i).1 = true)
  let first : Fin cycle.length := ⟨0, cycle.positive⟩
  obtain ⟨witness, _⟩ := h.exists_of_kept (keeps first)
  have mixed_vertices (v : Vertex h.graph) : ¬ Monochromatic (vertexOf h.declared) innerSign v := by
    rintro ⟨c, pure⟩
    have same_sign {d : Dart G} (kept : sideEdge r color d.1) (atV : d.vertex = v.val) : sign d = c := by
      obtain ⟨a, ea⟩ := h.exists_of_kept kept
      have value : a.vertex = v.val := (h.vertex a).symm.trans ((congrArg Dart.vertex ea).trans atV)
      exact (congrArg sign ea).symm.trans (pure a (Subtype.ext value))
    by_cases onCycle : ∃ i, (cycle.dart i).vertex = v.val
    · obtain ⟨i, atVertex⟩ := onCycle
      have outgoing := same_sign (keeps i) atVertex
      let j := (finRotate cycle.length).symm i
      have source : (cycle.dart j).reverse.vertex = v.val := by
        rw [cycle.next]
        simpa only [j, apply_symm_apply] using atVertex
      have incoming := same_sign (d := (cycle.dart j).reverse) (keeps j) source
      rw [opposite, directed j, Bool.not_true] at incoming
      rw [directed i, ← incoming] at outgoing
      contradiction
    · obtain ⟨a, ha⟩ := h.dart_at v.property
      let d := h.lift a
      have atV : d.vertex = v.val := (h.vertex a).trans ha
      have away (i) : d.vertex ≠ (cycle.dart i).vertex := fun eq => onCycle ⟨i, eq.symm.trans atV⟩
      have pair := color_reverse_off_cycle r cycle boundary (cycle.unsupported_at_vertex away)
      have side : color (faceOf r d) = true :=
        ((sideEdge_iff r color d).mp (h.kept a)).elim id (fun eq => pair.symm.trans eq)
      have all_inside (e : Dart G) (here : e.vertex = d.vertex) : color (faceOf r e) = true :=
        (cycle.color_constant_at_vertex r color boundary away here.symm).symm.trans side
      let original := vertexOf declared d
      have pure_original : Monochromatic (vertexOf declared) sign original := by
        refine ⟨c, fun e eq => ?_⟩
        have here : e.vertex = d.vertex := congrArg Subtype.val eq
        exact same_sign ((sideEdge_iff r color e).mpr (Or.inl (all_inside e here))) (here.trans atV)
      obtain ⟨e, here, face⟩ := pure_vertices original pure_original
      exact Bool.false_ne_true (outside_color.symm.trans ((congrArg color face).symm.trans
        (all_inside e (congrArg Subtype.val here))))
  obtain ⟨f, g, f_coherent, g_coherent, different⟩ :=
    exists_two_coherent_faces_of_mixed_vertices h.rotation innerSign h.declared h.planar witness opp mixed_vertices
  obtain ⟨a, rfl⟩ := Quotient.exists_rep f
  obtain ⟨b, rfl⟩ := Quotient.exists_rep g
  exact different (cycle.exterior_face_unique boundary h
    (h.coherent_face_outside sign mixed_faces f_coherent) (h.coherent_face_outside sign mixed_faces g_coherent))

/-- The direction on each indexed edge induces a relation on its
endpoint labels. -/
def DirectedStep (sign : Dart G → Bool) (u v : Nat) : Prop :=
  ∃ d, d.vertex = u ∧ d.reverse.vertex = v ∧ sign d = true

private theorem simple_dart_cycle_of_chain (sign : Dart G → Bool)
    (opposite : ∀ a, sign a.reverse = !(sign a))
    (l : List Nat) (nonempty : l ≠ []) (nodup : l.Nodup)
    (chain : (l : Cycle Nat).Chain (DirectedStep sign)) :
    ∃ cycle : SimpleDartCycle G, ∀ i, sign (cycle.dart i) = true := by
  classical
  have steps : (l ++ [l.head nonempty]).IsChain (DirectedStep sign) := by
    cases l with
    | nil => contradiction
    | cons a rest => exact (Cycle.chain_coe_cons _ _ _).mp chain
  have draw (i : Fin l.length) : DirectedStep sign (l.get i) (l.get (finRotate l.length i)) := by
    have index : i.val + 1 < (l ++ [l.head nonempty]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have step := (List.isChain_iff_getElem.mp steps) i.val index
    rw [List.getElem_append_left i.isLt] at step
    have next : (l ++ [l.head nonempty])[i.val + 1] = l.get (finRotate l.length i) := by
      by_cases wrap : i.val + 1 = l.length
      · rw [List.getElem_append_right (show l.length ≤ i.val + 1 by omega)]
        simp only [List.get_eq_getElem, val_finRotate, wrap, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
        exact List.head_eq_getElem_zero nonempty
      · have before : i.val + 1 < l.length := by omega
        rw [List.getElem_append_left before]
        simp only [List.get_eq_getElem, val_finRotate, wrap, ↓reduceIte]
    rw [next] at step
    exact step
  choose darts start finish directed using draw
  have vertexInjective : Function.Injective (fun i => (darts i).vertex) := by
    intro i j eq
    exact nodup.injective_get ((start i).symm.trans (eq.trans (start j)))
  have edgeInjective : Function.Injective (fun i => (darts i).1) := by
    intro i j eq
    rcases Dart.eq_or_eq_reverse_of_edge_eq eq with forward | backward
    · exact vertexInjective (congrArg Dart.vertex forward)
    · have wrong := directed i
      rw [backward, opposite, directed j, Bool.not_true] at wrong
      contradiction
  exact ⟨⟨l.length, List.length_pos_iff.mpr nonempty, darts, edgeInjective, vertexInjective,
    fun i => (finish i).trans (start (finRotate l.length i)).symm⟩, directed⟩

/-- In a genus-zero rotation, an orientation with both signs on every
face and all monochromatic vertices incident to one face is acyclic. -/
theorem acyclic_of_mixed_faces (sign : Dart G → Bool)
    (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (planar : r.NumericalGenusZero) (opposite : ∀ d, sign d.reverse = !(sign d))
    (mixed_faces : ∀ f, ¬ CoherentFace r sign f) (outside : r.Face)
    (pure_vertices : ∀ v : Vertex G, Monochromatic (vertexOf declared) sign v →
      ∃ d, vertexOf declared d = v ∧ faceOf r d = outside) :
    Relation.Acyclic (DirectedStep sign) := by
  apply Cslib.ForMathlib.Relation.acyclic_iff_forall_nodup_not_cycle_chain.mpr
  intro l nonempty nodup chain
  obtain ⟨cycle, directed⟩ := simple_dart_cycle_of_chain sign opposite l nonempty nodup chain
  exact no_directed_simple_cycle r sign declared planar opposite mixed_faces outside pure_vertices cycle directed

end MapFolding.PlanarOrientation
