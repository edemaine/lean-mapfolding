import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport
import CslibFrontier.Foundations.Data.List.Equiv
import Mathlib.Data.Fintype.EquivFin

/-! Restriction of a genus-zero rotation to a chosen set of indexed
edges. Face steps wholly on retained edges survive the restriction. -/

namespace MapFolding.PlanarOrientation

open Equiv Cslib.Complexity Graph RotationSystem

/-- A planar edge restriction, retaining the original indexed ends
and retaining every old face step between surviving darts. -/
structure RotationRestriction {G : Graph} (r : RotationSystem G) (keep : Fin G.edges.length → Prop) where
  graph : Graph
  rotation : RotationSystem graph
  lift : Dart graph ↪ Dart G
  incident_vertices : graph.vertices = graph.incidenceVertices
  planar : rotation.NumericalGenusZero
  vertex : ∀ d, (lift d).vertex = d.vertex
  reverse : ∀ d, lift d.reverse = (lift d).reverse
  range : ∀ d, d ∈ Set.range lift ↔ keep d.1
  face_step : ∀ a b, r.faceNext (lift a) = lift b → rotation.faceNext a = b

namespace RotationRestriction

variable {G : Graph} {r : RotationSystem G} {keep : Fin G.edges.length → Prop}

theorem declared (h : RotationRestriction r keep) : ∀ v ∈ h.graph.incidenceVertices, v ∈ h.graph.vertices := by
  rw [h.incident_vertices]
  exact fun _ => id

theorem kept (h : RotationRestriction r keep) (d : Dart h.graph) : keep (h.lift d).1 :=
  (h.range _).mp ⟨d, rfl⟩

theorem exists_of_kept (h : RotationRestriction r keep) {d : Dart G} (hd : keep d.1) :
    ∃ a : Dart h.graph, h.lift a = d := (h.range d).mpr hd

theorem dart_at (h : RotationRestriction r keep) {v : Nat} (member : v ∈ h.graph.vertices) :
    ∃ a : Dart h.graph, a.vertex = v := by
  rw [h.incident_vertices] at member
  obtain ⟨edge, mem, endpoint⟩ := List.mem_flatMap.mp member
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  let j : Fin h.graph.edges.length := ⟨i, hi⟩
  change v ∈ [h.graph.edges[j].1, h.graph.edges[j].2] at endpoint
  rw [Dart.edge_eq_vertices] at endpoint
  simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoint
  rcases endpoint with left | right
  · exact ⟨(j, false), left.symm⟩
  · exact ⟨(j, true), right.symm⟩

end RotationRestriction

set_option maxHeartbeats 900000 in
/-- Retain any specified edge occurrences and declare just their
endpoints. Equal endpoint pairs remain independent occurrences. -/
theorem exists_rotation_restriction {G : Graph} (r : RotationSystem G) (keep : Fin G.edges.length → Prop)
    (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (planar : r.NumericalGenusZero) : Nonempty (RotationRestriction r keep) := by
  classical
  let yes := {i : Fin G.edges.length // keep i}
  let no := {i : Fin G.edges.length // ¬ keep i}
  let retainedIndex := (Fintype.equivFin yes).symm
  let removedIndex := (Fintype.equivFin no).symm
  let retained := List.ofFn fun i => G.edges[(retainedIndex i).val]
  let removed := List.ofFn fun i => G.edges[(removedIndex i).val]
  let K : Graph := ⟨G.vertices, retained⟩
  let J : Graph := ⟨K.vertices, K.edges ++ removed⟩
  let e₁ : Fin K.edges.length ≃ yes := (finCongr List.length_ofFn).trans retainedIndex
  let e₂ : Fin removed.length ≃ no := (finCongr List.length_ofFn).trans removedIndex
  let join := List.appendIndexEquiv K.edges removed
  let order : Fin J.edges.length ≃ Fin G.edges.length :=
    join.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl keep))
  have orderLeft (i : Fin K.edges.length) : order (join (.inl i)) = (e₁ i).val := by simp [order]; rfl
  have orderRight (i : Fin removed.length) : order (join (.inr i)) = (e₂ i).val := by simp [order]; rfl
  have entry (i : Fin J.edges.length) : J.edges.get i = G.edges.get (order i) := by
    obtain ⟨i | i, rfl⟩ := join.surjective i
    · rw [orderLeft]
      change (K.edges ++ removed)[i.val] = _
      rw [List.getElem_append_left i.isLt]
      simp only [K, retained, List.getElem_ofFn, e₁]
      rfl
    · rw [orderRight]
      change (K.edges ++ removed)[K.edges.length + i.val] = _
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, removed, List.getElem_ofFn, e₂]
      rfl
  let reorder : Dart J ≃ Dart G := order.prodCongr (Equiv.refl Bool)
  have endpoint (d : Dart J) : (reorder d).vertex = d.vertex := by
    obtain ⟨i, tag⟩ := d
    have old : (order i).val < G.edges.length := (order i).isLt
    change G.edgeEndpoint (order i).val tag = J.edgeEndpoint i.val tag
    unfold Graph.edgeEndpoint
    rw [List.getD_eq_getElem _ _ old, List.getD_eq_getElem _ _ i.isLt]
    cases tag
    · exact congrArg Prod.fst (entry i).symm
    · exact congrArg Prod.snd (entry i).symm
  have vertexEquiv (a b : Dart G) : (reorder.symm a).vertex = (reorder.symm b).vertex ↔ a.vertex = b.vertex := by
    rw [← endpoint (reorder.symm a), ← endpoint (reorder.symm b), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have reverseEquiv (a : Dart G) : reorder.symm a.reverse = (reorder.symm a).reverse := rfl
  let ordered := r.transport reorder.symm vertexEquiv
  have declaredJ : ∀ v ∈ J.incidenceVertices, v ∈ J.vertices :=
    endpoints_declared_edge_reindex order.symm (fun i b => by
      have h := endpoint (order.symm i, b)
      change Dart.vertex (G := G) (order (order.symm i), b) = (Dart.vertex (G := J) (order.symm i, b)) at h
      simpa only [Equiv.apply_symm_apply] using h.symm)
      (fun _ => Iff.rfl) declared
  have planarJ := r.numericalGenusZero_transport reorder.symm vertexEquiv reverseEquiv declared declaredJ planar
  obtain ⟨s, hs, preserve⟩ := exists_deleteEdgeSuffix K removed ordered declaredJ planarJ
  have declaredK : ∀ v ∈ K.incidenceVertices, v ∈ K.vertices := by
    intro v mem
    exact declaredJ v ((List.mem_flatMap.mp mem).elim fun p ⟨hp, hv⟩ =>
      List.mem_flatMap.mpr ⟨p, List.mem_append_left removed hp, hv⟩)
  let H : Graph := ⟨K.incidenceVertices, K.edges⟩
  let toK : Dart H ≃ Dart K := Equiv.refl _
  have revK (d : Dart K) : toK.symm d.reverse = (toK.symm d).reverse := rfl
  let t := s.transport toK.symm (fun _ _ => Iff.rfl)
  let includePrefix := edgePrefixDart K removed
  let lift : Dart H ↪ Dart G := ⟨fun d => reorder (includePrefix (toK d)), by
    intro a b eq
    have same := reorder.injective eq
    have idx : (toK a).1.val = (toK b).1.val := congrArg (fun d : Dart J => d.1.val) same
    have tag : (toK a).2 = (toK b).2 := congrArg (fun d : Dart J => d.2) same
    exact toK.injective (Prod.ext (Fin.ext idx) tag)⟩
  have liftVertex (d : Dart H) : (lift d).vertex = d.vertex :=
    (endpoint _).trans (vertex_edgePrefixDart K removed (toK d))
  have prefixEq (i : Fin K.edges.length) (b : Bool) : includePrefix (i, b) = (join (.inl i), b) :=
    Prod.ext (Fin.ext (List.val_appendIndexEquiv_inl K.edges removed i).symm) rfl
  have coordinate (i : Fin K.edges.length) (b : Bool) : lift (i, b) = ((e₁ i).val, b) := by
    change reorder (includePrefix (i, b)) = _
    rw [prefixEq]
    exact Prod.ext (orderLeft i) rfl
  refine ⟨⟨H, t, lift, rfl, s.numericalGenusZero_transport toK.symm (fun _ _ => Iff.rfl) revK
    declaredK (fun _ => id) hs, liftVertex, fun _ => rfl, ?_, ?_⟩⟩
  · rintro ⟨i, b⟩
    constructor
    · rintro ⟨⟨j, u⟩, eq⟩
      rw [coordinate] at eq
      exact (congrArg Prod.fst eq) ▸ (e₁ j).property
    · intro hi
      refine ⟨(e₁.symm ⟨i, hi⟩, b), ?_⟩
      rw [coordinate, Equiv.apply_symm_apply]
  · intro a b step
    have original := step
    change r.faceNext (reorder (includePrefix (toK a))) = reorder (includePrefix (toK b)) at original
    have orderedStep := r.faceNext_transport reorder.symm vertexEquiv reverseEquiv (reorder (includePrefix (toK a)))
    rw [original, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at orderedStep
    have next := preserve (toK a) (toK b) orderedStep.symm
    have transported := s.faceNext_transport toK.symm (fun _ _ => Iff.rfl) revK (toK a)
    rw [next, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at transported
    exact transported.symm

end MapFolding.PlanarOrientation
