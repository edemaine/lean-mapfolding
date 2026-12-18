import MapFolding.PlanarAcyclicity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport

/-! Contract equality edges while retaining strictly oriented darts.
Contracting a nonloop preserves the faces of retained darts. Deleting
a loop in a genus-zero rotation can merge faces of retained darts. -/

namespace MapFolding.PlanarOrientation

open Equiv Perm.CycleSurgery Cslib.Complexity Graph RotationSystem

private theorem sameCycle_of_outgoing_swap {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) {a b x y : α} (different : ¬ f.SameCycle a b) (same : f.SameCycle x y) :
    (f * swap a b).SameCycle x y := by
  let g := f * swap a b
  have ne : a ≠ b := fun eq => different (eq ▸ Perm.SameCycle.rfl)
  have back : g * swap a b = f := by simp [g, mul_assoc]
  have joined : g.SameCycle a b := by
    by_contra separate
    have c₁ := (card_orbits_mul_swap f a b ne).2 different
    have c₂ := (card_orbits_mul_swap g a b ne).2 separate
    rw [back] at c₂
    change Nat.card (Quotient (Perm.SameCycle.setoid g)) + 1 = _ at c₁
    omega
  have successor (z : α) : g.SameCycle z (f z) := by
    have skips (p q : α) (h : swap a b p = q) : g p = f q := by simp [g, Perm.mul_apply, h]
    by_cases za : z = a
    · subst z
      rw [← skips b a (swap_apply_right a b)]
      exact joined.apply_right
    by_cases zb : z = b
    · subst z
      rw [← skips a b (swap_apply_left a b)]
      exact joined.symm.apply_right
    · rw [← skips z z (swap_apply_of_ne_of_ne za zb)]
      exact Perm.SameCycle.rfl.apply_right
  obtain ⟨n, rfl⟩ := same.exists_nat_pow_eq
  have walk (n : Nat) : g.SameCycle x ((f ^ n) x) := by
    induction n with
    | zero => exact Perm.SameCycle.rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (successor _)
  exact walk n

private theorem single_loop_vertexEven (G : Graph) (i : Fin G.edges.length)
    (loop : Dart.vertex (G := G) (i, false) = Dart.vertex (i, true)) :
    G.VertexEven (fun j => decide (j = i)) := by
  classical
  intro v
  unfold Graph.vertexParity
  rw [Fintype.sum_prod_type]
  change (∑ j : Fin G.edges.length,
    ∑ b : Bool, if Dart.vertex (G := G) (j, b) = v then decide (j = i) else 0) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases eq : j = i
  · subst j
    rw [Fintype.sum_bool, loop]
    simp only [decide_true]
    split <;> rfl
  · rw [Fintype.sum_bool, decide_eq_false_iff_not.mpr eq]
    split <;> split <;> rfl

private theorem loop_faces_ne {G : Graph} (r : RotationSystem G) (i : Fin G.edges.length)
    (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (planar : r.NumericalGenusZero)
    (loop : Dart.vertex (G := G) (i, false) = Dart.vertex (i, true)) :
    ¬ r.faceNext.SameCycle (i, false) (i, true) := by
  classical
  obtain ⟨color, boundary⟩ := (r.vertexEven_iff_exists_faceColors declared planar _).mp
    (single_loop_vertexEven G i loop)
  have across := congrFun boundary i
  intro same
  have eq : faceOf r (i, false) = faceOf r (i, true) := Quotient.sound same
  change (color (faceOf r (i, false)) ^^ color (faceOf r (i, true))) = decide (i = i) at across
  simp [eq] at across

/-- Retained darts that shared a face before deletion of a planar loop
still share a face after deletion. -/
theorem sameFace_delete_last_loop {G : Graph} {u : Nat}
    (r : RotationSystem (lastEdgeGraph G u u))
    (declared : ∀ v ∈ (lastEdgeGraph G u u).incidenceVertices, v ∈ (lastEdgeGraph G u u).vertices)
    (planar : r.NumericalGenusZero) {a b : Dart G}
    (same : r.faceNext.SameCycle (retainedLastEdgeDart G u u a) (retainedLastEdgeDart G u u b)) :
    r.deleteLastEdge.faceNext.SameCycle a b := by
  classical
  let e := lastEdgeDartEquiv G u u
  let f := e.permCongr r.faceNext
  have transport (d d' : Dart (lastEdgeGraph G u u)) :
      f.SameCycle (e d) (e d') ↔ r.faceNext.SameCycle d d' :=
    Perm.sameCycle_equiv_iff e r.faceNext f (by intro d; simp [f]) d d'
  have eFalse : e (lastEdgeDart G u u false) = some none := e.apply_symm_apply _
  have eTrue : e (lastEdgeDart G u u true) = none := e.apply_symm_apply _
  have separated : ¬ f.SameCycle (some none) none := by
    rw [← eFalse, ← eTrue, transport]
    exact loop_faces_ne r (lastEdgeDart G u u false).1 declared planar (by
      change (lastEdgeDart G u u false).vertex = (lastEdgeDart G u u true).vertex
      simp only [vertex_lastEdgeDart, ite_self])
  have retained (d : Dart G) : e (retainedLastEdgeDart G u u d) = some (some d) :=
    e.apply_symm_apply _
  have lifted := (transport _ _).mpr same
  rw [retained, retained] at lifted
  rw [r.faceNext_deleteLastEdge, sameCycle_removeNone, sameCycle_removeNone]
  exact sameCycle_of_outgoing_swap f separated lifted

private def retainedContractDart (G : Graph) (u v : ℕ) (d : Dart (contractLastEdgeGraph G u v)) :
    Dart (lastEdgeGraph G u v) :=
  retainedLastEdgeDart G u v ((Dart.relabelEquiv G (Function.update id u v)).symm d)

/-- Contracting a nonloop retains the face equality relation on the
remaining darts. -/
theorem sameFace_contract_last {G : Graph} {u v : Nat}
    (r : RotationSystem (lastEdgeGraph G u v)) (distinct : u ≠ v)
    (a b : Dart (contractLastEdgeGraph G u v)) :
    (r.contractLastEdge distinct).faceNext.SameCycle a b ↔
      r.faceNext.SameCycle (retainedContractDart G u v a) (retainedContractDart G u v b) := by
  classical
  let K := contractLastEdgeGraph G u v
  let e := (contractLastEdgeDartEquiv G u v).trans (lastEdgeDartEquiv K v v)
  let swapEnds : Perm (Option (Option (Dart K))) := swap (some none) none
  let f := e.permCongr r.faceNext
  let g := swapEnds * f * swapEnds
  have swapFix (d : Dart K) : swapEnds (some (some d)) = some (some d) :=
    swap_apply_of_ne_of_ne (by simp) (by simp)
  let coordinates := e.trans swapEnds
  have conjugates (d : Dart (lastEdgeGraph G u v)) : coordinates (r.faceNext d) = g (coordinates d) := by
    change swapEnds (e (r.faceNext d)) = swapEnds (f (swapEnds (swapEnds (e d))))
    have cancel (x) : swapEnds (swapEnds x) = x := swap_apply_self _ _ _
    rw [cancel]
    simp [f]
  have keep (d : Dart K) : coordinates (retainedContractDart G u v d) = some (some d) := by
    have retained : e (retainedContractDart G u v d) = some (some d) := by
      dsimp only [e, K]
      rw [contractLastEdge_coordinates]
      change (Dart.relabelEquiv G (Function.update id u v)).optionCongr.optionCongr
        ((lastEdgeDartEquiv G u v) ((lastEdgeDartEquiv G u v).symm
          (some (some ((Dart.relabelEquiv G (Function.update id u v)).symm d))))) = _
      rw [Equiv.apply_symm_apply]
      change some (some ((Dart.relabelEquiv G (Function.update id u v))
        ((Dart.relabelEquiv G (Function.update id u v)).symm d))) = _
      exact congrArg (fun a : Dart (G.relabel (Function.update id u v)) => some (some a))
        ((Dart.relabelEquiv G (Function.update id u v)).apply_symm_apply d)
    change swapEnds (e (retainedContractDart G u v d)) = _
    rw [retained, swapFix]
  change (r.contractLastEdge distinct).faceNext.SameCycle a b ↔ _
  rw [r.faceNext_contractLastEdge distinct, sameCycle_removeNone, sameCycle_removeNone]
  change g.SameCycle (some (some a)) (some (some b)) ↔ _
  rw [← keep, ← keep]
  exact Perm.sameCycle_equiv_iff coordinates r.faceNext g conjugates _ _

/-- Remove one indexed edge, identifying its endpoints. A loop is
deleted, and a nonloop edge is contracted. -/
structure EdgeContraction {G : Graph} (r : RotationSystem G) (edge : Fin G.edges.length) where
  graph : Graph
  rotation : RotationSystem graph
  lift : Dart graph ↪ Dart G
  declared : ∀ w ∈ graph.incidenceVertices, w ∈ graph.vertices
  planar : rotation.NumericalGenusZero
  length_lt : graph.edges.length < G.edges.length
  range : ∀ d, d ∈ Set.range lift ↔ d.1 ≠ edge
  reverse : ∀ d, lift d.reverse = (lift d).reverse
  vertex : ∀ d, d.vertex = Function.update id (Dart.vertex (G := G) (edge, false))
    (Dart.vertex (G := G) (edge, true)) (lift d).vertex
  face : ∀ a b, r.faceNext.SameCycle (lift a) (lift b) → rotation.faceNext.SameCycle a b

private theorem retainedLastEdgeDart_index (G : Graph) (u v : Nat) (d : Dart G) :
    (retainedLastEdgeDart G u v d).1.val = d.1.val := by
  obtain ⟨i, b⟩ := d
  rfl

private theorem lastEdgeDart_index (G : Graph) (u v : Nat) (b : Bool) :
    (lastEdgeDart G u v b).1.val = G.edges.length := by cases b <;> rfl

private theorem retainedLastEdgeDart_reverse (G : Graph) (u v : Nat) (d : Dart G) :
    retainedLastEdgeDart G u v d.reverse = (retainedLastEdgeDart G u v d).reverse := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

private theorem retainedLastEdgeDart_range (G : Graph) (u v : Nat) (d : Dart (lastEdgeGraph G u v)) :
    d ∈ Set.range (retainedLastEdgeDart G u v) ↔ d.1 ≠ (lastEdgeDart G u v false).1 := by
  constructor
  · rintro ⟨a, rfl⟩ eq
    have same := congrArg Fin.val eq
    rw [retainedLastEdgeDart_index, lastEdgeDart_index] at same
    exact a.1.isLt.ne same
  · intro ne
    let e := lastEdgeDartEquiv G u v
    obtain ⟨point, rfl⟩ := e.symm.surjective d
    rcases point with (_ | (_ | a))
    · exact (ne (Fin.ext (lastEdgeDart_index G u v true |>.trans (lastEdgeDart_index G u v false).symm))).elim
    · exact (ne rfl).elim
    · exact ⟨a, rfl⟩

private theorem exists_contract_last {G : Graph} {u v : Nat} (r : RotationSystem (lastEdgeGraph G u v))
    (declared : ∀ w ∈ (lastEdgeGraph G u v).incidenceVertices, w ∈ (lastEdgeGraph G u v).vertices)
    (planar : r.NumericalGenusZero) : Nonempty (EdgeContraction r (lastEdgeDart G u v false).1) := by
  have length_lt : G.edges.length < (lastEdgeGraph G u v).edges.length := by simp [lastEdgeGraph]
  have start : (Dart.vertex (G := lastEdgeGraph G u v) ((lastEdgeDart G u v false).1, false)) = u :=
    vertex_lastEdgeDart G u v false
  have finish : (Dart.vertex (G := lastEdgeGraph G u v) ((lastEdgeDart G u v false).1, true)) = v :=
    vertex_lastEdgeDart G u v true
  by_cases eq : u = v
  · subst v
    let lift : Dart G ↪ Dart (lastEdgeGraph G u u) :=
      ⟨retainedLastEdgeDart G u u, fun _ _ same =>
        Option.some.inj (Option.some.inj ((lastEdgeDartEquiv G u u).symm.injective same))⟩
    refine ⟨⟨G, r.deleteLastEdge, lift, endpoints_declared_deleteLastEdge declared,
      r.numericalGenusZero_deleteLastEdge declared planar, length_lt, retainedLastEdgeDart_range G u u,
      retainedLastEdgeDart_reverse G u u, ?_, fun _ _ => sameFace_delete_last_loop r declared planar⟩⟩
    intro d
    rw [start, finish]
    change d.vertex = Function.update id u u (retainedLastEdgeDart G u u d).vertex
    rw [vertex_retainedLastEdgeDart]
    by_cases hit : d.vertex = u
    · rw [hit, Function.update_self]
    · rw [Function.update_of_ne hit]
      rfl
  · let K := contractLastEdgeGraph G u v
    let relabel : Dart G ≃ Dart K := Dart.relabelEquiv G (Function.update id u v)
    let lift : Dart K ↪ Dart (lastEdgeGraph G u v) :=
      ⟨retainedContractDart G u v, fun _ _ same =>
        relabel.symm.injective
          (Option.some.inj (Option.some.inj ((lastEdgeDartEquiv G u v).symm.injective same)))⟩
    refine ⟨⟨K, r.contractLastEdge eq, lift, endpoints_declared_contractLastEdge declared,
      r.numericalGenusZero_contractLastEdge eq declared planar, ?_, ?_, ?_, ?_,
      fun a b => (sameFace_contract_last r eq a b).mpr⟩⟩
    · simpa only [K, contractLastEdgeGraph, Graph.relabel, List.length_map] using length_lt
    · intro d
      rw [← retainedLastEdgeDart_range]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨relabel.symm a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨relabel a, congrArg (retainedLastEdgeDart G u v) (relabel.symm_apply_apply a)⟩
    · intro d
      obtain ⟨a, rfl⟩ := relabel.surjective d
      have rev := Dart.reverse_relabelEquiv G (Function.update id u v) a
      change relabel a.reverse = (relabel a).reverse at rev
      change retainedLastEdgeDart G u v (relabel.symm (relabel a).reverse) =
        (retainedLastEdgeDart G u v (relabel.symm (relabel a))).reverse
      rw [← rev]
      simpa only [relabel.symm_apply_apply] using retainedLastEdgeDart_reverse G u v a
    · intro d
      rw [start, finish]
      change d.vertex = Function.update id u v (retainedLastEdgeDart G u v (relabel.symm d)).vertex
      rw [vertex_retainedLastEdgeDart]
      have vertex := Dart.vertex_relabelEquiv G (Function.update id u v) (relabel.symm d)
      change (relabel (relabel.symm d)).vertex = _ at vertex
      simpa only [relabel.apply_symm_apply] using vertex

/-- Contract an arbitrary indexed edge of a genus-zero rotation, with
endpoint and face correspondence for the retained darts. -/
theorem exists_edge_contraction {G : Graph} (r : RotationSystem G) (edge : Fin G.edges.length)
    (declared : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (planar : r.NumericalGenusZero) :
    Nonempty (EdgeContraction r edge) := by
  obtain ⟨H, u, v, p, vertices, _, _, point, _, last, hu, hv⟩ := G.exists_lastEdge_reindex edge
  let K := lastEdgeGraph H u v
  let e : Dart G ≃ Dart K := p.prodCongr (Equiv.refl Bool)
  have endpoint (d : Dart G) : (e d).vertex = d.vertex := point d.1 d.2
  have fiber (a b : Dart G) : (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
    rw [endpoint, endpoint]
  let s := r.transport e fiber
  have declaredK : ∀ w ∈ K.incidenceVertices, w ∈ K.vertices :=
    endpoints_declared_edge_reindex p point (fun w => by
      change w ∈ G.vertices ↔ w ∈ H.vertices
      rw [vertices]) declared
  have planarK := r.numericalGenusZero_transport e fiber (fun _ => rfl) declared declaredK planar
  obtain ⟨contracted⟩ := exists_contract_last s declaredK planarK
  let lift := contracted.lift.trans e.symm.toEmbedding
  have len : K.edges.length = G.edges.length := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr p).symm
  refine ⟨⟨contracted.graph, contracted.rotation, lift, contracted.declared, contracted.planar,
    contracted.length_lt.trans_le len.le, ?_, ?_, ?_, ?_⟩⟩
  · intro d
    have range : d ∈ Set.range lift ↔ e d ∈ Set.range contracted.lift := by
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, (e.apply_symm_apply _).symm⟩
      · rintro ⟨a, eq⟩
        exact ⟨a, (congrArg e.symm eq).trans (e.symm_apply_apply d)⟩
    rw [range, contracted.range, ← last]
    exact ⟨fun ne eq => ne (congrArg p eq), fun ne eq => ne (p.injective eq)⟩
  · intro d
    change e.symm (contracted.lift d.reverse) = (e.symm (contracted.lift d)).reverse
    rw [contracted.reverse]
    rfl
  · intro d
    have old : (lift d).vertex = (contracted.lift d).vertex := by
      change (e.symm (contracted.lift d)).vertex = _
      rw [← endpoint, e.apply_symm_apply]
    have atU : Dart.vertex (G := K) ((lastEdgeDart H u v false).1, false) = u :=
      vertex_lastEdgeDart H u v false
    have atV : Dart.vertex (G := K) ((lastEdgeDart H u v false).1, true) = v :=
      vertex_lastEdgeDart H u v true
    rw [contracted.vertex, atU, atV, old, ← hu, ← hv]
  · intro a b same
    apply contracted.face
    have related := (Perm.sameCycle_equiv_iff e r.faceNext s.faceNext (r.faceNext_transport e fiber (fun _ => rfl))
      (lift a) (lift b)).mpr same
    change s.faceNext.SameCycle (e (e.symm (contracted.lift a))) (e (e.symm (contracted.lift b))) at related
    simpa only [e.apply_symm_apply] using related

/-- The equivalence on vertex labels generated by the selected edges. -/
def NeutralIdentified (G : Graph) (neutral : Fin G.edges.length → Prop) : Nat → Nat → Prop :=
  Relation.EqvGen fun x y =>
    ∃ d : Dart G, neutral d.1 ∧ d.vertex = x ∧ d.reverse.vertex = y

/-- A genus-zero rotation on the retained edges, with vertex labels for
the neutral classes and a lift to the original darts. -/
structure NeutralContraction {G : Graph} (r : RotationSystem G) (neutral : Fin G.edges.length → Prop) where
  graph : Graph
  rotation : RotationSystem graph
  lift : Dart graph ↪ Dart G
  vertexMap : Nat → Nat
  incident : graph.vertices = graph.incidenceVertices
  planar : rotation.NumericalGenusZero
  range : ∀ d, d ∈ Set.range lift ↔ ¬ neutral d.1
  reverse : ∀ d, lift d.reverse = (lift d).reverse
  vertex : ∀ d, d.vertex = vertexMap (lift d).vertex
  vertex_eq : ∀ x y, vertexMap x = vertexMap y ↔ NeutralIdentified G neutral x y
  face : ∀ a b, r.faceNext.SameCycle (lift a) (lift b) → rotation.faceNext.SameCycle a b

private def EdgeContraction.retainedNeutral {G : Graph} {r : RotationSystem G} {edge : Fin G.edges.length}
    (c : EdgeContraction r edge) (neutral : Fin G.edges.length → Prop) (i : Fin c.graph.edges.length) : Prop :=
  neutral (c.lift (i, false)).1

private theorem EdgeContraction.retainedNeutral_iff {G : Graph} {r : RotationSystem G}
    {edge : Fin G.edges.length} (c : EdgeContraction r edge) (neutral : Fin G.edges.length → Prop)
    (d : Dart c.graph) : c.retainedNeutral neutral d.1 ↔ neutral (c.lift d).1 := by
  obtain ⟨i, b⟩ := d
  cases b
  · rfl
  · have eq := congrArg Prod.fst (c.reverse (i, false))
    change (c.lift (i, true)).1 = (c.lift (i, false)).1 at eq
    change neutral (c.lift (i, false)).1 ↔ neutral (c.lift (i, true)).1
    rw [eq]

private theorem EdgeContraction.neutralIdentified_iff {G : Graph} {r : RotationSystem G}
    {edge : Fin G.edges.length} (c : EdgeContraction r edge) {neutral : Fin G.edges.length → Prop}
    (removed : neutral edge) (x y : Nat) :
    let f := Function.update id (Dart.vertex (G := G) (edge, false)) (Dart.vertex (G := G) (edge, true))
    NeutralIdentified c.graph (c.retainedNeutral neutral) (f x) (f y) ↔ NeutralIdentified G neutral x y := by
  intro f
  have vertex (d : Dart c.graph) : d.vertex = f (c.lift d).vertex := c.vertex d
  let u := Dart.vertex (G := G) (edge, false)
  let v := Dart.vertex (G := G) (edge, true)
  have atU : f u = v := Function.update_self ..
  have atV : f v = v := by
    by_cases eq : v = u
    · rw [eq, atU, ← eq]
    · exact Function.update_of_ne eq _ _
  have identified (a : Nat) : NeutralIdentified G neutral a (f a) := by
    by_cases same : a = u
    · rw [same, atU]
      exact .rel _ _ ⟨(edge, false), removed, rfl, rfl⟩
    · have fixed : f a = a := Function.update_of_ne same _ _
      rw [fixed]
      exact .refl _
  have liftPath {a b : Nat} (path : NeutralIdentified c.graph (c.retainedNeutral neutral) a b) :
      NeutralIdentified G neutral a b := by
    induction path with
    | rel a b step =>
        obtain ⟨d, selected, rfl, rfl⟩ := step
        have step : NeutralIdentified G neutral (c.lift d).vertex (c.lift d).reverse.vertex :=
          .rel _ _ ⟨c.lift d, (c.retainedNeutral_iff neutral d).mp selected, rfl, rfl⟩
        rw [vertex d, vertex d.reverse, c.reverse]
        exact .trans _ _ _ (.symm _ _ (identified _)) (.trans _ _ _ step (identified _))
    | refl a => exact .refl a
    | symm a b _ ih => exact .symm a b ih
    | trans a b k _ _ ih₁ ih₂ => exact .trans a b k ih₁ ih₂
  constructor
  · intro path
    exact .trans _ _ _ (identified x) (.trans _ _ _ (liftPath path) (.symm _ _ (identified y)))
  · intro path
    induction path with
    | rel a b step =>
        obtain ⟨d, selected, rfl, rfl⟩ := step
        by_cases last : d.1 = edge
        · obtain ⟨i, direction⟩ := d
          change i = edge at last
          subst i
          have same : f u = f v := atU.trans atV.symm
          cases direction
          · change NeutralIdentified _ _ (f u) (f v)
            exact same ▸ .refl _
          · change NeutralIdentified _ _ (f v) (f u)
            exact same ▸ .refl _
        · obtain ⟨a, rfl⟩ := (c.range d).mpr last
          rw [← vertex, ← c.reverse, ← vertex]
          exact .rel _ _ ⟨a, (c.retainedNeutral_iff neutral a).mpr selected, rfl, rfl⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b k _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Contract all selected edges, dropping vertices without any retained
darts. The vertex map still records their neutral equivalence classes. -/
theorem exists_neutral_contraction {G : Graph} (r : RotationSystem G) (neutral : Fin G.edges.length → Prop)
    (declared : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (planar : r.NumericalGenusZero) :
    Nonempty (NeutralContraction r neutral) := by
  classical
  induction G using (measure fun g : Graph => g.edges.length).wf.induction with
  | h G ih =>
    by_cases selected : ∃ edge, neutral edge
    · obtain ⟨edge, removed⟩ := selected
      obtain ⟨first⟩ := exists_edge_contraction r edge declared planar
      obtain ⟨rest⟩ := ih first.graph first.length_lt first.rotation (first.retainedNeutral neutral)
        first.declared first.planar
      let f := Function.update id (Dart.vertex (G := G) (edge, false)) (Dart.vertex (G := G) (edge, true))
      refine ⟨⟨rest.graph, rest.rotation, rest.lift.trans first.lift, rest.vertexMap ∘ f,
        rest.incident, rest.planar, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro d
        constructor
        · rintro ⟨a, rfl⟩
          exact fun bad => (rest.range (rest.lift a)).mp ⟨a, rfl⟩
            ((first.retainedNeutral_iff neutral _).mpr bad)
        · intro keep
          have different : d.1 ≠ edge := fun eq => keep (eq ▸ removed)
          obtain ⟨a, rfl⟩ := (first.range d).mpr different
          obtain ⟨b, rfl⟩ := (rest.range a).mpr fun bad =>
            keep ((first.retainedNeutral_iff neutral a).mp bad)
          exact ⟨b, rfl⟩
      · intro d
        change first.lift (rest.lift d.reverse) = (first.lift (rest.lift d)).reverse
        rw [rest.reverse, first.reverse]
      · intro d
        change d.vertex = rest.vertexMap (f (first.lift (rest.lift d)).vertex)
        rw [rest.vertex, first.vertex]
      · intro x y
        exact (rest.vertex_eq (f x) (f y)).trans (first.neutralIdentified_iff removed x y)
      · intro a b same
        exact rest.face a b (first.face _ _ same)
    · let H : Graph := ⟨G.incidenceVertices, G.edges⟩
      let e : Dart G ≃ Dart H := Equiv.refl _
      let s := r.transport e (fun _ _ => Iff.rfl)
      have noNeutral (d : Dart G) : ¬ neutral d.1 := fun bad => selected ⟨d.1, bad⟩
      refine ⟨⟨H, s, e.symm.toEmbedding, id, rfl, r.numericalGenusZero_transport e (fun _ _ => Iff.rfl)
        (fun _ => rfl) declared (fun _ => id) planar, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_⟩⟩
      · intro d
        exact ⟨fun _ => noNeutral d, fun _ => ⟨e d, e.symm_apply_apply d⟩⟩
      · intro x y
        constructor
        · rintro rfl
          exact .refl _
        · intro path
          induction path with
          | rel a b step =>
              obtain ⟨d, bad, _, _⟩ := step
              exact (noNeutral d bad).elim
          | refl a => rfl
          | symm a b _ ih => exact ih.symm
          | trans a b k _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      · intro a b same
        exact (Perm.sameCycle_equiv_iff e r.faceNext s.faceNext (r.faceNext_transport e _ (fun _ => rfl))
          (e.symm a) (e.symm b)).mpr same

end MapFolding.PlanarOrientation
