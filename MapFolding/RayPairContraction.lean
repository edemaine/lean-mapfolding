import MapFolding.RayPairAugmentation
import MapFolding.NeutralContraction

/-! Contract the two edges internal to three consecutive turn stations
in the planar graph carrying the ray pairings. The retained darts keep
their pairings and face incidences. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayParity Cslib.Complexity Graph PlanarOrientation

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {pairs : GapRayPairs word}

private theorem paired_path_at {i : Nat} (hi : i < word.length + 1) :
    ∃ e : Fin (pairedGraph x height pairs).edges.length, e.val = i ∧
      (pairedGraph x height pairs).edges[e.val] = (i, i + 1) := by
  obtain ⟨e, read, weight⟩ := path_at (x := x) (height := height) hi
  let f : Fin (pairedGraph x height pairs).edges.length :=
    ⟨e.val, e.isLt.trans_le (by simp [pairedGraph])⟩
  exact ⟨f, congrArg Prod.fst ((path_endpoints weight).symm.trans read),
    (List.getElem_append_left e.isLt).trans read⟩

/-- The two centerline edges joining the three successive turn stations.
The first junction of the triple has index `start` in the word. -/
def tripleInteriorEdge (start : Nat) (i : Fin (pairedGraph x height pairs).edges.length) : Prop :=
  i.val = start + 1 ∨ i.val = start + 2

/-- Collapse the three station labels to the first label and shift the
labels of later word points by two. -/
def collapseTripleLabel (start v : Nat) : Nat := min v (max (start + 1) (v - 2))

private theorem paired_path_read {e : Fin (pairedGraph x height pairs).edges.length}
    (h : e.val < word.length + 1) : (pairedGraph x height pairs).edges[e.val] = (e.val, e.val + 1) := by
  obtain ⟨f, hf, read⟩ := paired_path_at (x := x) (height := height) (pairs := pairs) h
  exact Fin.ext hf ▸ read

private theorem identified_collapseTriple {start : Nat} (bound : start + 2 < word.length)
    (u v : Nat) :
    NeutralIdentified (pairedGraph x height pairs) (tripleInteriorEdge start) u v ↔
      collapseTripleLabel start u = collapseTripleLabel start v := by
  constructor
  · intro identified
    induction identified with
    | rel a b step =>
      obtain ⟨⟨e, side⟩, selected, rfl, rfl⟩ := step
      have chosen : e.val = start + 1 ∨ e.val = start + 2 := selected
      have read := paired_path_read (x := x) (height := height) (pairs := pairs) (e := e) (by omega)
      cases side <;>
        simp [Dart.vertex, Dart.reverse, Graph.edgeEndpoint, read, collapseTripleLabel] <;> omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · intro same
    by_cases equal : u = v
    · exact equal ▸ .refl _
    have inClass : start + 1 ≤ u ∧ u ≤ start + 3 ∧ start + 1 ≤ v ∧ v ≤ start + 3 := by
      unfold collapseTripleLabel at same
      omega
    have first : NeutralIdentified (pairedGraph x height pairs) (tripleInteriorEdge start) (start + 1) (start + 2) := by
      obtain ⟨e, index, read⟩ :=
        paired_path_at (x := x) (height := height) (pairs := pairs) (i := start + 1) (by omega)
      exact .rel _ _ ⟨(e, false), Or.inl index, by simp [Dart.vertex, Graph.edgeEndpoint, read],
        by simp [Dart.vertex, Dart.reverse, Graph.edgeEndpoint, read]⟩
    have second : NeutralIdentified (pairedGraph x height pairs) (tripleInteriorEdge start) (start + 2) (start + 3) := by
      obtain ⟨e, index, read⟩ :=
        paired_path_at (x := x) (height := height) (pairs := pairs) (i := start + 2) (by omega)
      exact .rel _ _ ⟨(e, false), Or.inr index, by simp [Dart.vertex, Graph.edgeEndpoint, read],
        by simp [Dart.vertex, Dart.reverse, Graph.edgeEndpoint, read]⟩
    have atStart (a : Nat) (lo : start + 1 ≤ a) (hi : a ≤ start + 3) :
        NeutralIdentified (pairedGraph x height pairs) (tripleInteriorEdge start) (start + 1) a := by
      have cases : a = start + 1 ∨ a = start + 2 ∨ a = start + 3 := by omega
      rcases cases with rfl | rfl | rfl
      · exact .refl _
      · exact first
      · exact .trans _ _ _ first second
    exact .trans _ _ _ (.symm _ _ (atStart u inClass.1 inClass.2.1))
      (atStart v inClass.2.2.1 inClass.2.2.2)

/-- The planar rotation with pairing edges survives contracting the
two internal edges of the triple. Its vertex map identifies exactly
the three turn stations, and the index map retains every chord. -/
theorem exists_planar_turn_contraction {scale : Nat} {start : Nat} (bound : start + 2 < word.length)
    (planar : IsPlanarOrthogonalDrawing (pairedGraph x height pairs) (pairedDrawing x height scale pairs)) :
    let r := planar.isEmbedding_polygonalDrawing.rotation
    ∃ c : NeutralContraction r (tripleInteriorEdge start),
      (∀ u v, c.vertexMap u = c.vertexMap v ↔ collapseTripleLabel start u = collapseTripleLabel start v) ∧
      (∀ d : Dart (pairedGraph x height pairs), word.length + 1 ≤ d.1.val → d ∈ Set.range c.lift) := by
  let embedding := planar.isEmbedding_polygonalDrawing
  let r := embedding.rotation
  have declared : ∀ v ∈ (pairedGraph x height pairs).incidenceVertices, v ∈ (pairedGraph x height pairs).vertices := by
    intro v hv
    obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.elim (fun eq => eq ▸ (planar.endpointsDeclared e he).1)
      (fun eq => eq ▸ (planar.endpointsDeclared e he).2)
  obtain ⟨c⟩ := exists_neutral_contraction r (tripleInteriorEdge start) declared
    (embedding.numericalGenusZero declared embedding.realizes_rotation)
  refine ⟨c, fun u v => (c.vertex_eq u v).trans (identified_collapseTriple bound u v), ?_⟩
  intro d h
  apply (c.range d).mpr
  simp only [tripleInteriorEdge]
  omega

/-- A chord endpoint stays outside the three collapsed labels if those
junctions are turns and the added edges join ray markers. -/
theorem paired_chord_avoids_turn_triple {start : Nat}
    (turns : ∀ j : Fin word.length, start ≤ j.val → j.val ≤ start + 2 → (word.get j).switchWalls = false)
    (rayEnds : ∀ g p, p ∈ pairs g →
      (word.get p.1).switchWalls = true ∧ (word.get p.2).switchWalls = true)
    {d : Dart (pairedGraph x height pairs)} (chord : word.length + 1 ≤ d.1.val) :
    d.vertex < start + 1 ∨ start + 3 < d.vertex := by
  obtain ⟨a, b, ar, br, read⟩ := paired_chord_endpoints rayEnds chord
  have outside {j : Fin word.length} (ray : (word.get j).switchWalls = true) :
      (markerPoint j).val < start + 1 ∨ start + 3 < (markerPoint j).val := by
    by_contra! inside
    change start + 1 ≤ j.val + 1 ∧ j.val + 1 ≤ start + 3 at inside
    have h := turns j (by omega) (by omega)
    rw [ray] at h
    cases h
  obtain ⟨e, side⟩ := d
  cases side
  · simpa [Dart.vertex, Graph.edgeEndpoint, read] using outside ar
  · simpa [Dart.vertex, Graph.edgeEndpoint, read] using outside br

/-- Contracted chord endpoints are identified exactly when the original
chords shared that endpoint. -/
theorem paired_chord_vertices_after_contraction {start : Nat} (bound : start + 2 < word.length)
    (turns : ∀ j : Fin word.length, start ≤ j.val → j.val ≤ start + 2 → (word.get j).switchWalls = false)
    (rayEnds : ∀ g p, p ∈ pairs g →
      (word.get p.1).switchWalls = true ∧ (word.get p.2).switchWalls = true)
    {r : RotationSystem (pairedGraph x height pairs)}
    (contraction : NeutralContraction r (tripleInteriorEdge start))
    {d e : Dart (pairedGraph x height pairs)} (hd : word.length + 1 ≤ d.1.val)
    (he : word.length + 1 ≤ e.1.val) :
    contraction.vertexMap d.vertex = contraction.vertexMap e.vertex ↔ d.vertex = e.vertex := by
  rw [contraction.vertex_eq, identified_collapseTriple bound]
  have dOutside := paired_chord_avoids_turn_triple turns rayEnds hd
  have eOutside := paired_chord_avoids_turn_triple turns rayEnds he
  unfold collapseTripleLabel
  omega

end MapFolding.RayFaceAccounting
