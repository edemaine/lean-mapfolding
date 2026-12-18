import MapFolding.BoundaryClosing
import MapFolding.BoundaryPagePairs
import MapFolding.BoundaryWallDirections
import MapFolding.NeutralContraction

/-! The strict order on perimeter classes as an orientation of the
genus-zero graph obtained by contracting the neutral edges. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open Cslib.Complexity Graph HiddenTree AcceptedBoundary PlanarOrientation

noncomputable section

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable (valid : ValidTree (searchOracles word exterior caps) (.node root child))
variable (opened : stationOnBoundary word exterior = some origin)

/-- An edge is neutral if neither of its darts travels east. -/
def perimeterNeutralEdge (i : Fin (perimeterGraph (trace := trace) valid opened).edges.length) : Prop :=
  PerimeterNeutralDart valid opened (i, false)

theorem perimeterNeutralEdge_iff (d : Dart (perimeterGraph (trace := trace) valid opened)) :
    perimeterNeutralEdge valid opened d.1 ↔ PerimeterNeutralDart valid opened d := by
  obtain ⟨i, b⟩ := d
  cases b
  · rfl
  · exact and_comm

abbrev PerimeterContraction :=
  NeutralContraction (perimeterRotation (trace := trace) valid opened) (perimeterNeutralEdge valid opened)

theorem exists_perimeter_contraction : Nonempty (PerimeterContraction (trace := trace) valid opened) := by
  apply exists_neutral_contraction _ _ _ (perimeterRotation_planar valid opened)
  apply (compressedBoundaryArrangement (trace := trace) valid opened).graph_endpoints_declared
  unfold Trace.boundarySize Trace.refineCode endCoordinate
  have pos := trace.refinementScale_pos
  exact (by omega : 2 ≤ 4 * (word.length + 1) + 2 * (word.length + 2) + 1).trans
    (Nat.le_mul_of_pos_left _ pos)

namespace PerimeterContraction

variable {valid opened}
variable (c : PerimeterContraction (trace := trace) valid opened)

theorem declared : ∀ w ∈ c.graph.incidenceVertices, w ∈ c.graph.vertices := by rw [c.incident]; exact fun _ => id

/-- The numeric vertex labels induce a map from the solver's perimeter
quotient into the contracted graph's endpoint labels. -/
def label : PerimeterVertex (trace := trace) valid opened → Nat :=
  Quotient.lift (fun a => c.vertexMap a.val) (fun a b same => by
    apply (c.vertex_eq a.val b.val).mpr
    have path := (perimeter_identified_iff_neutralDarts valid opened).mp same
    clear same
    induction path with
    | rel a b step =>
        obtain ⟨d, neutral, rfl, rfl⟩ := step
        exact .rel _ _ ⟨d, (perimeterNeutralEdge_iff valid opened d).mpr neutral, rfl, rfl⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b k _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂)

@[simp]
theorem label_perimeterVertexOf (a : Fin trace.boundarySize) :
    c.label (perimeterVertexOf valid opened a) = c.vertexMap a.val := rfl

theorem label_injective : Function.Injective c.label := by
  intro x y eq
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  change c.vertexMap a.val = c.vertexMap b.val at eq
  let index (n : Nat) : Fin trace.boundarySize := if h : n < trace.boundarySize then ⟨n, h⟩ else a
  have index_fin (i : Fin trace.boundarySize) : index i.val = i := dite_eq_left i.isLt
  have reflect {u v : Nat} (path : NeutralIdentified (perimeterGraph (trace := trace) valid opened)
      (perimeterNeutralEdge valid opened) u v) :
      Relation.EqvGen (PerimeterGlue (trace := trace) valid opened) (index u) (index v) := by
    induction path with
    | rel u v step =>
        obtain ⟨d, keep, rfl, rfl⟩ := step
        have start := index_fin (perimeterDartIndex valid opened d)
        have finish := index_fin (perimeterDartIndex valid opened d.reverse)
        change index d.vertex = _ at start
        change index d.reverse.vertex = _ at finish
        rw [start, finish]
        exact (perimeter_identified_iff_neutralDarts valid opened).mpr
          (.rel _ _ ⟨d, (perimeterNeutralEdge_iff valid opened d).mp keep, rfl, rfl⟩)
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  apply Quotient.sound
  change Relation.EqvGen (PerimeterGlue (trace := trace) valid opened) a b
  simpa only [index_fin] using reflect ((c.vertex_eq a.val b.val).mp eq)

theorem vertex_label (d : Dart c.graph) :
    d.vertex = c.label (perimeterVertexOf valid opened (perimeterDartIndex valid opened (c.lift d))) :=
  c.vertex d

/-- The sign of a retained dart is true exactly when it travels east. -/
def sign (d : Dart c.graph) : Bool := by
  classical
  exact decide (PerimeterEastDart valid opened (c.lift d))

@[simp]
theorem sign_eq_true (d : Dart c.graph) : c.sign d = true ↔ PerimeterEastDart valid opened (c.lift d) := by
  classical
  simp only [sign, decide_eq_true_eq]

theorem opposite (d : Dart c.graph) : c.sign d.reverse = !(c.sign d) := by
  classical
  have retained := (c.range (c.lift d)).mp ⟨d, rfl⟩
  have oriented : PerimeterEastDart valid opened (c.lift d) ∨ PerimeterEastDart valid opened (c.lift d).reverse := by
    by_contra! both
    exact retained ((perimeterNeutralEdge_iff valid opened _).mpr both)
  rcases oriented with east | west
  · have neg : c.sign d.reverse = false := Bool.eq_false_iff.mpr fun pos => by
      have back := (c.sign_eq_true _).mp pos
      rw [c.reverse] at back
      exact perimeterEastDart_asymm valid opened east back
    rw [(c.sign_eq_true _).mpr east, neg]
    rfl
  · have neg : c.sign d = false := Bool.eq_false_iff.mpr fun pos =>
      perimeterEastDart_asymm valid opened ((c.sign_eq_true _).mp pos) west
    rw [neg, Bool.not_false, c.sign_eq_true, c.reverse]
    exact west

theorem exists_lift_of_east {a : Dart (perimeterGraph (trace := trace) valid opened)}
    (east : PerimeterEastDart valid opened a) : ∃ d, c.lift d = a :=
  (c.range a).mpr fun neutral => ((perimeterNeutralEdge_iff valid opened a).mp neutral).1 east

theorem exists_lift_of_west {a : Dart (perimeterGraph (trace := trace) valid opened)}
    (west : PerimeterEastDart valid opened a.reverse) : ∃ d, c.lift d = a :=
  (c.range a).mpr fun neutral => ((perimeterNeutralEdge_iff valid opened a).mp neutral).2 west

theorem sign_eq_false_of_west {d : Dart c.graph} (west : PerimeterEastDart valid opened (c.lift d).reverse) :
    c.sign d = false :=
  Bool.eq_false_iff.mpr fun pos => perimeterEastDart_asymm valid opened ((c.sign_eq_true d).mp pos) west

theorem face_of_eq_lift {a b : Dart c.graph}
    (same : faceOf (perimeterRotation valid opened) (c.lift a) =
      faceOf (perimeterRotation valid opened) (c.lift b)) :
    faceOf c.rotation a = faceOf c.rotation b :=
  Quotient.sound (c.face a b (Quotient.exact same))

theorem directedStep_of_perimeterLess {x y : PerimeterVertex (trace := trace) valid opened}
    (strict : PerimeterLess valid opened x y) :
    DirectedStep c.sign (c.label x) (c.label y) := by
  obtain ⟨a, b, rfl, rfl, east⟩ := strict
  obtain ⟨d, directed, start, finish⟩ := (perimeterEast_iff_dart valid opened).mp east
  obtain ⟨e, rfl⟩ := c.exists_lift_of_east directed
  refine ⟨e, ?_, ?_, (c.sign_eq_true _).mpr directed⟩
  · rw [c.vertex_label e, start]
  · rw [c.vertex_label e.reverse, c.reverse, finish]

theorem perimeter_acyclic (acyclic : Relation.Acyclic (DirectedStep c.sign)) :
    Relation.Acyclic (PerimeterLess (trace := trace) valid opened) :=
  ⟨fun x path => acyclic.irrefl (c.label x) (path.lift c.label (fun _ _ => c.directedStep_of_perimeterLess))⟩

/-- The opening dart, the eastward dart reaching the lower closing
contact and the westward upper dart retain their common face. -/
theorem exterior_cofacial (ends : ExteriorEnds trace) :
    ∃ a b : Dart c.graph, c.sign a = true ∧ c.sign b = true ∧
      a.vertex = c.vertexMap trace.openingSeam ∧ b.reverse.vertex = c.vertexMap (trace.refinedFoot ends.lower) ∧
      faceOf c.rotation a = faceOf c.rotation b ∧ ¬ CoherentFace c.rotation c.sign (faceOf c.rotation a) := by
  obtain ⟨a, b, eastA, eastB, start, finish, same, w, westW, sameW⟩ :=
    ends.exterior_opening_closing_mixed valid opened
  obtain ⟨u, uEq⟩ := c.exists_lift_of_east eastA
  obtain ⟨v, vEq⟩ := c.exists_lift_of_east eastB
  obtain ⟨z, zEq⟩ := c.exists_lift_of_west westW
  have pos : c.sign u = true := (c.sign_eq_true _).mpr (uEq.symm ▸ eastA)
  have neg : c.sign z = false := c.sign_eq_false_of_west (zEq.symm ▸ westW)
  refine ⟨u, v, pos, (c.sign_eq_true _).mpr (vEq.symm ▸ eastB), ?_, ?_, ?_, ?_⟩
  · exact (c.vertex u).trans (congrArg c.vertexMap ((congrArg Dart.vertex uEq).trans start))
  · exact (c.vertex v.reverse).trans
      (congrArg c.vertexMap ((congrArg Dart.vertex (c.reverse v)).trans
        ((congrArg (fun d => d.reverse.vertex) vEq).trans finish)))
  · apply c.face_of_eq_lift
    rw [uEq, vEq]
    exact same
  · have common : faceOf c.rotation z = faceOf c.rotation u := by
      apply c.face_of_eq_lift
      rw [zEq, uEq]
      exact sameW
    rintro ⟨color, pure⟩
    exact Bool.false_ne_true (neg.symm.trans ((pure z common).trans ((pure u rfl).symm.trans pos)))

private theorem label_word_of_chords {s : WordPoint word} {a : Fin trace.boundarySize}
    (path : (boundaryArrangement valid trace opened).Identified (wordBoundaryIndex trace opened s) a)
    (fixed : compressBoundary trace a = a) :
    c.label (wordPerimeterVertex valid trace opened s) = c.vertexMap a.val := by
  have same := congrArg (c.label ∘ boundaryToPerimeter valid opened)
    (Quotient.sound path :
      wordBoundaryVertex valid trace opened s = boundaryVertexOf (boundaryArrangement valid trace opened) a)
  exact same.trans (congrArg (fun p : Fin trace.boundarySize => c.vertexMap p.val) fixed)

private theorem exterior_word_label {above : Bool} {x : Nat}
    (point : OnExteriorBoundary trace above x) (bound : x < trace.boundarySize) :
    ∃ s, c.label (wordPerimeterVertex valid trace opened s) = c.vertexMap x := by
  have represented : ∀ h : x < trace.boundarySize, ∃ s,
      (boundaryArrangement valid trace opened).Identified (wordBoundaryIndex trace opened s) ⟨x, h⟩ := by
    cases point with
    | @contact t contact => exact fun _ => ⟨_, identified_of_cutFoot valid opened contact.mem⟩
    | opening =>
        intro h
        refine ⟨exterior, ?_⟩
        cases above
        · have member : (root, (2 : Fin 3)) ∈ trace.visits := (trace.covers _).mpr .root
          have path := identified_of_cutFoot valid opened member
          have station := (accepted_root caps valid).1
          change ((Prepared.all word exterior).get root).candidate.station = exterior at station
          simpa only [Bool.false_eq_true, ↓reduceIte, station] using path
        · exact identified_openingSeam valid trace opened
  obtain ⟨s, path⟩ := represented bound
  exact ⟨s, c.label_word_of_chords path (Fin.ext (point.compress_eq opened valid))⟩

private theorem word_label_of_interval_end {a b : Fin trace.boundarySize} {above : Bool}
    (ordered : a.val ≤ b.val) (span : PerimeterInterval trace origin above a.val b.val) :
    ((∀ p : Fin trace.boundarySize, p.val + 1 = a.val → ¬ PerimeterInterval trace origin above p.val a.val) →
      ∃ s, c.label (wordPerimeterVertex valid trace opened s) = c.vertexMap a.val) ∧
    ((∀ p : Fin trace.boundarySize, b.val + 1 = p.val → ¬ PerimeterInterval trace origin above b.val p.val) →
      ∃ s, c.label (wordPerimeterVertex valid trace opened s) = c.vertexMap b.val) := by
  have atFirst {lo : Nat} (lo_a : lo ≤ a.val)
      (extend : ∀ p : Nat, lo ≤ p → PerimeterInterval trace origin above p a.val)
      (blocked : ∀ p : Fin trace.boundarySize, p.val + 1 = a.val →
        ¬ PerimeterInterval trace origin above p.val a.val) : a.val = lo := by
    by_contra ne
    let p : Fin trace.boundarySize := ⟨a.val - 1, by have := a.isLt; omega⟩
    exact blocked p (by dsimp [p]; omega) (extend _ (by dsimp [p]; omega))
  have atLast {hi : Nat} (b_hi : b.val ≤ hi) (bound : hi < trace.boundarySize)
      (extend : ∀ p : Nat, p ≤ hi → PerimeterInterval trace origin above b.val p)
      (blocked : ∀ p : Fin trace.boundarySize, b.val + 1 = p.val →
        ¬ PerimeterInterval trace origin above b.val p.val) : b.val = hi := by
    by_contra ne
    exact blocked ⟨b.val + 1, by omega⟩ rfl (extend (b.val + 1) (by omega))
  cases span with
  | gap g lo hi =>
      obtain ⟨first, last⟩ := identified_gapBoundary valid trace opened g above
      constructor
      · intro blocked
        have eq : a = gapBoundaryStart trace opened g above :=
          Fin.ext (atFirst lo (fun _ h => .gap g h (ordered.trans hi)) blocked)
        rw [eq]
        exact ⟨_, c.label_word_of_chords first (Fin.ext (compressBoundaryCode_refineCode _ _))⟩
      · intro blocked
        have eq : b = gapBoundaryStop trace opened g above := Fin.ext (atLast hi
          (gapBoundaryStop trace opened g above).isLt (fun _ h => .gap g (lo.trans ordered) h) blocked)
        rw [eq]
        exact ⟨_, c.label_word_of_chords last (Fin.ext (compressBoundaryCode_refineCode _ _))⟩
  | @exterior lo hi first last lo_a b_hi =>
      have hiBound : hi < trace.boundarySize := by
        cases last with
        | contact hit => exact trace.refinedFoot_lt_boundarySize valid hit.mem
        | opening =>
            cases above
            · exact trace.refinedFoot_lt_boundarySize valid ((trace.covers _).mpr .root)
            · exact trace.refineCode_lt_boundarySize (by unfold centerlineEnd endCoordinate; omega)
      constructor
      · intro blocked
        have eq := atFirst lo_a (fun _ h => .exterior first last h (ordered.trans b_hi)) blocked
        exact c.exterior_word_label (eq.symm ▸ first) a.isLt
      · intro blocked
        have eq := atLast b_hi hiBound (fun _ h => .exterior first last (lo_a.trans ordered) h) blocked
        exact c.exterior_word_label (eq.symm ▸ last) b.isLt

private theorem step_of_east {a b : Fin trace.boundarySize} (east : PerimeterEast trace origin a b) :
    DirectedStep c.sign (c.vertexMap a.val) (c.vertexMap b.val) :=
  c.directedStep_of_perimeterLess (x := perimeterVertexOf valid opened a) (y := perimeterVertexOf valid opened b)
    ⟨a, b, rfl, rfl, east⟩

private theorem source_is_word_label {a b : Fin trace.boundarySize} (east : PerimeterEast trace origin a b)
    (noIncoming : ∀ u, ¬ DirectedStep c.sign u (c.vertexMap a.val)) :
    ∃ s, c.label (wordPerimeterVertex valid trace opened s) = c.vertexMap a.val := by
  rcases east with ⟨near, span⟩ | ⟨near, span⟩
  · apply (c.word_label_of_interval_end (by omega) span).1
    exact fun p next wall => noIncoming _ (c.step_of_east (Or.inl ⟨next, wall⟩))
  · apply (c.word_label_of_interval_end (by omega) span).2
    exact fun p next wall => noIncoming _ (c.step_of_east (Or.inr ⟨next, wall⟩))

private theorem sink_is_word_label {a b : Fin trace.boundarySize} (east : PerimeterEast trace origin a b)
    (noOutgoing : ∀ u, ¬ DirectedStep c.sign (c.vertexMap b.val) u) :
    ∃ s, c.label (wordPerimeterVertex valid trace opened s) = c.vertexMap b.val := by
  rcases east with ⟨near, span⟩ | ⟨near, span⟩
  · apply (c.word_label_of_interval_end (by omega) span).2
    exact fun p next wall => noOutgoing _ (c.step_of_east (Or.inl ⟨next, wall⟩))
  · apply (c.word_label_of_interval_end (by omega) span).1
    exact fun p next wall => noOutgoing _ (c.step_of_east (Or.inr ⟨next, wall⟩))

/-- Every monochromatic vertex lies on the contracted face shared by
the two distinguished exterior darts. -/
theorem exterior_has_monochromatic_vertices (ends : ExteriorEnds trace) :
    ∃ outside : c.rotation.Face, (¬ CoherentFace c.rotation c.sign outside) ∧
      ∀ v : Vertex c.graph, Monochromatic (vertexOf c.declared) c.sign v →
        ∃ d, vertexOf c.declared d = v ∧ faceOf c.rotation d = outside := by
  obtain ⟨a, b, _, _, start, finish, common, mixed⟩ := c.exterior_cofacial ends
  have atOpening : c.label (wordPerimeterVertex valid trace opened exterior) = a.vertex :=
    (c.label_word_of_chords (identified_openingSeam valid trace opened)
      (Fin.ext (compressBoundaryCode_refineCode _ _))).trans start.symm
  have atClosing : c.label (wordPerimeterVertex valid trace opened ends.station) = b.reverse.vertex :=
    (c.label_word_of_chords (identified_of_cutFoot valid opened ends.lower_contact.mem)
      (Fin.ext ((OnExteriorBoundary.contact ends.lower_contact).compress_eq opened valid))).trans finish.symm
  refine ⟨faceOf c.rotation a, mixed, ?_⟩
  rintro v ⟨color, monochromatic⟩
  have incident : v.val ∈ c.graph.incidenceVertices := c.incident ▸ v.property
  obtain ⟨edge, mem, endpoint⟩ := List.mem_flatMap.mp incident
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  let j : Fin c.graph.edges.length := ⟨i, hi⟩
  change v.val ∈ [c.graph.edges[j].1, c.graph.edges[j].2] at endpoint
  rw [Dart.edge_eq_vertices] at endpoint
  simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoint
  have incidentDart : ∃ d : Dart c.graph, d.vertex = v.val :=
    endpoint.elim (fun atV => ⟨(j, false), atV.symm⟩) (fun atV => ⟨(j, true), atV.symm⟩)
  obtain ⟨d, atV⟩ := incidentDart
  have labelV : c.vertexMap (perimeterDartIndex valid opened (c.lift d)).val = v.val :=
    (c.vertex d).symm.trans atV
  have signD := monochromatic d (Subtype.ext atV)
  cases color
  · have noOutgoing (u : Nat) : ¬ DirectedStep c.sign v.val u := by
      rintro ⟨e, atE, _, east⟩
      exact Bool.false_ne_true ((monochromatic e (Subtype.ext atE)).symm.trans east)
    have signReverse : c.sign d.reverse = true := by rw [c.opposite, signD, Bool.not_false]
    have east := ((c.sign_eq_true d.reverse).mp signReverse).2
    rw [c.reverse, Dart.reverse_reverse] at east
    obtain ⟨s, wordLabel⟩ := c.sink_is_word_label east (fun u => labelV.symm ▸ noOutgoing u)
    have wordV := wordLabel.trans labelV
    have closing : s = ends.station := by
      by_contra away
      obtain ⟨target, strict⟩ := wordPerimeterVertex_has_outgoing ends valid opened away
      exact noOutgoing (c.label target) (wordV ▸ c.directedStep_of_perimeterLess strict)
    have next : (c.rotation.faceNext b).vertex = b.reverse.vertex := c.rotation.vertex_rotate_symm b.reverse
    exact ⟨c.rotation.faceNext b, Subtype.ext (next.trans (atClosing.symm.trans (closing ▸ wordV))),
      (c.rotation.face_eq_next b).trans common.symm⟩
  · have noIncoming (u : Nat) : ¬ DirectedStep c.sign u v.val := by
      rintro ⟨e, _, atE, east⟩
      have wrong := monochromatic e.reverse (Subtype.ext atE)
      rw [c.opposite, east, Bool.not_true] at wrong
      contradiction
    have east := ((c.sign_eq_true d).mp signD).2
    obtain ⟨s, wordLabel⟩ := c.source_is_word_label east (fun u => labelV.symm ▸ noIncoming u)
    have wordV := wordLabel.trans labelV
    have opening : s = exterior := by
      by_contra away
      obtain ⟨source, strict⟩ := wordPerimeterVertex_has_incoming valid opened away
      exact noIncoming (c.label source) (wordV ▸ c.directedStep_of_perimeterLess strict)
    exact ⟨a, Subtype.ext (atOpening.symm.trans (opening ▸ wordV)), rfl⟩

/-- Acyclicity of the perimeter order follows once each contracted face
has both signs. -/
theorem perimeter_acyclic_of_mixed_faces (ends : ExteriorEnds trace)
    (mixed : ∀ f, ¬ CoherentFace c.rotation c.sign f) :
    Relation.Acyclic (PerimeterLess (trace := trace) valid opened) := by
  obtain ⟨outside, _, vertices⟩ := c.exterior_has_monochromatic_vertices ends
  exact c.perimeter_acyclic (acyclic_of_mixed_faces c.rotation c.sign c.declared c.planar c.opposite
    mixed outside vertices)

/-- To prove the contracted faces mixed, it suffices to exhibit both
signs in every original face incident to a retained edge. -/
theorem mixed_faces_of_original
    (mixed : ∀ a : Dart (perimeterGraph (trace := trace) valid opened), ¬ PerimeterNeutralDart valid opened a →
      ∃ e w, PerimeterEastDart valid opened e ∧ PerimeterEastDart valid opened w.reverse ∧
        (perimeterRotation valid opened).faceNext.SameCycle e a ∧
        (perimeterRotation valid opened).faceNext.SameCycle w a) :
    ∀ f, ¬ CoherentFace c.rotation c.sign f := by
  intro f
  obtain ⟨a, rfl⟩ := Quotient.exists_rep f
  have keep : ¬ PerimeterNeutralDart valid opened (c.lift a) := fun neutral =>
    (c.range _).mp ⟨a, rfl⟩ ((perimeterNeutralEdge_iff valid opened _).mpr neutral)
  obtain ⟨e, w, east, west, faceE, faceW⟩ := mixed (c.lift a) keep
  obtain ⟨u, liftedU⟩ := c.exists_lift_of_east east
  obtain ⟨v, liftedV⟩ := c.exists_lift_of_west west
  have positive : c.sign u = true := (c.sign_eq_true u).mpr (liftedU.symm ▸ east)
  have negative : c.sign v = false := c.sign_eq_false_of_west (liftedV.symm ▸ west)
  have near : faceOf c.rotation u = faceOf c.rotation a :=
    Quotient.sound (c.face u a (liftedU.symm ▸ faceE))
  have far : faceOf c.rotation v = faceOf c.rotation a :=
    Quotient.sound (c.face v a (liftedV.symm ▸ faceW))
  rintro ⟨color, pure⟩
  exact Bool.false_ne_true (negative.symm.trans ((pure v far).trans ((pure u near).symm.trans positive)))

end PerimeterContraction

/-- It suffices to verify the face condition in the original drawing.
Neutral contraction then supplies the acyclicity required by horizontal
reconstruction. -/
theorem perimeter_acyclic_of_original_faces
    (mixed : ∀ a : Dart (perimeterGraph (trace := trace) valid opened), ¬ PerimeterNeutralDart valid opened a →
      ∃ e w, PerimeterEastDart valid opened e ∧ PerimeterEastDart valid opened w.reverse ∧
        (perimeterRotation valid opened).faceNext.SameCycle e a ∧
        (perimeterRotation valid opened).faceNext.SameCycle w a) :
    Relation.Acyclic (PerimeterLess (trace := trace) valid opened) := by
  obtain ⟨ends⟩ := exists_exteriorEnds valid opened
  obtain ⟨contraction⟩ := exists_perimeter_contraction valid opened
  exact contraction.perimeter_acyclic_of_mixed_faces ends (contraction.mixed_faces_of_original mixed)

/-- The remaining face check can be expressed in terms of chord
intervals. Find an oppositely oriented slot on the same page, spanned
by the same chords. -/
theorem perimeter_acyclic_of_chord_partners
    (partner : let pages := compressedBoundaryArrangement (trace := trace) valid opened
      ∀ (i : Fin (trace.boundarySize - 1)) (above : Bool),
        ¬ PerimeterNeutralDart valid opened (pages.regularDart i above) →
        ∃ j, PerimeterChordPartner valid opened i j above) :
    Relation.Acyclic (PerimeterLess (trace := trace) valid opened) := by
  classical
  let pages := compressedBoundaryArrangement (trace := trace) valid opened
  apply perimeter_acyclic_of_original_faces (trace := trace) valid opened
  rintro ⟨k, above⟩ strict
  let d : Dart pages.graph := (k, above)
  have directed : PerimeterEastDart valid opened d ∨ PerimeterEastDart valid opened d.reverse := by
    by_contra! neither
    exact strict neither
  obtain ⟨i, edge⟩ : ∃ i, pages.edgeAt d.1 = .inl i :=
    directed.elim (fun east => east.1) (fun east => east.1)
  have index : k = pages.edgeAt.symm (.inl i) :=
    pages.edgeAt.injective (edge.trans (pages.edgeAt.apply_symm_apply (.inl i)).symm)
  subst k
  obtain ⟨j, orientation, same⟩ := partner i above strict
  have cofacial := perimeter_regularDarts_same_face_of_chords (trace := trace) valid opened same
  rcases orientation with ⟨east, west⟩ | ⟨west, east⟩
  · exact ⟨_, _, east, west, .rfl, cofacial.symm⟩
  · exact ⟨_, _, east, west, cofacial.symm, .rfl⟩

/-- Outside-page partners follow from reflection and the exterior arcs.
It suffices to verify chord partners on the inside page. -/
theorem perimeter_acyclic_of_inside_chord_partners
    (inside : let pages := compressedBoundaryArrangement (trace := trace) valid opened
      ∀ i : Fin (trace.boundarySize - 1), ¬ PerimeterNeutralDart valid opened (pages.regularDart i true) →
        ∃ j, PerimeterChordPartner valid opened i j true) :
    Relation.Acyclic (PerimeterLess (trace := trace) valid opened) := by
  obtain ⟨ends⟩ := exists_exteriorEnds (trace := trace) valid opened
  apply perimeter_acyclic_of_chord_partners (trace := trace) valid opened
  intro pages i page strict
  cases page
  · exact outside_regular_slot_has_partner valid opened ends i strict
  · exact inside i strict

/-- Every strict slot on an active strip has an inside-page partner.
It suffices to check the inactive trace segments. -/
theorem perimeter_acyclic_of_inactive_segment_partners
    (inactivePartner : let pages := compressedBoundaryArrangement (trace := trace) valid opened
      ∀ (k : Fin trace.beforeLast.length) (i : Fin (trace.boundarySize - 1)),
        (searchOracles word exterior caps).active (trace.segment k).1.1 (trace.segment k).1.2 = false →
        compressedFoot trace (trace.segment k).1 ≤ i.val → i.val < compressedFoot trace (trace.segment k).2 →
        ¬ PerimeterNeutralDart valid opened (pages.regularDart i true) →
        ∃ j, PerimeterChordPartner valid opened i j true) :
    Relation.Acyclic (PerimeterLess (trace := trace) valid opened) := by
  obtain ⟨ends⟩ := exists_exteriorEnds (trace := trace) valid opened
  apply perimeter_acyclic_of_inside_chord_partners (trace := trace) valid opened
  intro pages i strict
  obtain ⟨k, _, lo, hi⟩ := strict_slot_trace_segment valid opened ends i true strict
  cases active : (searchOracles word exterior caps).active (trace.segment k).1.1 (trace.segment k).1.2
  · exact inactivePartner k i active lo hi strict
  · exact inside_active_segment_has_partner valid opened k active i lo hi

end
end MapFolding.GluingCandidate.AcceptedGap
