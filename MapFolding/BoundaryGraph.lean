import MapFolding.BoundaryEmbedding
import MapFolding.BoundaryPerimeter

/-! The directed and equality edges of an accepted perimeter, as
indexed darts of its genus-zero multigraph. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open Cslib.Complexity Graph HiddenTree AcceptedBoundary

noncomputable section

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}

private theorem boundarySize_large (trace : Trace caps root child) : 3 ≤ trace.boundarySize := by
  calc
    3 ≤ endCoordinate word + 1 := by unfold endCoordinate; omega
    _ = 1 * (endCoordinate word + 1) := (Nat.one_mul _).symm
    _ ≤ trace.boundarySize := Nat.mul_le_mul_right _ trace.refinementScale_pos

private theorem boundarySize_two (trace : Trace caps root child) : 2 ≤ trace.boundarySize :=
  (by decide : 2 ≤ 3).trans (boundarySize_large trace)

variable (valid : ValidTree (searchOracles word exterior caps) (.node root child))
variable (opened : stationOnBoundary word exterior = some origin)

abbrev perimeterGraph := (compressedBoundaryArrangement (trace := trace) valid opened).graph

local notation "pages" => compressedBoundaryArrangement (trace := trace) valid opened

def perimeterDartIndex (d : Dart (perimeterGraph (trace := trace) valid opened)) : Fin trace.boundarySize :=
  (pages).dartIndex (boundarySize_two trace) d

/-- Only a regular perimeter edge can carry a strict direction.
The two darts distinguish eastward and westward travel. -/
def PerimeterEastDart (d : Dart (perimeterGraph (trace := trace) valid opened)) : Prop :=
  (∃ i, (pages).edgeAt d.1 = .inl i) ∧
    PerimeterEast trace origin (perimeterDartIndex valid opened d) (perimeterDartIndex valid opened d.reverse)

def PerimeterNeutralDart (d : Dart (perimeterGraph (trace := trace) valid opened)) : Prop :=
  ¬ PerimeterEastDart valid opened d ∧ ¬ PerimeterEastDart valid opened d.reverse

theorem perimeterEastDart_asymm {d : Dart (perimeterGraph (trace := trace) valid opened)}
    (east : PerimeterEastDart valid opened d) : ¬ PerimeterEastDart valid opened d.reverse := by
  intro west
  have reverse := west.2
  rw [Dart.reverse_reverse] at reverse
  exact east.2.asymm valid opened reverse

def perimeterRotation : RotationSystem (perimeterGraph (trace := trace) valid opened) :=
  (pages).drawingRotation (boundarySize_two trace)

theorem perimeterRotation_planar : (perimeterRotation (trace := trace) valid opened).NumericalGenusZero :=
  (pages).drawingRotation_planar (boundarySize_two trace)

theorem perimeterGraph_planar :
    ∃ rotation : RotationSystem (perimeterGraph (trace := trace) valid opened), rotation.NumericalGenusZero :=
  ⟨_, perimeterRotation_planar valid opened⟩

theorem perimeter_regularDarts_same_face_of_chords {above : Bool} {i j : Fin (trace.boundarySize - 1)}
    (same : ∀ {a b}, ((pages).page above).chord a b →
      (a.val ≤ i.val ∧ i.val < b.val ↔ a.val ≤ j.val ∧ j.val < b.val)) :
    (perimeterRotation valid opened).faceNext.SameCycle ((pages).regularDart i above) ((pages).regularDart j above) :=
  (pages).regularDarts_same_face_of_chords (boundarySize_two trace) same

theorem outside_chord_le_openingSeam
    {a b : Fin trace.boundarySize} (chord : (pages).outside.chord a b) :
    b.val ≤ trace.openingSeam := by
  obtain ⟨_, x, y, ⟨_, linked⟩, _, rfl⟩ := chord
  apply (compressBoundaryCode_le trace y.val).trans
  rcases linked with forward | backward
  · exact (forward.le_openingSeam valid opened).2
  · exact (backward.le_openingSeam valid opened).1

theorem exterior_perimeter_same_face
    {i j : Fin (trace.boundarySize - 1)} (after : trace.openingSeam ≤ i.val) (ordered : i ≤ j) :
    let r := perimeterRotation (trace := trace) valid opened
    (Quotient.mk _ ((pages).regularDart i false) : r.Face) =
      Quotient.mk _ ((pages).regularDart j false) :=
  (pages).drawing_same_face_on_exterior (boundarySize_two trace)
    (outside_chord_le_openingSeam valid opened) after ordered

theorem regular_perimeterDart_index (i : Fin (trace.boundarySize - 1)) (b : Bool) :
    (perimeterDartIndex valid opened ((pages).regularDart i b)).val = if b then i.val + 1 else i.val :=
  (pages).regularDart_vertex i b

theorem regular_perimeterDart_east (i : Fin (trace.boundarySize - 1)) (b : Bool)
    (east : PerimeterEast trace origin (perimeterDartIndex valid opened ((pages).regularDart i b))
      (perimeterDartIndex valid opened ((pages).regularDart i (!b)))) :
    PerimeterEastDart valid opened ((pages).regularDart i b) :=
  ⟨⟨i, (pages).edgeAt.apply_symm_apply _⟩, east⟩

/-- An interval assigns an eastward direction to its regular dart. -/
theorem regular_perimeterDart_east_of_interval (i : Fin (trace.boundarySize - 1)) (above : Bool)
    (wall : PerimeterInterval trace origin above i.val (i.val + 1)) :
    PerimeterEastDart valid opened ((pages).regularDart i (!above)) := by
  apply regular_perimeterDart_east
  cases above
  · apply Or.inr
    simpa only [Bool.not_false, Bool.not_true, regular_perimeterDart_index, Bool.false_eq_true, ↓reduceIte]
      using And.intro (rfl : i.val + 1 = i.val + 1) wall
  · apply Or.inl
    simpa only [Bool.not_true, Bool.not_false, regular_perimeterDart_index, Bool.false_eq_true, ↓reduceIte]
      using And.intro (rfl : i.val + 1 = i.val + 1) wall

/-- The slots are oppositely oriented on the indicated page and the
same page chords span both. -/
def PerimeterChordPartner (i j : Fin (trace.boundarySize - 1)) (page : Bool) : Prop :=
  let d := (pages).regularDart i page
  let e := (pages).regularDart j page
  ((PerimeterEastDart valid opened d ∧ PerimeterEastDart valid opened e.reverse) ∨
    (PerimeterEastDart valid opened d.reverse ∧ PerimeterEastDart valid opened e)) ∧
  ∀ {a b}, ((pages).page page).chord a b →
    (a.val ≤ i.val ∧ i.val < b.val ↔ a.val ≤ j.val ∧ j.val < b.val)

private def edgeDart (e : (pages).Edge) (b : Bool) :
    Dart (perimeterGraph (trace := trace) valid opened) :=
  ((pages).edgeAt.symm e, b)

private theorem edgeDart_reverse (e : (pages).Edge) (b : Bool) :
    (edgeDart valid opened e b).reverse = edgeDart valid opened e (!b) := rfl

private theorem dartIndex_edgeDart (e : (pages).Edge) (b : Bool) :
    (perimeterDartIndex valid opened (edgeDart valid opened e b)).val = if b then e.ends.2 else e.ends.1 := by
  unfold perimeterDartIndex edgeDart
  rw [(pages).dartIndex_val, Equiv.apply_symm_apply]

private theorem regular_dart {a b : Fin trace.boundarySize} (step : a.val + 1 = b.val) :
    ∃ (i : Fin (trace.boundarySize - 1)),
      perimeterDartIndex valid opened (edgeDart valid opened (.inl i) false) = a ∧
      perimeterDartIndex valid opened (edgeDart valid opened (.inl i) true) = b := by
  let i : Fin (trace.boundarySize - 1) := ⟨a.val, by have := b.isLt; omega⟩
  refine ⟨i, Fin.ext ?_, Fin.ext ?_⟩
  · rw [dartIndex_edgeDart]
    rfl
  · rw [dartIndex_edgeDart]
    exact step

theorem perimeterEast_iff_dart {a b : Fin trace.boundarySize} :
    PerimeterEast trace origin a b ↔
      ∃ d, PerimeterEastDart valid opened d ∧
        perimeterDartIndex valid opened d = a ∧ perimeterDartIndex valid opened d.reverse = b := by
  refine ⟨fun h => ?_, ?_⟩
  · have build {u v : Fin trace.boundarySize} (step : u.val + 1 = v.val) (tag : Bool) :
        let a := if tag then v else u
        let b := if tag then u else v
        PerimeterEast trace origin a b →
          ∃ d, PerimeterEastDart valid opened d ∧
            perimeterDartIndex valid opened d = a ∧ perimeterDartIndex valid opened d.reverse = b := by
      intro a b strict
      obtain ⟨i, start, finish⟩ := regular_dart valid opened step
      let d := edgeDart valid opened (.inl i) tag
      have atA : perimeterDartIndex valid opened d = a := by cases tag <;> assumption
      have atB : perimeterDartIndex valid opened d.reverse = b := by cases tag <;> assumption
      refine ⟨d, ⟨⟨i, (pages).edgeAt.apply_symm_apply _⟩, ?_⟩, atA, atB⟩
      rwa [atA, atB]
    rcases h with ⟨next, wall⟩ | ⟨next, wall⟩
    · exact build next false (Or.inl ⟨next, wall⟩)
    · exact build next true (Or.inr ⟨next, wall⟩)
  · rintro ⟨d, strict, rfl, rfl⟩
    exact strict.2

private theorem neutral_of_not_east {d : Dart (perimeterGraph (trace := trace) valid opened)}
    {a b : Fin trace.boundarySize}
    (atA : perimeterDartIndex valid opened d = a) (atB : perimeterDartIndex valid opened d.reverse = b)
    (ab : ¬ PerimeterEast trace origin a b) (ba : ¬ PerimeterEast trace origin b a) :
    PerimeterNeutralDart valid opened d := by
  refine ⟨fun east => ab ?_, fun west => ba ?_⟩
  · simpa only [atA, atB] using east.2
  · simpa only [Dart.reverse_reverse, atA, atB] using west.2

private theorem neutral_chord (e : (pages).Chord) :
    PerimeterNeutralDart valid opened (edgeDart valid opened (.inr (some e)) false) := by
  constructor <;> intro strict <;> obtain ⟨_, eq⟩ := strict.1 <;>
    simp [edgeDart, Dart.reverse] at eq

theorem perimeterGlue_has_neutralDart {a b : Fin trace.boundarySize}
    (joined : PerimeterGlue valid opened a b) :
    ∃ d, PerimeterNeutralDart valid opened d ∧
      perimeterDartIndex valid opened d = a ∧ perimeterDartIndex valid opened d.reverse = b := by
  have chord (above : Bool) (h : ((pages).page above).chord a b) :
      ∃ d, PerimeterNeutralDart valid opened d ∧
        perimeterDartIndex valid opened d = a ∧ perimeterDartIndex valid opened d.reverse = b := by
    let e : (pages).Chord := ⟨(above, a, b), h⟩
    refine ⟨_, neutral_chord valid opened e, Fin.ext ?_, Fin.ext ?_⟩
    · rw [dartIndex_edgeDart]
      rfl
    · rw [edgeDart_reverse, dartIndex_edgeDart]
      rfl
  rcases joined with ((inside | outside) | ⟨(step | wrap), ab, ba⟩)
  · exact chord true inside
  · exact chord false outside
  · obtain ⟨i, atA, atB⟩ := regular_dart valid opened step
    refine ⟨edgeDart valid opened (.inl i) false, neutral_of_not_east valid opened atA atB ab ba, atA, atB⟩
  · let d := edgeDart (trace := trace) valid opened (.inr none) true
    have atA : perimeterDartIndex valid opened d = a := by
      apply Fin.ext
      rw [dartIndex_edgeDart]
      change trace.boundarySize - 1 = a.val
      omega
    have atB : perimeterDartIndex valid opened d.reverse = b := by
      apply Fin.ext
      rw [edgeDart_reverse, dartIndex_edgeDart]
      exact wrap.2.symm
    exact ⟨d, neutral_of_not_east valid opened atA atB ab ba, atA, atB⟩

private theorem neutralDart_glue_from_first (e : (pages).Edge)
    (neutral : PerimeterNeutralDart valid opened (edgeDart valid opened e false)) :
    let a := perimeterDartIndex valid opened (edgeDart valid opened e false)
    let b := perimeterDartIndex valid opened (edgeDart valid opened e true)
    PerimeterGlue valid opened a b ∨ PerimeterGlue valid opened b a := by
  rcases e with i | (_ | ⟨⟨above, l, r⟩, chord⟩)
  · intro a b
    have step : a.val + 1 = b.val := by
      dsimp only [a, b]
      rw [dartIndex_edgeDart, dartIndex_edgeDart]
      rfl
    have regular : (pages).edgeAt (edgeDart valid opened (.inl i) false).1 = .inl i :=
      (pages).edgeAt.apply_symm_apply _
    exact Or.inl (Or.inr ⟨Or.inl step, fun east => neutral.1 ⟨⟨i, regular⟩, east⟩,
      fun west => neutral.2 ⟨⟨i, regular⟩, west⟩⟩)
  · intro a b
    have start : a.val = 0 := by dsimp only [a]; rw [dartIndex_edgeDart]; rfl
    have finish : b.val = trace.boundarySize - 1 := by dsimp only [b]; rw [dartIndex_edgeDart]; rfl
    have large := boundarySize_large trace
    have ab : ¬ PerimeterEast trace origin a b := by
      rintro (⟨step, _⟩ | ⟨step, _⟩) <;> omega
    have ba : ¬ PerimeterEast trace origin b a := by
      rintro (⟨step, _⟩ | ⟨step, _⟩) <;> omega
    exact Or.inr (Or.inr ⟨Or.inr ⟨by omega, start⟩, ba, ab⟩)
  · intro a b
    have first : a = l := by apply Fin.ext; dsimp only [a]; rw [dartIndex_edgeDart]; rfl
    have last : b = r := by apply Fin.ext; dsimp only [b]; rw [dartIndex_edgeDart]; rfl
    rw [first, last]
    cases above
    · exact Or.inl (Or.inl (Or.inr chord))
    · exact Or.inl (Or.inl (Or.inl chord))

theorem neutralDart_glue {d : Dart (perimeterGraph (trace := trace) valid opened)}
    (neutral : PerimeterNeutralDart valid opened d) :
    let a := perimeterDartIndex valid opened d
    let b := perimeterDartIndex valid opened d.reverse
    PerimeterGlue valid opened a b ∨ PerimeterGlue valid opened b a := by
  rcases d with ⟨i, tag⟩
  let e := (pages).edgeAt i
  have eq (tag : Bool) : (i, tag) = edgeDart valid opened e tag := by simp [edgeDart, e]
  rw [eq tag] at neutral ⊢
  cases tag
  · exact neutralDart_glue_from_first valid opened e neutral
  · have backwards : PerimeterNeutralDart valid opened (edgeDart valid opened e false) :=
      ⟨neutral.2, neutral.1⟩
    exact (neutralDart_glue_from_first valid opened e backwards).symm

/-- The quotient used for horizontal reconstruction is exactly the
quotient identifying endpoints of the neutral edges in the plane graph. -/
theorem perimeter_identified_iff_neutralDarts {a b : Fin trace.boundarySize} :
    Relation.EqvGen (PerimeterGlue valid opened) a b ↔
      Relation.EqvGen (fun u v => ∃ d, PerimeterNeutralDart valid opened d ∧
        perimeterDartIndex valid opened d = u ∧ perimeterDartIndex valid opened d.reverse = v) a b := by
  constructor
  · exact Relation.EqvGen.mono (fun _ _ => perimeterGlue_has_neutralDart valid opened) a b
  · intro path
    induction path with
    | rel _ _ edge =>
      obtain ⟨d, neutral, rfl, rfl⟩ := edge
      rcases neutralDart_glue valid opened neutral with forward | backward
      · exact .rel _ _ forward
      · exact .symm _ _ (.rel _ _ backward)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end
end MapFolding.GluingCandidate.AcceptedGap
