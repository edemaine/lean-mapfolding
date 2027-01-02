import MapFolding.BoundaryOpening
import MapFolding.AcceptedGapSweep
import Mathlib.Data.Fintype.EquivFin

/-! The checked strip matches generate the required coincidences of ray
markers. The remaining horizontal problem is a strict order on the
resulting classes. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree

variable {word : List Junction} {exterior : WordPoint word}
variable {t : Tree (Prepared.all word exterior).length 3}

/-- A required horizontal coincidence between the two ends of a chosen
finite-strip ray match. -/
def RayLink (valid : ValidTree (searchOracles word exterior caps) t) (s u : WordPoint word) : Prop :=
  ∃ (link : FiniteLink t) (a b : Fin word.length),
    (link.indexedMatch valid).matching.Matches a b ∧ s = markerPoint a ∧ u = markerPoint b

theorem RayLink.not_stations {valid : ValidTree (searchOracles word exterior caps) t}
    {s u : WordPoint word} (h : RayLink valid s u) : ¬ IsStation word s ∧ ¬ IsStation word u := by
  obtain ⟨link, a, b, matched, rfl, rfl⟩ := h
  obtain ⟨color, upper, lower⟩ := (link.indexedMatch valid).rays matched
  exact ⟨markerPoint_not_station (by simp [upper]), markerPoint_not_station (by simp [lower])⟩

/-- A ray has at most one selected neighbor below it. -/
theorem RayLink.unique_below {valid : ValidTree (searchOracles word exterior caps) t}
    {s u v : WordPoint word} (first : RayLink valid s u) (second : RayLink valid s v) : u = v := by
  obtain ⟨l, a, b, ab, rfl, rfl⟩ := first
  obtain ⟨k, a', c, ac, same, rfl⟩ := second
  have eq := markerPoint_injective same
  subst a'
  have slots := IndexedMatch.unique_wall valid (l.indexedMatch valid) (k.indexedMatch valid) false
    (List.of_mem_zip ab).1 (List.of_mem_zip ac).1
  have sameLink : l = k := Subtype.ext slots
  subst k
  exact congrArg markerPoint ((l.indexedMatch valid).matching.unique_lower ab ac)

/-- A ray has at most one selected neighbor above it. -/
theorem RayLink.unique_above {valid : ValidTree (searchOracles word exterior caps) t}
    {s u v : WordPoint word} (first : RayLink valid u s) (second : RayLink valid v s) : u = v := by
  obtain ⟨l, a, b, ab, rfl, rfl⟩ := first
  obtain ⟨k, c, b', cb, rfl, same⟩ := second
  have eq := markerPoint_injective same
  subst b'
  have slots := IndexedMatch.unique_wall valid (l.indexedMatch valid) (k.indexedMatch valid) true
    ((l.indexedMatch valid).matching.fromBottom.subset (List.of_mem_zip ab).2)
    ((k.indexedMatch valid).matching.fromBottom.subset (List.of_mem_zip cb).2)
  have sameLink : l = k := Subtype.ext slots
  subst k
  exact congrArg markerPoint ((l.indexedMatch valid).matching.unique_upper ab cb)

private theorem rayPaths_from_same {valid : ValidTree (searchOracles word exterior caps) t}
    {s u v : WordPoint word} (first : Relation.ReflTransGen (RayLink valid) s u)
    (second : Relation.ReflTransGen (RayLink valid) s v) :
    Relation.ReflTransGen (RayLink valid) u v ∨ Relation.ReflTransGen (RayLink valid) v u := by
  induction first using Relation.ReflTransGen.head_induction_on generalizing v with
  | refl => exact Or.inl second
  | @head a b step rest ih =>
    rcases second.cases_head with rfl | ⟨c, next, path⟩
    · exact Or.inr (rest.head step)
    · have same := step.unique_below next
      subst c
      exact ih path

private theorem rayPaths_to_same {valid : ValidTree (searchOracles word exterior caps) t}
    {s u v : WordPoint word} (first : Relation.ReflTransGen (RayLink valid) s v)
    (second : Relation.ReflTransGen (RayLink valid) u v) :
    Relation.ReflTransGen (RayLink valid) s u ∨ Relation.ReflTransGen (RayLink valid) u s := by
  induction first generalizing u with
  | refl => exact Or.inr second
  | @tail b c rest step ih =>
    cases second with
    | refl => exact Or.inl (rest.tail step)
    | @tail a _ path next =>
      have same := step.unique_above next
      subst a
      exact ih path

/-- Two markers in the same ray class can be joined by following the
selected matches in a single vertical direction. -/
theorem ray_class_iff_directed_path {valid : ValidTree (searchOracles word exterior caps) t}
    {s u : WordPoint word} :
    Relation.EqvGen (RayLink valid) s u ↔
      Relation.ReflTransGen (RayLink valid) s u ∨ Relation.ReflTransGen (RayLink valid) u s := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact Or.inl (.single h)
    | refl => exact Or.inl .refl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second =>
      rcases first with forward₁ | backward₁ <;> rcases second with forward₂ | backward₂
      · exact Or.inl (forward₁.trans forward₂)
      · exact rayPaths_to_same forward₁ backward₂
      · exact rayPaths_from_same backward₁ forward₂
      · exact Or.inr (backward₂.trans backward₁)
  · have asEquivalence {a b : WordPoint word} (h : Relation.ReflTransGen (RayLink valid) a b) :
        Relation.EqvGen (RayLink valid) a b := by
      induction h with
      | refl => exact .refl _
      | tail _ step ih => exact .trans _ _ _ ih (.rel _ _ step)
    exact fun h => h.elim asEquivalence (fun backward => .symm _ _ (asEquivalence backward))

/-- Stations remain singleton classes when the matched ray positions
are identified. -/
theorem ray_class_station {valid : ValidTree (searchOracles word exterior caps) t}
    {s u : WordPoint word} (h : Relation.EqvGen (RayLink valid) s u) :
    IsStation word s ∨ IsStation word u → s = u := by
  induction h with
  | rel _ _ h => exact fun station => (station.elim h.not_stations.1 h.not_stations.2).elim
  | refl => exact fun _ => rfl
  | symm _ _ _ ih => exact fun station => (ih station.symm).symm
  | trans _ _ _ _ _ left right =>
    rintro (station | station)
    · have eq := left (Or.inl station)
      exact eq.trans (right (Or.inl (eq ▸ station)))
    · have eq := right (Or.inr station)
      exact (left (Or.inr (eq.symm ▸ station))).trans eq

abbrev RayClass (valid : ValidTree (searchOracles word exterior caps) t) :=
  Quotient (Relation.EqvGen.setoid (RayLink valid))

def rayClassOf (valid : ValidTree (searchOracles word exterior caps) t) (s : WordPoint word) :
    RayClass valid :=
  Quotient.mk _ s

theorem rayClassOf_eq_iff (valid : ValidTree (searchOracles word exterior caps) t) (s u : WordPoint word) :
    rayClassOf valid s = rayClassOf valid u ↔ Relation.EqvGen (RayLink valid) s u :=
  Quotient.eq

/-- The boundary arrangement realizes every equality required by the
chosen ray matches, including transitive identifications. -/
theorem rayClass_boundary_identified
    {root : Fin (Prepared.all word exterior).length} {child}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : AcceptedBoundary.Trace caps root child)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {s u : WordPoint word} (eq : rayClassOf valid s = rayClassOf valid u) :
    (boundaryArrangement valid trace opened).Identified
      (wordBoundaryIndex trace opened s) (wordBoundaryIndex trace opened u) := by
  have path := (rayClassOf_eq_iff valid s u).mp eq
  clear eq
  induction path with
  | rel _ _ h =>
    obtain ⟨link, i, j, matched, rfl, rfl⟩ := h
    exact identified_of_match valid trace opened link matched
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Project the strict horizontal inequalities of the accepted tree to
the classes of word points that must share a coordinate. -/
def RayClassBefore (valid : ValidTree (searchOracles word exterior caps) t) (a b : RayClass valid) : Prop :=
  ∃ s u, rayClassOf valid s = a ∧ rayClassOf valid u = b ∧ Horizontal.Before t s u

/-- Acyclic eastward travel on the contracted boundary suffices for
the horizontal order on the accepted ray classes. -/
theorem rayClassBefore_acyclic_of_boundary
    {root : Fin (Prepared.all word exterior).length} {child}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : AcceptedBoundary.Trace caps root child)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (acyclic : Relation.Acyclic (BoundaryLess valid trace opened)) :
    Relation.Acyclic (RayClassBefore valid) := by
  let embed : RayClass valid → BoundaryVertex (boundaryArrangement valid trace opened) :=
    Quotient.lift (wordBoundaryVertex valid trace opened) fun s u h =>
      Quotient.sound (rayClass_boundary_identified valid trace opened ((rayClassOf_eq_iff valid s u).mpr h))
  have steps {a b : RayClass valid} (h : RayClassBefore valid a b) :
      Relation.TransGen (BoundaryLess valid trace opened) (embed a) (embed b) := by
    obtain ⟨s, u, rfl, rfl, before⟩ := h
    exact boundaryPrecedes_of_before valid trace opened
      (fun _ away => boundaryPrecedes_from_opening valid trace opened acyclic away) before
  have paths {a b : RayClass valid} (path : Relation.TransGen (RayClassBefore valid) a b) :
      Relation.TransGen (BoundaryLess valid trace opened) (embed a) (embed b) := by
    induction path with
    | single step => exact steps step
    | tail _ step prev => exact prev.trans (steps step)
  exact ⟨fun a cycle => acyclic.irrefl (embed a) (paths cycle)⟩

/-- A layout with exactly the required coincidences and strictly
increasing coordinates on all horizontal constraints. -/
structure HorizontalLayout (valid : ValidTree (searchOracles word exterior caps) t) where
  x : WordPoint word → Nat
  bounded : ∀ s, x s < (word.length + 2) ^ 2
  order : ∀ s u, Horizontal.Before t s u → x s < x u
  coincides : ∀ s u, x s = x u ↔ Relation.EqvGen (RayLink valid) s u

theorem HorizontalLayout.separates_stations {valid : ValidTree (searchOracles word exterior caps) t}
    (layout : HorizontalLayout valid) {s u : WordPoint word}
    (station : IsStation word s) (eq : layout.x s = layout.x u) : s = u :=
  ray_class_station ((layout.coincides s u).mp eq) (Or.inl station)

theorem HorizontalLayout.aligns {valid : ValidTree (searchOracles word exterior caps) t}
    (layout : HorizontalLayout valid) (link : FiniteLink t) {a b : Fin word.length}
    (matched : (link.indexedMatch valid).matching.Matches a b) :
    layout.x (markerPoint a) = layout.x (markerPoint b) :=
  (layout.coincides _ _).mpr (.rel _ _ ⟨link, a, b, matched, rfl, rfl⟩)

private theorem respects_closure {valid : ValidTree (searchOracles word exterior caps) t}
    {x : WordPoint word → Nat} (aligned : ∀ s u, RayLink valid s u → x s = x u)
    {s u : WordPoint word} (h : Relation.EqvGen (RayLink valid) s u) : x s = x u := by
  induction h with
  | rel s u h => exact aligned s u h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

/-- Any compatible assignment, including one with additional coordinate
ties, excludes a strict cycle of required ray classes. -/
theorem rayClassBefore_acyclic_of_layout {valid : ValidTree (searchOracles word exterior caps) t}
    {x : WordPoint word → Nat} (order : ∀ s u, Horizontal.Before t s u → x s < x u)
    (aligned : ∀ s u, RayLink valid s u → x s = x u) : Relation.Acyclic (RayClassBefore valid) := by
  let rank : RayClass valid → Nat := Quotient.lift x (fun _ _ h => respects_closure aligned h)
  apply Cslib.ForMathlib.Relation.acyclic_of_rank (f := rank)
  rintro a b ⟨s, u, rfl, rfl, before⟩
  exact order s u before

/-- Acyclicity of the quotient relation is sufficient for bounded
coordinates. No accidental coincidences are needed. -/
theorem exists_horizontalLayout {valid : ValidTree (searchOracles word exterior caps) t}
    (acyclic : Relation.Acyclic (RayClassBefore valid)) : Nonempty (HorizontalLayout valid) := by
  classical
  let : Fintype (RayClass valid) := Fintype.ofFinite _
  let encode := Fintype.equivFin (RayClass valid)
  let classify (s : WordPoint word) := encode (rayClassOf valid s)
  have steps a b (h : Horizontal.ClassBefore t classify a b) :
      RayClassBefore valid (encode.symm a) (encode.symm b) := by
    obtain ⟨s, u, rfl, rfl, before⟩ := h
    exact ⟨s, u, (encode.symm_apply_apply _).symm, (encode.symm_apply_apply _).symm, before⟩
  have acyclic' : Relation.Acyclic (Horizontal.ClassBefore t classify) :=
    ⟨fun a cycle => acyclic.irrefl _ (cycle.lift encode.symm steps)⟩
  obtain ⟨xs, inj, bound, order⟩ := (Horizontal.exists_class_coordinates_iff t classify).mp acyclic'
  have cards : Fintype.card (RayClass valid) ≤ word.length + 2 := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_surjective (rayClassOf valid) Quotient.mk_surjective
  refine ⟨⟨xs ∘ classify, ?_, order, fun s u => ?_⟩⟩
  · intro s
    exact (bound (classify s)).trans_le (by simpa only [Nat.pow_two] using Nat.pow_le_pow_left cards 2)
  · change xs (encode (rayClassOf valid s)) = xs (encode (rayClassOf valid u)) ↔ _
    rw [inj.eq_iff, encode.injective.eq_iff, rayClassOf_eq_iff]

theorem horizontalLayout_iff (valid : ValidTree (searchOracles word exterior caps) t) :
    Nonempty (HorizontalLayout valid) ↔ Relation.Acyclic (RayClassBefore valid) := by
  refine ⟨?_, exists_horizontalLayout⟩
  rintro ⟨layout⟩
  exact rayClassBefore_acyclic_of_layout layout.order (fun s u link => (layout.coincides s u).mpr (.rel _ _ link))

/-- The chosen local balance checks are realized at the global ray
coordinates of a horizontal layout. -/
theorem HorizontalLayout.positioned {valid : ValidTree (searchOracles word exterior caps) t}
    (layout : HorizontalLayout valid) (link : FiniteLink t) :
    let data := link.indexedMatch valid
    RayMatching.PositionedTransition (link.val.left.state.getD RayMatching.GapState.initial) data.matching.exitState
      (indexedMarks word (sliceIndices word data.tl data.tr) (fun j => layout.x (markerPoint j)))
      (indexedMarks word (sliceIndices word data.bl data.br) (fun j => layout.x (markerPoint j))) :=
  (link.indexedMatch valid).positioned layout.order (fun _ _ matched => layout.aligns link matched)

end MapFolding.GluingCandidate.AcceptedGap
