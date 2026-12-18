import MapFolding.BoundaryGraph

/-! The exterior cap delimits the two directed exterior arcs. Together
with the centerline, these arcs describe exactly which ordinary
perimeter edges have a strict direction. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary Cslib.Complexity Graph

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}

private theorem ExteriorContact.top_lt_opening {s : Visit word exterior} (c : ExteriorContact trace s false)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    trace.refinedFoot s < trace.refinedFoot (root, 2) := by
  obtain ⟨rank, _, _, code⟩ := c.code opened
  have earlier : coordinate word exterior s < endCoordinate word := by
    rw [code]
    simp only [exteriorContactCode, Bool.false_eq_true, ↓reduceIte]
    unfold endCoordinate
    omega
  have untilEnd := trace.refinedFoot_lt_refineCode c.mem earlier
  have last := trace.refineCode_lt_refinedFoot (s := (root, 2)) le_rfl
  rw [root_coordinate caps valid] at last
  exact untilEnd.trans (by simpa using last)

theorem OnExteriorBoundary.top_le_opening {x : Nat} (point : OnExteriorBoundary trace false x)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    x ≤ trace.refinedFoot (root, 2) := by
  cases point with
  | opening => exact le_rfl
  | contact c => exact (c.top_lt_opening valid opened).le

/-- Extremal exterior contacts of the same closing station. -/
structure ExteriorEnds (trace : Trace caps root child) where
  lower : Visit word exterior
  upper : Visit word exterior
  lower_contact : ExteriorContact trace lower true
  upper_contact : ExteriorContact trace upper false
  same_station : lower.1 = upper.1
  lower_last : ∀ x, OnExteriorBoundary trace true x → x ≤ trace.refinedFoot lower
  upper_first : ∀ x, OnExteriorBoundary trace false x → trace.refinedFoot upper ≤ x

theorem exists_exteriorEnds
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) : Nonempty (ExteriorEnds trace) := by
  obtain ⟨i, same, away, upper, lower, first, last⟩ := trace.right_exterior_segment valid
  let s := (trace.segment i).1
  let t := (trace.segment i).2
  have bottom : ExteriorContact trace s true := ⟨List.getElem_mem _, away, lower, first⟩
  have tMem : t ∈ trace.visits := List.getElem_mem _
  have top : ExteriorContact trace t false := by
    refine ⟨tMem, ?_, ?_, ?_⟩
    · rw [← same]
      exact away
    · change ((Prepared.all word exterior).get t.1).candidate.gluing.topGap = none
      rw [← same]
      exact upper
    · change coordinate word exterior t = ((Prepared.all word exterior).get t.1).contacts.upper
      rw [← same]
      exact last
  have onLower : OnExteriorBoundary trace true (trace.refinedFoot s) := .contact bottom
  have onUpper : OnExteriorBoundary trace false (trace.refinedFoot t) := .contact top
  have lowerBound : trace.refinedFoot s < trace.refineCode (exteriorMiddle word + 1) :=
    (onLower.bounds valid opened).2
  have upperBound : trace.refineCode (exteriorMiddle word + 1) ≤ trace.refinedFoot t :=
    (onUpper.bounds valid opened).2
  refine ⟨⟨s, t, bottom, top, same, ?_, ?_⟩⟩
  · intro x point
    cases point with
    | opening => exact (bottom.beyond_seam opened).le
    | contact c =>
      apply le_of_not_gt
      intro after
      have bound : trace.refinedFoot _ < trace.refineCode (exteriorMiddle word + 1) :=
        (OnExteriorBoundary.contact c |>.bounds valid opened).2
      exact trace.no_refined_foot_inside_segment i c.mem ⟨after, bound.trans_le upperBound⟩
  · intro x point
    cases point with
    | opening => exact onUpper.top_le_opening valid opened
    | contact c =>
      apply le_of_not_gt
      intro before
      have bound : trace.refineCode (exteriorMiddle word + 1) ≤ trace.refinedFoot _ :=
        (OnExteriorBoundary.contact c |>.bounds valid opened).2
      exact trace.no_refined_foot_inside_segment i c.mem ⟨lowerBound.trans_le bound, before⟩

theorem ExteriorEnds.exterior_interval_iff (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) (above : Bool)
    {a b : Nat} (later : trace.openingSeam ≤ a) (lt : a < b) :
    PerimeterInterval trace origin above a b ↔
      if above then b ≤ trace.refinedFoot ends.lower else
        trace.refinedFoot ends.upper ≤ a ∧ b ≤ trace.refinedFoot (root, 2) := by
  constructor
  · intro interval
    cases interval with
    | gap g _ hi =>
      have seam : trace.refineCode (openedGapCode word origin g above + 1) ≤ trace.openingSeam :=
        trace.refineCode_strictMono.monotone (Nat.succ_le_succ (openedGapCode_bounds opened g above).2)
      exact (lt.not_ge (hi.trans (seam.trans later))).elim
    | exterior first last lo hi =>
      cases above
      · exact ⟨(ends.upper_first _ first).trans lo, hi.trans (last.top_le_opening valid opened)⟩
      · exact hi.trans (ends.lower_last _ last)
  · cases above
    · rintro ⟨lo, hi⟩
      exact .exterior (.contact ends.upper_contact) .opening lo hi
    · intro hi
      exact .exterior .opening (.contact ends.lower_contact) later hi

/-- Along the linear part of the perimeter, strict edges occur on the
centerline and lower exterior arc, and on the upper exterior arc.
The intervening interval is the closing cap. -/
theorem ExteriorEnds.oriented_edge_iff (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {a b : Fin trace.boundarySize} (adjacent : a.val + 1 = b.val) :
    PerimeterEast trace origin a b ∨ PerimeterEast trace origin b a ↔
      (trace.refineCode 1 ≤ a.val ∧ b.val ≤ trace.refinedFoot ends.lower) ∨
      (trace.refinedFoot ends.upper ≤ a.val ∧ b.val ≤ trace.refinedFoot (root, 2)) := by
  have seamAfterStart : trace.refineCode 1 ≤ trace.openingSeam :=
    trace.refineCode_strictMono.monotone (by omega)
  constructor
  · have whereFrom {above : Bool} (span : PerimeterInterval trace origin above a.val b.val) :
        (trace.refineCode 1 ≤ a.val ∧ b.val ≤ trace.refinedFoot ends.lower) ∨
        (trace.refinedFoot ends.upper ≤ a.val ∧ b.val ≤ trace.refinedFoot (root, 2)) := by
      cases span with
      | gap g lo hi =>
        obtain ⟨loCode, hiCode⟩ := openedGapCode_bounds opened g above
        have pastStart := trace.refineCode_strictMono.monotone (show 1 ≤ openedGapCode word origin g above - 1 by omega)
        have beforeSeam := trace.refineCode_strictMono.monotone (Nat.succ_le_succ hiCode)
        exact Or.inl ⟨pastStart.trans lo, hi.trans (beforeSeam.trans (ends.lower_contact.beyond_seam opened).le)⟩
      | exterior first last lo hi =>
        cases above
        · exact Or.inr ⟨(ends.upper_first _ first).trans lo, hi.trans (last.top_le_opening valid opened)⟩
        · exact Or.inl ⟨seamAfterStart.trans ((first.bounds valid opened).1.trans lo), hi.trans (ends.lower_last _ last)⟩
    rintro ((⟨_, span⟩ | ⟨reversed, _⟩) | (⟨reversed, _⟩ | ⟨_, span⟩))
    · exact whereFrom span
    · omega
    · omega
    · exact whereFrom span
  · rintro (⟨start, finish⟩ | ⟨start, finish⟩)
    · by_cases beforeSeam : b.val ≤ trace.openingSeam
      · exact perimeterEast_on_centerline opened adjacent start beforeSeam
      · have after : trace.openingSeam ≤ a.val := by omega
        exact Or.inl (Or.inl ⟨adjacent, (ends.exterior_interval_iff valid opened true after (by omega)).mpr finish⟩)
    · have after := (ends.upper_contact.beyond_seam opened).le.trans start
      exact Or.inr (Or.inr ⟨adjacent, (ends.exterior_interval_iff valid opened false after (by omega)).mpr ⟨start, finish⟩⟩)

/-- The ordinary neutral perimeter edges are exactly those at the
opening ends and those inside the closing cap. -/
theorem ExteriorEnds.neutral_edge_iff (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {a b : Fin trace.boundarySize} (adjacent : a.val + 1 = b.val) :
    PerimeterNeutral trace origin a b ↔
      b.val ≤ trace.refineCode 1 ∨
        (trace.refinedFoot ends.lower ≤ a.val ∧ b.val ≤ trace.refinedFoot ends.upper) ∨
        trace.refinedFoot (root, 2) ≤ a.val := by
  have nonstrict : PerimeterNeutral trace origin a b ↔
      ¬ (PerimeterEast trace origin a b ∨ PerimeterEast trace origin b a) := by
    rw [not_or]
    exact ⟨fun h => h.2, fun h => ⟨Or.inl adjacent, h⟩⟩
  rw [nonstrict, ends.oriented_edge_iff valid opened adjacent]
  have startOrder : trace.refineCode 1 ≤ trace.refinedFoot ends.lower :=
    (trace.refineCode_strictMono.monotone (by omega)).trans (ends.lower_contact.beyond_seam opened).le
  have lowerBound : trace.refinedFoot ends.lower < trace.refineCode (exteriorMiddle word + 1) :=
    (OnExteriorBoundary.contact ends.lower_contact |>.bounds valid opened).2
  have upperBound : trace.refineCode (exteriorMiddle word + 1) ≤ trace.refinedFoot ends.upper :=
    (OnExteriorBoundary.contact ends.upper_contact |>.bounds valid opened).2
  have rightOrder := lowerBound.trans_le upperBound
  have finishOrder := (OnExteriorBoundary.contact ends.upper_contact).top_le_opening valid opened
  omega

theorem ExteriorEnds.lower_arc_regular_east (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) (i : Fin (trace.boundarySize - 1))
    (lo : trace.openingSeam ≤ i.val) (hi : i.val + 1 ≤ trace.refinedFoot ends.lower) :
    PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i false) :=
  regular_perimeterDart_east_of_interval valid opened i true
    (.exterior .opening (.contact ends.lower_contact) lo hi)

theorem ExteriorEnds.upper_arc_start (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    ∃ i : Fin (trace.boundarySize - 1), i.val = trace.refinedFoot ends.upper ∧
      PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i true) := by
  have before := ends.upper_contact.top_lt_opening valid opened
  have openingBound := trace.refinedFoot_lt_boundarySize valid ((trace.covers (root, 2)).mpr .root)
  let i : Fin (trace.boundarySize - 1) := ⟨trace.refinedFoot ends.upper, by omega⟩
  exact ⟨i, rfl, regular_perimeterDart_east_of_interval valid opened i false
    (.exterior (.contact ends.upper_contact) .opening le_rfl before)⟩

/-- The exterior face contains the eastward opening and closing darts
of the lower arc and a westward dart on the upper arc. -/
theorem ExteriorEnds.exterior_opening_closing_mixed (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    let r := perimeterRotation (trace := trace) valid opened
    ∃ a b : Dart (perimeterGraph (trace := trace) valid opened),
      PerimeterEastDart valid opened a ∧ PerimeterEastDart valid opened b ∧
      (perimeterDartIndex valid opened a).val = trace.openingSeam ∧
      (perimeterDartIndex valid opened b.reverse).val = trace.refinedFoot ends.lower ∧
      (Quotient.mk _ a : r.Face) = Quotient.mk _ b ∧
      ∃ w, PerimeterEastDart valid opened w.reverse ∧ (Quotient.mk _ w : r.Face) = Quotient.mk _ a := by
  let pages := compressedBoundaryArrangement (trace := trace) valid opened
  have range := ends.lower_contact.beyond_seam opened
  have upper := trace.refinedFoot_lt_boundarySize valid ends.lower_contact.mem
  let first : Fin (trace.boundarySize - 1) := ⟨trace.openingSeam, by omega⟩
  let last : Fin (trace.boundarySize - 1) := ⟨trace.refinedFoot ends.lower - 1, by omega⟩
  have ordered : first ≤ last := by
    change trace.openingSeam ≤ trace.refinedFoot ends.lower - 1
    omega
  obtain ⟨top, atTop, topEast⟩ := ends.upper_arc_start valid opened
  have after : first ≤ top := by
    change trace.openingSeam ≤ top.val
    rw [atTop]
    exact (ends.upper_contact.beyond_seam opened).le
  refine ⟨pages.regularDart first false, pages.regularDart last false,
    ends.lower_arc_regular_east valid opened first le_rfl
      (by change trace.openingSeam + 1 ≤ trace.refinedFoot ends.lower; omega),
    ends.lower_arc_regular_east valid opened last ordered
      (by change trace.refinedFoot ends.lower - 1 + 1 ≤ trace.refinedFoot ends.lower; omega),
    regular_perimeterDart_index valid opened first false, ?_,
    exterior_perimeter_same_face valid opened (i := first) le_rfl ordered,
    pages.regularDart top false, topEast, (exterior_perimeter_same_face valid opened (i := first) le_rfl after).symm⟩
  change (perimeterDartIndex valid opened (pages.regularDart last true)).val = trace.refinedFoot ends.lower
  rw [regular_perimeterDart_index]
  change trace.refinedFoot ends.lower - 1 + 1 = trace.refinedFoot ends.lower
  omega

/-- The opening and closing darts of the lower exterior arc share a face. -/
theorem ExteriorEnds.exterior_opening_closing_cofacial (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    let r := perimeterRotation (trace := trace) valid opened
    ∃ a b : Dart (perimeterGraph (trace := trace) valid opened),
      PerimeterEastDart valid opened a ∧ PerimeterEastDart valid opened b ∧
      (perimeterDartIndex valid opened a).val = trace.openingSeam ∧
      (perimeterDartIndex valid opened b.reverse).val = trace.refinedFoot ends.lower ∧
      (Quotient.mk _ a : r.Face) = Quotient.mk _ b := by
  obtain ⟨a, b, eastA, eastB, start, finish, same, _⟩ := ends.exterior_opening_closing_mixed valid opened
  exact ⟨a, b, eastA, eastB, start, finish, same⟩

end MapFolding.GluingCandidate.AcceptedGap
