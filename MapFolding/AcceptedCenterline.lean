import MapFolding.RayCoordinates
import MapFolding.CenterlineDrawing

/-! The adjacent run order in the gap sweep prevents intersections at
the vertical connectors of the drawn centerline. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open RayDiagram SlabSweep

variable {w : List Junction} {exterior : WordPoint w}
variable {t : HiddenTree.Tree (Prepared.all w exterior).length 3}

private abbrev Vertex (t : HiddenTree.Tree (Prepared.all w exterior).length 3) := {v // t.Contains v}

private abbrev cut (v : Vertex t) := ((Prepared.all w exterior).get v.val).state.gluing

private theorem occupies_adjacent_slabs {last : Nat}
    {stations : Fin last ≃ {s // IsStation w s}} {x : WordPoint w → Nat}
    (sorted : StrictMono fun i => x (stations i).val)
    {cuts : Fin last → GluingCandidate w.length} (location : ∀ i, (cuts i).station = (stations i).val)
    {patch : Fin last → StationPatch w} (decoded : ∀ i, stationPatch w (cuts i) = some (patch i))
    {left right : RunIndex w → Nat} (extents : StationPatch.RunExtents patch left right)
    (g : Fin (w.length + 1)) (i : Fin last)
    (covers : min (x (firstRunGap g).castSucc) (x (lastRunGap g).succ) ≤ x (stations i).val ∧
      x (stations i).val ≤ max (x (firstRunGap g).castSucc) (x (lastRunGap g).succ))
    (nonincident : SlabWall.run (gapRun w g) ∉ (patch i).incident) :
    left (gapRun w g) ≤ i.val ∧ i.val + 1 ≤ right (gapRun w g) := by
  let birth := stations.symm (runLeftPoint g)
  let death := stations.symm (runRightPoint g)
  obtain ⟨firstActive, lastActive⟩ := extents.endpoint_positions location decoded g
  have span : birth < death := by
    have ordered := (extents.extent (gapRun w g)).2.1
    rw [firstActive, lastActive] at ordered
    exact ordered
  have abscissas : x (runLeftPoint g).val < x (runRightPoint g).val := by
    simpa only [birth, death, stations.apply_symm_apply] using sorted span
  have inside : x (stations birth).val ≤ x (stations i).val ∧ x (stations i).val ≤ x (stations death).val := by
    simp only [birth, death, stations.apply_symm_apply]
    cases dir : goingRight w g.val <;>
      simp only [runLeftPoint, runRightPoint, dir, Bool.false_eq_true, ite_false, ite_true] at abscissas ⊢
    · simpa only [min_eq_right abscissas.le, max_eq_left abscissas.le] using covers
    · simpa only [min_eq_left abscissas.le, max_eq_right abscissas.le] using covers
  have other (endPoint : {s // IsStation w s})
      (atEnd : endPoint.val = (firstRunGap g).castSucc ∨ endPoint.val = (lastRunGap g).succ) :
      i ≠ stations.symm endPoint := by
    intro same
    have point : (cuts i).station = endPoint.val := by rw [location, same, stations.apply_symm_apply]
    exact nonincident ((stationPatch_endpoints (decoded i)).2.2.2 g (atEnd.imp point.trans point.trans))
  have notBirth : i ≠ birth := other _ (by
    cases dir : goingRight w g.val <;> simp [runLeftPoint, dir])
  have notDeath : i ≠ death := other _ (by
    cases dir : goingRight w g.val <;> simp [runRightPoint, dir])
  have afterBirth := sorted.lt_iff_lt.mp
    (lt_of_le_of_ne inside.1 (fun eq => notBirth (sorted.injective eq.symm)))
  have beforeDeath := sorted.lt_iff_lt.mp
    (lt_of_le_of_ne inside.2 (fun eq => notDeath (sorted.injective eq)))
  exact ⟨firstActive ▸ Nat.succ_le_of_lt afterBirth, lastActive ▸ Nat.succ_le_of_lt beforeDeath⟩

/-- At a turn the two incident runs bound the inner gap on their common
side. A third run crossing the connector would also be live in that slab,
contradicting the adjacency of the two walls. -/
theorem connectors_clear_of_sweep
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ s u, Horizontal.Before t s u → x s < x u)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    (separate : ∀ {s u}, IsStation w s → x s = x u → s = u)
    {last : Nat} {stations : Fin last ≃ {s // IsStation w s}}
    (sorted : StrictMono fun i => x (stations i).val)
    {cuts : Fin last → GluingCandidate w.length} (location : ∀ i, (cuts i).station = (stations i).val)
    {patch : Fin last → StationPatch w} (decoded : ∀ i, stationPatch w (cuts i) = some (patch i))
    {pieces : List (GapInterval (SlabWall w))}
    (fits : ∀ i : Fin last, (patch i).FitsIntervals pieces i.val)
    {left right : RunIndex w → Nat} (extents : StationPatch.RunExtents patch left right)
    (adjacency : ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ GapInterval.atSlab pieces i →
      height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c → ¬ (height a < height c ∧ height c < height b)) :
    ConnectorsClear (drawWord x height) := by
  intro pair pairMem r rMem low high
  obtain ⟨firstMem, secondMem⟩ := List.of_mem_zip pairMem
  obtain ⟨g₁, height₁, _, finish₁⟩ := drawWord_run_endpoints firstMem
  obtain ⟨g₂, height₂, start₂, _⟩ := drawWord_run_endpoints (List.mem_of_mem_tail secondMem)
  obtain ⟨g, rHeight, rStart, rFinish⟩ := drawWord_run_endpoints rMem
  let a := gapRun w g₁
  let b := gapRun w g₂
  let c := gapRun w g
  let s := (lastRunGap g₁).succ
  let i := stations.symm ⟨s, lastRunGap_isStation g₁⟩
  have here : (stations i).val = s := congrArg Subtype.val (stations.apply_symm_apply _)
  have atCut := (location i).trans here
  have join := ((drawWord_localGeometry xOrder heightOrder).2.2 pair pairMem).1
  have atStart₂ : s = (firstRunGap g₂).castSucc :=
    separate (lastRunGap_isStation g₁) (finish₁.symm.trans (join.trans start₂))
  have member := (stationPatch_endpoints (decoded i)).2.2.2
  have mem₁ : SlabWall.run a ∈ (patch i).incident := member g₁ (Or.inr atCut)
  have mem₂ : SlabWall.run b ∈ (patch i).incident := member g₂ (Or.inl (atCut.trans atStart₂))
  have minLt : min (height a) (height b) < height c := by rw [← height₁, ← height₂, ← rHeight]; exact low
  have ltMax : height c < max (height a) (height b) := by rw [← height₁, ← height₂, ← rHeight]; exact high
  have distinct : a ≠ b := by
    intro eq
    rw [eq, min_self] at minLt
    rw [eq, max_self] at ltMax
    exact (Nat.lt_asymm minLt ltMax)
  cases read : incidentGaps w (cuts i).station with
  | none =>
    have impossible := decoded i
    simp [stationPatch, read] at impossible
  | some data =>
    obtain ⟨side, up, down⟩ := data
    have incident := decoded i
    simp [stationPatch, read] at incident
    have walls := congrArg StationPatch.incident incident.symm
    by_cases same : up = down
    · simp only [same, ite_true, List.mem_singleton, SlabWall.run.injEq, walls] at mem₁ mem₂
      exact (distinct (mem₁.trans mem₂.symm)).elim
    · simp only [ite_eq_right same] at walls
      have actual : (a = gapRun w down ∧ b = gapRun w up) ∨
          (a = gapRun w up ∧ b = gapRun w down) := by
        rw [walls] at mem₁ mem₂
        simp only [List.mem_cons, List.not_mem_nil, or_false, SlabWall.run.injEq] at mem₁ mem₂
        rcases mem₁ with ad | au <;> rcases mem₂ with bd | bu
        · exact (distinct (ad.trans bd.symm)).elim
        · exact Or.inl ⟨ad, bu⟩
        · exact Or.inr ⟨au, bd⟩
        · exact (distinct (au.trans bu.symm)).elim
      obtain ⟨p, _, _, _, pRead, _, _, _, _, _, wide⟩ := stationPatch_gaps read
      have pEq := Option.some.inj (pRead.symm.trans (decoded i))
      subst p
      let slab := if (patch i).rightward then i.val + 1 else i.val
      have within : slab ≤ last := by
        have le := i.isLt
        unfold slab
        split <;> omega
      have gap : (SlabWall.run (gapRun w down), SlabWall.run (gapRun w up)) ∈ GapInterval.atSlab pieces slab :=
        (fits i).move.2.1 _ (by simp [wide, same])
      obtain ⟨ordered, noBetween⟩ := adjacency slab within _ _ gap
      have lo : height (gapRun w down) < height c := by
        rcases actual with ⟨ad, bu⟩ | ⟨au, bd⟩
        · simpa [ad, bu, min_eq_left ordered.le] using minLt
        · simpa [au, bd, min_eq_right ordered.le] using minLt
      have hi : height c < height (gapRun w up) := by
        rcases actual with ⟨ad, bu⟩ | ⟨au, bd⟩
        · simpa [ad, bu, max_eq_right ordered.le] using ltMax
        · simpa [au, bd, max_eq_left ordered.le] using ltMax
      have outside : SlabWall.run c ∉ (patch i).incident := by
        rw [walls]
        simp only [List.mem_cons, List.not_mem_nil, or_false, SlabWall.run.injEq, not_or]
        exact ⟨fun eq => lo.ne (congrArg height eq.symm), fun eq => hi.ne (congrArg height eq)⟩
      apply Bool.eq_false_iff.mpr
      intro crosses
      simp only [Run.covers, Bool.and_eq_true] at crosses
      have covered : min r.start r.finish ≤ pair.1.finish ∧ pair.1.finish ≤ max r.start r.finish :=
        ⟨of_decide_eq_true crosses.1, of_decide_eq_true crosses.2⟩
      have finishAt : pair.1.finish = x (stations i).val := finish₁.trans (congrArg x here.symm)
      rw [rStart, rFinish, finishAt] at covered
      obtain ⟨born, dies⟩ := occupies_adjacent_slabs sorted location decoded extents g i covered outside
      change left c ≤ i.val at born
      change i.val + 1 ≤ right c at dies
      have onLeft : left c ≤ slab := by
        unfold slab
        split
        · exact born.trans (Nat.le_succ _)
        · exact born
      have onRight : slab ≤ right c := by
        unfold slab
        split
        · exact dies
        · exact (Nat.le_succ _).trans dies
      exact noBetween c onLeft onRight ⟨lo, hi⟩

/-- A layout of the required ray classes gives a simple centerline for
the original word, with all vertical inequalities of the accepted tree. -/
theorem HorizontalLayout.exists_simpleCenterline
    {valid : HiddenTree.ValidTree (searchOracles w exterior caps) t} (layout : HorizontalLayout valid) :
    ∃ height : RunIndex w → Nat, Function.Injective height ∧
      (∀ a, height a < (runNumber w w.length + 1) ^ 2) ∧
      (∀ a b, Vertical.Below t a b → height a < height b) ∧
      RayDiagram.word (drawWord layout.x height) = w ∧ simpleCenterline (drawWord layout.x height) = true := by
  obtain ⟨_, stationAt, sorted⟩ := exists_sorted_stations valid
    (fun _ hs _ _ same => layout.separates_stations hs same)
  obtain ⟨pieces, patch, left, right, height, decoded, fits, extents, _, injective, bounded, below, _, adjacent⟩ :=
    exists_height_sweep valid layout.order stationAt sorted
  let stations := stationAt.trans (acceptedStationEquiv caps valid)
  have clear := connectors_clear_of_sweep layout.order below (fun hs eq => layout.separates_stations hs eq)
    (stations := stations) sorted (cuts := fun i => cut (stationAt i)) (fun _ => rfl)
    decoded fits extents adjacent
  exact ⟨height, injective, bounded, below, word_drawWord layout.order below,
    (simpleCenterline_drawWord_iff layout.order below injective
      (fun hs eq => layout.separates_stations hs eq)).mpr clear⟩

/-- Each selected finite-gap match is drawn as two same-colored markers
at the same abscissa on the correct pair of runs. -/
theorem HorizontalLayout.realizes_match
    {valid : HiddenTree.ValidTree (searchOracles w exterior caps) t} (layout : HorizontalLayout valid)
    {height : RunIndex w → Nat} (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    (link : FiniteLink t) {a b : Fin w.length} (matched : (link.indexedMatch valid).matching.Matches a b) :
    ∃ top ∈ drawWord layout.x height, ∃ bottom ∈ drawWord layout.x height, ∃ color : RayMatching.Ray,
      bottom.height < top.height ∧ (layout.x (markerPoint a), color) ∈ top.marks ∧
        (layout.x (markerPoint a), color) ∈ bottom.marks := by
  let data := link.indexedMatch valid
  obtain ⟨color, upperRay, lowerRay⟩ := data.rays matched
  obtain ⟨top, topMem, topHeight, topMark⟩ := drawWord_mark layout.order heightOrder upperRay
  obtain ⟨bottom, bottomMem, bottomHeight, bottomMark⟩ := drawWord_mark layout.order heightOrder lowerRay
  refine ⟨top, topMem, bottom, bottomMem, color, ?_, topMark, ?_⟩
  · rw [bottomHeight, topHeight]
    exact heightOrder _ _ (data.below matched)
  · rwa [layout.aligns link matched]

end MapFolding.GluingCandidate.AcceptedGap
