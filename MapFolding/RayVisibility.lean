import MapFolding.AcceptedCenterline
import MapFolding.WallPlacement
import Mathlib.Data.Finset.Max

/-! A checked matched pair is visible across its gap. The station order
locates the pair in a slab where the sweep certifies wall adjacency. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open RayDiagram RayMatching SlabSweep

variable {word : List Junction} {exterior : WordPoint word}
variable {t : HiddenTree.Tree (Prepared.all word exterior).length 3}

private theorem exists_slab_of_abscissa {last : Nat} {stations : Fin last ≃ {s // IsStation word s}}
    {x : WordPoint word → Nat} (sorted : StrictMono fun i => x (stations i).val)
    {p : Nat} (separate : ∀ s, IsStation word s → x s ≠ p)
    (notPast : ∃ s, IsStation word s ∧ p < x s) :
    ∃ i : Fin last, ∀ s : {s // IsStation word s},
      (stationPosition stations s.val ≤ i.val ↔ x s.val < p) ∧
      (i.val < stationPosition stations s.val ↔ p < x s.val) := by
  let after := Finset.univ.filter fun i : Fin last => p < x (stations i).val
  obtain ⟨s, hs, follows⟩ := notPast
  have nonempty : after.Nonempty := ⟨stations.symm ⟨s, hs⟩, by simp [after, follows]⟩
  let i := after.min' nonempty
  have next : p < x (stations i).val := (Finset.mem_filter.mp (Finset.min'_mem after nonempty)).2
  refine ⟨i, fun u => ?_⟩
  rw [stationPosition_of_station stations u]
  have rank (j : Fin last) : j.val + 1 ≤ i.val ↔ x (stations j).val < p := by
    constructor
    · intro before
      by_contra! later
      have strict : p < x (stations j).val :=
        lt_of_le_of_ne later (separate _ (stations j).property).symm
      have member : j ∈ after := by simp [after, strict]
      have le : i.val ≤ j.val := Finset.min'_le after j member
      omega
    · intro lt
      exact Nat.succ_le_of_lt (sorted.lt_iff_lt.mp (lt.trans next))
  have atU := rank (stations.symm u)
  rw [stations.apply_symm_apply] at atU
  refine ⟨atU, ?_⟩
  rw [← Nat.not_le, atU]
  exact ⟨fun h => lt_of_le_of_ne (Nat.le_of_not_gt h) (separate _ u.property).symm,
    fun h => not_lt_of_gt h⟩

theorem Slot.gapEnd_walls (a : Slot t) (position : WordPoint word → Nat) (last : Nat) :
    (a.gapEnd position last).walls = a.mouth.slabGap := by cases a <;> rfl

theorem Slot.gapEnd_rightward (a : Slot t) (position : WordPoint word → Nat) (last : Nat) :
    (a.gapEnd position last).rightward = a.mouth.rightward := by cases a <;> rfl

private theorem drawn_run_live {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {r : Run} (mem : r ∈ drawWord x height) {p : Nat} (covers : r.covers p = true)
    (separate : ∀ s, IsStation word s → x s ≠ p)
    {last : Nat} {stations : Fin last ≃ {s // IsStation word s}} {i : Fin last}
    (slab : ∀ s : {s // IsStation word s},
      (stationPosition stations s.val ≤ i.val ↔ x s.val < p) ∧
      (i.val < stationPosition stations s.val ↔ p < x s.val))
    {cuts : Fin last → GluingCandidate word.length} (location : ∀ j, (cuts j).station = (stations j).val)
    {patch : Fin last → StationPatch word} (decoded : ∀ j, stationPatch word (cuts j) = some (patch j))
    {left right : RunIndex word → Nat} (extents : StationPatch.RunExtents patch left right) :
    ∃ c : RunIndex word, r.height = height c ∧ left c ≤ i.val ∧ i.val ≤ right c := by
  obtain ⟨g, h, start, finish⟩ := drawWord_run_span order mem
  simp only [Run.covers, Bool.and_eq_true] at covers
  have startLt := lt_of_le_of_ne (of_decide_eq_true covers.1) (start.symm ▸ separate _ (runLeftPoint g).property)
  have endLt := lt_of_le_of_ne (of_decide_eq_true covers.2) (finish.symm ▸ separate _ (runRightPoint g).property).symm
  rw [start] at startLt
  rw [finish] at endLt
  obtain ⟨birth, death⟩ := extents.endpoint_positions location decoded g
  refine ⟨gapRun word g, h, ?_, ?_⟩
  · rw [birth, ← stationPosition_of_station]
    exact (slab (runLeftPoint g)).1.mpr startLt
  · rw [death]
    have before := (slab (runRightPoint g)).2.mpr endLt
    rw [stationPosition_of_station] at before
    exact Nat.le_of_lt_succ before

/-- The runs bearing the two selected rays see each other across the
checked gap, since no intervening run is live at the rays' abscissa. -/
theorem HorizontalLayout.visible_match_in_sweep
    {valid : HiddenTree.ValidTree (searchOracles word exterior caps) t} (layout : HorizontalLayout valid)
    {height : RunIndex word → Nat} (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    {last : Nat} {stations : Fin last ≃ {s // IsStation word s}}
    (sorted : StrictMono fun i => layout.x (stations i).val)
    {cuts : Fin last → GluingCandidate word.length} (location : ∀ i, (cuts i).station = (stations i).val)
    {patch : Fin last → StationPatch word} (decoded : ∀ i, stationPatch word (cuts i) = some (patch i))
    {pieces : List (GapInterval (SlabWall word))} (recorded : RecordsLinks (t := t) stations pieces)
    {left right : RunIndex word → Nat} (extents : StationPatch.RunExtents patch left right)
    (adjacency : ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ GapInterval.atSlab pieces i →
      height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c → ¬ (height a < height c ∧ height c < height b))
    (link : FiniteLink t) {a b : Fin word.length} (matched : (link.indexedMatch valid).matching.Matches a b) :
    ∃ top ∈ drawWord layout.x height, ∃ bottom ∈ drawWord layout.x height, ∃ color : Ray,
      toRay word[a.val] = some color ∧
      top.height = height (gapRun word a.castSucc) ∧ bottom.height = height (gapRun word b.castSucc) ∧
      (layout.x (markerPoint a), color) ∈ top.marks ∧ (layout.x (markerPoint a), color) ∈ bottom.marks ∧
      visible (drawWord layout.x height) bottom top (layout.x (markerPoint a)) = true := by
  let data := link.indexedMatch valid
  let p := layout.x (markerPoint a)
  let runs := drawWord layout.x height
  obtain ⟨color, rayTop, rayBottom⟩ := data.rays matched
  have separate (s : WordPoint word) (hs : IsStation word s) : layout.x s ≠ p := by
    intro eq
    have same := layout.separates_stations hs eq
    exact markerPoint_not_station (by simp [rayTop]) (same ▸ hs)
  obtain ⟨s, u, sSlot, uSlot, after, before⟩ := link.val.marker_between_stations valid layout.order false
    data.topLeft data.topRight data.readTop (List.of_mem_zip matched).1
  obtain ⟨i, atI⟩ := exists_slab_of_abscissa sorted separate ⟨u.val, u.property, before⟩
  obtain ⟨gap, gapMem, leftEnd, rightEnd, walls, _⟩ :=
    recorded.interval_of_link link.val.left link.val.right link.val.property.1
      ((Slot.gapEnd_rightward _ _ _).trans link.val.property.2)
  rw [Slot.gapEnd_position sSlot] at leftEnd
  rw [Slot.gapEnd_position uSlot] at rightEnd
  rw [Slot.gapEnd_walls] at walls
  have wallLabels : gap.walls = (.run (gapRun word data.bl), .run (gapRun word data.tl)) := by
    rw [walls]
    simp only [Mouth.slabGap, data.topLeft, data.bottomLeft]
    rfl
  have live := GapInterval.walls_mem_atSlab gapMem (leftEnd ▸ (atI s).1.mpr after)
    (rightEnd ▸ (atI u).2.mpr before)
  rw [wallLabels] at live
  obtain ⟨wallOrder, noBetween⟩ := adjacency i.val i.isLt.le _ _ live
  obtain ⟨top, topMem, topH, topMark⟩ := drawWord_mark layout.order heightOrder rayTop
  obtain ⟨bottom, bottomMem, bottomH, bottomMark⟩ := drawWord_mark layout.order heightOrder rayBottom
  have topWall : gapRun word a.castSucc = gapRun word data.tl :=
    Fin.ext (runNumber_sliceIndex (runSlice_span data.readTop) (List.of_mem_zip matched).1)
  have bottomWall : gapRun word b.castSucc = gapRun word data.bl :=
    Fin.ext (runNumber_sliceIndex (runSlice_span data.readBottom)
      (data.matching.fromBottom.subset (List.of_mem_zip matched).2))
  have aligned := layout.aligns link matched
  refine ⟨top, topMem, bottom, bottomMem, color, rayTop, topH, bottomH, topMark, aligned ▸ ?_, ?_⟩
  · exact bottomMark
  · have coverTop : top.covers p = true := by
      have inside := top.mark_inside ((drawWord_localGeometry layout.order heightOrder).2.1 top topMem) topMark
      simp [Run.covers, inside.1.le, inside.2.le, p]
    have lower : bottom.height < top.height := by rwa [bottomH, topH, bottomWall, topWall]
    have clear : (runs.any fun r => bottom.height < r.height && r.height < top.height && r.covers p) = false := by
      apply List.any_eq_false.mpr
      intro r rMem crossing
      simp only [Bool.and_eq_true] at crossing
      obtain ⟨c, eq, fromLeft, toRight⟩ :=
        drawn_run_live layout.order rMem crossing.2 separate atI location decoded extents
      have higher : height (gapRun word data.bl) < height c := by
        rw [← bottomWall, ← bottomH, ← eq]
        exact of_decide_eq_true crossing.1.1
      have lower : height c < height (gapRun word data.tl) := by
        rw [← topWall, ← topH, ← eq]
        exact of_decide_eq_true crossing.1.2
      exact noBetween c fromLeft toRight ⟨higher, lower⟩
    simp only [visible, show layout.x (markerPoint a) = p from rfl, show drawWord layout.x height = runs from rfl,
      lower, decide_true, coverTop, clear, Bool.not_false, Bool.and_self]

theorem predecessor_is_finite {height : RunIndex word → Nat}
    {last : Nat} {stations : Fin last ≃ {s // IsStation word s}}
    {pieces : List (GapInterval (SlabWall word))} (recorded : RecordsLinks (t := t) stations pieces)
    {patch : Fin last → StationPatch word} (fits : ∀ j : Fin last, (patch j).FitsIntervals pieces j.val)
    (initial : (GapInterval.atSlab pieces 0).Perm [(.bottom, .top)])
    {left right : RunIndex word → Nat} (extents : StationPatch.RunExtents patch left right)
    (bounded : ∀ a, height a < (runNumber word word.length + 1) ^ 2)
    (increasing : ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ GapInterval.atSlab pieces i → height a < height b)
    {i : Nat} (bound : i ≤ last) {low high : RunIndex word}
    (inLow : left low ≤ i ∧ i ≤ right low) (inHigh : left high ≤ i ∧ i ≤ right high)
    (below : height low < height high) :
    ∃ r, (.run r, .run high) ∈ GapInterval.atSlab pieces i := by
  have moves (j : Nat) (hj : j < last) := (fits ⟨j, hj⟩).move.1
  obtain ⟨orders, _, ordered, _⟩ :=
    SlabSweep.exists_orders (GapInterval.atSlab pieces) last
      (first := [.bottom, .top]) initial.symm (by simp) (by simp) moves
  have occupied := (extents.fits_and_occurs initial (fun j => (fits j).toIntervalEnds)).2
  have available (a : RunIndex word) (live : left a ≤ i ∧ i ≤ right a) : .run a ∈ orders i :=
    (mem_order_iff (ordered i bound).2.1 (ordered i bound).2.2 _).mpr ((occupied i bound a).mpr live)
  have direction {e : SlabWall word × SlabWall word} (mem : e ∈ GapInterval.atSlab pieces i) :
      e.1 ≠ .top ∧ e.2 ≠ .bottom := by
    obtain ⟨p, listed, _, _, walls⟩ := GapInterval.mem_atSlab_iff.mp mem
    obtain ⟨a, _, _, _, _, _, atA, _⟩ := recorded.link_of_interval p listed
    rw [← walls, atA, Slot.gapEnd_walls]
    exact a.mouth.slabGap_orientation
  let rank : SlabWall word → Nat
    | .bottom => 0
    | .run a => height a + 1
    | .top => (runNumber word word.length + 1) ^ 2 + 1
  have rank_increases (e : SlabWall word × SlabWall word) (given : e ∈ gaps (orders i)) :
      rank e.1 < rank e.2 := by
    have mem := (ordered i bound).2.2.mem_iff.mp given
    obtain ⟨lo, hi⟩ := direction mem
    obtain ⟨a, b⟩ := e
    cases a <;> cases b <;> simp [rank] at lo hi ⊢
    · next a b => exact increasing i bound a b mem
    · next a => exact bounded a
  obtain ⟨prev, edge, rankBound⟩ := incoming_gap_of_lower_wall rank rank_increases
    (available low inLow) (available high inHigh) (Nat.succ_lt_succ below)
  have preceding := (ordered i bound).2.2.mem_iff.mp edge
  cases prev with
  | bottom => exact (Nat.not_succ_le_zero _ rankBound).elim
  | top => exact ((direction preceding).1 rfl).elim
  | run r => exact ⟨r, preceding⟩

private theorem finite_link_of_run_gap {last : Nat} {stations : Fin last ≃ {s // IsStation word s}}
    {pieces : List (GapInterval (SlabWall word))} (recorded : RecordsLinks (t := t) stations pieces)
    {a b : RunIndex word} {i : Nat} (mem : (.run a, .run b) ∈ GapInterval.atSlab pieces i) :
    ∃ link : FiniteLink t, ∃ lo hi lo' hi' : Fin (word.length + 1),
      link.val.left.mouth.lower = some lo ∧ link.val.left.mouth.upper = some hi ∧
      link.val.right.mouth.lower = some lo' ∧ link.val.right.mouth.upper = some hi' ∧
      gapRun word lo = a ∧ gapRun word hi = b ∧
      (link.val.left.gapEnd (stationPosition stations) last).position ≤ i ∧
      i < (link.val.right.gapEnd (stationPosition stations) last).position := by
  obtain ⟨p, listed, began, ends, walls⟩ := GapInterval.mem_atSlab_iff.mp mem
  obtain ⟨s, u, link, dir, began', ends', sWalls, uWalls⟩ := recorded.link_of_interval p listed
  rw [Slot.gapEnd_walls] at sWalls uWalls
  obtain ⟨lo, hi, leftLower, leftUpper, eqLow, eqHigh⟩ := Mouth.slabGap_finite (sWalls.symm.trans walls)
  obtain ⟨lo', hi', rightLower, rightUpper, _, _⟩ := Mouth.slabGap_finite (uWalls.symm.trans walls)
  let oriented : FacingLink t := ⟨(s, u), link, (Slot.gapEnd_rightward _ _ _).symm.trans dir⟩
  have finite : oriented.left.mouth.upper.isSome = true ∧ oriented.left.mouth.lower.isSome = true := by
    change s.mouth.upper.isSome = true ∧ s.mouth.lower.isSome = true
    simp [leftUpper, leftLower]
  exact ⟨⟨oriented, finite⟩, lo, hi, lo', hi', leftLower, leftUpper,
    rightLower, rightUpper, eqLow, eqHigh, began' ▸ began, ends' ▸ ends⟩
private theorem visible_bottom_height_unique {runs : List Run} {top a b : Run} {p : Nat}
    (aMem : a ∈ runs) (bMem : b ∈ runs) (aCovers : a.covers p = true) (bCovers : b.covers p = true)
    (seesA : visible runs a top p = true) (seesB : visible runs b top p = true) : a.height = b.height := by
  have below (r : Run) (see : visible runs r top p = true) : r.height < top.height := by
    simp only [visible, Bool.and_eq_true] at see
    exact of_decide_eq_true see.1.1
  have noIntermediate (l r : Run) (see : visible runs l top p = true) (mem : r ∈ runs) (covers : r.covers p = true)
      (aboveL : l.height < r.height) (belowTop : r.height < top.height) : False := by
    have bad : (runs.any fun s => l.height < s.height && s.height < top.height && s.covers p) = true :=
      List.any_eq_true.mpr ⟨r, mem, by simp [aboveL, belowTop, covers]⟩
    simp [visible, bad] at see
  rcases lt_trichotomy a.height b.height with lt | eq | gt
  · exact (noIntermediate a b seesA bMem bCovers lt (below b seesB)).elim
  · exact eq
  · exact (noIntermediate b a seesB aMem aCovers gt (below a seesA)).elim

/-- Every ray with a run below it is matched on the first such run.
The sweep provides its lower gap, and the indexed upper slice contains
the ray because its abscissa is strictly between the gap's stations. -/
theorem HorizontalLayout.matchesVisibleRays_of_sweep
    {valid : HiddenTree.ValidTree (searchOracles word exterior caps) t} (layout : HorizontalLayout valid)
    {height : RunIndex word → Nat} (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    (injective : Function.Injective height) (bounded : ∀ a, height a < (runNumber word word.length + 1) ^ 2)
    {last : Nat} {stations : Fin last ≃ {s // IsStation word s}}
    (sorted : StrictMono fun i => layout.x (stations i).val)
    {cuts : Fin last → GluingCandidate word.length} (location : ∀ i, (cuts i).station = (stations i).val)
    {patch : Fin last → StationPatch word} (decoded : ∀ i, stationPatch word (cuts i) = some (patch i))
    {pieces : List (GapInterval (SlabWall word))} (recorded : RecordsLinks (t := t) stations pieces)
    (initial : (GapInterval.atSlab pieces 0).Perm [(.bottom, .top)])
    (fits : ∀ i : Fin last, (patch i).FitsIntervals pieces i.val)
    {left right : RunIndex word → Nat} (extents : StationPatch.RunExtents patch left right)
    (adjacency : ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ GapInterval.atSlab pieces i →
      height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c → ¬ (height a < height c ∧ height c < height b)) :
    MatchesVisibleRays (drawWord layout.x height) := by
  intro top topMem mark marked bottom bottomMem bottomCovers seen
  obtain ⟨j, color, ray, topHeight, rfl⟩ := drawWord_mark_origin layout.order heightOrder topMem marked
  let p := layout.x (markerPoint j)
  have topOrdered := (drawWord_localGeometry layout.order heightOrder).2.1 _ topMem
  have bottomLt : bottom.height < top.height := by
    simp only [visible, Bool.and_eq_true] at seen
    exact of_decide_eq_true seen.1.1
  have separate (s : WordPoint word) (hs : IsStation word s) : layout.x s ≠ p := fun eq =>
    markerPoint_not_station (by simp [ray]) (layout.separates_stations hs eq ▸ hs)
  have topInside := top.mark_inside topOrdered marked
  obtain ⟨g, _, _, topEnd⟩ := drawWord_run_span layout.order topMem
  have notPast : ∃ s, IsStation word s ∧ p < layout.x s :=
    ⟨_, (runRightPoint g).property, topEnd ▸ topInside.2⟩
  obtain ⟨i, atI⟩ := exists_slab_of_abscissa sorted separate notPast
  have topCovers : top.covers p = true := by simp [Run.covers, topInside.1.le, topInside.2.le, p]
  obtain ⟨a, aHeight, aLive⟩ :=
    drawn_run_live layout.order topMem topCovers separate atI location decoded extents
  obtain ⟨b, bHeight, bLive⟩ :=
    drawn_run_live layout.order bottomMem bottomCovers separate atI location decoded extents
  have heightLt : height b < height a := by simpa only [aHeight, bHeight] using bottomLt
  have aEq := injective (aHeight.symm.trans topHeight)
  obtain ⟨c, gap⟩ := predecessor_is_finite recorded fits initial extents bounded
    (fun i hi a b mem => (adjacency i hi a b mem).1) i.isLt.le bLive aLive heightLt
  obtain ⟨link, low, hi, low', hi', lowWall, highWall, lowWall', highWall', _, aWall, sRank, uRank⟩ :=
    finite_link_of_run_gap recorded gap
  let data := link.indexedMatch valid
  have highGap : data.tl = hi := Option.some.inj (data.topLeft.symm.trans highWall)
  obtain ⟨s, atS, _⟩ := link.val.left.wall_bound layout.order false data.topLeft
  obtain ⟨u, atU, _⟩ := link.val.right.wall_bound layout.order false data.topRight
  rw [Slot.gapEnd_position atS] at sRank
  rw [Slot.gapEnd_position atU] at uRank
  have inSlice : j ∈ sliceIndices word data.tl data.tr :=
    link.val.mem_wall_slice valid layout.order false data.topLeft data.topRight atS atU (by simp [ray])
      (by rw [highGap, aWall, aEq]) ((atI s).1.mp sRank) ((atI u).2.mp uRank)
  obtain ⟨k, selected⟩ := data.matching.exists_lower inSlice
  obtain ⟨top', topMem', bottom', bottomMem', color', ray', topHeight', _, _, bottomMark', sees'⟩ :=
    layout.visible_match_in_sweep heightOrder sorted location decoded recorded extents adjacency link selected
  have sameTop := drawWord_run_eq_of_height injective topMem topMem' (topHeight.trans topHeight'.symm)
  subst top'
  have same := Option.some.inj (ray'.symm.trans ray)
  subst color'
  have bottomInside := bottom'.mark_inside ((drawWord_localGeometry layout.order heightOrder).2.1 _ bottomMem') bottomMark'
  have bottomCovers' : bottom'.covers p = true := by simp [Run.covers, bottomInside.1.le, bottomInside.2.le, p]
  have sameHeight := visible_bottom_height_unique bottomMem bottomMem' bottomCovers bottomCovers' seen sees'
  exact (drawWord_run_eq_of_height injective bottomMem bottomMem' sameHeight).symm ▸ bottomMark'

/-- Compatible horizontal coordinates give a simple centerline with
matching rays for an accepted word. -/
theorem HorizontalLayout.exists_simpleCenterline_matchingRays
    {valid : HiddenTree.ValidTree (searchOracles word exterior caps) t} (layout : HorizontalLayout valid) :
    ∃ height : RunIndex word → Nat, Function.Injective height ∧
      (∀ a, height a < (runNumber word word.length + 1) ^ 2) ∧
      (∀ a b, Vertical.Below t a b → height a < height b) ∧
      RayDiagram.word (drawWord layout.x height) = word ∧
      simpleCenterline (drawWord layout.x height) = true ∧ matchingRays (drawWord layout.x height) = true := by
  obtain ⟨_, stationAt, sorted⟩ := exists_sorted_stations valid
    (fun _ hs _ _ same => layout.separates_stations hs same)
  obtain ⟨pieces, patch, left, right, height, decoded, fits, extents, initial, injective, bounded,
    below, recorded, adjacent⟩ := exists_height_sweep valid layout.order stationAt sorted
  let stations := stationAt.trans (acceptedStationEquiv caps valid)
  let cuts i := ((Prepared.all word exterior).get (stationAt i).val).state.gluing
  have clear := connectors_clear_of_sweep layout.order below (fun hs eq => layout.separates_stations hs eq)
    (stations := stations) sorted (cuts := cuts) (fun _ => rfl) decoded fits extents adjacent
  have matched := layout.matchesVisibleRays_of_sweep below injective bounded
    (stations := stations) sorted (cuts := cuts) (fun _ => rfl) decoded recorded initial fits extents adjacent
  exact ⟨height, injective, bounded, below, word_drawWord layout.order below,
    (simpleCenterline_drawWord_iff layout.order below injective (fun hs eq => layout.separates_stations hs eq)).mpr clear,
    (matchingRays_iff_visible _ (drawWord_localGeometry layout.order below).2.1).mpr matched⟩

end MapFolding.GluingCandidate.AcceptedGap
