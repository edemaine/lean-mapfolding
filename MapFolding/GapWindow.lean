import MapFolding.RayVisibility
import MapFolding.DiagramTransition

/-! A sweep interval below a finite run is a geometric strip in the
reconstructed centerline. Its upper and lower bounds retain the checked
mouths and indexed wall slices. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open RayDiagram SlabSweep RayMatching

variable {w : List Junction} {exterior : WordPoint w}
variable {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
variable {valid : HiddenTree.ValidTree (searchOracles w exterior caps) t}
variable {x : WordPoint w → Nat}

/-- A gap below a finite run, with its two station cuts and its drawn
upper run. -/
structure GapWindow (sweep : HeightSweep valid x) (p : GapInterval (SlabWall w)) (a : RunIndex w) where
  member : p ∈ sweep.pieces
  upper : p.walls.2 = .run a
  link : FacingLink t
  start : {s // IsStation w s}
  finish : {s // IsStation w s}
  leftStation : link.left.station? = some start
  rightStation : link.right.station? = some finish
  began : p.left = stationPosition sweep.stations start.val
  ends : p.right = stationPosition sweep.stations finish.val
  leftWalls : p.walls = link.left.mouth.slabGap
  rightWalls : p.walls = link.right.mouth.slabGap
  topLeft : Fin (w.length + 1)
  topRight : Fin (w.length + 1)
  readTopLeft : link.left.mouth.upper = some topLeft
  readTopRight : link.right.mouth.upper = some topRight
  topRunLeft : gapRun w topLeft = a
  topRunRight : gapRun w topRight = a
  top : Run
  topMem : top ∈ drawWord x sweep.height
  topHeight : top.height = sweep.height a
  topBoundLeft : top.left = x (runLeftPoint topLeft).val
  topBoundRight : top.right = x (runRightPoint topRight).val

namespace GapWindow

variable {sweep : HeightSweep valid x} {p : GapInterval (SlabWall w)} {a : RunIndex w}

/-- Recover the two checked stations and the actual drawn upper run
of a gap with a finite upper wall. -/
theorem exists_window (order : ∀ s u, Horizontal.Before t s u → x s < x u)
    (member : p ∈ sweep.pieces) (upper : p.walls.2 = .run a) : Nonempty (GapWindow sweep p a) := by
  obtain ⟨l, r, checked, direction, began, ends, leftWalls, rightWalls⟩ :=
    sweep.recorded.link_of_interval p member
  rw [Slot.gapEnd_walls] at leftWalls rightWalls
  obtain ⟨g, readG, atG⟩ := Mouth.slabGap_upper ((congrArg Prod.snd leftWalls).symm.trans upper)
  obtain ⟨h, readH, atH⟩ := Mouth.slabGap_upper ((congrArg Prod.snd rightWalls).symm.trans upper)
  obtain ⟨s, leftStation, _⟩ := l.wall_bound order false readG
  obtain ⟨u, rightStation, _⟩ := r.wall_bound order false readH
  rw [Slot.gapEnd_position leftStation] at began
  rw [Slot.gapEnd_position rightStation] at ends
  let link : FacingLink t := ⟨(l, r), checked, (Slot.gapEnd_rightward _ _ _).symm.trans direction⟩
  obtain ⟨top, topMem, heightEq, spanLeft, spanRight⟩ := drawWord_run_of_gap order sweep.injective g
  have same := (run_endpoints_eq (atG.trans atH.symm)).2
  exact ⟨⟨member, upper, link, s, u, leftStation, rightStation, began, ends, leftWalls, rightWalls, g, h, readG,
    readH, atG, atH, top, topMem, heightEq.trans (congrArg sweep.height atG), spanLeft,
    spanRight.trans (congrArg (fun s => x s.val) same)⟩⟩

variable (window : GapWindow sweep p a)

theorem positive : x window.start.val < x window.finish.val := by
  have lt := p.positive
  rw [window.began, window.ends, stationPosition_of_station, stationPosition_of_station] at lt
  have ordered : sweep.stations.symm window.start < sweep.stations.symm window.finish := Nat.lt_of_succ_lt_succ lt
  have sorted := sweep.sorted ordered
  change x (sweep.stations (sweep.stations.symm window.start)).val <
    x (sweep.stations (sweep.stations.symm window.finish)).val at sorted
  simpa only [sweep.stations.apply_symm_apply] using sorted

theorem top_bounds (order : ∀ s u, Horizontal.Before t s u → x s < x u) :
    window.top.left ≤ x window.start.val ∧ x window.finish.val ≤ window.top.right := by
  obtain ⟨s, atS, lo, _⟩ := window.link.left.wall_in_run_span order false window.readTopLeft
  obtain ⟨u, atU, _, hi⟩ := window.link.right.wall_in_run_span order false window.readTopRight
  cases Option.some.inj (atS.symm.trans window.leftStation)
  cases Option.some.inj (atU.symm.trans window.rightStation)
  exact ⟨window.topBoundLeft.symm ▸ lo, window.topBoundRight.symm ▸ hi⟩

theorem live_at {z : Nat} {i : Fin sweep.last} (slab : SlabAt sweep.stations x z i)
    (lo : x window.start.val ≤ z) (hi : z < x window.finish.val) :
    p.walls ∈ GapInterval.atSlab sweep.pieces i.val :=
  GapInterval.walls_mem_atSlab window.member (window.began ▸ (slab window.start).mpr lo)
    (window.ends ▸ (slab.after window.finish).mpr hi)

end GapWindow

namespace HeightSweep

variable (sweep : HeightSweep valid x)

theorem ordered_gaps {i : Nat} (bound : i ≤ sweep.last) :
    ∃ walls : List (SlabWall w), walls.Nodup ∧ (gaps walls).Perm (GapInterval.atSlab sweep.pieces i) := by
  have steps (j : Nat) (hj : j < sweep.last) := (sweep.fits ⟨j, hj⟩).move.1
  obtain ⟨orders, _, valid, _⟩ := SlabSweep.exists_orders (GapInterval.atSlab sweep.pieces)
    sweep.last (first := [.bottom, .top]) sweep.initial.symm (by simp) (by simp) steps
  exact ⟨orders i, (valid i bound).1, (valid i bound).2.2⟩

theorem lower_wall_unique {i : Nat} (bound : i ≤ sweep.last) {a b c : SlabWall w}
    (ac : (a, c) ∈ GapInterval.atSlab sweep.pieces i) (bc : (b, c) ∈ GapInterval.atSlab sweep.pieces i) : a = b := by
  obtain ⟨_, nodup, reads⟩ := sweep.ordered_gaps bound
  exact SlabSweep.lower_wall_unique nodup (reads.mem_iff.mpr ac) (reads.mem_iff.mpr bc)

theorem piece_unique_below {i : Nat} (bound : i ≤ sweep.last) {p q : GapInterval (SlabWall w)}
    (pMem : p ∈ sweep.pieces) (qMem : q ∈ sweep.pieces)
    (pLive : p.left ≤ i ∧ i < p.right) (qLive : q.left ≤ i ∧ i < q.right)
    (sameTop : p.walls.2 = q.walls.2) : p = q := by
  obtain ⟨_, distinct, reads⟩ := sweep.ordered_gaps bound
  have nd := (reads.map Prod.snd).nodup_iff.mp (gap_uppers_nodup distinct)
  let live := sweep.pieces.filter fun piece => decide (piece.left ≤ i ∧ i < piece.right)
  let top := fun piece : GapInterval (SlabWall w) => piece.walls.2
  have unique : (live.map top).Nodup := by
    rw [GapInterval.atSlab, List.map_map] at nd
    exact nd
  have inj := (List.nodup_map_iff_inj_on (f := top) (unique.of_map top)).mp unique
  exact inj p (List.mem_filter.mpr ⟨pMem, by simp [pLive]⟩) q
    (List.mem_filter.mpr ⟨qMem, by simp [qLive]⟩) sameTop

/-- An active run has a unique live interval below it. -/
theorem piece_below {i : Nat} (bound : i ≤ sweep.last) (a : RunIndex w)
    (live : sweep.left a ≤ i ∧ i ≤ sweep.right a) :
    ∃ p ∈ sweep.pieces, p.left ≤ i ∧ i < p.right ∧ p.walls.2 = .run a := by
  obtain ⟨_, distinct, reads⟩ := sweep.ordered_gaps bound
  have count := sweep.extents.endpoint_count sweep.initial (fun j => (sweep.fits j).toIntervalEnds) a i bound
  rw [← endpointCount_perm _ reads, ite_eq_left live] at count
  obtain ⟨b, edge⟩ := incoming_of_endpointCount_two distinct count
  obtain ⟨p, listed, lo, hi, eq⟩ := GapInterval.mem_atSlab_iff.mp (reads.mem_iff.mp edge)
  exact ⟨p, listed, lo, hi, congrArg Prod.snd eq⟩

theorem covered_run_live (order : ∀ s u, Horizontal.Before t s u → x s < x u)
    {r : Run} (member : r ∈ drawWord x sweep.height) {z : Nat} (lo : r.left ≤ z) (hi : z < r.right)
    {i : Fin sweep.last} (slab : SlabAt sweep.stations x z i) :
    ∃ c, r.height = sweep.height c ∧ sweep.left c ≤ i.val ∧ i.val ≤ sweep.right c := by
  obtain ⟨g, eq, start, finish⟩ := drawWord_run_span order member
  rw [start] at lo
  rw [finish] at hi
  exact ⟨_, eq, (slab.run_active (cuts := fun j => ((Prepared.all w exterior).get (sweep.stationAt j).val).state.gluing)
    (fun _ => rfl) sweep.decoded sweep.extents g).mpr ⟨lo, hi⟩⟩

end HeightSweep

namespace GapWindow

variable {sweep : HeightSweep valid x} {p : GapInterval (SlabWall w)} {a : RunIndex w}
variable (window : GapWindow sweep p a)

/-- A finite gap is a facing strip over its entire window, including
the unit intervals that start at an intermediate station. -/
theorem facing (order : ∀ s u, Horizontal.Before t s u → x s < x u)
    {b : RunIndex w} (lower : p.walls.1 = .run b) :
    ∃ bottom, bottom.height = sweep.height b ∧
      Facing (drawWord x sweep.height) window.top bottom (x window.start.val) (x window.finish.val) := by
  have walls : p.walls = (.run b, .run a) := Prod.ext lower window.upper
  obtain ⟨lo, _, loRead, _, loRun, _⟩ := Mouth.slabGap_finite (window.leftWalls.symm.trans walls)
  obtain ⟨hi, _, hiRead, _, hiRun, _⟩ := Mouth.slabGap_finite (window.rightWalls.symm.trans walls)
  obtain ⟨s, leftPoint, leftBound, _⟩ := window.link.left.wall_in_run_span order true loRead
  obtain ⟨u, rightPoint, _, rightBound⟩ := window.link.right.wall_in_run_span order true hiRead
  have atStart := Option.some.inj (leftPoint.symm.trans window.leftStation)
  have atFinish := Option.some.inj (rightPoint.symm.trans window.rightStation)
  obtain ⟨bottom, mem, h, start, finish⟩ := drawWord_run_of_gap order sweep.injective lo
  obtain ⟨_, sameRight⟩ := run_endpoints_eq (loRun.trans hiRun.symm)
  obtain ⟨topLeft, topRight⟩ := window.top_bounds order
  have gapLive (z : Nat) (lo : x window.start.val ≤ z) (hi : z < x window.finish.val) :
      ∃ i : Fin sweep.last, SlabAt sweep.stations x z i ∧ (.run b, .run a) ∈ GapInterval.atSlab sweep.pieces i.val := by
    obtain ⟨i, slab⟩ := exists_slab_at (stations := sweep.stations) sweep.sorted ⟨_, window.finish.property, hi⟩
    exact ⟨i, slab, walls ▸ window.live_at slab lo hi⟩
  obtain ⟨i, _, gap⟩ := gapLive (x window.start.val) (Nat.le_refl _) window.positive
  have heightLt := (sweep.adjacent _ i.isLt.le b a gap).1
  have bHeight := h.trans (congrArg sweep.height loRun)
  refine ⟨bottom, bHeight, ⟨window.topMem, mem, ?_, topLeft, topRight, ?_, ?_, ?_⟩⟩
  · rwa [bHeight, window.topHeight]
  · rwa [start, ← atStart]
  · rwa [finish, sameRight, ← atFinish]
  · intro r rMem above below z zl zr
    apply Bool.eq_false_iff.mpr
    intro covers
    simp only [Run.covers, Bool.and_eq_true] at covers
    obtain ⟨g, _, rLeft, rRight⟩ := drawWord_run_span order rMem
    have positive : r.left < r.right := by rw [rLeft, rRight]; exact runEndpoints_ordered order g
    have leftOf : r.left ≤ z := of_decide_eq_true covers.1
    have rightOf : z ≤ r.right := of_decide_eq_true covers.2
    have overlap : ∃ point : Nat, x window.start.val ≤ point ∧ point < x window.finish.val ∧
        r.left ≤ point ∧ point < r.right := by
      by_cases right : z < r.right
      · exact ⟨z, zl.le, zr, leftOf, right⟩
      · exact ⟨z - 1, by omega, by omega, by omega, by omega⟩
    obtain ⟨point, sl, sr, rl, rr⟩ := overlap
    obtain ⟨i, slab, gap⟩ := gapLive point sl sr
    obtain ⟨c, h, active⟩ := sweep.covered_run_live order rMem rl rr slab
    exact (sweep.adjacent _ i.isLt.le b a gap).2 c active.1 active.2
      ⟨by simpa only [bHeight, h] using above, by simpa only [window.topHeight, h] using below⟩

/-- A gap with no lower wall is exposed throughout its half-open window. -/
theorem exposed (order : ∀ s u, Horizontal.Before t s u → x s < x u)
    (lower : p.walls.1 = .bottom) :
    ExposedBelow (drawWord x sweep.height) window.top (x window.start.val) (x window.finish.val) := by
  obtain ⟨topLeft, topRight⟩ := window.top_bounds order
  refine ⟨window.topMem, topLeft, topRight, ?_⟩
  rintro low mem lt z zl zr ⟨lo, hi⟩
  obtain ⟨i, slab⟩ := exists_slab_at (stations := sweep.stations) sweep.sorted ⟨_, window.finish.property, zr⟩
  have walls : p.walls = (.bottom, .run a) := Prod.ext lower window.upper
  have live := walls ▸ window.live_at slab zl zr
  obtain ⟨b, h, active⟩ := sweep.covered_run_live order mem lo hi slab
  have occ := (sweep.extents.fits_and_occurs sweep.initial (fun j => (sweep.fits j).toIntervalEnds)).2
  have topLive := (occ _ i.isLt.le a).mp ⟨_, live, Or.inr rfl⟩
  obtain ⟨_, finite⟩ := predecessor_is_finite sweep.recorded sweep.fits sweep.initial sweep.extents sweep.bounded
    (fun i hi a b mem => (sweep.adjacent i hi a b mem).1) i.isLt.le active topLive
    (by simpa only [h, window.topHeight] using lt)
  have impossible := sweep.lower_wall_unique i.isLt.le live finite
  cases impossible

end GapWindow

end MapFolding.GluingCandidate.AcceptedGap
