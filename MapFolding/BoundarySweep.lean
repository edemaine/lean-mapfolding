import MapFolding.StripAdjacency

/-! The two walls traced by the sweep correspond to intervals of the
opened boundary. No contact from another station lies strictly inside
one of these wall intervals. -/

namespace MapFolding.GluingCandidate

/-- The point of a marker gap on a physical side of its run, before
opening the boundary. The upper side follows increasing horizontal
coordinates on the boundary, and the lower side decreasing ones. -/
def gapOnBoundary (word : List Junction) (p : Fin (word.length + 1)) (above : Bool) : Nat :=
  onFace word.length (2 * p.val + 1) (if above then goingRight word p.val else !goingRight word p.val)

theorem gapOnBoundary_bounds (word : List Junction) (p : Fin (word.length + 1)) (above : Bool) :
    gapOnBoundary word p above < 4 * (word.length + 1) ∧ gapOnBoundary word p above % 2 = 1 :=
  gapOnFace_bounds p _

/-- Rotation preserves the order of two boundary coordinates when
the opening lies outside their interval and is distinct from both. -/
theorem rotated_le_iff {period origin a b : Nat} (originBound : origin < period) (neA : origin ≠ a) (neB : origin ≠ b)
    (outside : origin ∉ Set.uIoo a b) :
    rotated period origin a ≤ rotated period origin b ↔ a ≤ b := by
  simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at outside
  unfold rotated
  split <;> split <;> omega

/-- If the origin does not cut an interval, opening preserves its strict
interior and preserves any ties among its endpoints. -/
theorem rotated_uIoo_iff {period origin a b c : Nat} (ha : a ≤ period) (hb : b ≤ period)
    (hc : c ≤ period) (ho : origin < period) (oa : origin ≠ a) (ob : origin ≠ b)
    (outside : origin ∉ Set.uIoo a b) :
    rotated period origin c ∈ Set.uIoo (rotated period origin a) (rotated period origin b) ↔
      c ∈ Set.uIoo a b := by
  simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at outside ⊢
  unfold rotated
  split <;> split <;> split <;> omega

/-- The duplicate coordinate at the end of the circle opens to the
same point as zero unless it is the origin of the opening. -/
theorem rotated_mod_of_ne {period origin k : Nat} (originBound : origin < period)
    (bound : k ≤ period) (different : k % period ≠ origin) :
    rotated period origin (k % period) = rotated period origin k := by
  by_cases h : k < period
  · rw [Nat.mod_eq_of_lt h]
  · have eq : k = period := by omega
    subst k
    simp only [Nat.mod_self] at different ⊢
    have pos : 0 < origin := by omega
    simp [rotated, pos, Nat.not_lt_of_ge originBound.le]

/-- A point between two points of one boundary face must lie on the same
face and between their traversal coordinates. -/
theorem onFace_between {n a b c : Nat} {f g : Bool}
    (ha : a ≤ 2 * (n + 1)) (hb : b ≤ 2 * (n + 1)) (hc : c ≤ 2 * (n + 1))
    (interior : onFace n c g ∈ Set.uIoo (onFace n a f) (onFace n b f)) :
    f = g ∧ c ∈ Set.uIoo a b := by
  cases f <;> cases g <;>
    simp [onFace, Set.uIoo_eq_union] at interior ⊢ <;> omega

private theorem OpenCut.cut_inside {c : OpenCut} {cut : BoundaryCut}
    (sorted : c.boundaryCut = some cut) {lo hi : Nat}
    (station : lo < c.station ∧ c.station < hi) (upper : lo < c.upper ∧ c.upper < hi)
    (lower : lo < c.lower ∧ c.lower < hi) : lo < cut.first ∧ cut.last < hi := by
  dsimp only [OpenCut.boundaryCut] at sorted
  split at sorted
  · cases sorted
    exact ⟨Nat.lt_min.mpr ⟨station.1, Nat.lt_min.mpr ⟨upper.1, lower.1⟩⟩,
      Nat.max_lt.mpr ⟨station.2, Nat.max_lt.mpr ⟨upper.2, lower.2⟩⟩⟩
  · contradiction

/-- The opening and any other prepared cut are mutually separated. The
opening uses its upper arc, and the other cut uses the arc through zero. -/
theorem separation_opening_pair {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior) {v u : Fin vertices}
    (root : (candidate v).candidate.station = exterior)
    (other : (candidate u).candidate.station ≠ exterior) :
    (separation candidate).portOf v u = some 1 ∧ (separation candidate).portOf u v = some 2 := by
  let high := 4 * (word.length + 1) + 2 * (word.length + 2)
  have highBound : 1 < high := by dsimp [high]; omega
  have rootCoords := ExteriorCandidate.openContacts_at_opening (candidate v).contacts_eq root
  have rootCut := (candidate v).cut_eq
  rw [rootCoords] at rootCut
  have sorted : (OpenCut.mk 1 high 0).boundaryCut = some ⟨0, 1, high, by decide, highBound⟩ := by
    simp [OpenCut.boundaryCut, Nat.le_of_lt highBound, highBound]
  change (OpenCut.mk 1 high 0).boundaryCut = _ at rootCut
  rw [sorted] at rootCut
  have rootEq := (Option.some.inj rootCut).symm
  obtain ⟨station, upper, lower⟩ := ExteriorCandidate.openContacts_other_bounds (candidate u).contacts_eq other
  obtain ⟨first, last⟩ := OpenCut.cut_inside (candidate u).cut_eq station upper lower
  have ordered := (candidate u).cut.first_lt_middle
  have ordered' := (candidate u).cut.middle_lt_last
  constructor
  · change (BoundaryCut.stationSeparation _ _).portOf v u = some _
    exact BoundaryCut.stationSeparation_eq_some.mpr (by
      simp [rootEq, BoundaryCut.InPort, BoundaryCut.Arc, BoundaryCut.Interior]
      omega)
  · change (BoundaryCut.stationSeparation _ _).portOf u v = some _
    exact BoundaryCut.stationSeparation_eq_some.mpr (by
      simp [rootEq, rootCoords, BoundaryCut.InPort, BoundaryCut.Arc, BoundaryCut.Interior]
      dsimp [high] at *
      omega)

/-- On the upper face of its supporting run a wall contact is the
station's lower contact. On the lower face it is the upper contact. -/
def OpenCut.wallContact (c : OpenCut) (above : Bool) : Nat :=
  if above then c.lower else c.upper

end MapFolding.GluingCandidate

namespace MapFolding.RayDiagram

open GluingCandidate

theorem gapOnBoundary_order {runs : List Run} {r : Run} (valid : check runs = true) (mem : r ∈ runs)
    {left right : Nat} (order : left ≤ right) {a b : Fin ((word runs).length + 1)}
    (ga : gapIndex r left runs = some a.val) (gb : gapIndex r right runs = some b.val)
    (above : Bool) :
    if above then gapOnBoundary (word runs) a above ≤ gapOnBoundary (word runs) b above
    else gapOnBoundary (word runs) b above ≤ gapOnBoundary (word runs) a above := by
  have da := goingRight_of_gapIndex valid mem ga
  have db := goingRight_of_gapIndex valid mem gb
  have gapOrder := gapIndex_order valid mem order ga gb
  cases above <;> cases d : r.forward <;>
    simp [gapOnBoundary, onFace, da, db, d] at gapOrder ⊢ <;> omega

/-- Even the origin of the opening cannot be strictly between two gap
coordinates on the same side of one run. -/
theorem station_notMem_gapOnBoundary {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {left right : Nat} {a b : Fin ((word runs).length + 1)}
    (ga : gapIndex r left runs = some a.val) (gb : gapIndex r right runs = some b.val)
    (above : Bool) {s : Fin ((word runs).length + 2)} {c : Nat}
    (station : stationOnBoundary (word runs) s = some c) :
    c ∉ Set.uIoo (gapOnBoundary (word runs) a above) (gapOnBoundary (word runs) b above) := by
  intro inside
  have da := goingRight_of_gapIndex valid mem ga
  have db := goingRight_of_gapIndex valid mem gb
  obtain ⟨g, gc⟩ := stationOnBoundary_onFace station
  rw [gc] at inside
  simp only [gapOnBoundary, da, db] at inside
  have ha := a.isLt
  have hb := b.isLt
  have hs := s.isLt
  obtain ⟨_, order⟩ := onFace_between (by omega : 2 * a.val + 1 ≤ 2 * ((word runs).length + 1))
    (by omega : 2 * b.val + 1 ≤ 2 * ((word runs).length + 1))
    (by omega : 2 * s.val ≤ 2 * ((word runs).length + 1)) inside
  have site := stationOnBoundary_exists.mpr ⟨c, station⟩
  rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo] at order
  rcases order with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact no_station_between_gapIndices valid mem ga gb site (by omega) (by omega)
  · exact no_station_between_gapIndices valid mem gb ga site (by omega) (by omega)

/-- A gap coordinate between two wall contacts belongs to their run and
physical side, and its horizontal coordinate is strictly between theirs. -/
theorem gapOnBoundary_between {runs : List Run} {r t : Run} (valid : check runs = true) (mem : r ∈ runs)
    (tMem : t ∈ runs) {left right x : Nat} (order : left ≤ right)
    {a b c : Fin ((word runs).length + 1)}
    (ga : gapIndex r left runs = some a.val) (gb : gapIndex r right runs = some b.val)
    (gc : gapIndex t x runs = some c.val) (above cAbove : Bool)
    (inside : gapOnBoundary (word runs) c cAbove ∈
      Set.uIoo (gapOnBoundary (word runs) a above) (gapOnBoundary (word runs) b above)) :
    t = r ∧ cAbove = above ∧ left < x ∧ x < right := by
  have da := goingRight_of_gapIndex valid mem ga
  have db := goingRight_of_gapIndex valid mem gb
  have dc := goingRight_of_gapIndex valid tMem gc
  have aBound := a.isLt
  have bBound := b.isLt
  have cBound := c.isLt
  have faces := inside
  simp only [gapOnBoundary, da, db, dc] at faces
  obtain ⟨side, indices⟩ := onFace_between (by omega : 2 * a.val + 1 ≤ 2 * ((word runs).length + 1))
    (by omega : 2 * b.val + 1 ≤ 2 * ((word runs).length + 1))
    (by omega : 2 * c.val + 1 ≤ 2 * ((word runs).length + 1)) faces
  rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo] at indices
  have run : t = r := by
    rcases indices with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · exact (gapIndex_run_of_between ga gb gc (by omega) (by omega)).symm
    · exact (gapIndex_run_of_between gb ga gc (by omega) (by omega)).symm
  subst t
  have sameSide : cAbove = above := by cases above <;> cases cAbove <;> cases d : r.forward <;> simp_all
  subst cAbove
  have orientation := gapOnBoundary_order valid mem order ga gb above
  rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo] at inside
  have afterLeft : left < x := by
    by_contra! other
    have reverse := gapOnBoundary_order valid mem other gc ga above
    cases above <;> simp at orientation reverse <;> omega
  have beforeRight : x < right := by
    by_contra! other
    have reverse := gapOnBoundary_order valid mem other gb gc above
    cases above <;> simp at orientation reverse <;> omega
  exact ⟨rfl, rfl, afterLeft, beforeRight⟩

/-- The opened finite wall interval of a traced strip contains no
intervening encoded contact. Distinct contacts in the same marker gap
can share a coordinate at an endpoint of the interval. -/
theorem GapRange.no_contact_between_finiteWalls {runs : List Run} {top bottom : Option Run}
    {left right : Nat} (range : GapRange runs top bottom left right) (valid : check runs = true)
    {r t : Run} {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) (above contactAbove : Bool)
    (wall : (if above then bottom else top) = some r)
    (contact : (if contactAbove then s.below runs else s.above runs) = some t)
    {a b c : Fin ((word runs).length + 1)} {root : Fin ((word runs).length + 2)} {o : Nat}
    (ga : gapIndex r left runs = some a.val) (gb : gapIndex r right runs = some b.val)
    (gc : gapIndex t s.x runs = some c.val) (origin : stationOnBoundary (word runs) root = some o) :
    rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) c contactAbove) ∉
      Set.uIoo (rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) a above))
        (rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) b above)) := by
  intro opened
  have start := range.gap left (Nat.le_refl _) range.width
  have active : r ∈ activeRuns runs left := by
    cases h : above
    · exact start.top_mem r (by simp [Option.mem_def, ← wall, h])
    · exact start.bottom_mem r (by simp [Option.mem_def, ← wall, h])
  have rm := (mem_activeRuns.mp active).1
  have tm : t ∈ runs := by
    cases h : contactAbove
    · have spec := s.above_spec runs
      simp only [h, Bool.false_eq_true, ↓reduceIte] at contact
      rw [contact] at spec
      exact spec.1
    · have spec := s.below_spec runs
      simp only [h, ↓reduceIte] at contact
      rw [contact] at spec
      exact spec.1
  obtain ⟨originBound, originParity⟩ := stationOnBoundary_bounds origin
  obtain ⟨aBound, aParity⟩ := gapOnBoundary_bounds (word runs) a above
  obtain ⟨bBound, bParity⟩ := gapOnBoundary_bounds (word runs) b above
  have cBound := (gapOnBoundary_bounds (word runs) c contactAbove).1
  have originOutside := station_notMem_gapOnBoundary valid rm ga gb above origin
  have interior := (rotated_uIoo_iff aBound.le bBound.le cBound.le originBound (by omega) (by omega) originOutside).mp opened
  obtain ⟨sameRun, side, lo, hi⟩ :=
    gapOnBoundary_between valid rm tm (Nat.le_of_lt range.width) ga gb gc above contactAbove interior
  subst t
  subst contactAbove
  cases h : above
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at wall contact
    exact range.no_upper_contact valid station lo hi (contact.trans wall.symm)
  · simp only [h, ↓reduceIte] at wall contact
    exact range.no_lower_contact valid station lo hi (contact.trans wall.symm)

/-- A finite wall contact of an opened, encoded station uses the
gap coordinate of the geometric contact. -/
theorem openContacts_wallCoordinate {runs : List Run}
    (p : {p // p ∈ indexedSites runs}) {root : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) root = some o)
    (opened : ExteriorCandidate.openContacts (word runs) root (encodeExteriorSite runs p) = some c)
    (above : Bool) {r : Run}
    (contact : (if above then p.val.1.below runs else p.val.1.above runs) = some r) :
    ∃ g : Fin ((word runs).length + 1), gapIndex r p.val.1.x runs = some g.val ∧
      c.wallContact above = rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) g above) := by
  let encoded := encodeSite runs p
  let gap := if above then encoded.bottomGap else encoded.topGap
  have mem : r ∈ runs := by
    cases h : above
    · have spec := p.val.1.above_spec runs
      simp only [h, Bool.false_eq_true, ↓reduceIte] at contact
      rw [contact] at spec
      exact spec.1
    · have spec := p.val.1.below_spec runs
      simp only [h, ↓reduceIte] at contact
      rw [contact] at spec
      exact spec.1
  have code : gap.map Fin.val = gapIndex r p.val.1.x runs := by
    cases h : above
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at contact
      simpa [gap, h, encoded, contact] using encodeSite_topGap runs p
    · simp only [h, ↓reduceIte] at contact
      simpa [gap, h, encoded, contact] using encodeSite_bottomGap runs p
  obtain ⟨u, hu⟩ := gapIndex_exists mem p.val.1.x
  have finite := ExteriorCandidate.openContacts_finite_coords opened origin
  cases hg : gap with
  | none => simp [hg, hu] at code
  | some g =>
    refine ⟨g, by simpa [hg] using code.symm, ?_⟩
    rcases finite with ⟨up, down⟩
    cases h : above
    · simp only [gap, h, Bool.false_eq_true, ↓reduceIte] at hg
      have position := up g (by simpa [encoded] using hg)
      simpa [OpenCut.wallContact, gapOnBoundary, h] using position
    · simp only [gap, h, ↓reduceIte] at hg
      have position := down g (by simpa [encoded] using hg)
      simpa [OpenCut.wallContact, gapOnBoundary, h] using position

/-- Between two finite contacts on one wall of a traced strip, the opened
boundary has no finite contact of any encoded cut in the strict interior. -/
theorem GapRange.no_openCut_contact_between {runs : List Run} (valid : check runs = true)
    (p q z : {p // p ∈ indexedSites runs}) {top bottom : Option Run}
    (range : GapRange runs top bottom p.val.1.x q.val.1.x)
    {root : Fin ((word runs).length + 2)} {o : Nat} {cp cq cz : OpenCut}
    (origin : stationOnBoundary (word runs) root = some o)
    (hp : ExteriorCandidate.openContacts (word runs) root (encodeExteriorSite runs p) = some cp)
    (hq : ExteriorCandidate.openContacts (word runs) root (encodeExteriorSite runs q) = some cq)
    (hz : ExteriorCandidate.openContacts (word runs) root (encodeExteriorSite runs z) = some cz)
    (above zAbove : Bool) {r t : Run} (wall : (if above then bottom else top) = some r)
    (pWall : (if above then p.val.1.below runs else p.val.1.above runs) = some r)
    (qWall : (if above then q.val.1.below runs else q.val.1.above runs) = some r)
    (contact : (if zAbove then z.val.1.below runs else z.val.1.above runs) = some t) :
    cz.wallContact zAbove ∉ Set.uIoo (cp.wallContact above) (cq.wallContact above) := by
  obtain ⟨a, ga, pa⟩ := openContacts_wallCoordinate p origin hp above pWall
  obtain ⟨b, gb, qb⟩ := openContacts_wallCoordinate q origin hq above qWall
  obtain ⟨c, gc, zc⟩ := openContacts_wallCoordinate z origin hz zAbove contact
  rw [pa, qb, zc]
  exact range.no_contact_between_finiteWalls valid z.property above zAbove wall contact ga gb gc origin

end MapFolding.RayDiagram
