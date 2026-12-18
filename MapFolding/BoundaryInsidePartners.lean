import MapFolding.BoundaryInside

/-! Choosing slots on opposite walls without crossing any inside chord. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary Boundary

private theorem find_right_slot_between_pairs (pairs : Finset (Nat × Nat)) {c d : Nat} (nonempty : c < d)
    (bounds : ∀ p ∈ pairs, c < p.2 ∧ p.2 < d)
    (reversed : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 < q.1 → q.2 < p.2)
    (i : Nat) :
    ∃ j, c ≤ j ∧ j < d ∧ ∀ p ∈ pairs, (p.1 ≤ i ↔ j < p.2) := by
  let suffix := (pairs.filter fun p => i < p.1).image Prod.snd
  let candidates := insert c suffix
  let j := candidates.sup id
  have aboveC : c ≤ j := Finset.le_sup (f := id) (Finset.mem_insert_self _ _)
  have jLt {n : Nat} (base : c < n) (rest : ∀ p ∈ pairs, i < p.1 → p.2 < n) : j < n := by
    apply (Finset.sup_lt_iff (show (⊥ : Nat) < n from Nat.zero_le c |>.trans_lt base)).mpr
    intro k member
    rcases Finset.mem_insert.mp member with rfl | inSuffix
    · exact base
    · obtain ⟨p, selected, rfl⟩ := Finset.mem_image.mp inSuffix
      exact rest p (Finset.mem_filter.mp selected).1 (Finset.mem_filter.mp selected).2
  refine ⟨j, aboveC, jLt nonempty (fun p hp _ => (bounds p hp).2), ?_⟩
  intro p hp
  constructor
  · intro source
    exact jLt (bounds p hp).1 (fun q hq selected => reversed p hp q hq (source.trans_lt selected))
  · intro target
    by_contra! late
    have member : p.2 ∈ candidates := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, late⟩, rfl⟩)
    exact target.not_ge (Finset.le_sup (f := id) member)

private theorem find_left_slot_between_pairs (pairs : Finset (Nat × Nat)) {a b : Nat} (nonempty : a < b)
    (bounds : ∀ p ∈ pairs, a < p.1 ∧ p.1 < b)
    (reversed : ∀ p ∈ pairs, ∀ q ∈ pairs, p.2 < q.2 → q.1 < p.1)
    (j : Nat) :
    ∃ i, a ≤ i ∧ i < b ∧ ∀ p ∈ pairs, (p.1 ≤ i ↔ j < p.2) := by
  let initial := (pairs.filter fun p => j < p.2).image Prod.fst
  let candidates := insert a initial
  let i := candidates.sup id
  have aboveA : a ≤ i := Finset.le_sup (f := id) (Finset.mem_insert_self _ _)
  have iLt {n : Nat} (base : a < n) (rest : ∀ p ∈ pairs, j < p.2 → p.1 < n) : i < n := by
    apply (Finset.sup_lt_iff (show (⊥ : Nat) < n from Nat.zero_le a |>.trans_lt base)).mpr
    intro k member
    rcases Finset.mem_insert.mp member with rfl | inPrefix
    · exact base
    · obtain ⟨p, selected, rfl⟩ := Finset.mem_image.mp inPrefix
      exact rest p (Finset.mem_filter.mp selected).1 (Finset.mem_filter.mp selected).2
  refine ⟨i, aboveA, iLt nonempty (fun p hp _ => (bounds p hp).2), ?_⟩
  intro p hp
  constructor
  · intro source
    by_contra! early
    exact (iLt (bounds p hp).1 (fun q hq selected => reversed p hp q hq (early.trans_lt selected))).not_ge source
  · intro target
    have member : p.1 ∈ candidates := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, target⟩, rfl⟩)
    exact Finset.le_sup (f := id) member

/-- If every chord incident to the interior of either wall joins the
two interiors, and these chords form a matching, each slot of either
wall has a slot on the opposite wall with the same incident face. -/
theorem NoncrossingChords.exists_paired_wall_slots {n : Nat} (page : NoncrossingChords n)
    {a b c d : Fin n} (left : a < b) (middle : b ≤ c) (right : c < d)
    (outer : page.chord a d) (inner : b = c ∨ page.chord b c)
    (crosses : ∀ {x y}, page.chord x y →
      ((a < x ∧ x < b) ∨ (a < y ∧ y < b) ∨ (c < x ∧ x < d) ∨ (c < y ∧ y < d)) →
        (a < x ∧ x < b) ∧ (c < y ∧ y < d))
    (leftUnique : ∀ {x y z}, page.chord x y → page.chord x z →
      a < x → x < b → c < y → y < d → c < z → z < d → y = z)
    (rightUnique : ∀ {x y z}, page.chord x z → page.chord y z →
      a < x → x < b → a < y → y < b → c < z → z < d → x = y)
    (noLeft : ¬ page.chord a b ∧ ¬ page.chord a c)
    (noRight : ¬ page.chord b d ∧ ¬ page.chord c d) :
    let same (i j : Nat) := ∀ {x y}, page.chord x y → (x.val ≤ i ∧ i < y.val ↔ x.val ≤ j ∧ j < y.val)
    (∀ i, a.val ≤ i → i < b.val → ∃ j, c.val ≤ j ∧ j < d.val ∧ same i j) ∧
    (∀ j, c.val ≤ j → j < d.val → ∃ i, a.val ≤ i ∧ i < b.val ∧ same i j) := by
  classical
  let Across (x y : Fin n) := page.chord x y ∧ (a < x ∧ x < b) ∧ (c < y ∧ y < d)
  let chords : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => Across p.1 p.2)
  let pairs := chords.image (fun p => (p.1.val, p.2.val))
  have asChord {p : Nat × Nat} (mem : p ∈ pairs) :
      ∃ x y : Fin n, Across x y ∧ x.val = p.1 ∧ y.val = p.2 := by
    obtain ⟨⟨x, y⟩, member, rfl⟩ := Finset.mem_image.mp mem
    exact ⟨x, y, (Finset.mem_filter.mp member).2, rfl, rfl⟩
  have asPair {x y : Fin n} (cross : Across x y) : (x.val, y.val) ∈ pairs :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, cross⟩, rfl⟩
  have reversed {x y u v : Fin n} (xy : Across x y) (uv : Across u v) (xu : x < u) : v < y := by
    rcases lt_trichotomy v y with less | rfl | greater
    · exact less
    · exact (xu.ne (rightUnique xy.1 uv.1 xy.2.1.1 xy.2.1.2 uv.2.1.1 uv.2.1.2 xy.2.2.1 xy.2.2.2)).elim
    · exact (page.nonalternating xy.1 uv.1
        ⟨xu, uv.2.1.2.trans_le (middle.trans xy.2.2.1.le), greater⟩).elim
  have reversedBack {x y u v : Fin n} (xy : Across x y) (uv : Across u v) (yv : y < v) : u < x := by
    rcases lt_trichotomy u x with less | rfl | greater
    · exact less
    · exact (yv.ne (leftUnique xy.1 uv.1 xy.2.1.1 xy.2.1.2 xy.2.2.1 xy.2.2.2 uv.2.2.1 uv.2.2.2)).elim
    · exact (lt_asymm yv (reversed xy uv greater)).elim
  have compare {i j : Nat} (iLo : a.val ≤ i) (iHi : i < b.val) (jLo : c.val ≤ j) (jHi : j < d.val)
      (agree : ∀ p ∈ pairs, p.1 ≤ i ↔ j < p.2) {x y} (chord : page.chord x y) :
      (x.val ≤ i ∧ i < y.val ↔ x.val ≤ j ∧ j < y.val) := by
    by_cases incident : (a < x ∧ x < b) ∨ (a < y ∧ y < b) ∨ (c < x ∧ x < d) ∨ (c < y ∧ y < d)
    · have cross := crosses chord incident
      have leftBound : x.val ≤ j :=
        (show x.val < b.val from cross.1.2).le.trans ((show b.val ≤ c.val from middle).trans jLo)
      have rightBound : i < y.val :=
        iHi.trans_le ((show b.val ≤ c.val from middle).trans (show c.val < y.val from cross.2.1).le)
      simpa only [leftBound, rightBound, true_and, and_true] using
        (agree (x.val, y.val) (asPair ⟨chord, cross⟩))
    · apply page.slot_span_iff_of_connectors iLo iHi middle jLo jHi outer inner chord
      · exact ⟨fun hit => incident (Or.inl hit), fun hit => incident (Or.inr (Or.inr (Or.inl hit)))⟩
      · exact ⟨fun hit => incident (Or.inr (Or.inl hit)), fun hit => incident (Or.inr (Or.inr (Or.inr hit)))⟩
      · rintro ⟨rfl, rfl | rfl⟩
        · exact noLeft.1 chord
        · exact noLeft.2 chord
      · rintro ⟨rfl | rfl, rfl⟩
        · exact noRight.1 chord
        · exact noRight.2 chord
  constructor
  · intro i lo hi
    obtain ⟨j, jLo, jHi, agreement⟩ := find_right_slot_between_pairs pairs (show c.val < d.val from right)
      (fun p mem => by obtain ⟨x, y, cross, _, hy⟩ := asChord mem; rw [← hy]; exact cross.2.2)
      (fun p hp q hq lt => by
        obtain ⟨x, y, xy, hx, hy⟩ := asChord hp
        obtain ⟨u, v, uv, hu, hv⟩ := asChord hq
        rw [← hx, ← hu] at lt
        rw [← hy, ← hv]
        exact reversed xy uv lt) i
    exact ⟨j, jLo, jHi, compare lo hi jLo jHi agreement⟩
  · intro j lo hi
    obtain ⟨i, iLo, iHi, agreement⟩ := find_left_slot_between_pairs pairs (show a.val < b.val from left)
      (fun p mem => by obtain ⟨x, y, cross, hx, _⟩ := asChord mem; rw [← hx]; exact cross.2.1)
      (fun p hp q hq lt => by
        obtain ⟨x, y, xy, hx, hy⟩ := asChord hp
        obtain ⟨u, v, uv, hu, hv⟩ := asChord hq
        rw [← hy, ← hv] at lt
        rw [← hx, ← hu]
        exact reversedBack xy uv lt) j
    exact ⟨i, iLo, iHi, compare iLo iHi lo hi agreement⟩

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable (valid : ValidTree (searchOracles word exterior caps) (.node root child))
variable (opened : stationOnBoundary word exterior = some origin)

/-- An inside chord specified by the two occurrences of a matched ray. -/
def InsideRayChord (a b : Fin trace.boundarySize) : Prop :=
  ∃ (link : FiniteLink (.node root child)) (p q : Fin word.length),
    (link.indexedMatch valid).matching.Matches p q ∧
    trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = a.val ∧
    trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = b.val

theorem ray_endpoint_side {p q : Fin word.length} {x : Nat}
    (endpoint :
      trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = x ∨
      trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = x) :
    ∃ above : Bool, trace.refineCode (rayFaceCoordinate word origin above (if above then q else p)) = x := by
  rcases le_total (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q) with left | right
  · rcases endpoint with lo | hi
    · exact ⟨false, (min_eq_left left) ▸ lo⟩
    · exact ⟨true, (max_eq_right left) ▸ hi⟩
  · rcases endpoint with lo | hi
    · exact ⟨true, (min_eq_right right) ▸ lo⟩
    · exact ⟨false, (max_eq_left right) ▸ hi⟩

include opened in
theorem InsideRayChord.endpoints_eq {a b c d : Fin trace.boundarySize}
    (first : InsideRayChord (origin := origin) valid a b) (second : InsideRayChord (origin := origin) valid c d)
    (shared : a = c ∨ b = d) : a = c ∧ b = d := by
  obtain ⟨link, p, q, pair, atA, atB⟩ := first
  obtain ⟨other, s, t, match', atC, atD⟩ := second
  have equal {x : Nat}
      (firstAt :
        trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = x ∨
        trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = x)
      (secondAt :
        trace.refineCode (min (rayFaceCoordinate word origin false s) (rayFaceCoordinate word origin true t)) = x ∨
        trace.refineCode (max (rayFaceCoordinate word origin false s) (rayFaceCoordinate word origin true t)) = x) :
      p = s ∧ q = t := by
    obtain ⟨face, loc⟩ := ray_endpoint_side firstAt
    obtain ⟨otherFace, otherLoc⟩ := ray_endpoint_side secondAt
    exact (FiniteLink.match_eq_of_shared_endpoint valid trace opened pair match' face otherFace
      (loc.trans otherLoc.symm)).2
  have aligned : p = s ∧ q = t := by
    rcases shared with rfl | rfl
    · exact equal (Or.inl atA) (Or.inl atC)
    · exact equal (Or.inr atB) (Or.inr atD)
  obtain ⟨rfl, rfl⟩ := aligned
  exact ⟨Fin.ext (atA.symm.trans atC), Fin.ext (atB.symm.trans atD)⟩

include opened in
private theorem InsideRayChord.avoids_foot {a b : Fin trace.boundarySize}
    (chord : InsideRayChord (origin := origin) valid a b) {s : Visit word exterior} (mem : s ∈ trace.visits) :
    compressedFoot trace s ≠ a.val ∧ compressedFoot trace s ≠ b.val := by
  obtain ⟨link, p, q, pair, atA, atB⟩ := chord
  obtain ⟨color, top, bottom⟩ := (link.indexedMatch valid).rays pair
  have avoid {x}
      (endpoint :
        trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = x ∨
        trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = x) :
      compressedFoot trace s ≠ x := by
    obtain ⟨side, place⟩ := ray_endpoint_side endpoint
    cases side
    · rw [← place]
      exact compressedFoot_ne_ray opened mem (by simp [top]) false
    · rw [← place]
      exact compressedFoot_ne_ray opened mem (by simp [bottom]) true
  exact ⟨avoid (Or.inl atA), avoid (Or.inr atB)⟩

private theorem no_inside_chord_between_distinct_cuts {s t : Visit word exterior}
    (hs : s ∈ trace.visits) (ht : t ∈ trace.visits) (different : s.1 ≠ t.1) :
    ¬ (compressedBoundaryArrangement valid opened).inside.chord
      (compressedFootIndex valid s hs) (compressedFootIndex valid t ht) := by
  intro chord
  rcases compressed_inside_chord_cases valid opened chord with ⟨u, v, hu, hv, same, atU, atV⟩ | ray
  · have us : u = s := compressedFoot_injective valid opened hu hs atU
    have vt : v = t := compressedFoot_injective valid opened hv ht atV
    exact different ((congrArg Prod.fst us).symm.trans (same.trans (congrArg Prod.fst vt)))
  · exact (InsideRayChord.avoids_foot valid opened ray hs).1 rfl

theorem inside_chord_at_segment_interior {x y : Fin trace.boundarySize}
    (chord : (compressedBoundaryArrangement valid opened).inside.chord x y) (k : Fin trace.beforeLast.length)
    (hit : (compressedFoot trace (trace.segment k).1 < x.val ∧ x.val < compressedFoot trace (trace.segment k).2) ∨
      (compressedFoot trace (trace.segment k).1 < y.val ∧ y.val < compressedFoot trace (trace.segment k).2)) :
    InsideRayChord (origin := origin) valid x y := by
  rcases compressed_inside_chord_cases valid opened chord with ⟨u, v, hu, hv, _, atU, atV⟩ | ray
  · rw [← atU, ← atV] at hit
    exact (hit.elim (no_compressed_foot_inside_segment k hu) (no_compressed_foot_inside_segment k hv)).elim
  · exact ray

/-- On two paired trace segments, it suffices to check that any ray
chord incident to either wall joins the interior of the two walls.
The cut connectors and the matching then supply partners in both
directions. -/
theorem inside_paired_segment_slots {k l : Fin trace.beforeLast.length} (earlier : k < l)
    (firstCut : (trace.segment k).1.1 = (trace.segment l).2.1)
    (secondCut : (trace.segment k).2.1 = (trace.segment l).1.1)
    (distinct : (trace.segment k).1.1 ≠ (trace.segment k).2.1) :
    let page := (compressedBoundaryArrangement (trace := trace) valid opened).inside
    let a := compressedFootIndex valid (trace.segment k).1 (List.getElem_mem _)
    let b := compressedFootIndex valid (trace.segment k).2 (List.getElem_mem _)
    let c := compressedFootIndex valid (trace.segment l).1 (List.getElem_mem _)
    let d := compressedFootIndex valid (trace.segment l).2 (List.getElem_mem _)
    (∀ {x y}, InsideRayChord (origin := origin) valid x y →
      ((a < x ∧ x < b) ∨ (a < y ∧ y < b) ∨ (c < x ∧ x < d) ∨ (c < y ∧ y < d)) →
        (a < x ∧ x < b) ∧ (c < y ∧ y < d)) →
    let same (i j : Nat) := ∀ {x y}, page.chord x y → (x.val ≤ i ∧ i < y.val ↔ x.val ≤ j ∧ j < y.val)
    (∀ i, a.val ≤ i → i < b.val → ∃ j, c.val ≤ j ∧ j < d.val ∧ same i j) ∧
    (∀ j, c.val ≤ j → j < d.val → ∃ i, a.val ≤ i ∧ i < b.val ∧ same i j) := by
  intro page a b c d rayAcross same
  have firstMem (f : Fin trace.beforeLast.length) : (trace.segment f).1 ∈ trace.visits := List.getElem_mem _
  have lastMem (f : Fin trace.beforeLast.length) : (trace.segment f).2 ∈ trace.visits := List.getElem_mem _
  have wallOrder (f : Fin trace.beforeLast.length) :
      compressedFootIndex valid (trace.segment f).1 (firstMem f) <
      compressedFootIndex valid (trace.segment f).2 (lastMem f) := by
    apply compressedFootIndex_lt valid opened
    rw [show trace.footOrdinal (trace.segment f).1 = f.val from trace.distinct.idxOf_getElem _ _,
      show trace.footOrdinal (trace.segment f).2 = f.val + 1 from trace.distinct.idxOf_getElem _ _]
    exact Nat.lt_succ_self _
  obtain ⟨outer, middle, inner⟩ := inside_paired_segment_connectors valid opened earlier firstCut secondCut
  have abc : (trace.segment k).1.1 ≠ (trace.segment l).1.1 :=
    fun eq => distinct (eq.trans secondCut.symm)
  have bcd : (trace.segment k).2.1 ≠ (trace.segment l).2.1 :=
    fun eq => distinct (firstCut.trans eq.symm)
  have acd : (trace.segment l).1.1 ≠ (trace.segment l).2.1 :=
    fun eq => abc (firstCut.trans eq.symm)
  apply page.exists_paired_wall_slots (wallOrder k) middle (wallOrder l) outer inner
  · intro x y chord hit
    apply rayAcross _ hit
    rcases hit with firstX | firstY | lastX | lastY
    · exact inside_chord_at_segment_interior valid opened chord k (Or.inl firstX)
    · exact inside_chord_at_segment_interior valid opened chord k (Or.inr firstY)
    · exact inside_chord_at_segment_interior valid opened chord l (Or.inl lastX)
    · exact inside_chord_at_segment_interior valid opened chord l (Or.inr lastY)
  · intro x y z xy xz aX xB _ _ _ _
    exact (InsideRayChord.endpoints_eq valid opened
      (inside_chord_at_segment_interior valid opened xy k (Or.inl ⟨aX, xB⟩))
      (inside_chord_at_segment_interior valid opened xz k (Or.inl ⟨aX, xB⟩)) (Or.inl rfl)).2
  · intro x y z xz yz _ _ _ _ cZ zD
    exact (InsideRayChord.endpoints_eq valid opened
      (inside_chord_at_segment_interior valid opened xz l (Or.inr ⟨cZ, zD⟩))
      (inside_chord_at_segment_interior valid opened yz l (Or.inr ⟨cZ, zD⟩)) (Or.inr rfl)).1
  · exact ⟨no_inside_chord_between_distinct_cuts valid opened (firstMem k) (lastMem k) distinct,
      no_inside_chord_between_distinct_cuts valid opened (firstMem k) (firstMem l) abc⟩
  · exact ⟨no_inside_chord_between_distinct_cuts valid opened (lastMem k) (lastMem l) bcd,
      no_inside_chord_between_distinct_cuts valid opened (firstMem l) (lastMem l) acd⟩

private def inSegment (trace : Trace caps root child) (k : Fin trace.beforeLast.length) (x : Nat) : Prop :=
  compressedFoot trace (trace.segment k).1 < x ∧ x < compressedFoot trace (trace.segment k).2

private theorem segment_eq_of_departure {k l : Fin trace.beforeLast.length}
    (same : (trace.segment k).1 = (trace.segment l).1) : k = l := by
  apply Fin.ext
  have eq := congrArg trace.footOrdinal same
  rwa [show trace.footOrdinal (trace.segment k).1 = k.val from trace.distinct.idxOf_getElem _ _,
    show trace.footOrdinal (trace.segment l).1 = l.val from trace.distinct.idxOf_getElem _ _] at eq

include valid opened in
private theorem IndexedMatch.ray_on_strip_segments {link : FacingLink (.node root child)}
    (data : IndexedMatch link) {v u : TreePort (.node root child)}
    (left : link.left = .port v) (right : link.right = .port u)
    {k l : Fin trace.beforeLast.length}
    (atK : (trace.segment k).1 = (v.1.val, v.2)) (atL : (trace.segment l).1 = (u.1.val, u.2))
    {p q : Fin word.length} (matched : data.matching.Matches p q) :
    inSegment trace k (trace.refineCode (rayFaceCoordinate word origin true q)) ∧
      inSegment trace l (trace.refineCode (rayFaceCoordinate word origin false p)) := by
  have lower : q ∈ data.wallIndices true := data.matching.fromBottom.subset (List.of_mem_zip matched).2
  have upper : p ∈ data.wallIndices false := (List.of_mem_zip matched).1
  obtain ⟨down, dLo, dHi⟩ := data.compressed_wall_segment valid opened true lower
  obtain ⟨up, uLo, uHi⟩ := data.compressed_wall_segment valid opened false upper
  have downIndex := segment_eq_of_departure ((down.left v left).trans atK.symm)
  have upIndex := segment_eq_of_departure ((up.right u right).trans atL.symm)
  exact ⟨downIndex ▸ ⟨dLo, dHi⟩, upIndex ▸ ⟨uLo, uHi⟩⟩

include opened in
private theorem inside_ray_chord_order {x y : Fin trace.boundarySize}
    (ray : InsideRayChord (origin := origin) valid x y) : x.val < y.val := by
  obtain ⟨link, p, q, matched, atX, atY⟩ := ray
  have chord := compressed_inside_ray_chord valid opened matched atX atY
  exact (compressedBoundaryArrangement valid opened).inside.ordered chord

/-- On the two walls of an active strip, every slot has a slot on the
opposite wall spanned by the same inside chords. -/
theorem inside_checked_strip_slots {v u : TreePort (.node root child)} (strip : v.Strip u)
    (rightward : v.openedMouth.rightward = true) :
    let page := (compressedBoundaryArrangement (trace := trace) valid opened).inside
    let lowerStart := compressedFoot trace (v.1.val, v.2)
    let lowerEnd := compressedFoot trace (u.1.val, nextPort u.2)
    let upperStart := compressedFoot trace (u.1.val, u.2)
    let upperEnd := compressedFoot trace (v.1.val, nextPort v.2)
    let same (i j : Nat) := ∀ {x y}, page.chord x y → (x.val ≤ i ∧ i < y.val ↔ x.val ≤ j ∧ j < y.val)
    (∀ i, lowerStart ≤ i → i < lowerEnd → ∃ j, upperStart ≤ j ∧ j < upperEnd ∧ same i j) ∧
    (∀ j, upperStart ≤ j → j < upperEnd → ∃ i, lowerStart ≤ i ∧ i < lowerEnd ∧ same i j) := by
  intro page lowerStart lowerEnd upperStart upperEnd same
  let facing : FacingLink (.node root child) := ⟨(.port v, .port u), .strip strip, rightward⟩
  obtain ⟨k, l, first, second⟩ := checked_strip_trace_segments (trace := trace) valid strip.1 strip.2
  have atK : (trace.segment k).1 = (v.1.val, v.2) := congrArg Prod.fst first
  have atL : (trace.segment l).1 = (u.1.val, u.2) := congrArg Prod.fst second
  have endK : (trace.segment k).2 = (u.1.val, nextPort u.2) := congrArg Prod.snd first
  have endL : (trace.segment l).2 = (v.1.val, nextPort v.2) := congrArg Prod.snd second
  have different : v.1.val ≠ u.1.val := by
    intro eq
    have out : (separation (Prepared.all word exterior).get).portOf v.1.val u.1.val = some v.2 := strip.2.out
    rw [eq, (separation (Prepared.all word exterior).get).noSelf] at out
    contradiction
  have distinct : k ≠ l := fun eq => different (congrArg Prod.fst (atK.symm.trans (eq ▸ atL)))
  have classify {x y : Fin trace.boundarySize} (ray : InsideRayChord (origin := origin) valid x y)
      (hit : inSegment trace k x.val ∨ inSegment trace l x.val ∨
        inSegment trace k y.val ∨ inSegment trace l y.val) :
      (inSegment trace k x.val ∧ inSegment trace l y.val) ∨
        (inSegment trace l x.val ∧ inSegment trace k y.val) := by
    obtain ⟨link, p, q, matched, atX, atY⟩ := ray
    let data := link.indexedMatch valid
    have owner {z : Nat}
        (endpoint :
          trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = z ∨
          trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = z)
        (there : inSegment trace k z ∨ inSegment trace l z) : link.val = facing := by
      obtain ⟨face, position⟩ := ray_endpoint_side endpoint
      have member : (if face then q else p) ∈ data.wallIndices face := by
        cases face
        · exact (List.of_mem_zip matched).1
        · exact data.matching.fromBottom.subset (List.of_mem_zip matched).2
      rw [← position] at there
      rcases there with here | here
      · exact data.eq_of_ray_in_compressed_segment valid opened facing face member atK (Or.inl rfl) here.1 here.2
      · exact data.eq_of_ray_in_compressed_segment valid opened facing face member atL (Or.inr rfl) here.1 here.2
    have linked : link.val = facing := by
      rcases hit with lowerX | upperX | lowerY | upperY
      · exact owner (Or.inl atX) (Or.inl lowerX)
      · exact owner (Or.inl atX) (Or.inr upperX)
      · exact owner (Or.inr atY) (Or.inl lowerY)
      · exact owner (Or.inr atY) (Or.inr upperY)
    obtain ⟨lower, upper⟩ := data.ray_on_strip_segments valid opened
      (show link.val.left = .port v by rw [linked]) (show link.val.right = .port u by rw [linked])
      atK atL matched
    rcases le_total (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q) with order | order
    · rw [min_eq_left order] at atX
      rw [max_eq_right order] at atY
      exact Or.inr ⟨atX ▸ upper, atY ▸ lower⟩
    · rw [min_eq_right order] at atX
      rw [max_eq_left order] at atY
      exact Or.inl ⟨atX ▸ lower, atY ▸ upper⟩
  have resolve {f g : Fin trace.beforeLast.length} (order : f < g)
      (firstCut : (trace.segment f).1.1 = (trace.segment g).2.1)
      (secondCut : (trace.segment f).2.1 = (trace.segment g).1.1)
      (cutsNe : (trace.segment f).1.1 ≠ (trace.segment f).2.1)
      (inWalls : ∀ {x y : Fin trace.boundarySize}, InsideRayChord (origin := origin) valid x y →
        (inSegment trace f x.val ∨ inSegment trace g x.val ∨ inSegment trace f y.val ∨ inSegment trace g y.val) →
          (inSegment trace f x.val ∧ inSegment trace g y.val) ∨
            (inSegment trace g x.val ∧ inSegment trace f y.val)) :
      (∀ i, compressedFoot trace (trace.segment f).1 ≤ i → i < compressedFoot trace (trace.segment f).2 →
        ∃ j, compressedFoot trace (trace.segment g).1 ≤ j ∧ j < compressedFoot trace (trace.segment g).2 ∧
          same i j) ∧
      (∀ j, compressedFoot trace (trace.segment g).1 ≤ j → j < compressedFoot trace (trace.segment g).2 →
        ∃ i, compressedFoot trace (trace.segment f).1 ≤ i ∧ i < compressedFoot trace (trace.segment f).2 ∧
          same i j) := by
    apply inside_paired_segment_slots valid opened order firstCut secondCut cutsNe
    intro x y ray hit
    have middle := (inside_paired_segment_connectors valid opened order firstCut secondCut).2.1
    change compressedFoot trace (trace.segment f).2 ≤ compressedFoot trace (trace.segment g).1 at middle
    rcases hit with fx | fy | gx | gy
    all_goals
      first
      | have host := inWalls ray (Or.inl fx)
      | have host := inWalls ray (Or.inr (Or.inr (Or.inl fy)))
      | have host := inWalls ray (Or.inr (Or.inl gx))
      | have host := inWalls ray (Or.inr (Or.inr (Or.inr gy)))
      refine host.resolve_right ?_
      rintro ⟨wrongX, wrongY⟩
      exact (inside_ray_chord_order valid opened ray).not_ge
        (wrongY.2.le.trans (middle.trans wrongX.1.le))
  rcases lt_or_gt_of_ne distinct with forward | backward
  · have partner := resolve forward (congrArg Prod.fst atK |>.trans (congrArg Prod.fst endL).symm)
      (congrArg Prod.fst endK |>.trans (congrArg Prod.fst atL).symm)
      (fun eq => different ((congrArg Prod.fst atK).symm.trans (eq.trans (congrArg Prod.fst endK)))) classify
    simpa only [atK, atL, endK, endL] using partner
  · have swapped {x y : Fin trace.boundarySize} (ray : InsideRayChord (origin := origin) valid x y)
        (hit : inSegment trace l x.val ∨ inSegment trace k x.val ∨
          inSegment trace l y.val ∨ inSegment trace k y.val) :
        (inSegment trace l x.val ∧ inSegment trace k y.val) ∨
          (inSegment trace k x.val ∧ inSegment trace l y.val) := by
      have normal : inSegment trace k x.val ∨ inSegment trace l x.val ∨
          inSegment trace k y.val ∨ inSegment trace l y.val := by tauto
      exact (classify ray normal).symm
    have partner := resolve backward (congrArg Prod.fst atL |>.trans (congrArg Prod.fst endK).symm)
      (congrArg Prod.fst endL |>.trans (congrArg Prod.fst atK).symm)
      (fun eq => different.symm ((congrArg Prod.fst atL).symm.trans (eq.trans (congrArg Prod.fst endL)))) swapped
    constructor
    · intro i lo hi
      obtain ⟨j, jLo, jHi, agree⟩ := partner.2 i (atK ▸ lo) (endK ▸ hi)
      exact ⟨j, by simpa only [atL] using jLo, by simpa only [endL] using jHi, fun chord => (agree chord).symm⟩
    · intro j lo hi
      obtain ⟨i, iLo, iHi, agree⟩ := partner.1 j (atL ▸ lo) (endL ▸ hi)
      exact ⟨i, by simpa only [atK] using iLo, by simpa only [endK] using iHi, fun chord => (agree chord).symm⟩

/-- Once the two wall directions are verified, every slot of a checked
strip has an opposite inside-page partner. -/
theorem inside_checked_strip_partners {v u : TreePort (.node root child)} (strip : v.Strip u)
    (rightward : v.openedMouth.rightward = true) :
    let pages := compressedBoundaryArrangement (trace := trace) valid opened
    let onLower (i : Fin (trace.boundarySize - 1)) :=
      compressedFoot trace (v.1.val, v.2) ≤ i.val ∧ i.val < compressedFoot trace (u.1.val, nextPort u.2)
    let onUpper (j : Fin (trace.boundarySize - 1)) :=
      compressedFoot trace (u.1.val, u.2) ≤ j.val ∧ j.val < compressedFoot trace (v.1.val, nextPort v.2)
    (∀ i, onLower i → PerimeterEastDart valid opened (pages.regularDart i false)) →
    (∀ j, onUpper j → PerimeterEastDart valid opened (pages.regularDart j true)) →
    (∀ i, onLower i → ∃ j, onUpper j ∧ PerimeterChordPartner valid opened i j true) ∧
    (∀ j, onUpper j → ∃ i, onLower i ∧ PerimeterChordPartner valid opened j i true) := by
  intro pages onLower onUpper lowerEast upperEast
  obtain ⟨fromLower, fromUpper⟩ := inside_checked_strip_slots (trace := trace) valid opened strip rightward
  have inRange (port : TreePort (.node root child)) :
      compressedFoot trace (port.1.val, nextPort port.2) < trace.boundarySize :=
    (compressBoundaryCode_le trace _).trans_lt
      (trace.refinedFoot_lt_boundarySize valid ((trace.covers _).mpr port.1.property))
  constructor
  · rintro i ⟨lo, hi⟩
    obtain ⟨j, jLo, jHi, same⟩ := fromLower i.val lo hi
    let opposite : Fin (trace.boundarySize - 1) := ⟨j, by have := inRange v; omega⟩
    have onWall : onUpper opposite := ⟨jLo, jHi⟩
    exact ⟨opposite, onWall, Or.inr ⟨lowerEast i ⟨lo, hi⟩, upperEast opposite onWall⟩, @same⟩
  · rintro j ⟨lo, hi⟩
    obtain ⟨i, iLo, iHi, same⟩ := fromUpper j.val lo hi
    let opposite : Fin (trace.boundarySize - 1) := ⟨i, by have := inRange u; omega⟩
    have onWall : onLower opposite := ⟨iLo, iHi⟩
    exact ⟨opposite, onWall, Or.inl ⟨upperEast j ⟨lo, hi⟩, lowerEast opposite onWall⟩, fun h => (same h).symm⟩

end MapFolding.GluingCandidate.AcceptedGap
