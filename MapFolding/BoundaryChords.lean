import MapFolding.RayBoundaryOrder
import Mathlib.Data.List.NodupEquivFin

/-! A common boundary order for the selected ray chords and all cut
feet, including several feet with the same numerical boundary code. -/

namespace MapFolding.GluingCandidate.AcceptedBoundary.Trace

open HiddenTree Boundary

variable {word : List Junction} {exterior : WordPoint word}
variable {capOK : Prepared word exterior → Fin 3 → Bool}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}

/-- Leave room on each side of a boundary code for distinct cut feet
and their reflections. -/
def refinementScale (trace : Trace capOK root child) : Nat :=
  2 * (trace.visits.length + 1)

theorem refinementScale_pos (trace : Trace capOK root child) : 0 < trace.refinementScale := by
  unfold refinementScale
  omega

def refineCode (trace : Trace capOK root child) (x : Nat) : Nat :=
  trace.refinementScale * x

/-- Feet at a shared code are placed in their order of visits. -/
def refinedFoot (trace : Trace capOK root child) (s : Visit word exterior) : Nat :=
  trace.refineCode (coordinate word exterior s) + (trace.footOrdinal s + 1)

theorem refineCode_strictMono (trace : Trace capOK root child) : StrictMono trace.refineCode :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h trace.refinementScale_pos

theorem refineCode_lt_refinedFoot (trace : Trace capOK root child) {s : Visit word exterior} {x : Nat}
    (lo : x ≤ coordinate word exterior s) : trace.refineCode x < trace.refinedFoot s := by
  have le := trace.refineCode_strictMono.monotone lo
  unfold refinedFoot
  omega

theorem refinedFoot_lt_refineCode (trace : Trace capOK root child) {s : Visit word exterior} {x : Nat}
    (mem : s ∈ trace.visits) (hi : coordinate word exterior s < x) : trace.refinedFoot s < trace.refineCode x := by
  have bound : trace.footOrdinal s < trace.visits.length := List.idxOf_lt_length_iff.mpr mem
  have gap : trace.refinedFoot s < trace.refineCode (coordinate word exterior s + 1) := by
    unfold refinedFoot refineCode
    rw [Nat.mul_succ]
    unfold refinementScale
    omega
  exact gap.trans_le (trace.refineCode_strictMono.monotone hi)

private theorem refinedFoot_lt_of_ordinal_lt (trace : Trace capOK root child) {a b : Visit word exterior}
    (aMem : a ∈ trace.visits) (bMem : b ∈ trace.visits) (order : trace.footOrdinal a < trace.footOrdinal b) :
    trace.refinedFoot a < trace.refinedFoot b := by
  have le : coordinate word exterior a ≤ coordinate word exterior b := Nat.le_of_not_gt fun reverse =>
    (not_lt_of_gt order) (trace.footOrdinal_lt_of_coordinate_lt bMem aMem reverse)
  rcases Nat.lt_or_eq_of_le le with earlier | same
  · exact (trace.refinedFoot_lt_refineCode aMem earlier).trans (trace.refineCode_lt_refinedFoot (Nat.le_refl _))
  · unfold refinedFoot
    rw [same]
    omega

theorem refinedFoot_lt_iff (trace : Trace capOK root child) {a b : Visit word exterior}
    (aMem : a ∈ trace.visits) (bMem : b ∈ trace.visits) :
    trace.refinedFoot a < trace.refinedFoot b ↔ trace.footOrdinal a < trace.footOrdinal b := by
  refine ⟨?_, trace.refinedFoot_lt_of_ordinal_lt aMem bMem⟩
  intro order
  rcases lt_trichotomy (trace.footOrdinal a) (trace.footOrdinal b) with earlier | same | later
  · exact earlier
  · exact (order.ne (congrArg trace.refinedFoot (trace.footOrdinal_injective aMem bMem same))).elim
  · exact (lt_asymm order (trace.refinedFoot_lt_of_ordinal_lt bMem aMem later)).elim

theorem refinedFoot_ne_refineCode (trace : Trace capOK root child) {s : Visit word exterior}
    (mem : s ∈ trace.visits) (x : Nat) : trace.refinedFoot s ≠ trace.refineCode x := by
  rcases lt_or_ge (coordinate word exterior s) x with before | after
  · exact (trace.refinedFoot_lt_refineCode mem before).ne
  · exact (trace.refineCode_lt_refinedFoot after).ne.symm

theorem refinedFoot_injective (trace : Trace capOK root child) {a b : Visit word exterior}
    (ha : a ∈ trace.visits) (hb : b ∈ trace.visits) (same : trace.refinedFoot a = trace.refinedFoot b) : a = b := by
  apply trace.footOrdinal_injective ha hb
  rcases lt_trichotomy (trace.footOrdinal a) (trace.footOrdinal b) with earlier | sameIndex | later
  · exact ((trace.refinedFoot_lt_iff ha hb).mpr earlier).ne.elim same
  · exact sameIndex
  · exact ((trace.refinedFoot_lt_iff hb ha).mpr later).ne.elim same.symm

/-- The refined open interval of a trace segment contains no cut foot,
even when its endpoints had equal unrefined codes. -/
theorem no_refined_foot_inside_segment (trace : Trace capOK root child)
    (i : Fin trace.beforeLast.length) {s : Visit word exterior} (mem : s ∈ trace.visits) :
    ¬ (trace.refinedFoot (trace.segment i).1 < trace.refinedFoot s ∧
      trace.refinedFoot s < trace.refinedFoot (trace.segment i).2) := by
  rintro ⟨lo, hi⟩
  have first : (trace.segment i).1 ∈ trace.visits := List.getElem_mem _
  have last : (trace.segment i).2 ∈ trace.visits := List.getElem_mem _
  have startOrdinal : trace.footOrdinal (trace.segment i).1 = i.val :=
    List.Nodup.idxOf_getElem trace.distinct i.val _
  have stopOrdinal : trace.footOrdinal (trace.segment i).2 = i.val + 1 :=
    List.Nodup.idxOf_getElem trace.distinct (i.val + 1) _
  have before := (trace.refinedFoot_lt_iff first mem).mp lo
  have after := (trace.refinedFoot_lt_iff mem last).mp hi
  omega

/-- Refinement keeps a point in the strict interior of its original
segment whenever it is distinct from the departure code. -/
theorem refineCode_inside_segment (trace : Trace capOK root child)
    {i : Fin trace.beforeLast.length} {x : Nat} (covers : trace.Covers i x)
    (off : coordinate word exterior (trace.segment i).1 ≠ x) :
    trace.refinedFoot (trace.segment i).1 < trace.refineCode x ∧
      trace.refineCode x < trace.refinedFoot (trace.segment i).2 :=
  ⟨trace.refinedFoot_lt_refineCode (List.getElem_mem _) (lt_of_le_of_ne covers.1 off),
    trace.refineCode_lt_refinedFoot covers.2.le⟩

private theorem sublist_of_ascending_indices {α : Type} {items : List α}
    (indices : List (Fin items.length)) (order : indices.Pairwise (· < ·)) :
    (indices.map items.get).Sublist items := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  let index (i : Fin (indices.map items.get).length) : Fin items.length :=
    indices.get (i.cast (List.length_map _))
  have mono : StrictMono index := by
    intro i j lt
    exact List.pairwise_iff_getElem.mp order i.val j.val (by simpa using i.isLt) (by simpa using j.isLt) lt
  exact ⟨OrderEmbedding.ofStrictMono index mono, fun i => by simp [index]⟩

/-- Feet of distinct cuts cannot alternate even when some of the
original boundary codes coincide. -/
theorem feet_nonalternating (trace : Trace capOK root child)
    {a b c d : Visit word exterior} (ha : a ∈ trace.visits) (hb : b ∈ trace.visits)
    (hc : c ∈ trace.visits) (hd : d ∈ trace.visits)
    (ac : a.1 = c.1) (bd : b.1 = d.1) (different : a.1 ≠ b.1) :
    ¬ (trace.refinedFoot a < trace.refinedFoot b ∧ trace.refinedFoot b < trace.refinedFoot c ∧
      trace.refinedFoot c < trace.refinedFoot d) := by
  rintro ⟨ab, bc, cd⟩
  let index (s : Visit word exterior) (mem : s ∈ trace.visits) : Fin trace.visits.length :=
    ⟨trace.footOrdinal s, List.idxOf_lt_length_iff.mpr mem⟩
  have ab' : index a ha < index b hb := (trace.refinedFoot_lt_iff ha hb).mp ab
  have bc' : index b hb < index c hc := (trace.refinedFoot_lt_iff hb hc).mp bc
  have cd' : index c hc < index d hd := (trace.refinedFoot_lt_iff hc hd).mp cd
  have order : [index a ha, index b hb, index c hc, index d hd].Pairwise (· < ·) := by
    simp [ab', bc', cd', ab'.trans bc', bc'.trans cd', ab'.trans (bc'.trans cd')]
  have sub := (sublist_of_ascending_indices _ order).map Prod.fst
  have atIndex (s : Visit word exterior) (mem : s ∈ trace.visits) : trace.visits.get (index s mem) = s :=
    List.getElem_idxOf (index s mem).isLt
  apply trace.nonalternating different
  change [a.1, b.1, a.1, b.1].Sublist (trace.visits.map Prod.fst)
  simpa only [List.map_cons, List.map_nil, atIndex, ← ac, ← bd] using sub

theorem coordinate_port_strictMono (v : Fin (Prepared.all word exterior).length) :
    StrictMono (fun p : Fin 3 => coordinate word exterior (v, p)) := by
  let cut := ((Prepared.all word exterior).get v).cut
  have first := cut.first_lt_middle
  have second := cut.middle_lt_last
  intro p q order
  change cut.start p < cut.start q
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> rcases BoundaryCut.cases_port q with rfl | rfl | rfl <;>
    simp [BoundaryCut.start] at order ⊢ <;> omega

private theorem refinedFoot_port_strictMono (trace : Trace capOK root child)
    (v : Fin (Prepared.all word exterior).length) (mem : (Tree.node root child).Contains v) :
    StrictMono (fun p : Fin 3 => trace.refinedFoot (v, p)) := by
  intro p q order
  have hp : (v, p) ∈ trace.visits := (trace.covers _).mpr mem
  have hq : (v, q) ∈ trace.visits := (trace.covers _).mpr mem
  exact trace.refinedFoot_lt_of_ordinal_lt hp hq (trace.footOrdinal_lt_of_coordinate_lt hp hq
    (coordinate_port_strictMono (word := word) (exterior := exterior) v order))

/-- Chords between feet of accepted cuts do not alternate. The case
of one cut uses that it has only three feet. -/
theorem cut_chords_nonalternating (trace : Trace capOK root child)
    {a b c d : Visit word exterior} (ha : a ∈ trace.visits) (hb : b ∈ trace.visits)
    (hc : c ∈ trace.visits) (hd : d ∈ trace.visits) (ac : a.1 = c.1) (bd : b.1 = d.1) :
    ¬ (trace.refinedFoot a < trace.refinedFoot b ∧ trace.refinedFoot b < trace.refinedFoot c ∧
      trace.refinedFoot c < trace.refinedFoot d) := by
  by_cases same : a.1 = b.1
  · rintro ⟨ab, bc, cd⟩
    rcases a with ⟨v, p⟩
    rcases b with ⟨u, q⟩
    rcases c with ⟨w, r⟩
    rcases d with ⟨z, s⟩
    change v = u at same
    change v = w at ac
    change u = z at bd
    subst z u w
    have mono := trace.refinedFoot_port_strictMono v ((trace.covers (v, p)).mp ha)
    have pq := mono.lt_iff_lt.mp ab
    have qr := mono.lt_iff_lt.mp bc
    have rs := mono.lt_iff_lt.mp cd
    have bound := s.isLt
    omega
  · exact trace.feet_nonalternating ha hb hc hd ac bd same

end MapFolding.GluingCandidate.AcceptedBoundary.Trace

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {valid : ValidTree (searchOracles word exterior caps) (.node root child)}
variable {trace : Trace caps root child} {origin : Nat}

/-- Chords between feet of a cut and the chosen ray chords, represented
by their ordered endpoints in the same refined boundary. -/
inductive BoundaryChord (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (origin : Nat) : Nat → Nat → Prop where
  | cut {a b : Visit word exterior} :
      a ∈ trace.visits → b ∈ trace.visits → a.1 = b.1 → trace.refinedFoot a < trace.refinedFoot b →
      BoundaryChord valid trace origin (trace.refinedFoot a) (trace.refinedFoot b)
  | ray {link : FiniteLink (.node root child)} {i j : Fin word.length} :
      (link.indexedMatch valid).matching.Matches i j →
      BoundaryChord valid trace origin
        (trace.refineCode (min (rayFaceCoordinate word origin false i) (rayFaceCoordinate word origin true j)))
        (trace.refineCode (max (rayFaceCoordinate word origin false i) (rayFaceCoordinate word origin true j)))

/-- A finite wall's ray face lies between consecutive cut feet
in the refined boundary. -/
theorem IndexedMatch.refined_wall_segment {link : FacingLink (.node root child)} (data : IndexedMatch link)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) {j : Fin word.length} (mem : j ∈ data.wallIndices above) :
    let x := trace.refineCode (rayFaceCoordinate word origin above j)
    ∃ i : Fin trace.beforeLast.length,
      trace.refinedFoot (trace.segment i).1 < x ∧ x < trace.refinedFoot (trace.segment i).2 := by
  obtain ⟨wall⟩ := data.wall_segment valid trace opened above mem
  have ray : (toRay word[j.val]).isSome = true := by
    cases above
    · exact sliceIndex_isRay data.readTop mem
    · exact sliceIndex_isRay data.readBottom mem
  let s := (trace.segment wall.index).1
  let v := (Prepared.all word exterior).get s.1
  have on : v.cut.OnCut (coordinate word exterior s) := BoundaryCut.JoinedByWalls.start_onCut v.cut s.2
  have off : coordinate word exterior s ≠ rayFaceCoordinate word origin above j := fun eq =>
    ray_coordinate_off_cut v opened ray _ (eq ▸ on)
  exact ⟨wall.index, trace.refineCode_inside_segment wall.covers off⟩

/-- A refined ray endpoint identifies its chosen pair uniquely. -/
theorem FiniteLink.match_eq_of_shared_endpoint {a b : FiniteLink (.node root child)}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    {i j k l : Fin word.length}
    (ij : (a.indexedMatch valid).matching.Matches i j) (kl : (b.indexedMatch valid).matching.Matches k l)
    (above below : Bool)
    (same : trace.refineCode (rayFaceCoordinate word origin above (if above then j else i)) =
      trace.refineCode (rayFaceCoordinate word origin below (if below then l else k))) :
    a = b ∧ i = k ∧ j = l := by
  have endpoint : (above, if above then j else i) = (below, if below then l else k) :=
    rayFaceCoordinate_injective opened (trace.refineCode_strictMono.injective same)
  have side := congrArg Prod.fst endpoint
  change above = below at side
  subst below
  have letter := congrArg (fun s : Bool × Fin word.length => s.2) endpoint
  cases above
  · change i = k at letter
    subst k
    have gap := IndexedMatch.unique_wall valid (a.indexedMatch valid) (b.indexedMatch valid) false
      (List.of_mem_zip ij).1 (List.of_mem_zip kl).1
    have eq : a = b := Subtype.ext gap
    subst b
    exact ⟨rfl, rfl, (a.indexedMatch valid).matching.unique_lower ij kl⟩
  · change j = l at letter
    subst l
    have gap := IndexedMatch.unique_wall valid (a.indexedMatch valid) (b.indexedMatch valid) true
      ((a.indexedMatch valid).matching.fromBottom.subset (List.of_mem_zip ij).2)
      ((b.indexedMatch valid).matching.fromBottom.subset (List.of_mem_zip kl).2)
    have eq : a = b := Subtype.ext gap
    subst b
    exact ⟨rfl, (a.indexedMatch valid).matching.unique_upper ij kl, rfl⟩

theorem BoundaryChord.increasing {a b : Nat} (chord : BoundaryChord valid trace origin a b)
    (opened : stationOnBoundary word exterior = some origin) : a < b := by
  cases chord with
  | cut _ _ _ order => exact order
  | @ray _ i j _ =>
    have distinct : rayFaceCoordinate word origin false i ≠ rayFaceCoordinate word origin true j := by
      intro eq
      have same : (false, i) = (true, j) := rayFaceCoordinate_injective opened eq
      cases congrArg Prod.fst same
    apply trace.refineCode_strictMono
    rcases lt_or_gt_of_ne distinct with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h

private theorem refined_ray_cut_same_side {a b : Visit word exterior}
    (ha : a ∈ trace.visits) (hb : b ∈ trace.visits) (same : a.1 = b.1)
    (opened : stationOnBoundary word exterior = some origin)
    {link : FiniteLink (.node root child)} {i j : Fin word.length}
    (matched : (link.indexedMatch valid).matching.Matches i j) :
    let lo := trace.refineCode (min (rayFaceCoordinate word origin false i) (rayFaceCoordinate word origin true j))
    let hi := trace.refineCode (max (rayFaceCoordinate word origin false i) (rayFaceCoordinate word origin true j))
    (lo < trace.refinedFoot a ∧ trace.refinedFoot a < hi) ↔
      (lo < trace.refinedFoot b ∧ trace.refinedFoot b < hi) := by
  let p : TreePort (.node root child) := (⟨a.1, (trace.covers a).mp ha⟩, a.2)
  have onA : p.cut.cut.OnCut (coordinate word exterior a) :=
    BoundaryCut.JoinedByWalls.start_onCut p.cut.cut a.2
  have onB : p.cut.cut.OnCut (coordinate word exterior b) := by
    change ((Prepared.all word exterior).get a.1).cut.OnCut (((Prepared.all word exterior).get b.1).cut.start b.2)
    rw [same]
    exact BoundaryCut.JoinedByWalls.start_onCut _ _
  intro lo hi
  rcases (link.indexedMatch valid).chord_separates_cuts valid trace opened matched p with inside | outside
  · have lift {s : Visit word exterior} (mem : s ∈ trace.visits)
        (on : p.cut.cut.OnCut (coordinate word exterior s)) : lo < trace.refinedFoot s ∧ trace.refinedFoot s < hi :=
      ⟨trace.refineCode_lt_refinedFoot (inside _ on).1.le, trace.refinedFoot_lt_refineCode mem (inside _ on).2⟩
    exact iff_of_true (lift ha onA) (lift hb onB)
  · have lift {s : Visit word exterior} (mem : s ∈ trace.visits)
        (on : p.cut.cut.OnCut (coordinate word exterior s)) : ¬ (lo < trace.refinedFoot s ∧ trace.refinedFoot s < hi) := by
      rintro ⟨insideL, insideR⟩
      rcases outside _ on with before | after
      · exact lt_asymm insideL (trace.refinedFoot_lt_refineCode mem before)
      · exact lt_asymm insideR (trace.refineCode_lt_refinedFoot after.le)
    exact iff_of_false (lift ha onA) (lift hb onB)

private theorem refined_ray_ray_same_side
    (opened : stationOnBoundary word exterior = some origin)
    {a b : FiniteLink (.node root child)} {i j k l : Fin word.length}
    (ij : (a.indexedMatch valid).matching.Matches i j) (kl : (b.indexedMatch valid).matching.Matches k l) :
    let x := rayFaceCoordinate word origin false i
    let y := rayFaceCoordinate word origin true j
    let z := rayFaceCoordinate word origin false k
    let w := rayFaceCoordinate word origin true l
    let lo := trace.refineCode (min x y)
    let hi := trace.refineCode (max x y)
    (lo < trace.refineCode (min z w) ∧ trace.refineCode (min z w) < hi) ↔
      (lo < trace.refineCode (max z w) ∧ trace.refineCode (max z w) < hi) := by
  intro x y z w lo hi
  have side : (min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y) :=
    FiniteLink.pairs_nonalternating valid trace a b opened ij kl
  dsimp only [lo, hi]
  simp only [trace.refineCode_strictMono.lt_iff_lt]
  rcases le_total z w with le | le
  · simpa only [min_eq_left le, max_eq_right le] using side
  · simpa only [min_eq_right le, max_eq_left le] using side.symm

/-- The refined boundary gives one noncrossing collection of cut
chords and selected ray chords. -/
theorem BoundaryChord.nonalternating {a b c d : Nat} (first : BoundaryChord valid trace origin a b)
    (second : BoundaryChord valid trace origin c d) (opened : stationOnBoundary word exterior = some origin) :
    ¬ (a < c ∧ c < b ∧ b < d) := by
  rintro ⟨ac, cb, bd⟩
  cases first with
  | cut ha hb sameAB _ =>
    cases second with
    | cut hc hd sameCD _ => exact trace.cut_chords_nonalternating ha hc hb hd sameAB sameCD ⟨ac, cb, bd⟩
    | ray rays =>
      have side := refined_ray_cut_same_side ha hb sameAB opened rays
      exact (not_lt_of_gt ac) (side.mpr ⟨cb, bd⟩).1
  | ray rays =>
    cases second with
    | cut hc hd sameCD _ =>
      have side := refined_ray_cut_same_side hc hd sameCD opened rays
      exact (not_lt_of_gt bd) (side.mp ⟨ac, cb⟩).2
    | ray other =>
      have side := refined_ray_ray_same_side (trace := trace) opened rays other
      exact (not_lt_of_gt bd) (side.mp ⟨ac, cb⟩).2

private theorem rotated_nested_chords {period origin a b c d : Nat}
    (ab : a < b) (bc : b < c) (cd : c < d) (bound : d < period) (opening : origin < period) :
    let x := rotated period origin a
    let y := rotated period origin d
    let z := rotated period origin b
    let w := rotated period origin c
    ((min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y)) ∧
    ((min z w < x ∧ x < max z w) ↔ (min z w < y ∧ y < max z w)) := by
  dsimp only [rotated]
  by_cases ha : a < origin <;> by_cases hb : b < origin <;> by_cases hc : c < origin <;> by_cases hd : d < origin <;>
    simp only [ha, hb, hc, hd, ↓reduceIte] <;> omega

private theorem rotated_ordered_reflections {period origin a b : Nat} (opening : origin < period)
    (ha : 0 < a) (ha' : a ≤ period - a) (hb : 0 < b) (hb' : b ≤ period - b) :
    let x := rotated period origin a
    let y := rotated period origin (period - a)
    let z := rotated period origin b
    let w := rotated period origin (period - b)
    (min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y) := by
  by_cases haFixed : a = period - a
  · simp only [← haFixed, min_self, max_self]
    omega
  by_cases hbFixed : b = period - b
  · simp only [← hbFixed]
  rcases lt_trichotomy a b with lt | eq | gt
  · exact (rotated_nested_chords lt (lt_of_le_of_ne hb' hbFixed) (by omega) (by omega) opening).1
  · subst b
    dsimp only
    omega
  · exact (rotated_nested_chords gt (lt_of_le_of_ne ha' haFixed) (by omega) (by omega) opening).2

/-- Reflection pairs cannot alternate on a circle opened at any point.
The paired positions may be at unequal distances from the opening. -/
theorem rotated_reflections_nonalternating {period origin a b : Nat} (opening : origin < period)
    (ha : 0 < a) (ha' : a < period) (hb : 0 < b) (hb' : b < period) :
    let x := rotated period origin a
    let y := rotated period origin (period - a)
    let z := rotated period origin b
    let w := rotated period origin (period - b)
    (min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y) := by
  have roundA : period - (period - a) = a := by omega
  have roundB : period - (period - b) = b := by omega
  rcases le_total a (period - a) with forwardA | backA <;> rcases le_total b (period - b) with forwardB | backB
  · exact rotated_ordered_reflections opening ha forwardA hb forwardB
  · simpa only [roundB] using
      (rotated_ordered_reflections opening ha forwardA (a := a) (b := period - b) (by omega) (by omega)).symm
  · simpa only [roundA, min_comm, max_comm] using
      rotated_ordered_reflections opening (a := period - a) (b := b) (by omega) (by omega) hb forwardB
  · simpa only [roundA, roundB, min_comm, max_comm] using
      (rotated_ordered_reflections opening (a := period - a) (b := period - b)
        (by omega) (by omega) (by omega) (by omega)).symm

/-- Identifying the two boundary copies of each letter requires only
nonalternating chords on the other side of the boundary. -/
theorem mirror_letter_chords_nonalternating
    (opened : stationOnBoundary word exterior = some origin) (i j : Fin word.length) :
    let x := rayFaceCoordinate word origin false i
    let y := rayFaceCoordinate word origin true i
    let z := rayFaceCoordinate word origin false j
    let w := rayFaceCoordinate word origin true j
    (min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y) := by
  let period := 4 * (word.length + 1)
  let pos (k : Fin word.length) := 2 * (k.val + 1)
  let front (k : Fin word.length) := rotated period origin (pos k)
  let back (k : Fin word.length) := rotated period origin (period - pos k)
  have iBound := i.isLt
  have jBound := j.isLt
  have ordered :
      (min (front i) (back i) < front j ∧ front j < max (front i) (back i)) ↔
        (min (front i) (back i) < back j ∧ back j < max (front i) (back i)) :=
    rotated_reflections_nonalternating (a := pos i) (b := pos j) (period := period)
      (stationOnBoundary_bounds opened).1 (by dsimp [pos]; omega) (by dsimp [pos, period]; omega)
      (by dsimp [pos]; omega) (by dsimp [pos, period]; omega)
  intro x y z w
  cases di : goingRight word i.val <;> cases dj : goingRight word j.val <;>
    simp only [x, y, z, w, rayFaceCoordinate, letterCode, onFace, di, dj, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
  · exact ordered
  · exact ordered.symm
  · rw [min_comm, max_comm]
    exact ordered
  · rw [min_comm, max_comm]
    exact ordered.symm

/-- Refinement preserves the noncrossing pairing of the two boundary
copies of each letter. -/
theorem refined_mirror_letter_chords_nonalternating (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin) (i j : Fin word.length) :
    let x := rayFaceCoordinate word origin false i
    let y := rayFaceCoordinate word origin true i
    let z := trace.refineCode (rayFaceCoordinate word origin false j)
    let w := trace.refineCode (rayFaceCoordinate word origin true j)
    let lo := trace.refineCode (min x y)
    let hi := trace.refineCode (max x y)
    (lo < z ∧ z < hi) ↔ (lo < w ∧ w < hi) := by
  simpa only [trace.refineCode_strictMono.lt_iff_lt] using mirror_letter_chords_nonalternating opened i j

end MapFolding.GluingCandidate.AcceptedGap
