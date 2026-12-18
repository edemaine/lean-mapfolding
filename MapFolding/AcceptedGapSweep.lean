import MapFolding.AcceptedGapPairing
import Mathlib.Data.Finset.Sort

/-! The slots paired by an accepted tree account for the entering and
leaving gaps at every sweep event. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open SlabSweep

variable {word : List Junction} {exterior : WordPoint word}
variable {t : HiddenTree.Tree (Prepared.all word exterior).length 3}

noncomputable instance : Fintype (Slot t) := by
  classical
  have : Finite (Slot t) := Finite.of_injective
    (fun s : Slot t => match s with
      | .port a => Sum.inl a
      | .inner j => Sum.inr (Sum.inl j)
      | .leftExterior => Sum.inr (Sum.inr false)
      | .rightExterior => Sum.inr (Sum.inr true) :
      Slot t → TreePort t ⊕ (Turn word ⊕ Bool))
    (by intro a b eq; cases a <;> cases b <;> simp_all)
  exact Fintype.ofFinite _

private abbrev Vertex (t : HiddenTree.Tree (Prepared.all word exterior).length 3) :=
  {v // t.Contains v}

private abbrev candidate (v : Vertex t) : Prepared word exterior := (Prepared.all word exterior).get v.val

private noncomputable def portAt (v : Vertex t) (p : Port) : TreePort t :=
  (v, Classical.choose ((candidate v).port_surjective p))

private theorem portAt_kind (v : Vertex t) (p : Port) : (candidate v).port (portAt v p).2 = p :=
  Classical.choose_spec ((candidate v).port_surjective p)

private theorem portAt_eq (v : Vertex t) (p : Fin 3) : portAt v ((candidate v).port p) = (v, p) :=
  Prod.ext rfl ((candidate v).port_injective (portAt_kind v _))

private theorem portAt_injective (v : Vertex t) : Function.Injective (portAt v) := by
  intro p q eq
  rw [← portAt_kind v p, ← portAt_kind v q, eq]

private theorem portAt_mouth (v : Vertex t) (p : Port) {m : Mouth word.length}
    (read : mouth word (candidate v).state.gluing p = some m) : (portAt v p).openedMouth = m := by
  have atPort := (portAt v p).openedMouth_read
  change mouth word (candidate v).state.gluing ((candidate v).port (portAt v p).2) = _ at atPort
  rw [portAt_kind, read] at atPort
  exact (Option.some.inj atPort).symm

private theorem Turn.gaps_distinct (j : Turn word) : j.upperGap ≠ j.lowerGap := by
  intro eq
  have vals := congrArg Fin.val eq
  rcases j.property with h | h <;> simp [Turn.upperGap, Turn.lowerGap, h] at vals

/-- The only right-facing slot at position zero is the initial exterior gap. -/
theorem starts_exterior {position : WordPoint word → Nat} {last : Nat}
    (positive : ∀ s, IsStation word s → 0 < position s) :
    (GapEnd.Pairing.rightFacing (Slot.gapEnd (t := t) position last) 0).Perm [(.bottom, .top)] := by
  have enumerate := GapEnd.Pairing.facingAt_perm_map (Slot.gapEnd (t := t) position last) true 0
    [.leftExterior] (by simp) (by
      intro b
      cases b with
      | port a => have bound := positive _ a.isStation; simp [Slot.gapEnd, Nat.ne_of_gt bound]
      | inner j => have bound := positive _ j.isStation; simp [Slot.gapEnd, Nat.ne_of_gt bound]
      | leftExterior | rightExterior => simp [Slot.gapEnd])
  simpa [Slot.gapEnd] using enumerate

set_option maxHeartbeats 700000 in
/-- A turn contributes its inner slot to the incident side of the patch.
The wide side also contains the two outer ports, while the narrow side
has only the opposite port. -/
private theorem station_facing
    (valid : HiddenTree.ValidTree (searchOracles word exterior caps) t)
    {position : WordPoint word → Nat} {last : Nat}
    (bounds : ∀ s, IsStation word s → 0 < position s ∧ position s ≤ last)
    (injective : ∀ s u, IsStation word s → IsStation word u → position s = position u → s = u)
    (v : Vertex t) {d : Bool} {up down : Fin (word.length + 1)}
    (read : incidentGaps word (candidate v).state.gluing.station = some (d, up, down))
    {patch : StationPatch word} (decoded : stationPatch word (candidate v).state.gluing = some patch) :
    let i := position (candidate v).candidate.station
    let slot := Slot.gapEnd (t := t) position last
    (GapEnd.Pairing.facingAt slot patch.rightward i).Perm
      (gaps (patch.lower :: (patch.incident ++ [patch.upper]))) ∧
    (GapEnd.Pairing.facingAt slot (!patch.rightward) i).Perm (gaps [patch.lower, patch.upper]) := by
  classical
  let s := (candidate v).candidate.station
  let i := position s
  let slot := Slot.gapEnd (t := t) position last
  have sStation : IsStation word s := (portAt v .lower).isStation
  have iBounds := bounds s sStation
  have notStart : 0 ≠ i := Nat.ne_of_lt iBounds.1
  have notFinish : last + 1 ≠ i := Nat.ne_of_gt (Nat.lt_succ_of_le iBounds.2)
  obtain ⟨patch', lo, hi, across, patchRead, dir, lowerRead, upperRead, oppositeRead, narrow, wide⟩ :=
    stationPatch_gaps read
  have same := Option.some.inj (patchRead.symm.trans decoded)
  subst patch'
  let low := portAt v .lower
  let high := portAt v .upper
  let other := portAt v .opposite
  have lowMouth := portAt_mouth v .lower lowerRead
  have highMouth := portAt_mouth v .upper upperRead
  have otherMouth := portAt_mouth v .opposite oppositeRead
  have dRead : stationFacesRight word s = d := by
    change stationFacesRight word (candidate v).state.gluing.station = d
    rw [stationFacesRight, read]
    rfl
  have ports (p : Port) : (slot (.port (portAt v p))).rightward = if p = .opposite then !d else d := by
    have h := (candidate v).mouth_direction (portAt v p).2 (portAt v p).openedMouth_read
    change (portAt v p).openedMouth.rightward = if (candidate v).port (portAt v p).2 = .opposite
      then !stationFacesRight word s else stationFacesRight word s at h
    rwa [portAt_kind, dRead] at h
  have atStation (a : TreePort t) : (slot (.port a)).position = i ↔ a.1 = v := by
    constructor
    · intro eq
      exact (accepted_distinct_stations caps valid).label_injective (injective _ _ a.isStation sStation eq)
    · intro eq
      exact congrArg (fun v => position (candidate v).candidate.station) eq
  have port_account (a : TreePort t) :
      ((a = low ∨ a = high) ↔ (slot (.port a)).rightward = d ∧ (slot (.port a)).position = i) ∧
      (a = other ↔ (slot (.port a)).rightward = !d ∧ (slot (.port a)).position = i) := by
    rw [atStation]
    by_cases atV : a.1 = v
    · obtain ⟨u, p⟩ := a
      change u = v at atV
      subst u
      rw [← portAt_eq v p, ports]
      have vertex (p : Port) : (portAt v p).1 = v := rfl
      cases d <;> cases (candidate v).port p <;> simp [low, high, other, vertex, (portAt_injective v).eq_iff]
    · have different (p : Port) : a ≠ portAt v p := fun h => atV (congrArg Prod.fst h)
      simp [atV, low, high, other, different]
  let inner : List (Slot t) := if h : ∃ j : Turn word, markerPoint j.val = s then [.inner (Classical.choose h)] else []
  have inner_mem (j : Turn word) : Slot.inner j ∈ inner ↔ markerPoint j.val = s := by
    unfold inner
    split
    · rename_i existsJ
      have eq := Classical.choose_spec existsJ
      constructor
      · intro mem
        have same := Slot.inner.inj (List.mem_singleton.mp mem)
        exact same ▸ eq
      · intro atS
        have same : j = Classical.choose existsJ :=
          Subtype.ext (markerPoint_injective (atS.trans eq.symm))
        exact List.mem_singleton.mpr (congrArg Slot.inner same)
    · rename_i none
      simp only [List.not_mem_nil, false_iff]
      exact fun atS => none ⟨j, atS⟩
  have inner_only (b : Slot t) (h : b ∈ inner) : ∃ j : Turn word, b = .inner j := by
    unfold inner at h
    split at h
    · exact ⟨_, List.mem_singleton.mp h⟩
    · simp at h
  have innerPos (j : Turn word) : (slot (.inner j)).position = i ↔ markerPoint j.val = s := by
    constructor
    · exact injective _ _ j.isStation sStation
    · exact congrArg position
  have innerDir (j : Turn word) (atS : markerPoint j.val = s) : j.innerMouth.rightward = d := by
    have stationRead := j.read
    rw [atS] at stationRead
    exact congrArg Prod.fst (Option.some.inj (stationRead.symm.trans read))
  let large := Slot.port low :: (inner ++ [Slot.port high])
  have lowHigh : low ≠ high := fun eq => (by decide : (Port.lower : Port) ≠ .upper) ((portAt_injective v) eq)
  have noPort (a : TreePort t) : Slot.port a ∉ inner := by
    intro mem
    obtain ⟨_, falseEq⟩ := inner_only _ mem
    contradiction
  have noLeft : (Slot.leftExterior : Slot t) ∉ inner := by
    intro mem
    obtain ⟨_, falseEq⟩ := inner_only _ mem
    contradiction
  have noRight : (Slot.rightExterior : Slot t) ∉ inner := by
    intro mem
    obtain ⟨_, falseEq⟩ := inner_only _ mem
    contradiction
  have largeDistinct : large.Nodup := by
    have innerDistinct : inner.Nodup := by unfold inner; split <;> simp
    simp [large, List.nodup_append, noPort, lowHigh, innerDistinct]
    intro j mem eq
    exact noPort high (eq ▸ mem)
  have largeExact (b : Slot t) : b ∈ large ↔ (slot b).rightward = d ∧ (slot b).position = i := by
    cases b with
    | port a => simpa [large, noPort] using (port_account a).1
    | inner j =>
      simp only [large, List.mem_cons, List.mem_append, reduceCtorEq, false_or]
      rw [inner_mem, innerPos]
      simp only [List.not_mem_nil, or_false]
      exact ⟨fun here => ⟨innerDir j here, here⟩, And.right⟩
    | leftExterior | rightExterior =>
      simp [large, slot, Slot.gapEnd, noLeft, noRight, notStart, notFinish]
  have smallExact (b : Slot t) :
      b ∈ [Slot.port other] ↔ (slot b).rightward = !d ∧ (slot b).position = i := by
    cases b with
    | port a => simpa using (port_account a).2
    | inner j =>
      simp only [List.mem_singleton, reduceCtorEq, innerPos, false_iff]
      rintro ⟨face, atS⟩
      have right := innerDir j atS
      change j.innerMouth.rightward = !d at face
      cases d <;> simp_all
    | leftExterior | rightExterior =>
      simp [slot, Slot.gapEnd, notStart, notFinish]
  have wideListed := GapEnd.Pairing.facingAt_perm_map slot d i large largeDistinct largeExact
  have narrowListed := GapEnd.Pairing.facingAt_perm_map slot (!d) i [Slot.port other] (by simp) smallExact
  have innerListed : inner.map (fun b => (slot b).walls) =
      if up = down then [] else [(.run (gapRun word down), .run (gapRun word up))] := by
    unfold inner
    split
    · rename_i existsJ
      let j := Classical.choose existsJ
      have atS : markerPoint j.val = s := Classical.choose_spec existsJ
      have turnRead := j.read
      rw [atS] at turnRead
      have eq := Option.some.inj (turnRead.symm.trans read)
      have upEq : j.upperGap = up := congrArg (fun x => x.2.1) eq
      have downEq : j.lowerGap = down := congrArg (fun x => x.2.2) eq
      have ne : up ≠ down := upEq ▸ downEq ▸ j.gaps_distinct
      simp only [ite_eq_right ne, List.map_singleton, slot, Slot.gapEnd]
      change [j.innerMouth.slabGap] = _
      rw [show j.innerMouth =
        ⟨j.innerMouth.rightward, some up, some down, 0⟩ from by
          simp only [Turn.innerMouth, upEq, downEq]]
      rfl
    · rename_i noTurn
      have endPoint : s.val = 0 ∨ s.val = word.length + 1 := by
        by_cases zero : s.val = 0
        · exact Or.inl zero
        by_cases final : s.val = word.length + 1
        · exact Or.inr final
        have turn := sStation.resolve_left (fun eq => zero (congrArg Fin.val eq)) |>.resolve_left final
        have bound : s.val - 1 < word.length := by have := s.isLt; omega
        let j : Fin word.length := ⟨s.val - 1, bound⟩
        have atS : markerPoint j = s := Fin.ext (by dsimp [markerPoint, j]; omega)
        rw [List.getElem?_eq_getElem bound, Option.some.injEq, Option.some.injEq] at turn
        exact (noTurn ⟨⟨j, turn⟩, atS⟩).elim
      have equal : up = down := by
        change incidentGaps word s = some (d, up, down) at read
        rcases endPoint with zero | final
        · simp only [incidentGaps, zero, ite_true] at read
          have eq := Option.some.inj read
          exact (congrArg (fun x => x.2.1) eq).symm.trans (congrArg (fun x => x.2.2) eq)
        · simp only [incidentGaps, final, dite_eq_left] at read
          have eq := Option.some.inj read
          exact (congrArg (fun x => x.2.1) eq).symm.trans (congrArg (fun x => x.2.2) eq)
      simp [equal]
  refine ⟨?_, ?_⟩
  · simp only [large, List.map_cons, List.map_append, innerListed] at wideListed
    simpa [dir, i, s, slot, Slot.gapEnd, low, high, lowMouth, highMouth, wide] using wideListed
  · simpa [dir, i, s, slot, Slot.gapEnd, other, otherMouth, narrow] using narrowListed

/-- Station events lie between slabs `i` and `i + 1`, so the event
position of the station with index `i` is `i + 1`. -/
noncomputable def stationPosition {last : Nat} (stations : Fin last ≃ {s // IsStation word s})
    (s : WordPoint word) : Nat := by
  classical
  exact if h : IsStation word s then (stations.symm ⟨s, h⟩).val + 1 else 0

theorem stationPosition_of_station {last : Nat} (stations : Fin last ≃ {s // IsStation word s})
    (s : {s // IsStation word s}) :
    stationPosition stations s.val = (stations.symm s).val + 1 :=
  dite_eq_left s.property

/-- The events at or before an abscissa are exactly those passed in
its slab. At a station the half-open convention uses the slab to its right. -/
def SlabAt {last : Nat} (stations : Fin last ≃ {s // IsStation word s})
    (x : WordPoint word → Nat) (p : Nat) (i : Fin last) : Prop :=
  ∀ s : {s // IsStation word s}, stationPosition stations s.val ≤ i.val ↔ x s.val ≤ p

theorem SlabAt.after {last : Nat} {stations : Fin last ≃ {s // IsStation word s}}
    {x : WordPoint word → Nat} {p : Nat} {i : Fin last} (slab : SlabAt stations x p i)
    (s : {s // IsStation word s}) : i.val < stationPosition stations s.val ↔ p < x s.val := by
  exact Nat.not_le.symm.trans ((not_congr (slab s)).trans Nat.not_le)

theorem exists_slab_at {last : Nat} {stations : Fin last ≃ {s // IsStation word s}}
    {x : WordPoint word → Nat} (sorted : StrictMono fun i => x (stations i).val)
    {p : Nat} (notPast : ∃ s, IsStation word s ∧ p < x s) :
    ∃ i : Fin last, SlabAt stations x p i := by
  let after := Finset.univ.filter fun i : Fin last => p < x (stations i).val
  obtain ⟨s, hs, follows⟩ := notPast
  have nonempty : after.Nonempty := ⟨stations.symm ⟨s, hs⟩, by simp [after, follows]⟩
  let i := after.min' nonempty
  have next : p < x (stations i).val := (Finset.mem_filter.mp (Finset.min'_mem after nonempty)).2
  refine ⟨i, fun u => ?_⟩
  rw [stationPosition_of_station stations u]
  have rank (j : Fin last) : j.val + 1 ≤ i.val ↔ x (stations j).val ≤ p := by
    constructor
    · intro before
      by_contra! later
      have member : j ∈ after := by simp [after, later]
      have le : i.val ≤ j.val := Finset.min'_le after j member
      omega
    · intro le
      exact Nat.succ_le_of_lt (sorted.lt_iff_lt.mp (le.trans_lt next))
  simpa only [stations.apply_symm_apply] using rank (stations.symm u)

theorem SlabAt.run_active {last : Nat} {stations : Fin last ≃ {s // IsStation word s}}
    {x : WordPoint word → Nat} {p : Nat} {i : Fin last} (slab : SlabAt stations x p i)
    {cuts : Fin last → GluingCandidate word.length}
    (location : ∀ j, (cuts j).station = (stations j).val)
    {patch : Fin last → StationPatch word} (decoded : ∀ j, stationPatch word (cuts j) = some (patch j))
    {left right : RunIndex word → Nat} (extents : StationPatch.RunExtents patch left right)
    (g : Fin (word.length + 1)) :
    (left (gapRun word g) ≤ i.val ∧ i.val ≤ right (gapRun word g)) ↔
      (x (runLeftPoint g).val ≤ p ∧ p < x (runRightPoint g).val) := by
  obtain ⟨birth, death⟩ := extents.endpoint_positions location decoded g
  rw [birth, death, ← stationPosition_of_station]
  apply and_congr (slab _)
  rw [← slab.after, stationPosition_of_station]
  omega

/-- The interval list realizes the directed checked links of the tree. -/
structure RecordsLinks {last : Nat} (stations : Fin last ≃ {s // IsStation word s})
    (pieces : List (GapInterval (SlabWall word))) : Prop where
  interval_of_link : let slot := Slot.gapEnd (t := t) (stationPosition stations) last
    ∀ a b, Linked a b → (slot a).rightward = true →
      ∃ p ∈ pieces, p.left = (slot a).position ∧ p.right = (slot b).position ∧
        p.walls = (slot a).walls ∧ p.walls = (slot b).walls
  link_of_interval : let slot := Slot.gapEnd (t := t) (stationPosition stations) last
    ∀ p ∈ pieces, ∃ a b, Linked a b ∧ (slot a).rightward = true ∧
      p.left = (slot a).position ∧ p.right = (slot b).position ∧
        p.walls = (slot a).walls ∧ p.walls = (slot b).walls

/-- Every accepted tree with consistent horizontal coordinates and a
strictly increasing station order has a vertical sweep of its checked gaps. -/
theorem exists_height_sweep (valid : HiddenTree.ValidTree (searchOracles word exterior caps) t)
    {x : WordPoint word → Nat} (coords : ∀ s u, Horizontal.Before t s u → x s < x u)
    {last : Nat} (stationAt : Fin last ≃ {v // t.Contains v})
    (sorted : StrictMono fun i => x (candidate (stationAt i)).candidate.station) :
    ∃ (pieces : List (GapInterval (SlabWall word))) (patch : Fin last → StationPatch word)
      (left right height : RunIndex word → Nat),
      (∀ i, stationPatch word (candidate (stationAt i)).state.gluing = some (patch i)) ∧
      (∀ i : Fin last, (patch i).FitsIntervals pieces i.val) ∧
      StationPatch.RunExtents patch left right ∧
      ((GapInterval.atSlab pieces 0).Perm [(.bottom, .top)]) ∧
      Function.Injective height ∧
      (∀ a, height a < (runNumber word word.length + 1) ^ 2) ∧
      (∀ a b, Vertical.Below t a b → height a < height b) ∧
      RecordsLinks (t := t) (stationAt.trans (acceptedStationEquiv caps valid)) pieces ∧
      ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ GapInterval.atSlab pieces i →
        height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c →
          ¬ (height a < height c ∧ height c < height b) := by
  classical
  let stations := stationAt.trans (acceptedStationEquiv caps valid)
  let position := stationPosition stations
  have rank {s : WordPoint word} (h : IsStation word s) : position s = (stations.symm ⟨s, h⟩).val + 1 :=
    stationPosition_of_station stations ⟨s, h⟩
  have bounds (s : WordPoint word) (h : IsStation word s) : 0 < position s ∧ position s ≤ last := by
    rw [rank h]
    exact ⟨Nat.zero_lt_succ _, (stations.symm ⟨s, h⟩).isLt⟩
  have distinct (s u : WordPoint word) (hs : IsStation word s) (hu : IsStation word u)
      (same : position s = position u) : s = u := by
    rw [rank hs, rank hu] at same
    exact congrArg Subtype.val (stations.symm.injective (Fin.ext (Nat.succ.inj same)))
  have increasing : ∀ s u, IsStation word s → IsStation word u →
      Horizontal.Before t s u → position s < position u := by
    intro s u hs hu before
    rw [rank hs, rank hu]
    apply Nat.succ_lt_succ
    apply sorted.lt_iff_lt.mp
    change x (stations (stations.symm ⟨s, hs⟩)).val < x (stations (stations.symm ⟨u, hu⟩)).val
    simpa only [stations.apply_symm_apply] using coords s u before
  let pairs := pairing valid coords increasing bounds
  let slot := Slot.gapEnd (t := t) position last
  have initial : (GapInterval.atSlab pairs.intervals 0).Perm [(.bottom, .top)] := by
    rw [pairs.atSlab_zero_intervals]
    exact starts_exterior (fun s hs => (bounds s hs).1)
  have patchAt (i : Fin last) :
      ∃ p, stationPatch word (candidate (stationAt i)).state.gluing = some p ∧
        p.IntervalEnds pairs.intervals i.val := by
    let v := stationAt i
    obtain ⟨⟨dir, up, down⟩, read⟩ := (candidate v).incidentGaps_some
    obtain ⟨p, _, _, _, decoded, _, _⟩ := stationPatch_gaps read
    obtain ⟨large, small⟩ := station_facing valid bounds distinct v read decoded
    have atI : position (candidate v).candidate.station = i.val + 1 := by
      change position (stations i).val = i.val + 1
      rw [rank (stations i).property]
      simp
    change (GapEnd.Pairing.facingAt slot p.rightward (position (candidate v).candidate.station)).Perm _ at large
    change (GapEnd.Pairing.facingAt slot (!p.rightward) (position (candidate v).candidate.station)).Perm _ at small
    rw [atI] at large small
    refine ⟨p, decoded, ⟨(pairs.endsAt_intervals _).trans ?_, (pairs.startsAt_intervals _) ▸ ?_⟩⟩
    · cases side : p.rightward
      · simpa [side] using large
      · simpa [side] using small
    · cases side : p.rightward
      · simpa [side] using small
      · simpa [side] using large
  choose patch decoded ends using patchAt
  obtain ⟨left, right, extents⟩ := exists_runExtents_of_station_order coords stations sorted
    (fun i => (candidate (stationAt i)).state.gluing) patch (fun _ => rfl) decoded
  obtain ⟨fits, _⟩ := extents.fits_and_occurs initial ends
  obtain ⟨height, inj, bound, below, adjacency⟩ :=
    Vertical.exists_heights_of_station_endpoints caps valid stationAt stationAt.surjective
      patch decoded ends left right extents initial
  exact ⟨pairs.intervals, patch, left, right, height, decoded, fits, extents, initial, inj, bound, below,
    ⟨fun _ _ link facing => interval_of_link valid coords increasing bounds link facing,
     fun _ mem => link_of_interval valid coords increasing bounds mem⟩, adjacency⟩

/-- Distinct station coordinates induce a sweep order of precisely the
stations used by the accepted tree. -/
theorem exists_sorted_stations (valid : HiddenTree.ValidTree (searchOracles word exterior caps) t)
    {x : WordPoint word → Nat} (separated : Set.InjOn x {s | IsStation word s}) :
    ∃ (last : Nat) (stationAt : Fin last ≃ {v // t.Contains v}),
      StrictMono fun i => x (candidate (stationAt i)).candidate.station := by
  classical
  let coord (v : Vertex t) := x (candidate v).candidate.station
  have injective : Function.Injective coord := by
    intro v u eq
    exact (accepted_distinct_stations caps valid).label_injective
      (separated (portAt v .lower).isStation (portAt u .lower).isStation eq)
  let stations := Equiv.ofInjective coord injective
  let : Fintype (Set.range coord) := Fintype.ofEquiv (Vertex t) stations
  let sorted := Fintype.orderIsoFinOfCardEq (Set.range coord) rfl
  let stationAt := sorted.toEquiv.trans stations.symm
  refine ⟨_, stationAt, fun i j lt => ?_⟩
  have increasing := sorted.strictMono lt
  have image (b : Set.range coord) : coord (stations.symm b) = b.val :=
    congrArg Subtype.val (stations.apply_symm_apply b)
  change coord (stations.symm (sorted i)) < coord (stations.symm (sorted j))
  rw [image, image]
  exact increasing

/-- The accepted-tree checks force all strict vertical inequalities
once the horizontal inequalities have a solution. -/
theorem exists_heights_of_horizontal (valid : HiddenTree.ValidTree (searchOracles word exterior caps) t)
    (acyclic : Relation.Acyclic (Horizontal.Before t)) :
    ∃ height : RunIndex word → Nat, Function.Injective height ∧
      (∀ a, height a < (runNumber word word.length + 1) ^ 2) ∧
      ∀ a b, Vertical.Below t a b → height a < height b := by
  obtain ⟨x, injective, _, order⟩ := (exists_injective_rank_iff (Horizontal.Before t)).mp acyclic
  obtain ⟨_, stations, sorted⟩ := exists_sorted_stations valid injective.injOn
  obtain ⟨_, _, _, _, height, _, _, _, _, distinct, bounded, below, _⟩ :=
    exists_height_sweep valid order stations sorted
  exact ⟨height, distinct, bounded, below⟩

/-- The station order, gap pieces, and run heights of one accepted
sweep. The order of the cuts is the order induced by the coordinates. -/
structure HeightSweep (valid : HiddenTree.ValidTree (searchOracles word exterior caps) t)
    (x : WordPoint word → Nat) where
  last : Nat
  stationAt : Fin last ≃ {v // t.Contains v}
  sorted : StrictMono fun i => x (candidate (stationAt i)).candidate.station
  pieces : List (GapInterval (SlabWall word))
  patch : Fin last → StationPatch word
  left : RunIndex word → Nat
  right : RunIndex word → Nat
  height : RunIndex word → Nat
  decoded : ∀ i, stationPatch word (candidate (stationAt i)).state.gluing = some (patch i)
  fits : ∀ i, (patch i).FitsIntervals pieces i.val
  extents : StationPatch.RunExtents patch left right
  initial : (GapInterval.atSlab pieces 0).Perm [(.bottom, .top)]
  injective : Function.Injective height
  bounded : ∀ a, height a < (runNumber word word.length + 1) ^ 2
  below : ∀ a b, Vertical.Below t a b → height a < height b
  recorded : RecordsLinks (t := t) (stationAt.trans (acceptedStationEquiv caps valid)) pieces
  adjacent : ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ GapInterval.atSlab pieces i →
    height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c →
      ¬ (height a < height c ∧ height c < height b)

noncomputable abbrev HeightSweep.stations {valid : HiddenTree.ValidTree (searchOracles word exterior caps) t}
    {x : WordPoint word → Nat} (sweep : HeightSweep valid x) :=
  sweep.stationAt.trans (acceptedStationEquiv caps valid)

theorem exists_heightSweep (valid : HiddenTree.ValidTree (searchOracles word exterior caps) t)
    {x : WordPoint word → Nat} (coords : ∀ s u, Horizontal.Before t s u → x s < x u)
    (separated : Set.InjOn x {s | IsStation word s}) : Nonempty (HeightSweep valid x) := by
  obtain ⟨last, stationAt, sorted⟩ := exists_sorted_stations valid separated
  obtain ⟨pieces, patch, left, right, height, decoded, fits, extents, initial, injective, bounded, below,
    recorded, adjacent⟩ := exists_height_sweep valid coords stationAt sorted
  exact ⟨⟨last, stationAt, sorted, pieces, patch, left, right, height, decoded, fits, extents, initial, injective,
    bounded, below, recorded, adjacent⟩⟩

end MapFolding.GluingCandidate.AcceptedGap
