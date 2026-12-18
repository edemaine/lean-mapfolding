import MapFolding.SlabSweep

/-! Ports of a gluing candidate specify the gaps that appear and disappear
at its station. Finite caps supply the gap between incident runs at a turn. -/

namespace MapFolding.GluingCandidate

open SlabSweep

/-- Runs and the two different unbounded walls of a slab. -/
inductive SlabWall (word : List Junction)
  | bottom
  | run (index : RunIndex word)
  | top
  deriving DecidableEq

private def slabWall {word : List Junction} (unbounded : SlabWall word)
    (gap : Option (Fin (word.length + 1))) : SlabWall word :=
  (gap.map (fun g => SlabWall.run (gapRun word g))).getD unbounded

/-- The two walls of the gap at a mouth, from lower to upper. -/
def Mouth.slabGap {word : List Junction} (m : Mouth word.length) : SlabWall word × SlabWall word :=
  (slabWall .bottom m.lower, slabWall .top m.upper)

theorem Mouth.slabGap_orientation {word : List Junction} (m : Mouth word.length) :
    (m.slabGap : SlabWall word × SlabWall word).1 ≠ .top ∧ (m.slabGap : SlabWall word × SlabWall word).2 ≠ .bottom := by
  cases lo : m.lower <;> cases hi : m.upper <;> simp [Mouth.slabGap, slabWall, lo, hi]

theorem Mouth.slabGap_finite {word : List Junction} {m : Mouth word.length} {a b : RunIndex word}
    (walls : m.slabGap = (.run a, .run b)) :
    ∃ lo hi, m.lower = some lo ∧ m.upper = some hi ∧ gapRun word lo = a ∧ gapRun word hi = b := by
  cases lo : m.lower <;> cases hi : m.upper <;> simp [Mouth.slabGap, slabWall, lo, hi] at walls ⊢
  exact walls

theorem Mouth.slabGap_upper {word : List Junction} {m : Mouth word.length} {a : RunIndex word}
    (wall : (m.slabGap : SlabWall word × SlabWall word).2 = .run a) :
    ∃ g, m.upper = some g ∧ gapRun word g = a := by
  cases h : m.upper <;> simp [Mouth.slabGap, slabWall, h] at wall ⊢
  exact wall

theorem Mouth.slabGap_exposed {word : List Junction} {m : Mouth word.length}
    (wall : (m.slabGap : SlabWall word × SlabWall word).1 = .bottom) : m.lower = none := by
  cases h : m.lower <;> simp [Mouth.slabGap, slabWall, h] at wall ⊢

private theorem same_slabWall {word : List Junction} (unbounded : SlabWall word)
    {a b : Option (Fin (word.length + 1))} (span : WallSpan word a b) :
    slabWall unbounded a = slabWall unbounded b := by
  cases a <;> cases b
  · rfl
  · contradiction
  · contradiction
  · exact congrArg SlabWall.run (Fin.ext span.1)

/-- A strip gives one gap with the same run labels or exterior walls at
both of its station endpoints. -/
theorem PortStrip.slabGap_eq {word : List Junction} {v u : CandidateState word.length} {p q : Port}
    (strip : PortStrip word v u p q) : strip.left.slabGap = strip.right.slabGap := by
  exact Prod.ext (same_slabWall .bottom strip.wall_spans.2) (same_slabWall .top strip.wall_spans.1)

/-- The ordered local walls at a station. All its incident runs lie on
the side indicated by `rightward`. An endpoint has one incident run,
while a turn has two. -/
structure StationPatch (word : List Junction) where
  rightward : Bool
  lower : SlabWall word
  upper : SlabWall word
  incident : List (SlabWall word)

def stationPatch (word : List Junction) (g : GluingCandidate word.length) :
    Option (StationPatch word) := do
  let (side, up, down) ← incidentGaps word g.station
  return ⟨side, slabWall .bottom g.bottomGap, slabWall .top g.topGap,
    if up = down then [.run (gapRun word down)] else [.run (gapRun word down), .run (gapRun word up)]⟩

/-- Changing the active runs at a station leaves one gap on the side with
no incident runs. The other side has the lower port, the inner turn gap
when present, and the upper port, in that order. -/
theorem stationPatch_gaps {word : List Junction} {g : GluingCandidate word.length}
    {side : Bool} {up down : Fin (word.length + 1)}
    (read : incidentGaps word g.station = some (side, up, down)) :
    ∃ patch lo hi across,
      stationPatch word g = some patch ∧ patch.rightward = side ∧
      mouth word g .lower = some lo ∧ mouth word g .upper = some hi ∧
      mouth word g .opposite = some across ∧
      gaps (patch.lower :: [patch.upper]) = [across.slabGap] ∧
      gaps (patch.lower :: (patch.incident ++ [patch.upper])) =
        lo.slabGap :: ((if up = down then [] else [(.run (gapRun word down), .run (gapRun word up))]) ++
          [hi.slabGap]) := by
  let patch : StationPatch word :=
    ⟨side, slabWall .bottom g.bottomGap, slabWall .top g.topGap,
      if up = down then [.run (gapRun word down)] else [.run (gapRun word down), .run (gapRun word up)]⟩
  let lo : Mouth word.length := ⟨side, some down, g.bottomGap, 0⟩
  let hi : Mouth word.length := ⟨side, g.topGap, some up, g.difference⟩
  let across : Mouth word.length := ⟨!side, g.topGap, g.bottomGap, g.difference⟩
  refine ⟨patch, lo, hi, across, ?_, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · simp [stationPatch, read, patch]
  · simp [mouth, read, lo]
  · simp [mouth, read, hi]
  · simp [mouth, read, across]
  · by_cases same : up = down
    · subst up
      simp [patch, gaps, lo, hi, Mouth.slabGap, slabWall]
    · simp [patch, gaps, lo, hi, Mouth.slabGap, slabWall, same]

private theorem goingRight_runEnd (word : List Junction) (g : Fin (word.length + 1)) (dir : Bool) :
    goingRight word (runEnd word g dir).gap.val = goingRight word g.val := by
  exact congrArg (fun n : Nat => n % 2 == 0) (runEnd_same_run word g dir)

theorem arriving_run_direction (word : List Junction) (g : Fin (word.length + 1)) (dir : Bool)
    (arrives : (runEnd word g dir).gap.val + 1 = (runEnd word g dir).station.val) :
    goingRight word (runEnd word g dir).gap.val = dir := by
  rw [goingRight_runEnd]
  have side := runEnd_side word g dir
  by_cases same : dir = goingRight word g.val
  · exact same.symm
  · simp only [same, ite_false] at side
    omega

/-- A checked finite cap supplies exactly the inner gap of the turn that
terminates it. Its two walls and the side of that turn agree with the cap. -/
theorem finiteCap_incidentGaps {word : List Junction} {m cap : Mouth word.length}
    (closed : finiteCap word m = some cap) :
    ∃ upper lower, m.upper = some upper ∧ m.lower = some lower ∧
      let up := runEnd word upper m.rightward
      let down := runEnd word lower m.rightward
      up.station = down.station ∧ up.gap ≠ down.gap ∧
        incidentGaps word up.station = some (cap.rightward, up.gap, down.gap) ∧
        (cap.slabGap : SlabWall word × SlabWall word) = m.slabGap := by
  obtain ⟨upper, lower, upperEq, lowerEq, meet, capEq, turn⟩ := finiteCap_target closed
  let up := runEnd word upper m.rightward
  let down := runEnd word lower m.rightward
  let q := up.station
  change q = down.station at meet
  change (word[q.val - 1]? = some .east ∧ up.gap.val + 1 = q.val ∧ down.gap.val = q.val) ∨
    (word[q.val - 1]? = some .west ∧ down.gap.val + 1 = q.val ∧ up.gap.val = q.val) at turn
  change cap = ⟨!m.rightward, some up.gap, some down.gap, 0⟩ at capEq
  have arriving : q.val ≠ 0 := by
    rcases turn with ⟨_, before, _⟩ | ⟨_, before, _⟩ <;> omega
  have interior : q.val ≠ word.length + 1 := by
    intro last
    have past : word[q.val - 1]? = none :=
      List.getElem?_eq_none (by omega)
    rcases turn with ⟨code, _, _⟩ | ⟨code, _, _⟩ <;> rw [past] at code <;> contradiction
  have upWall : gapRun word up.gap = gapRun word upper :=
    Fin.ext (runEnd_same_run word upper m.rightward)
  have downWall : gapRun word down.gap = gapRun word lower :=
    Fin.ext (runEnd_same_run word lower m.rightward)
  refine ⟨upper, lower, upperEq, lowerEq, meet, ?_, ?_, ?_⟩
  · intro eq
    have vals := congrArg Fin.val eq
    change up.gap.val = down.gap.val at vals
    rcases turn with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;> omega
  · rw [capEq]
    change incidentGaps word q = some (!m.rightward, up.gap, down.gap)
    let before : Fin (word.length + 1) := ⟨q.val - 1, by have := q.isLt; omega⟩
    let after : Fin (word.length + 1) := ⟨q.val, by have := q.isLt; omega⟩
    simp only [incidentGaps, arriving, interior, ite_false, dite_false]
    change (match word[q.val - 1]? with
      | some .east => some (!goingRight word before.val, before, after)
      | some .west => some (!goingRight word before.val, after, before)
      | _ => none) = _
    rcases turn with ⟨code, beforeEq, afterEq⟩ | ⟨code, beforeEq, afterEq⟩
    · have first : before = up.gap := Fin.ext (by dsimp [before]; omega)
      have second : after = down.gap := Fin.ext afterEq.symm
      have dir := arriving_run_direction word upper m.rightward beforeEq
      rw [code, first, second, dir]
    · have first : before = down.gap := Fin.ext (by dsimp [before]; omega)
      have second : after = up.gap := Fin.ext afterEq.symm
      have arrive : down.gap.val + 1 = down.station.val := beforeEq.trans (congrArg Fin.val meet)
      have dir := arriving_run_direction word lower m.rightward arrive
      rw [code, first, second, dir]
  · simp [capEq, Mouth.slabGap, slabWall, upperEq, lowerEq, upWall, downWall]

/-- A station's incident gaps are recorded on the side occupied by its
runs, and its opposite gap is recorded on the other side. -/
def StationPatch.OnSlabs {word : List Junction} (p : StationPatch word)
    (atSlab : Nat → List (SlabWall word × SlabWall word)) (i : Nat) : Prop :=
  (∀ edge ∈ gaps (p.lower :: (p.incident ++ [p.upper])),
    edge ∈ atSlab (if p.rightward then i + 1 else i)) ∧
  (∀ edge ∈ gaps (p.lower :: [p.upper]),
    edge ∈ atSlab (if p.rightward then i else i + 1))

private theorem recorded_mouth {word : List Junction} {g : GluingCandidate word.length}
    {p : Port} {m : Mouth word.length} (read : mouth word g p = some m)
    {patch : StationPatch word} (decoded : stationPatch word g = some patch)
    {atSlab : Nat → List (SlabWall word × SlabWall word)} {i : Nat} (placed : patch.OnSlabs atSlab i) :
    ∃ j ≤ i + 1, m.slabGap ∈ atSlab j := by
  cases incident : incidentGaps word g.station with
  | none => simp [mouth, incident] at read
  | some data =>
    obtain ⟨side, up, down⟩ := data
    obtain ⟨found, lo, hi, across, hFound, _, hLo, hHi, hAcross, narrow, wide⟩ :=
      stationPatch_gaps incident
    have eq := Option.some.inj (decoded.symm.trans hFound)
    subst found
    have outerBound : (if patch.rightward then i else i + 1) ≤ i + 1 := by split <;> omega
    have innerBound : (if patch.rightward then i + 1 else i) ≤ i + 1 := by split <;> omega
    cases p with
    | lower =>
      have eq := Option.some.inj (read.symm.trans hLo)
      subst lo
      exact ⟨_, innerBound, placed.1 _ (by simp [wide])⟩
    | upper =>
      have eq := Option.some.inj (read.symm.trans hHi)
      subst hi
      exact ⟨_, innerBound, placed.1 _ (by simp [wide])⟩
    | opposite =>
      have eq := Option.some.inj (read.symm.trans hAcross)
      subst across
      exact ⟨_, outerBound, placed.2 _ (by simp [narrow])⟩

private theorem recorded_inner_gap {word : List Junction} {g : GluingCandidate word.length}
    {side : Bool} {up down : Fin (word.length + 1)}
    (read : incidentGaps word g.station = some (side, up, down)) (distinct : up ≠ down)
    {patch : StationPatch word} (decoded : stationPatch word g = some patch)
    {atSlab : Nat → List (SlabWall word × SlabWall word)} {i : Nat} (placed : patch.OnSlabs atSlab i) :
    ∃ j ≤ i + 1, (SlabWall.run (gapRun word down), SlabWall.run (gapRun word up)) ∈ atSlab j := by
  obtain ⟨found, _, _, _, hFound, _, _, _, _, _, wide⟩ := stationPatch_gaps read
  have eq := Option.some.inj (decoded.symm.trans hFound)
  subst found
  refine ⟨if patch.rightward then i + 1 else i, by split <;> omega, placed.1 _ ?_⟩
  simp [wide, distinct]

private theorem incidentGaps_east {word : List Junction} {j : Fin word.length}
    (turn : word[j.val] = .east) :
    incidentGaps word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) =
      some (!goingRight word j.val, j.castSucc, j.succ) := by
  simp [incidentGaps, j.isLt.ne, turn, Fin.ext_iff]

private theorem incidentGaps_west {word : List Junction} {j : Fin word.length}
    (turn : word[j.val] = .west) :
    incidentGaps word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) =
      some (!goingRight word j.val, j.succ, j.castSucc) := by
  simp [incidentGaps, j.isLt.ne, turn, Fin.ext_iff]

/-- Once every station patch of an accepted tree is recorded on its two
slabs, every vertical inequality of the tree has a gap witnessing it.
A turn uses its inner gap and a finite mouth uses its port gap. -/
theorem accepted_below_witnessed_by_gaps {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (capOK : Prepared word exterior → Fin 3 → Bool)
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    (atSlab : Nat → List (SlabWall word × SlabWall word)) (last : Nat)
    (recorded : ∀ v, t.Contains v → ∃ i < last, ∃ patch,
      stationPatch word ((Prepared.all word exterior).get v).state.gluing = some patch ∧
        patch.OnSlabs atSlab i) :
    ∀ a b, Vertical.Below t a b → ∃ i ≤ last, (.run a, .run b) ∈ atSlab i := by
  intro a b below
  have opening : IsStation word exterior := by
    cases t with
    | node root child =>
      exact (openStation_isStation (ExteriorCandidate.openContacts_station_eq
        ((Prepared.all word exterior).get root).contacts_eq)).1
  have fromTurn {j : Fin word.length} {side : Bool} {up down : Fin (word.length + 1)}
      (station : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word))
      (read : incidentGaps word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) = some (side, up, down))
      (distinct : up ≠ down) :
      ∃ i ≤ last, (.run (gapRun word down), .run (gapRun word up)) ∈ atSlab i := by
    obtain ⟨v, occurs, atStation⟩ := accepted_covers capOK valid ((openStation_exists opening).mp station)
    obtain ⟨i, hi, patch, decoded, placed⟩ := recorded v occurs
    have same : ((Prepared.all word exterior).get v).state.gluing.station =
        (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) := atStation
    rw [← same] at read
    obtain ⟨k, hk, mem⟩ := recorded_inner_gap read distinct decoded placed
    exact ⟨k, by omega, mem⟩
  cases below with
  | east j turn =>
    have station : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) :=
      Or.inr (Or.inr (Or.inl (by simp [turn])))
    refine fromTurn station (incidentGaps_east turn) ?_
    intro eq
    have vals := congrArg Fin.val eq
    change j.val = j.val + 1 at vals
    omega
  | west j turn =>
    have station : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) :=
      Or.inr (Or.inr (Or.inr (by simp [turn])))
    refine fromTurn station (incidentGaps_west turn) ?_
    intro eq
    have vals := congrArg Fin.val eq
    change j.val + 1 = j.val at vals
    omega
  | walls mem p read top bottom =>
    obtain ⟨i, hi, patch, decoded, placed⟩ := recorded _ mem
    obtain ⟨k, hk, hit⟩ := recorded_mouth read decoded placed
    exact ⟨k, by omega, by simpa [Mouth.slabGap, slabWall, top, bottom] using hit⟩

/-- The two lists of interval endpoints at the sweep event for a station.
The lower and upper exterior contacts persist across the event. -/
structure StationPatch.IntervalEnds {word : List Junction} (patch : StationPatch word)
    (pieces : List (GapInterval (SlabWall word))) (i : Nat) : Prop where
  leaving : (GapInterval.endsAt pieces (i + 1)).Perm
    (gaps (patch.lower :: ((if patch.rightward then [] else patch.incident) ++ [patch.upper])))
  entering : (GapInterval.startsAt pieces (i + 1)).Perm
    (gaps (patch.lower :: ((if patch.rightward then patch.incident else []) ++ [patch.upper])))

/-- The interval endpoints give a valid local replacement of the live gaps. -/
structure StationPatch.FitsIntervals {word : List Junction} (patch : StationPatch word)
    (pieces : List (GapInterval (SlabWall word))) (i : Nat) : Prop
    extends patch.IntervalEnds pieces i where
  distinct : patch.incident.Nodup
  fresh : ∀ a ∈ patch.incident, patch.rightward = true →
    ∀ edge ∈ GapInterval.atSlab pieces i, edge.1 ≠ a ∧ edge.2 ≠ a

theorem StationPatch.FitsIntervals.move {word : List Junction} {patch : StationPatch word}
    {pieces : List (GapInterval (SlabWall word))} {i : Nat}
    (fits : patch.FitsIntervals pieces i) :
    Nonempty (GapMove (GapInterval.atSlab pieces i) (GapInterval.atSlab pieces (i + 1))) ∧
      patch.OnSlabs (GapInterval.atSlab pieces) i := by
  cases dir : patch.rightward with
  | false =>
    let move := GapInterval.move pieces i patch.lower patch.upper patch.incident []
      (by simpa only [dir, Bool.false_eq_true, ite_false] using fits.leaving)
      (by simpa only [dir, Bool.false_eq_true, ite_false] using fits.entering)
      List.nodup_nil (by simp)
    refine ⟨⟨move⟩, ?_⟩
    simp only [OnSlabs, dir, Bool.false_eq_true, ite_false]
    exact ⟨fun e mem => move.beforeGaps.mem_iff.mpr (List.mem_append_left _ mem),
      fun e mem => move.afterGaps.mem_iff.mpr (List.mem_append_left _ mem)⟩
  | true =>
    let move := GapInterval.move pieces i patch.lower patch.upper [] patch.incident
      (by simpa only [dir, ite_true] using fits.leaving)
      (by simpa only [dir, ite_true] using fits.entering)
      fits.distinct (fun a ha => fits.fresh a ha dir)
    refine ⟨⟨move⟩, ?_⟩
    simp only [OnSlabs, dir, ite_true]
    exact ⟨fun e mem => move.afterGaps.mem_iff.mpr (List.mem_append_left _ mem),
      fun e mem => move.beforeGaps.mem_iff.mpr (List.mem_append_left _ mem)⟩

/-- If the gap intervals of an accepted tree account for the station
patches in sweep order and cover their indicated runs, then the tree
admits globally consistent heights realizing every finite gap. -/
theorem Vertical.exists_heights_of_accepted_gap_intervals {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (capOK : Prepared word exterior → Fin 3 → Bool)
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    (pieces : List (GapInterval (SlabWall word))) (last : Nat)
    (stationAt : Fin last → {v // t.Contains v}) (complete : Function.Surjective stationAt)
    (fits : ∀ i : Fin last, ∃ patch,
      stationPatch word ((Prepared.all word exterior).get (stationAt i).val).state.gluing = some patch ∧
        patch.FitsIntervals pieces i.val)
    (left right : RunIndex word → Nat) (extent : ∀ a, left a ≤ right a ∧ right a ≤ last)
    (initial : (GapInterval.atSlab pieces 0).Perm [(.bottom, .top)])
    (occupied : ∀ i ≤ last, ∀ a, (∃ edge ∈ GapInterval.atSlab pieces i, edge.1 = .run a ∨ edge.2 = .run a) ↔
      left a ≤ i ∧ i ≤ right a) :
    ∃ height : RunIndex word → Nat, Function.Injective height ∧
      (∀ a, height a < (runNumber word word.length + 1) ^ 2) ∧
      (∀ a b, Below t a b → height a < height b) ∧
      ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ GapInterval.atSlab pieces i →
        height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c → ¬ (height a < height c ∧ height c < height b) := by
  let encode : RunIndex word ↪ SlabWall word := ⟨SlabWall.run, fun _ _ eq => SlabWall.run.inj eq⟩
  have step : ∀ i < last, Nonempty (GapMove (GapInterval.atSlab pieces i)
      (GapInterval.atSlab pieces (i + 1))) := by
    intro i hi
    obtain ⟨_, _, ok⟩ := fits ⟨i, hi⟩
    exact ok.move.1
  have recorded : ∀ v, t.Contains v → ∃ i < last, ∃ patch,
      stationPatch word ((Prepared.all word exterior).get v).state.gluing = some patch ∧
        patch.OnSlabs (GapInterval.atSlab pieces) i := by
    intro v occurs
    obtain ⟨i, eq⟩ := complete ⟨v, occurs⟩
    obtain ⟨patch, decoded, ok⟩ := fits i
    have same : (stationAt i).val = v := congrArg Subtype.val eq
    rw [same] at decoded
    exact ⟨i.val, i.isLt, patch, decoded, ok.move.2⟩
  have witnessed := accepted_below_witnessed_by_gaps capOK valid (GapInterval.atSlab pieces) last recorded
  exact exists_heights_of_gap_sweep encode (GapInterval.atSlab pieces) last left right
    (first := [.bottom, .top]) initial.symm (by simp) (by simp) step extent occupied witnessed

/-- With horizontal coordinates assigned, a checked active connection
gives a positive-length gap interval. Both station mouths have its walls. -/
theorem accepted_active_gap_interval {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (capOK : Prepared word exterior → Fin 3 → Bool)
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {x : WordPoint word → Nat} (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (active : ((Prepared.all word exterior).get v).active p = true) :
    let cs := (Prepared.all word exterior).get
    ∃ u q, ∃ (m n : Mouth word.length) (piece : GapInterval (SlabWall word)),
      (t.Edge v p u ∨ t.Edge u q v) ∧
      mouth word (cs v).state.gluing ((cs v).port p) = some m ∧
      mouth word (cs u).state.gluing ((cs u).port q) = some n ∧
      piece.walls = m.slabGap ∧ piece.walls = n.slabGap ∧ m.rightward = !n.rightward ∧
      if m.rightward then
        piece.left = x (cs v).candidate.station ∧ piece.right = x (cs u).candidate.station
      else
        piece.left = x (cs u).candidate.station ∧ piece.right = x (cs v).candidate.station := by
  let cs := (Prepared.all word exterior).get
  obtain ⟨u, q, joined, _, _, out, back, checked⟩ := accepted_port_neighbor capOK valid mem p active
  have candidateStrip : Nonempty
      (PortStrip word (cs v).state (cs u).state ((cs v).port p) ((cs u).port q)) := by
    rcases checked with forward | backward
    · exact edge_portStrip cs out back forward
    · exact (edge_portStrip cs back out backward).map PortStrip.swap
  obtain ⟨strip⟩ := candidateStrip
  obtain ⟨fromLeft, fromRight, _, _⟩ := readStrip_fields strip.read
  have pair := strip.slabGap_eq
  let a := (cs v).candidate.station
  let b := (cs u).candidate.station
  rcases strip.mouths with first | second
  · have lt : x a < x b := order a b (Horizontal.Before.strip joined out back strip first.1)
    refine ⟨u, q, strip.left, strip.right, ⟨x a, x b, lt, strip.left.slabGap⟩,
      joined, first.1, first.2.1, rfl, pair, ?_, ?_⟩
    · simp [fromLeft, fromRight]
    · rw [fromLeft]
      exact ⟨rfl, rfl⟩
  · have lt : x b < x a :=
      order b a (Horizontal.Before.strip joined.symm back out strip.swap second.2.1)
    refine ⟨u, q, strip.right, strip.left, ⟨x b, x a, lt, strip.left.slabGap⟩,
      joined, second.1, second.2.1, pair, rfl, ?_, ?_⟩
    · simp [fromLeft, fromRight]
    · rw [fromRight]
      exact ⟨rfl, rfl⟩

/-- A finite cap and its incident turn also give a positive-length gap
interval with the same two finite walls at both ends. -/
theorem finiteCap_gap_interval {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    {x : WordPoint word → Nat} (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (inactive : ((Prepared.all word exterior).get v).active p = false)
    {m cap : Mouth word.length} {upper : Fin (word.length + 1)}
    (read : mouth word ((Prepared.all word exterior).get v).state.gluing
      (((Prepared.all word exterior).get v).port p) = some m)
    (closed : finiteCap word m = some cap) (top : m.upper = some upper) :
    let a := ((Prepared.all word exterior).get v).candidate.station
    let b := (runEnd word upper m.rightward).station
    ∃ piece : GapInterval (SlabWall word), piece.walls = m.slabGap ∧ piece.walls = cap.slabGap ∧
      if m.rightward then piece.left = x a ∧ piece.right = x b
      else piece.left = x b ∧ piece.right = x a := by
  obtain ⟨_, _, _, _, _, _, _, same⟩ := finiteCap_incidentGaps closed
  let a := ((Prepared.all word exterior).get v).candidate.station
  let b := (runEnd word upper m.rightward).station
  have before := Horizontal.Before.cap mem inactive read closed top
  cases dir : m.rightward with
  | true =>
    have lt : x a < x b := order a b (by simpa [dir, a, b] using before)
    exact ⟨⟨x a, x b, lt, m.slabGap⟩, rfl, same.symm, by simp [dir, a, b]⟩
  | false =>
    have lt : x b < x a := order b a (by simpa [dir, a, b] using before)
    exact ⟨⟨x b, x a, lt, m.slabGap⟩, rfl, same.symm, by simp [dir, a, b]⟩

/-- The lower face of the opening is omitted from the tree. The opening
strip check recovers its interval from the opening and the checked tip. -/
theorem opening_gap_interval {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    {x : WordPoint word → Nat} (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    (v : Prepared word exterior) (p : Fin 3) (other : v.candidate.station ≠ exterior)
    {tip : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some tip)
    (checked : checkOpeningStrip word exterior v.state (v.port p) = true) :
    ∃ up lower, ∃ piece : GapInterval (SlabWall word),
      incidentGaps word exterior = some (true, up, lower) ∧
      piece.walls = (.bottom, .run (gapRun word lower)) ∧ piece.walls = tip.slabGap ∧
      piece.left = x exterior ∧ piece.right = x v.candidate.station ∧ tip.rightward = false := by
  cases incident : incidentGaps word exterior with
  | none => simp [checkOpeningStrip, incident] at checked
  | some data =>
    obtain ⟨side, up, lower⟩ := data
    cases side
    case false => simp [checkOpeningStrip, incident] at checked
    case true =>
      let slit : Mouth word.length := ⟨true, some lower, none, 0⟩
      have facing : checkFacingWithCoverage word slit tip none (endpointState v.state (v.port p)) = true := by
        simp only [checkOpeningStrip, incident, read, Bool.and_eq_true] at checked
        exact checked.2
      cases strip : readStrip word slit tip with
      | none => simp [checkFacingWithCoverage, strip] at facing
      | some data =>
        obtain ⟨top, bottom⟩ := data
        have dir := (readStrip_fields strip).2.1
        obtain ⟨above, below⟩ := readStrip_wall_spans strip
        have gap : (slit.slabGap : SlabWall word × SlabWall word) = tip.slabGap :=
          Prod.ext (same_slabWall .bottom below) (same_slabWall .top above)
        have station := (openStation_isStation (ExteriorCandidate.openContacts_station_eq v.contacts_eq)).2
        have lt : x exterior < x v.candidate.station := order _ _ (Horizontal.Before.opening station other)
        exact ⟨up, lower, ⟨_, _, lt, slit.slabGap⟩, rfl, rfl, gap, rfl, rfl, dir⟩

private theorem Prepared.exterior_cut_bounds {word : List Junction} {exterior : WordPoint word}
    (v : Prepared word exterior) (other : v.candidate.station ≠ exterior)
    (top : v.candidate.gluing.topGap = none) (bot : v.candidate.gluing.bottomGap = none) :
    v.cut.first = v.contacts.station ∧ v.cut.first ≤ 4 * (word.length + 1) ∧
      4 * (word.length + 1) < v.cut.middle ∧
      v.cut.middle ≤ 4 * (word.length + 1) + (word.length + 2) ∧
      4 * (word.length + 1) + (word.length + 2) < v.cut.last := by
  have station := ExteriorCandidate.openContacts_station_eq v.contacts_eq
  obtain ⟨origin, ho⟩ := stationOnBoundary_exists.mp (openStation_isStation station).1
  obtain ⟨rank, recorded⟩ : ∃ rank, v.candidate.rank? = some rank := by
    simp [ExteriorCandidate.rank?, top]
  obtain ⟨bound, upper, lower⟩ := ExteriorCandidate.openContacts_exterior_rank v.contacts_eq ho other rank recorded
  have up := upper top
  have low := lower bot
  have st := (openStation_bounds station).2
  have sl : v.contacts.station < v.contacts.lower := by omega
  have lu : v.contacts.lower < v.contacts.upper := by omega
  have su := sl.trans lu
  have cut : v.contacts.boundaryCut = some ⟨v.contacts.station, v.contacts.lower, v.contacts.upper, sl, lu⟩ := by
    simp [OpenCut.boundaryCut, sl, lu, sl.le, lu.le, su.le]
  have eq := Option.some.inj (v.cut_eq.symm.trans cut)
  rw [eq]
  change v.contacts.station = v.contacts.station ∧ v.contacts.station ≤ 4 * (word.length + 1) ∧
    4 * (word.length + 1) < v.contacts.lower ∧
    v.contacts.lower ≤ 4 * (word.length + 1) + (word.length + 2) ∧
    4 * (word.length + 1) + (word.length + 2) < v.contacts.upper
  exact ⟨rfl, st, by omega, by omega, by omega⟩

/-- Apart from the opening, at most one accepted station has two
unbounded contacts. Mutual separation would otherwise force the two
station feet to coincide. -/
theorem accepted_unique_outer_extreme {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (capOK : Prepared word exterior → Fin 3 → Bool)
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (Prepared.all word exterior).length} (vMem : t.Contains v) (uMem : t.Contains u)
    (vOther : ((Prepared.all word exterior).get v).candidate.station ≠ exterior)
    (uOther : ((Prepared.all word exterior).get u).candidate.station ≠ exterior)
    (vTop : ((Prepared.all word exterior).get v).candidate.gluing.topGap = none)
    (vBot : ((Prepared.all word exterior).get v).candidate.gluing.bottomGap = none)
    (uTop : ((Prepared.all word exterior).get u).candidate.gluing.topGap = none)
    (uBot : ((Prepared.all word exterior).get u).candidate.gluing.bottomGap = none) : v = u := by
  by_contra different
  let a := (Prepared.all word exterior).get v
  let b := (Prepared.all word exterior).get u
  let period := 4 * (word.length + 1)
  let middle := period + (word.length + 2)
  have order {c d : BoundaryCut} {p : Fin 3}
      (cFirst : c.first ≤ period) (cMiddle : period < c.middle) (cUpper : c.middle ≤ middle)
      (cLast : middle < c.last) (dFirst : d.first ≤ period) (dLast : middle < d.last)
      (inside : c.InPort p d) : d.first ≤ c.first := by
    rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;>
      simp [BoundaryCut.InPort, BoundaryCut.Arc] at inside <;> omega
  obtain ⟨aEq, aFirst, aMid, aUpper, aLast⟩ := a.exterior_cut_bounds vOther vTop vBot
  obtain ⟨bEq, bFirst, bMid, bUpper, bLast⟩ := b.exterior_cut_bounds uOther uTop uBot
  obtain ⟨p, q, _, _, outward, backward⟩ := accepted_cuts_separate capOK valid vMem uMem different
  have ab := order aFirst aMid aUpper aLast bFirst bLast outward
  have ba := order bFirst bMid bUpper bLast aFirst aLast backward
  have same : a.contacts.station = b.contacts.station := by rw [← aEq, ← bEq]; omega
  have equalLabel := openStation_injective (ExteriorCandidate.openContacts_station_eq a.contacts_eq)
    (same ▸ ExteriorCandidate.openContacts_station_eq b.contacts_eq)
  have equalVertex : (⟨v, vMem⟩ : {w // t.Contains w}) = ⟨u, uMem⟩ :=
    (accepted_distinct_stations capOK valid).label_injective equalLabel
  exact different (congrArg Subtype.val equalVertex)

end MapFolding.GluingCandidate
