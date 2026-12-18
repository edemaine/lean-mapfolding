import MapFolding.BoundaryOrder
import MapFolding.RunEndpoints

/-! Concatenating eastward boundary intervals through the contracted
vertices at intervening markers and cuts. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}

abbrev BoundaryPrecedes
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (a b : WordPoint word) : Prop :=
  Relation.TransGen (BoundaryLess valid trace opened)
    (wordBoundaryVertex valid trace opened a) (wordBoundaryVertex valid trace opened b)

abbrev BoundaryReaches
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (a b : WordPoint word) : Prop :=
  Relation.ReflTransGen (BoundaryLess valid trace opened)
    (wordBoundaryVertex valid trace opened a) (wordBoundaryVertex valid trace opened b)

/-- Consecutive gaps of a run can be traversed in one horizontal
direction after identifying the two copies of each marker. -/
theorem boundaryPrecedes_run
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    {first last : Fin (word.length + 1)} (le : first.val ≤ last.val)
    (same : runNumber word first.val = runNumber word last.val) :
    if goingRight word first.val then BoundaryPrecedes valid trace opened first.castSucc last.succ
    else BoundaryPrecedes valid trace opened last.succ first.castSucc := by
  have bound (i : Nat) (hi : i ≤ last.val) : i < word.length + 1 := hi.trans_lt last.isLt
  let after (i : Nat) (hi : i ≤ last.val) := (⟨i, bound i hi⟩ : Fin (word.length + 1)).succ
  have direction (i : Nat) (lo : first.val ≤ i) (hi : i ≤ last.val) :
      goingRight word i = goingRight word first.val :=
    congrArg (fun n : Nat => n % 2 == 0)
      (Nat.le_antisymm ((runNumber_mono word hi).trans_eq same.symm) (runNumber_mono word lo))
  have path (i : Nat) (lo : first.val ≤ i) : ∀ hi : i ≤ last.val,
      if goingRight word first.val then BoundaryPrecedes valid trace opened first.castSucc (after i hi)
      else BoundaryPrecedes valid trace opened (after i hi) first.castSucc := by
    induction i, lo using Nat.le_induction with
    | base =>
      intro hi
      rw [show after first.val hi = first.succ from Fin.ext rfl]
      have step := boundaryLess_gap valid trace opened first
      cases dir : goingRight word first.val <;>
        simpa [gapLeft, gapRight, dir] using (Relation.TransGen.single step)
    | succ i lo ih =>
      intro hi
      have prev := ih (Nat.le_of_succ_le hi)
      let g : Fin (word.length + 1) := ⟨i + 1, bound (i + 1) hi⟩
      have go : goingRight word g.val = goingRight word first.val :=
        direction (i + 1) (Nat.le_succ_of_le lo) hi
      have step := boundaryLess_gap valid trace opened g
      have left : g.castSucc = after i (Nat.le_of_succ_le hi) := Fin.ext rfl
      have right : g.succ = after (i + 1) hi := rfl
      cases dir : goingRight word first.val <;>
        simp only [gapLeft, gapRight, go, dir, left, right, Bool.false_eq_true, ↓reduceIte] at step <;>
        simp only [dir, Bool.false_eq_true, ↓reduceIte] at prev ⊢
      · exact prev.head step
      · exact prev.tail step
  exact path last.val le (Nat.le_refl _)

theorem boundaryReaches_run
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    {first last : Fin (word.length + 1)} (same : runNumber word first.val = runNumber word last.val)
    {s t : WordPoint word} (lo : first.val ≤ s.val) (hi : t.val ≤ last.val + 1) (st : s.val ≤ t.val) :
    if goingRight word first.val then BoundaryReaches valid trace opened s t
    else BoundaryReaches valid trace opened t s := by
  by_cases equal : s = t
  · subst t
    split <;> exact .refl
  have strict : s.val < t.val := lt_of_le_of_ne st (fun h => equal (Fin.ext h))
  let g : Fin (word.length + 1) := ⟨s.val, by have := last.isLt; omega⟩
  let k : Fin (word.length + 1) := ⟨t.val - 1, by have := last.isLt; omega⟩
  have inRun (i : Nat) (lower : first.val ≤ i) (upper : i ≤ last.val) :
      runNumber word i = runNumber word first.val :=
    Nat.le_antisymm ((runNumber_mono word upper).trans_eq same.symm) (runNumber_mono word lower)
  have gs := inRun g.val lo (by dsimp [g]; omega)
  have ks := inRun k.val (by dsimp [k]; omega) (by dsimp [k]; omega)
  have path := boundaryPrecedes_run valid trace opened (first := g) (last := k)
    (by dsimp [g, k]; omega) (gs.trans ks.symm)
  have go : goingRight word g.val = goingRight word first.val :=
    congrArg (fun n : Nat => n % 2 == 0) gs
  have left : g.castSucc = s := Fin.ext rfl
  have right : k.succ = t := Fin.ext (by dsimp [k]; omega)
  rw [left, right, go] at path
  cases dir : goingRight word first.val <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at path ⊢ <;>
    exact Relation.TransGen.to_reflTransGen path

theorem incident_gap_station {s : WordPoint word} {dir : Bool} {up down : Fin (word.length + 1)}
    (read : incidentGaps word s = some (dir, up, down)) (above : Bool) :
    let g := if above then up else down
    s = if dir then gapLeft word g else gapRight word g := by
  let g := if above then up else down
  have pos : wallPosition g dir true = 2 * s.val := (incident_wall_position read above).1
  change s = if dir then gapLeft word g else gapRight word g
  apply Fin.ext
  cases side : goingRight word g.val <;> cases dir <;>
    simp only [wallPosition, side, gapLeft, gapRight, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Fin.val_castSucc, Fin.val_succ]
      at pos ⊢ <;> omega

/-- A finite mouth either contacts its wall's gap or starts at the
incident end of that gap. -/
theorem finite_mouth_wall_location (v : Prepared word exterior) (p : Fin 3)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (above : Bool) {g : Fin (word.length + 1)} (wall : m.wallGap above = some g) :
    (v.state.gluing.topGap = some g ∨ v.state.gluing.bottomGap = some g) ∨
    v.candidate.station = (if m.rightward then gapLeft word g else gapRight word g) := by
  obtain ⟨⟨d, up, down⟩, incident⟩ := v.incidentGaps_some
  have hi := incident_gap_station incident true
  have lo := incident_gap_station incident false
  cases kind : v.port p <;> cases above <;>
    simp [mouth, incident, kind] at read <;> rw [← read] at wall ⊢ <;>
    simp only [Mouth.wallGap, Bool.false_eq_true, ↓reduceIte] at wall ⊢
  · exact Or.inl (Or.inl wall)
  · cases Option.some.inj wall
    exact Or.inr hi
  · cases Option.some.inj wall
    exact Or.inr lo
  · exact Or.inl (Or.inr wall)
  · exact Or.inl (Or.inl wall)
  · exact Or.inl (Or.inr wall)

private theorem boundaryReaches_runEnd
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (dir : Bool) :
    let s := (runEnd word g dir).station
    if dir then BoundaryReaches valid trace opened (gapRight word g) s
    else BoundaryReaches valid trace opened s (gapLeft word g) := by
  let stop := runEnd word g dir
  have side : if dir = goingRight word g.val then g.val ≤ stop.gap.val ∧ stop.station.val = stop.gap.val + 1
      else stop.gap.val ≤ g.val ∧ stop.station.val = stop.gap.val := runEnd_side word g dir
  have same : runNumber word stop.gap.val = runNumber word g.val := runEnd_same_run word g dir
  have heading : goingRight word stop.gap.val = goingRight word g.val :=
    congrArg (fun n : Nat => n % 2 == 0) same
  cases dir <;> cases go : goingRight word g.val <;>
    simp only [go, gapLeft, gapRight, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at side ⊢
  · have eq : stop.station = stop.gap.succ := Fin.ext side.2
    rw [eq]
    simpa only [go, Bool.false_eq_true, ↓reduceIte] using boundaryReaches_run valid trace opened same.symm
      (s := g.succ) (t := stop.gap.succ) (by simp) (by simp) (by simpa using Nat.succ_le_succ side.1)
  · have eq : stop.station = stop.gap.castSucc := Fin.ext side.2
    rw [eq]
    simpa only [heading, go, ↓reduceIte] using boundaryReaches_run valid trace opened same
      (s := stop.gap.castSucc) (t := g.castSucc) (by simp) (by simp) side.1
  · have eq : stop.station = stop.gap.castSucc := Fin.ext side.2
    rw [eq]
    simpa only [heading, go, Bool.false_eq_true, ↓reduceIte] using boundaryReaches_run valid trace opened same
      (s := stop.gap.castSucc) (t := g.castSucc) (by simp) (by simp) side.1
  · have eq : stop.station = stop.gap.succ := Fin.ext side.2
    rw [eq]
    simpa only [go, ↓reduceIte] using boundaryReaches_run valid trace opened same.symm
      (s := g.succ) (t := stop.gap.succ) (by simp) (by simp) (by simpa using Nat.succ_le_succ side.1)

/-- The finite cap inequality is the eastward path to or from the
incident end of its upper wall. -/
theorem boundaryPrecedes_cap
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    {v : Fin (Prepared.all word exterior).length} (mem : (Tree.node root child).Contains v) (p : Fin 3)
    {m : Mouth word.length} {g : Fin (word.length + 1)}
    (read : let a := (Prepared.all word exterior).get v
      mouth word a.state.gluing (a.port p) = some m) (wall : m.upper = some g) :
    let s := ((Prepared.all word exterior).get v).candidate.station
    let t := (runEnd word g m.rightward).station
    if m.rightward then BoundaryPrecedes valid trace opened s t else BoundaryPrecedes valid trace opened t s := by
  let a := (Prepared.all word exterior).get v
  have atWall := finite_mouth_wall_location a p read false wall
  have path := boundaryReaches_runEnd valid trace opened g m.rightward
  have gap := boundaryLess_gap valid trace opened g
  have order :
      if m.rightward then BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened a.candidate.station)
          (wordBoundaryVertex valid trace opened (gapRight word g))
      else BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened (gapLeft word g))
          (wordBoundaryVertex valid trace opened a.candidate.station) := by
    rcases atWall with top | incident
    · have contact : BoundaryLess valid trace opened
          (wordBoundaryVertex valid trace opened (gapLeft word g))
          (wordBoundaryVertex valid trace opened a.candidate.station) ∧
        BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened a.candidate.station)
          (wordBoundaryVertex valid trace opened (gapRight word g)) := by
        rcases top with top | bottom
        · exact boundaryLess_contact valid trace opened mem false top
        · exact boundaryLess_contact valid trace opened mem true bottom
      cases m.rightward
      · exact contact.1
      · exact contact.2
    · rw [incident]
      cases m.rightward <;> exact gap
  cases dir : m.rightward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at order path ⊢
  · exact Relation.TransGen.tail' path order
  · exact Relation.TransGen.head' order path

end MapFolding.GluingCandidate.AcceptedGap
