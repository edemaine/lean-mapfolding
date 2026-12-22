import MapFolding.TerminalAnchor
import MapFolding.CoveredRunCeiling

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}
variable {columns : Finset (Column n)} {g c q r : Column n}

/-- A retained tunnel contains a new ceiling's ports and required
columns. Its outer slots meet the same links as its ports. -/
structure AnchorPlacement (old : PartialWallOrder first word columns)
    (g q : Column n) (required : Finset (Column n)) : Prop where
  anchor_mem : q ∈ columns
  required_subset : required ⊆ columns
  contains : ∀ i ∈ required, i = q ∨
    InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord q)
  ports : ∀ j, IncidentCut columns g j → portColumn g j = q ∨
    InsideTunnel (coordinateInterval old.coord (portColumn g j)) (coordinateInterval old.coord q)
  agrees : ∀ j k, IncidentCut columns g j → RetainedCut columns k → j.val % 2 = k.val % 2 →
    ∀ a b, let e := link word k b
      BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j))

/-- One anchor supplies both sides of a span. -/
theorem AnchorPlacement.as_span {old : PartialWallOrder first word columns} {required : Finset (Column n)}
    (placement : AnchorPlacement old g q required) : SpanAnchorPlacement old g required q q := by
  have bounds {i : Column n} (fit : i = q ∨
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord q)) :
      old.coord (false, q) ≤ old.coord (false, i) ∧ old.coord (true, i) ≤ old.coord (true, q) := by
    rcases fit with rfl | inside
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨inside.1.le, inside.2.le⟩
  exact ⟨placement.anchor_mem, placement.anchor_mem, (old.ordered _ placement.anchor_mem).le,
    fun _ _ => Iff.rfl, fun i hi => bounds (placement.contains i hi), fun j inc => bounds (placement.ports j inc),
    by simpa only [ite_self] using placement.agrees⟩

/-- The lower span lies in one region of the higher turn, or the lower
port encloses the higher port so each link stays in its own band. -/
def SpanClearsCeilingPort (coord : Wall n → Nat) (left right higherPort lowerPort : Column n) : Prop :=
  coord (true, right) < coord (false, higherPort) ∨
    coord (true, higherPort) < coord (false, left) ∨
    InsideTunnel (coord (false, left), coord (true, right)) (coordinateInterval coord higherPort) ∨
    InsideTunnel (coordinateInterval coord higherPort) (coordinateInterval coord lowerPort)

/-- Two span placements preserve the lower order if their same-page
links are separated or the second span fits in one region of the
first turn. -/
theorem exists_extension_of_spans_with_clear_ports (old : PartialWallOrder first word columns)
    (absentG : g ∉ columns) (absentC : c ∉ columns) (different : g ≠ c)
    (separateCuts : ∀ k : Fin n, ¬ (k.castSucc = g ∧ k.succ = c) ∧
      ¬ (k.castSucc = c ∧ k.succ = g))
    (turnsG : EnclosingTurns columns g word) (turnsC : EnclosingTurns columns c word)
    {requiredG requiredC : Finset (Column n)} {gLeft gRight cLeft cRight : Column n}
    (lower : SpanAnchorPlacement old g requiredG gLeft gRight)
    (upper : SpanAnchorPlacement old c requiredC cLeft cRight)
    (keepG : requiredG ⊆ columns) (keepC : requiredC ⊆ columns)
    (sameSide :
      (old.coord (false, gLeft) ≤ old.coord (false, cLeft) ∧ old.coord (true, cLeft) ≤ old.coord (true, gRight)) ↔
      (old.coord (false, gLeft) ≤ old.coord (false, cRight) ∧ old.coord (true, cRight) ≤ old.coord (true, gRight)))
    (compatible : ∀ j k, IncidentCut columns c j → IncidentCut columns g k → j.val % 2 = k.val % 2 →
      old.coord (true, gRight) < old.coord (false, cLeft) ∨
        (old.coord (false, gLeft) ≤ old.coord (false, cLeft) ∧
          old.coord (true, cRight) ≤ old.coord (true, gRight) ∧
          SpanClearsCeilingPort old.coord cLeft cRight (portColumn g k) (portColumn c j))) :
    ∃ full : PartialWallOrder first word (insert c (insert g columns)),
      SameComparisons columns full.coord old.coord ∧
      (∀ i ∈ requiredG, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord g)) ∧
      (∀ i ∈ requiredC, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord c)) ∧
      (old.coord (true, gRight) < old.coord (false, cLeft) →
        BelowTunnel (coordinateInterval full.coord g) (coordinateInterval full.coord c)) ∧
      (old.coord (false, gLeft) ≤ old.coord (false, cLeft) ∧ old.coord (true, cLeft) ≤ old.coord (true, gRight) →
        InsideTunnel (coordinateInterval full.coord c) (coordinateInterval full.coord g)) := by
  let slots := lower.slots
  let mid := insertTunnel old absentG turnsG slots
  let lo := old.coord (false, gLeft)
  let hi := old.coord (true, gRight) + 1
  obtain ⟨cmp, gWraps⟩ := insertTunnel_preserves old absentG turnsG slots keepG
  have keep (i : Column n) (im : i ∈ columns) : i ∈ insert g columns := Finset.mem_insert_of_mem im
  have memG : g ∈ insert g columns := Finset.mem_insert_self _ _
  have cOld (j : Fin n) (inc : IncidentCut (insert g columns) c j) : IncidentCut columns c j := by
    rcases inc with ⟨l, rm⟩ | ⟨r, lm⟩
    · exact Or.inl ⟨l, (Finset.mem_insert.mp rm).resolve_left (fun eq => (separateCuts j).2 ⟨l, eq⟩)⟩
    · exact Or.inr ⟨r, (Finset.mem_insert.mp lm).resolve_left (fun eq => (separateCuts j).1 ⟨eq, r⟩)⟩
  have retain (j : Fin n) (km : RetainedCut (insert g columns) j) :
      RetainedCut columns j ∨ IncidentCut columns g j := by
    have differentEnds : j.castSucc ≠ j.succ := fun same => by
      have vals := congrArg (fun i : Column n => i.val) same
      simp only [Fin.val_castSucc, Fin.val_succ] at vals
      omega
    rcases Finset.mem_insert.mp km.1 with l | lm
    · exact Or.inr (Or.inl ⟨l, (Finset.mem_insert.mp km.2).resolve_left
        (fun eq => differentEnds (l.trans eq.symm))⟩)
    · exact (Finset.mem_insert.mp km.2).elim
        (fun eq => Or.inr (Or.inr ⟨eq, lm⟩)) (fun rm => Or.inl ⟨lm, rm⟩)
  have turnC : EnclosingTurns (insert g columns) c word := fun j inc => turnsC j (cOld j inc)
  have cAbsent : c ∉ insert g columns := fun mem => (Finset.mem_insert.mp mem).elim different.symm absentC
  have midOld (i : Wall n) (im : i.2 ∈ columns) : mid.coord i = 3 * old.coord i + 3 := by
    have ne : i.2 ≠ g := fun eq => absentG (eq ▸ im)
    simp only [mid, insertTunnel, insertCoord, ite_eq_right ne]
  have midNew (a : Bool) : mid.coord (a, g) = if a then 3 * hi + 2 else 3 * lo + 1 := by
    simp only [mid, insertTunnel, insertCoord, lo, hi, ↓reduceIte]
  have gBelow (apart : old.coord (true, gRight) < old.coord (false, cLeft)) :
      mid.coord (true, g) < mid.coord (false, cLeft) := by
    rw [midNew, midOld _ upper.left_mem]
    simp only [hi, ite_true]
    omega
  have liftLe (a b : Wall n) (am : a.2 ∈ columns) (bm : b.2 ∈ columns) :
      mid.coord a ≤ mid.coord b ↔ old.coord a ≤ old.coord b := by
    simpa only [not_lt] using not_congr (cmp bm am)
  have liftInside {a b : Column n} (am : a ∈ columns) (bm : b ∈ columns) :
      InsideTunnel (coordinateInterval mid.coord a) (coordinateInterval mid.coord b) ↔
        InsideTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord b) :=
    and_congr (cmp bm am) (cmp am bm)
  have insideG {a : Column n} (mem : a ∈ columns) :
      InsideTunnel (coordinateInterval mid.coord a) (coordinateInterval mid.coord g) ↔
        old.coord (false, gLeft) ≤ old.coord (false, a) ∧
          old.coord (true, a) ≤ old.coord (true, gRight) := by
    unfold InsideTunnel coordinateInterval
    rw [midNew false, midNew true, midOld _ mem, midOld _ mem]
    simp only [lo, hi, Bool.false_eq_true, ite_false, ite_true]
    omega
  have fitsC {p : Column n} (mem : p ∈ columns)
      (bounds : old.coord (false, cLeft) ≤ old.coord (false, p) ∧
        old.coord (true, p) ≤ old.coord (true, cRight)) :
      mid.coord (false, cLeft) ≤ mid.coord (false, p) ∧
        mid.coord (true, p) ≤ mid.coord (true, cRight) :=
    ⟨(liftLe _ _ upper.left_mem mem).mpr bounds.1, (liftLe _ _ mem upper.right_mem).mpr bounds.2⟩
  have cPorts (j : Fin n) (inc : IncidentCut (insert g columns) c j) :
      mid.coord (false, cLeft) ≤ mid.coord (false, portColumn c j) ∧
        mid.coord (true, portColumn c j) ≤ mid.coord (true, cRight) :=
    fitsC (port_mem (cOld j inc)) (upper.ports j (cOld j inc))
  have cContains (i : Column n) (im : i ∈ requiredC) :
      mid.coord (false, cLeft) ≤ mid.coord (false, i) ∧ mid.coord (true, i) ≤ mid.coord (true, cRight) :=
    fitsC (keepC im) (upper.contains i im)
  have cContainers (i : Column n) (im : i ∈ insert g columns) :
      InsideTunnel (coordinateInterval mid.coord cLeft) (coordinateInterval mid.coord i) ↔
        InsideTunnel (coordinateInterval mid.coord cRight) (coordinateInterval mid.coord i) := by
    rcases Finset.mem_insert.mp im with rfl | im
    · exact (insideG upper.left_mem).trans (sameSide.trans (insideG upper.right_mem).symm)
    · exact (liftInside upper.left_mem im).trans ((upper.containers i im).trans
        (liftInside upper.right_mem im).symm)
  have cAgrees (j k : Fin n) (inc : IncidentCut (insert g columns) c j)
      (kept : RetainedCut (insert g columns) k) (side : j.val % 2 = k.val % 2) (a b : Bool) :
      let e := link word k b
      BetweenOuterSlot (mid.coord e.1) (mid.coord e.2) (mid.coord (a, if a then cRight else cLeft)) a ↔
        BetweenWalls (mid.coord e.1) (mid.coord e.2) (mid.coord (a, portColumn c j)) := by
    let e := link word k b
    rcases retain k kept with oldCut | newCut
    · have agreed := upper.agrees j k (cOld j inc) oldCut side a b
      change BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, if a then cRight else cLeft)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn c j)) at agreed
      change BetweenOuterSlot (mid.coord e.1) (mid.coord e.2) (mid.coord (a, if a then cRight else cLeft)) a ↔
        BetweenWalls (mid.coord e.1) (mid.coord e.2) (mid.coord (a, portColumn c j))
      have mem : (if a then cRight else cLeft) ∈ columns := by
        cases a
        · exact upper.left_mem
        · exact upper.right_mem
      rw [midOld e.1 oldCut.1, midOld e.2 oldCut.2, midOld _ mem, midOld _ (port_mem (cOld j inc))]
      cases a <;> simp only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ite_true] at agreed ⊢ <;> omega
    · let port := portColumn g k
      have pm : port ∈ columns := port_mem newCut
      have unflipped : (word k).switchWalls = false := by
        rw [turnsG k newCut]
        split <;> rfl
      have ends : (e.1 = (b, g) ∧ e.2 = (b, port)) ∨
          (e.1 = (b, port) ∧ e.2 = (b, g)) := by
        rcases newCut with ⟨atG, _⟩ | ⟨atG, mem⟩
        · exact Or.inl (by simp [e, link, unflipped, port, portColumn, atG])
        · have ne : k.castSucc ≠ g := fun eq => absentG (eq ▸ mem)
          exact Or.inr (by simp [e, link, unflipped, port, portColumn, ne, atG])
      have gPort := (insideG pm).mpr (lower.ports k newCut)
      have gLeftPort : mid.coord (false, g) < mid.coord (false, port) := gPort.1
      have portGRight : mid.coord (true, port) < mid.coord (true, g) := gPort.2
      have portWidth := mid.ordered port (keep _ pm)
      have spanWidth := (liftLe (false, cLeft) (true, cRight) upper.left_mem upper.right_mem).mpr upper.ordered
      have cPortWidth := mid.ordered _ (port_mem inc)
      obtain ⟨loPort, hiPort⟩ := cPorts j inc
      change BetweenOuterSlot (mid.coord e.1) (mid.coord e.2) (mid.coord (a, if a then cRight else cLeft)) a ↔
        BetweenWalls (mid.coord e.1) (mid.coord e.2) (mid.coord (a, portColumn c j))
      rcases compatible j k (cOld j inc) newCut side with apart | ⟨wrapLow, wrapHigh, region⟩
      · have disjoint := gBelow apart
        have gWidth := mid.ordered g memG
        rcases ends with ⟨l, r⟩ | ⟨l, r⟩ <;> rw [l, r] <;> cases a <;> cases b <;>
          simp only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;> omega
      · have enclosesLeft : mid.coord (false, g) < mid.coord (false, cLeft) := by
          rw [midNew false, midOld _ upper.left_mem]
          simp only [lo, Bool.false_eq_true, ite_false]
          omega
        have enclosesRight : mid.coord (true, cRight) < mid.coord (true, g) := by
          rw [midNew true, midOld _ upper.right_mem]
          simp only [hi, ite_true]
          omega
        have region' : SpanClearsCeilingPort mid.coord cLeft cRight port (portColumn c j) := by
          rcases region with below | above | ⟨insideLeft, insideRight⟩ | wrapsPort
          · exact Or.inl ((cmp upper.right_mem pm).mpr below)
          · exact Or.inr (Or.inl ((cmp pm upper.left_mem).mpr above))
          · exact Or.inr (Or.inr (Or.inl ⟨(cmp pm upper.left_mem).mpr insideLeft,
              (cmp upper.right_mem pm).mpr insideRight⟩))
          · exact Or.inr (Or.inr (Or.inr ((liftInside pm (port_mem (cOld j inc))).mpr wrapsPort)))
        simp only [SpanClearsCeilingPort, InsideTunnel, coordinateInterval] at region'
        rcases region' with below | above | ⟨insideLeft, insideRight⟩ | ⟨portLeft, portRight⟩ <;>
          rcases ends with ⟨l, r⟩ | ⟨l, r⟩ <;> rw [l, r] <;> cases a <;> cases b <;>
          simp only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;> omega
  let newSlots := InsertionSlots.across_anchors mid (keep _ upper.left_mem) (keep _ upper.right_mem)
    ((liftLe _ _ upper.left_mem upper.right_mem).mpr upper.ordered) cContainers cPorts cAgrees cContains
  let full := insertTunnel mid cAbsent turnC newSlots
  obtain ⟨finalCmp, enclosesC⟩ := insertTunnel_preserves mid cAbsent turnC newSlots
    (fun _ im => keep _ (keepC im))
  refine ⟨full, fun pm qm => (finalCmp (keep _ pm) (keep _ qm)).trans (cmp pm qm), ?_, enclosesC, ?_, ?_⟩
  · intro i im
    have wraps := gWraps i im
    have kept := keep i (keepG im)
    exact ⟨(finalCmp memG kept).mpr wraps.1, (finalCmp kept memG).mpr wraps.2⟩
  · intro apart
    have before := gBelow apart
    change insertCoord mid.coord c (mid.coord (false, cLeft)) (mid.coord (true, cRight) + 1) (true, g) <
      insertCoord mid.coord c (mid.coord (false, cLeft)) (mid.coord (true, cRight) + 1) (false, c)
    simp only [insertCoord, different, Bool.false_eq_true, ↓reduceIte]
    omega

  · intro bounds
    have left := (insideG upper.left_mem).mpr bounds
    have right := (insideG upper.right_mem).mpr (sameSide.mp bounds)
    change insertCoord mid.coord c (mid.coord (false, cLeft)) (mid.coord (true, cRight) + 1) (false, g) <
        insertCoord mid.coord c (mid.coord (false, cLeft)) (mid.coord (true, cRight) + 1) (false, c) ∧
      insertCoord mid.coord c (mid.coord (false, cLeft)) (mid.coord (true, cRight) + 1) (true, c) <
        insertCoord mid.coord c (mid.coord (false, cLeft)) (mid.coord (true, cRight) + 1) (true, g)
    simp only [insertCoord, different, Bool.false_eq_true, ↓reduceIte]
    simp only [InsideTunnel, coordinateInterval] at left right
    omega

/-- Successive span placements preserve the lower wall order when
the second ceiling does not split the first and new same-page links
occupy separate spans. -/
theorem exists_extension_of_compatible_spans (old : PartialWallOrder first word columns)
    (absentG : g ∉ columns) (absentC : c ∉ columns) (different : g ≠ c)
    (separateCuts : ∀ k : Fin n, ¬ (k.castSucc = g ∧ k.succ = c) ∧
      ¬ (k.castSucc = c ∧ k.succ = g))
    (turnsG : EnclosingTurns columns g word) (turnsC : EnclosingTurns columns c word)
    {requiredG requiredC : Finset (Column n)} {gLeft gRight cLeft cRight : Column n}
    (lower : SpanAnchorPlacement old g requiredG gLeft gRight)
    (upper : SpanAnchorPlacement old c requiredC cLeft cRight)
    (keepG : requiredG ⊆ columns) (keepC : requiredC ⊆ columns)
    (sameSide :
      (old.coord (false, gLeft) ≤ old.coord (false, cLeft) ∧ old.coord (true, cLeft) ≤ old.coord (true, gRight)) ↔
      (old.coord (false, gLeft) ≤ old.coord (false, cRight) ∧ old.coord (true, cRight) ≤ old.coord (true, gRight)))
    (compatible : ∀ j k, IncidentCut columns c j → IncidentCut columns g k → j.val % 2 = k.val % 2 →
      old.coord (true, gRight) < old.coord (false, cLeft)) :
    ∃ full : PartialWallOrder first word (insert c (insert g columns)),
      SameComparisons columns full.coord old.coord ∧
      (∀ i ∈ requiredG, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord g)) ∧
      (∀ i ∈ requiredC, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord c)) ∧
      (old.coord (true, gRight) < old.coord (false, cLeft) →
        BelowTunnel (coordinateInterval full.coord g) (coordinateInterval full.coord c)) ∧
      (old.coord (false, gLeft) ≤ old.coord (false, cLeft) ∧ old.coord (true, cLeft) ≤ old.coord (true, gRight) →
        InsideTunnel (coordinateInterval full.coord c) (coordinateInterval full.coord g)) :=
  exists_extension_of_spans_with_clear_ports old absentG absentC different separateCuts turnsG turnsC
    lower upper keepG keepC sameSide (fun j k left right side => Or.inl (compatible j k left right side))

/-- Two anchor placements are compatible when their new links
on the same page are separated by the anchors. -/
private theorem exists_extension_of_compatible_anchors (old : PartialWallOrder first word columns)
    (absentG : g ∉ columns) (absentC : c ∉ columns) (different : g ≠ c)
    (separateCuts : ∀ k : Fin n, ¬ (k.castSucc = g ∧ k.succ = c) ∧
      ¬ (k.castSucc = c ∧ k.succ = g))
    (turnsG : EnclosingTurns columns g word) (turnsC : EnclosingTurns columns c word)
    {requiredG requiredC : Finset (Column n)}
    (lower : AnchorPlacement old g q requiredG) (upper : AnchorPlacement old c r requiredC)
    (compatible : ∀ j k, IncidentCut columns c j → IncidentCut columns g k → j.val % 2 = k.val % 2 →
      BelowTunnel (coordinateInterval old.coord q) (coordinateInterval old.coord r)) :
    ∃ full : PartialWallOrder first word (insert c (insert g columns)),
      SameComparisons columns full.coord old.coord ∧
      (∀ i ∈ requiredG, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord g)) ∧
      (∀ i ∈ requiredC, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord c)) ∧
      (BelowTunnel (coordinateInterval old.coord q) (coordinateInterval old.coord r) →
        BelowTunnel (coordinateInterval full.coord g) (coordinateInterval full.coord c)) := by
  obtain ⟨out, compare, containsG, containsC, disjoint, _⟩ :=
    exists_extension_of_compatible_spans old absentG absentC different separateCuts turnsG turnsC
      lower.as_span upper.as_span lower.required_subset upper.required_subset Iff.rfl compatible
  exact ⟨out, compare, containsG, containsC, disjoint⟩

/-- Two disjoint anchors can supply the slots for two ceilings on
the same retained columns, preserving all old wall comparisons. -/
theorem exists_extension_of_disjoint_anchors (old : PartialWallOrder first word columns)
    (absentG : g ∉ columns) (absentC : c ∉ columns) (different : g ≠ c)
    (separateCuts : ∀ k : Fin n, ¬ (k.castSucc = g ∧ k.succ = c) ∧
      ¬ (k.castSucc = c ∧ k.succ = g))
    (turnsG : EnclosingTurns columns g word) (turnsC : EnclosingTurns columns c word)
    {requiredG requiredC : Finset (Column n)}
    (lower : AnchorPlacement old g q requiredG) (upper : AnchorPlacement old c r requiredC)
    (apart : BelowTunnel (coordinateInterval old.coord q) (coordinateInterval old.coord r)) :
    ∃ full : PartialWallOrder first word (insert c (insert g columns)),
      SameComparisons columns full.coord old.coord ∧
      (∀ i ∈ requiredG, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord g)) ∧
      (∀ i ∈ requiredC, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord c)) ∧
      BelowTunnel (coordinateInterval full.coord g) (coordinateInterval full.coord c) := by
  obtain ⟨full, compares, lowerInside, upperInside, separates⟩ :=
    exists_extension_of_compatible_anchors old absentG absentC different separateCuts turnsG turnsC
      lower upper (fun _ _ _ _ _ => apart)
  exact ⟨full, compares, lowerInside, upperInside, separates apart⟩

/-- Ceilings whose turns use different pages can be inserted even
when their anchors are nested or coincide. -/
theorem exists_extension_of_anchors_on_different_pages (old : PartialWallOrder first word columns)
    (absentG : g ∉ columns) (absentC : c ∉ columns) (different : g ≠ c)
    (separateCuts : ∀ k : Fin n, ¬ (k.castSucc = g ∧ k.succ = c) ∧
      ¬ (k.castSucc = c ∧ k.succ = g))
    (turnsG : EnclosingTurns columns g word) (turnsC : EnclosingTurns columns c word)
    {requiredG requiredC : Finset (Column n)}
    (lower : AnchorPlacement old g q requiredG) (upper : AnchorPlacement old c r requiredC)
    (pages : ∀ j k, IncidentCut columns g j → IncidentCut columns c k → j.val % 2 ≠ k.val % 2) :
    ∃ full : PartialWallOrder first word (insert c (insert g columns)),
      SameComparisons columns full.coord old.coord ∧
      (∀ i ∈ requiredG, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord g)) ∧
      ∀ i ∈ requiredC, InsideTunnel (coordinateInterval full.coord i) (coordinateInterval full.coord c) := by
  obtain ⟨full, compares, lowerInside, upperInside, _⟩ :=
    exists_extension_of_compatible_anchors old absentG absentC different separateCuts turnsG turnsC
      lower upper (fun k j hk hj same => (pages j k hj hk same.symm).elim)
  exact ⟨full, compares, lowerInside, upperInside⟩

end MapFolding.TunnelInsertion

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion

/-- A shared lower wall order and anchor placements for two
horizontally disjoint ceilings. Their anchors can share walls when
the new links use different pages. -/
def DisjointCeilingAnchors {w : List Junction} (first : Bool)
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g c : Gap w) : Prop :=
  let cols := (Finset.univ.erase g).erase c
  ∃ (old : PartialWallOrder first w.get cols) (q r : Gap w),
    (∀ p ∈ cols, ∀ s ∈ cols, h (gapRun w p) < h (gapRun w s) → GapOverlap x p s →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord s)) ∧
    AnchorPlacement old g q (highestGapContacts x g) ∧
    AnchorPlacement old c r (highestGapContacts x c) ∧
    (BelowTunnel (coordinateInterval old.coord q) (coordinateInterval old.coord r) ∨
      BelowTunnel (coordinateInterval old.coord r) (coordinateInterval old.coord q) ∨
      ∀ j k, IncidentCut cols g j → IncidentCut cols c k → j.val % 2 ≠ k.val % 2)

private theorem complete_two_ceiling_order {w : List Junction} {first : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g c : Gap w}
    (lower : h (gapRun w c) < h (gapRun w g))
    (highest : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    {old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c)}
    (nested : ∀ p ∈ (Finset.univ.erase g).erase c, ∀ s ∈ (Finset.univ.erase g).erase c,
      h (gapRun w p) < h (gapRun w s) → GapOverlap x p s →
        InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord s))
    (out : PartialWallOrder first w.get (insert c (insert g ((Finset.univ.erase g).erase c))))
    (cmp : SameComparisons ((Finset.univ.erase g).erase c) out.coord old.coord)
    (wrapG : ∀ p ∈ (highestGapContacts x g).erase c,
      InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord g))
    (wrapC : ∀ p ∈ (highestGapContacts x c).erase g,
      InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord c))
    (roofOrder : GapOverlap x g c → InsideTunnel (coordinateInterval out.coord c) (coordinateInterval out.coord g)) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let cols := (Finset.univ.erase g).erase c
  have all (i : Gap w) : i ∈ insert c (insert g cols) := by
    simp only [cols, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  obtain ⟨layout, compares⟩ := out.complete all
  refine ⟨layout, fun p s low ov => ?_⟩
  have toFull (inside : InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord s)) :
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank s) :=
    ⟨(compares (all s) (all p)).mpr inside.1, (compares (all p) (all s)).mpr inside.2⟩
  apply toFull
  by_cases atG : s = g
  · subst s
    by_cases atC : p = c
    · subst p
      exact roofOrder ov.symm
    · exact wrapG p (Finset.mem_erase.mpr ⟨atC,
        mem_highestGapContacts.mpr ⟨fun eq => (lt_irrefl _) (eq ▸ low), ov⟩⟩)
  by_cases atC : s = c
  · subst s
    exact wrapC p (Finset.mem_erase.mpr ⟨fun eq => lower.not_gt (eq ▸ low),
      mem_highestGapContacts.mpr ⟨fun eq => (lt_irrefl _) (eq ▸ low), ov⟩⟩)
  have sm : s ∈ cols := by simp [cols, atG, atC]
  have below := highest s atG atC
  have pNeC : p ≠ c := fun eq => below.not_gt (eq ▸ low)
  have pNeG : p ≠ g := fun eq => (below.trans lower).not_gt (eq ▸ low)
  have pm : p ∈ cols := by simp [cols, pNeC, pNeG]
  have inside := nested p pm s sm low ov
  exact ⟨(cmp sm pm).mpr inside.1, (cmp pm sm).mpr inside.2⟩

/-- Add two horizontally disjoint ceilings to the shared lower order.
The two placements preserve every nesting forced by overlap. -/
theorem exists_layout_of_disjoint_ceiling_anchors {w : List Junction} {first : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} (order : WordDrawingOrder x h) {g c : Gap w}
    (apart : ¬ GapOverlap x g c) (lower : h (gapRun w c) < h (gapRun w g))
    (highest : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (anchors : DisjointCeilingAnchors first x h g c) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let cols := (Finset.univ.erase g).erase c
  obtain ⟨old, q, r, nested, firstPlace, secondPlace, separation⟩ := anchors
  have different : g ≠ c := fun eq => (lt_irrefl _) (eq ▸ lower)
  have gAbsent : g ∉ cols := by simp [cols]
  have cAbsent : c ∉ cols := by simp [cols]
  have lowC (p : Gap w) (pm : p ∈ cols) : h (gapRun w p) < h (gapRun w c) := by
    have ne : p ≠ c ∧ p ≠ g := by simpa [cols] using pm
    exact highest p ne.2 ne.1
  have gTurns := enclosing_turns_of_lower_gaps order gAbsent
    (fun {p} pm => (lowC p pm).trans lower)
  have cTurns := enclosing_turns_of_lower_gaps order cAbsent (fun {p} => lowC p)
  have cutSeparation (j : Fin w.length) :
      ¬ (j.castSucc = g ∧ j.succ = c) ∧ ¬ (j.castSucc = c ∧ j.succ = g) := by
    have turn (ne : gapRun w j.castSucc ≠ gapRun w j.succ) : (w.get j).switchWalls = false :=
      Bool.eq_false_iff.mpr (fun ray => ne (ray_same_run j ray))
    constructor
    · rintro ⟨atG, atC⟩
      have ne : gapRun w j.castSucc ≠ gapRun w j.succ := by rw [atG, atC]; exact fun eq => lower.ne (congrArg h eq).symm
      exact apart (atG ▸ atC ▸ RayStationStack.incident_gaps_overlap_of_turn order (turn ne))
    · rintro ⟨atC, atG⟩
      have ne : gapRun w j.castSucc ≠ gapRun w j.succ := by rw [atC, atG]; exact fun eq => lower.ne (congrArg h eq)
      exact apart (atC ▸ atG ▸ (RayStationStack.incident_gaps_overlap_of_turn order (turn ne)).symm)
  have placement : ∃ out : PartialWallOrder first w.get (insert c (insert g cols)),
      SameComparisons cols out.coord old.coord ∧
      (∀ p ∈ highestGapContacts x g, InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord g)) ∧
      (∀ p ∈ highestGapContacts x c, InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord c)) := by
    rcases separation with qr | rq | pages
    · obtain ⟨out, cmp, wrapG, wrapC, _⟩ := exists_extension_of_disjoint_anchors old gAbsent cAbsent different
        cutSeparation gTurns cTurns firstPlace secondPlace qr
      exact ⟨out, cmp, wrapG, wrapC⟩
    · obtain ⟨out, cmp, wrapC, wrapG, _⟩ := exists_extension_of_disjoint_anchors old cAbsent gAbsent different.symm
        (fun k => (cutSeparation k).symm) cTurns gTurns secondPlace firstPlace rq
      exact (Finset.insert_comm g c cols) ▸ ⟨out, cmp, wrapG, wrapC⟩
    · exact exists_extension_of_anchors_on_different_pages old gAbsent cAbsent different
        cutSeparation gTurns cTurns firstPlace secondPlace pages
  obtain ⟨out, cmp, wrapG, wrapC⟩ := placement
  exact complete_two_ceiling_order lower highest nested out cmp
    (fun p pm => wrapG p (Finset.mem_of_mem_erase pm))
    (fun p pm => wrapC p (Finset.mem_of_mem_erase pm))
    (fun ov => (apart ov).elim)

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion

/-- The attaching turns at opposite endpoints lie on different
pages in a word of even length. -/
theorem different_pages_at_even_terminal_ceilings {w : List Junction} (even : w.length % 2 = 0)
    {g c : Gap w} {cols : Finset (Gap w)}
    (ends : (g = 0 ∧ c = Fin.last w.length) ∨ (c = 0 ∧ g = Fin.last w.length)) :
    ∀ j k, IncidentCut cols g j → IncidentCut cols c k → j.val % 2 ≠ k.val % 2 := by
  have initial {cols : Finset (Gap w)} (j : Fin w.length) (inc : IncidentCut cols 0 j) :
      j.val % 2 = 0 := by
    rcases inc with ⟨eq, _⟩ | ⟨eq, _⟩
    · have index := congrArg Fin.val eq
      simp only [Fin.val_castSucc, Fin.val_zero] at index
      simp [index]
    · have index := congrArg Fin.val eq
      simp only [Fin.val_succ, Fin.val_zero] at index
      omega
  have final {cols : Finset (Gap w)} (j : Fin w.length) (inc : IncidentCut cols (Fin.last w.length) j) :
      j.val % 2 = 1 := by
    rcases inc with ⟨eq, _⟩ | ⟨eq, _⟩
    · have index := congrArg Fin.val eq
      simp only [Fin.val_castSucc, Fin.val_last] at index
      exact (j.isLt.ne index).elim
    · have index := congrArg Fin.val eq
      simp only [Fin.val_succ, Fin.val_last] at index
      omega
  intro j k left right
  rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [initial j left, final k right]
    decide
  · rw [final j left, initial k right]
    decide

/-- The attaching turns at opposite endpoints use different pages
when the word has an even number of junctions. In that case the
ceilings can use any pair of compatible anchors in the lower layout. -/
theorem DisjointCeilingAnchors.of_even_terminal_word {w : List Junction} {first : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} (even : w.length % 2 = 0)
    {g c q r : Gap w}
    (ends : (g = 0 ∧ c = Fin.last w.length) ∨ (c = 0 ∧ g = Fin.last w.length))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ p ∈ (Finset.univ.erase g).erase c,
      ∀ s ∈ (Finset.univ.erase g).erase c, h (gapRun w p) < h (gapRun w s) → GapOverlap x p s →
        InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord s))
    (lo : AnchorPlacement old g q (highestGapContacts x g))
    (hi : AnchorPlacement old c r (highestGapContacts x c)) :
    DisjointCeilingAnchors first x h g c := by
  exact ⟨old, q, r, nested, lo, hi, Or.inr (Or.inr (different_pages_at_even_terminal_ceilings even ends))⟩

/-- The higher ceiling spans the lower one. On a shared
page the lower span stays in one region of the higher turn. -/
theorem exists_layout_of_nested_ceiling_spans_of_clear_ports {w : List Junction} {first : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} (order : WordDrawingOrder x h) {g c : Gap w}
    (separate : ∀ j : Fin w.length, ¬ (j.castSucc = g ∧ j.succ = c) ∧ ¬ (j.castSucc = c ∧ j.succ = g))
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ p ∈ (Finset.univ.erase g).erase c, ∀ q ∈ (Finset.univ.erase g).erase c,
      h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    {gLeft gRight cLeft cRight : Gap w}
    (outside : SpanAnchorPlacement old g ((highestGapContacts x g).erase c) gLeft gRight)
    (inside : SpanAnchorPlacement old c ((highestGapContacts x c).erase g) cLeft cRight)
    (wrapLeft : old.coord (false, gLeft) ≤ old.coord (false, cLeft) ∧
      old.coord (true, cLeft) ≤ old.coord (true, gRight))
    (wrapRight : old.coord (false, gLeft) ≤ old.coord (false, cRight) ∧
      old.coord (true, cRight) ≤ old.coord (true, gRight))
    (clear : ∀ j k, IncidentCut ((Finset.univ.erase g).erase c) c j →
      IncidentCut ((Finset.univ.erase g).erase c) g k → j.val % 2 = k.val % 2 →
      SpanClearsCeilingPort old.coord cLeft cRight (portColumn g k) (portColumn c j)) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let cols := (Finset.univ.erase g).erase c
  have gAbsent : g ∉ cols := by simp [cols]
  have cAbsent : c ∉ cols := by simp [cols]
  have gNeC : g ≠ c := fun eq => (lt_irrefl _) (eq ▸ low)
  have lower (p : Gap w) (pm : p ∈ cols) : h (gapRun w p) < h (gapRun w c) := by
    have ne : p ≠ c ∧ p ≠ g := by simpa [cols] using pm
    exact below p ne.2 ne.1
  have gTurns := enclosing_turns_of_lower_gaps order gAbsent (fun {p} pm => (lower p pm).trans low)
  have cTurns := enclosing_turns_of_lower_gaps order cAbsent (fun {p} => lower p)
  have keepG : (highestGapContacts x g).erase c ⊆ cols := by
    intro p pm
    obtain ⟨notC, contact⟩ := Finset.mem_erase.mp pm
    exact Finset.mem_erase.mpr ⟨notC, Finset.mem_erase.mpr ⟨(mem_highestGapContacts.mp contact).1, Finset.mem_univ _⟩⟩
  have keepC : (highestGapContacts x c).erase g ⊆ cols := by
    intro p pm
    obtain ⟨notG, contact⟩ := Finset.mem_erase.mp pm
    exact Finset.mem_erase.mpr ⟨(mem_highestGapContacts.mp contact).1, Finset.mem_erase.mpr ⟨notG, Finset.mem_univ _⟩⟩
  obtain ⟨out, cmp, wrapsG, wrapsC, _, roofInside⟩ :=
    exists_extension_of_spans_with_clear_ports old gAbsent cAbsent gNeC separate gTurns cTurns
      outside inside keepG keepC (iff_of_true wrapLeft wrapRight)
      (fun j k jNew kNew same => Or.inr ⟨wrapLeft.1, wrapRight.2, clear j k jNew kNew same⟩)
  exact complete_two_ceiling_order low below nested out cmp wrapsG wrapsC (fun _ => roofInside wrapLeft)

theorem separate_terminal_ceilings {w : List Junction} {g c : Gap w}
    (long : 1 < w.length)
    (ends : (g = 0 ∧ c = Fin.last w.length) ∨ (c = 0 ∧ g = Fin.last w.length))
    (j : Fin w.length) : ¬ (j.castSucc = g ∧ j.succ = c) ∧ ¬ (j.castSucc = c ∧ j.succ = g) := by
  have impossible (a b : Gap w) (ends : (a = 0 ∧ b = Fin.last w.length) ∨ (b = 0 ∧ a = Fin.last w.length)) :
      ¬ (j.castSucc = a ∧ j.succ = b) := by
    rintro ⟨atA, atB⟩
    have left := congrArg Fin.val atA
    have right := congrArg Fin.val atB
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero] at left right <;> omega
  exact ⟨impossible g c ends, impossible c g ends.symm⟩

abbrev exists_layout_of_nested_terminal_ceiling_spans_of_clear_ports {w : List Junction} {first : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} (order : WordDrawingOrder x h) {g c : Gap w}
    (long : 1 < w.length)
    (ends : (g = 0 ∧ c = Fin.last w.length) ∨ (c = 0 ∧ g = Fin.last w.length)) :=
  @exists_layout_of_nested_ceiling_spans_of_clear_ports w first x h order g c (separate_terminal_ceilings long ends)

/-- Opposite pages allow a terminal ceiling to span the lower one
while preserving the inherited lower wall comparisons. -/
theorem exists_layout_of_nested_terminal_ceiling_spans {w : List Junction} {first : Bool}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} (order : WordDrawingOrder x h) {g c : Gap w}
    (even : w.length % 2 = 0) (long : 1 < w.length)
    (ends : (g = 0 ∧ c = Fin.last w.length) ∨ (c = 0 ∧ g = Fin.last w.length))
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (old : PartialWallOrder first w.get ((Finset.univ.erase g).erase c))
    (nested : ∀ p ∈ (Finset.univ.erase g).erase c, ∀ q ∈ (Finset.univ.erase g).erase c,
      h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    {gLeft gRight cLeft cRight : Gap w}
    (outside : SpanAnchorPlacement old g ((highestGapContacts x g).erase c) gLeft gRight)
    (inside : SpanAnchorPlacement old c ((highestGapContacts x c).erase g) cLeft cRight)
    (wrapLeft : old.coord (false, gLeft) ≤ old.coord (false, cLeft) ∧
      old.coord (true, cLeft) ≤ old.coord (true, gRight))
    (wrapRight : old.coord (false, gLeft) ≤ old.coord (false, cRight) ∧
      old.coord (true, cRight) ≤ old.coord (true, gRight)) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_nested_ceiling_spans_of_clear_ports order (separate_terminal_ceilings long ends) low below old nested
    outside inside wrapLeft wrapRight (fun j k jNew kNew same =>
      (different_pages_at_even_terminal_ceilings even ends k j kNew jNew same.symm).elim)

end MapFolding.ComponentAssembly
