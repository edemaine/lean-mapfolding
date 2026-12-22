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
  let slots := InsertionSlots.around_anchor old lower.anchor_mem lower.ports lower.agrees lower.contains
  let mid := insertTunnel old absentG turnsG slots
  let lo := old.coord (false, q)
  let hi := old.coord (true, q) + 1
  obtain ⟨cmp, gWraps⟩ := insertTunnel_preserves old absentG turnsG slots lower.required_subset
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
  have gBelow (apart : BelowTunnel (coordinateInterval old.coord q) (coordinateInterval old.coord r)) :
      mid.coord (true, g) < mid.coord (false, r) := by
    rw [midNew, midOld _ upper.anchor_mem]
    have ordered := apart
    simp only [BelowTunnel, coordinateInterval] at ordered
    simp only [hi, ite_true]
    omega
  have liftInside {a b : Column n} (am : a ∈ columns) (bm : b ∈ columns) :
      InsideTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord b) →
        InsideTunnel (coordinateInterval mid.coord a) (coordinateInterval mid.coord b) :=
    fun box => ⟨(cmp bm am).mpr box.1, (cmp am bm).mpr box.2⟩
  have cPorts (j : Fin n) (inc : IncidentCut (insert g columns) c j) :
      portColumn c j = r ∨
        InsideTunnel (coordinateInterval mid.coord (portColumn c j)) (coordinateInterval mid.coord r) :=
    (upper.ports j (cOld j inc)).imp id (liftInside (port_mem (cOld j inc)) upper.anchor_mem)
  have cContains (i : Column n) (im : i ∈ requiredC) :
      i = r ∨ InsideTunnel (coordinateInterval mid.coord i) (coordinateInterval mid.coord r) :=
    (upper.contains i im).imp id (liftInside (upper.required_subset im) upper.anchor_mem)
  have cAgrees (j k : Fin n) (inc : IncidentCut (insert g columns) c j)
      (kept : RetainedCut (insert g columns) k) (side : j.val % 2 = k.val % 2) (a b : Bool) :
      let e := link word k b
      BetweenOuterSlot (mid.coord e.1) (mid.coord e.2) (mid.coord (a, r)) a ↔
        BetweenWalls (mid.coord e.1) (mid.coord e.2) (mid.coord (a, portColumn c j)) := by
    let e := link word k b
    rcases retain k kept with oldCut | newCut
    · have agreed := upper.agrees j k (cOld j inc) oldCut side a b
      change BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, r)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn c j)) at agreed
      change BetweenOuterSlot (mid.coord e.1) (mid.coord e.2) (mid.coord (a, r)) a ↔
        BetweenWalls (mid.coord e.1) (mid.coord e.2) (mid.coord (a, portColumn c j))
      rw [midOld e.1 oldCut.1, midOld e.2 oldCut.2, midOld _ upper.anchor_mem, midOld _ (port_mem (cOld j inc))]
      cases a <;> simp only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ite_true] at agreed ⊢ <;> omega
    · have apart := compatible j k (cOld j inc) newCut side
      have boundPort : ∀ d : Bool, mid.coord (d, portColumn g k) < mid.coord (false, r) := by
        intro d
        have pm := port_mem newCut
        have width := old.ordered _ pm
        have top := (slots.turns k newCut).2
        have separation := apart
        simp only [BelowTunnel, coordinateInterval] at separation
        rw [midOld _ pm, midOld _ upper.anchor_mem]
        cases d <;> omega
      have boundG : ∀ d : Bool, mid.coord (d, g) < mid.coord (false, r) := by
        intro d
        cases d
        · exact (mid.ordered g memG).trans (gBelow apart)
        · exact gBelow apart
      have left : mid.coord e.1 < mid.coord (false, r) := by
        change mid.coord (b, k.castSucc) < _
        rcases newCut with ⟨eq, _⟩ | ⟨eq, _⟩
        · rw [eq]
          exact boundG b
        · have ne : k.castSucc ≠ g := fun same => by
            have vals := congrArg (fun i : Column n => i.val) (same.trans eq.symm)
            simp only [Fin.val_castSucc, Fin.val_succ] at vals
            omega
          simpa only [portColumn, ite_eq_right ne] using boundPort b
      have right : mid.coord e.2 < mid.coord (false, r) := by
        change mid.coord (b ^^ (word k).switchWalls, k.succ) < _
        rcases newCut with ⟨eq, _⟩ | ⟨eq, _⟩
        · simpa only [portColumn, ite_eq_left eq] using boundPort (b ^^ (word k).switchWalls)
        · rw [eq]
          exact boundG _
      have rWidth := mid.ordered r (keep r upper.anchor_mem)
      have atPort := mid.ordered _ (port_mem inc)
      have belowPort : mid.coord (false, r) ≤ mid.coord (a, portColumn c j) := by
        rcases cPorts j inc with eq | nest
        · rw [eq]
          cases a <;> omega
        · simp only [InsideTunnel, coordinateInterval] at nest
          cases a <;> omega
      change BetweenOuterSlot (mid.coord e.1) (mid.coord e.2) (mid.coord (a, r)) a ↔
        BetweenWalls (mid.coord e.1) (mid.coord e.2) (mid.coord (a, portColumn c j))
      cases a <;> simp only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ite_true] at * <;> omega
  let newSlots := InsertionSlots.around_anchor mid (keep r upper.anchor_mem) cPorts cAgrees cContains
  let full := insertTunnel mid cAbsent turnC newSlots
  obtain ⟨finalCmp, enclosesC⟩ := insertTunnel_preserves mid cAbsent turnC newSlots
    (fun _ im => keep _ (upper.required_subset im))
  refine ⟨full, fun pm qm => (finalCmp (keep _ pm) (keep _ qm)).trans (cmp pm qm), ?_, enclosesC, ?_⟩
  · intro i im
    have wraps := gWraps i im
    have kept := keep i (lower.required_subset im)
    exact ⟨(finalCmp memG kept).mpr wraps.1, (finalCmp kept memG).mpr wraps.2⟩
  · intro apart
    have before := gBelow apart
    change insertCoord mid.coord c (mid.coord (false, r)) (mid.coord (true, r) + 1) (true, g) <
      insertCoord mid.coord c (mid.coord (false, r)) (mid.coord (true, r) + 1) (false, c)
    simp only [insertCoord, different, Bool.false_eq_true, ↓reduceIte]
    omega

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
    exact wrapG p (mem_highestGapContacts.mpr ⟨fun eq => (lt_irrefl _) (eq ▸ low), ov⟩)
  by_cases atC : s = c
  · subst s
    exact wrapC p (mem_highestGapContacts.mpr ⟨fun eq => (lt_irrefl _) (eq ▸ low), ov⟩)
  have sm : s ∈ cols := by simp [cols, atG, atC]
  have pNeC : p ≠ c := fun eq => (lowC s sm).not_gt (eq ▸ low)
  have pNeG : p ≠ g := fun eq => ((lowC s sm).trans lower).not_gt (eq ▸ low)
  have pm : p ∈ cols := by simp [cols, pNeC, pNeG]
  have inside := nested p pm s sm low ov
  exact ⟨(cmp sm pm).mpr inside.1, (cmp pm sm).mpr inside.2⟩

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion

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
  refine ⟨old, q, r, nested, lo, hi, Or.inr (Or.inr ?_)⟩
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

end MapFolding.ComponentAssembly
