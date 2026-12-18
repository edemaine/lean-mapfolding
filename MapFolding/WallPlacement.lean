import MapFolding.AcceptedRayMatching

/-! Finite walls of a checked gap locate their ray markers strictly
between the stations at the two ends of the gap. -/

namespace MapFolding.GluingCandidate

open RayMatching

private theorem weak_order_on_run {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3} {x : WordPoint word → Nat}
    (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {first last : Fin (word.length + 1)} (same : runNumber word first.val = runNumber word last.val)
    {s u : WordPoint word} (lo : first.val ≤ s.val) (hi : u.val ≤ last.val + 1) (su : s.val ≤ u.val) :
    if goingRight word first.val then x s ≤ x u else x u ≤ x s :=
  Horizontal.weak_order_on_run_of_gaps (fun g => order _ _ (.gap g)) same lo hi su

theorem Horizontal.gap_in_run_span {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3} {x : WordPoint word → Nat}
    (order : ∀ a b, Before t a b → x a < x b) (g : Fin (word.length + 1)) :
    x (runLeftPoint g).val ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ x (runRightPoint g).val :=
  gap_in_run_span_of_gaps (fun i => order _ _ (.gap i)) g

/-- Any ray index of a finite wall lies between the inner endpoints of
the two bounding gaps in physical order. -/
theorem Horizontal.marker_between_wall_gaps {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3} {x : WordPoint word → Nat}
    (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {l r : Fin (word.length + 1)} {rays : List Ray} (read : runSlice word l r = some rays)
    {j : Fin word.length} (mem : j ∈ sliceIndices word l r) :
    x (gapRight word l) ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word r) := by
  have span := runSlice_span read
  obtain ⟨lo, hi⟩ := (mem_sliceIndices l r j).mp mem
  have direction : goingRight word l.val = goingRight word r.val :=
    congrArg (fun n : Nat => n % 2 == 0) span.1
  cases side : goingRight word l.val with
  | true =>
    have lr : l.val ≤ r.val := by simpa [side] using span.2
    rw [Nat.min_eq_left lr] at lo
    rw [Nat.max_eq_right lr] at hi
    have first := weak_order_on_run order span.1 (s := l.succ) (u := markerPoint j)
      (by simp) (by simpa [markerPoint] using Nat.succ_le_succ hi.le)
      (by simpa [markerPoint] using Nat.succ_le_succ lo)
    have last := weak_order_on_run order span.1 (s := markerPoint j) (u := r.castSucc)
      (by simp only [markerPoint, Fin.val_castSucc, Fin.val_succ]; omega) (by simp)
      (by simpa [markerPoint] using Nat.succ_le_of_lt hi)
    simpa [gapRight, gapLeft, side, ← direction] using And.intro first last
  | false =>
    have rl : r.val ≤ l.val := by simpa [side] using span.2
    rw [Nat.min_eq_right rl] at lo
    rw [Nat.max_eq_left rl] at hi
    have first := weak_order_on_run order span.1.symm (s := markerPoint j) (u := l.castSucc)
      (by simp only [markerPoint, Fin.val_castSucc, Fin.val_succ]; omega) (by simp)
      (by simpa [markerPoint] using Nat.succ_le_of_lt hi)
    have last := weak_order_on_run order span.1.symm (s := r.succ) (u := markerPoint j)
      (by simp) (by simpa [markerPoint] using Nat.succ_le_succ hi.le)
      (by simpa [markerPoint] using Nat.succ_le_succ lo)
    simpa [gapRight, gapLeft, side, ← direction] using And.intro first last

/-- A ray of the wall run between the outer endpoints of the bounding
gaps belongs to the wall's indexed slice. -/
theorem Horizontal.mem_wall_slice_of_between {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3} {x : WordPoint word → Nat}
    (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {l r : Fin (word.length + 1)} (span : WallSpan word (some l) (some r))
    {j : Fin word.length} (ray : (toRay word[j.val]).isSome = true)
    (run : gapRun word j.castSucc = gapRun word l)
    (after : x (gapLeft word l) < x (markerPoint j)) (before : x (markerPoint j) < x (gapRight word r)) :
    j ∈ sliceIndices word l r := by
  have sameJ : runNumber word j.succ.val = runNumber word l.val := by
    have step := runNumber_step j.isLt
    simp only [ray, ite_true, Nat.add_zero] at step
    exact step.trans (congrArg Fin.val run)
  have direction : goingRight word l.val = goingRight word r.val :=
    congrArg (fun n : Nat => n % 2 == 0) span.1
  have jDir : goingRight word (j.val + 1) = goingRight word l.val :=
    congrArg (fun n : Nat => n % 2 == 0) sameJ
  apply (mem_sliceIndices l r j).mpr
  cases d : goingRight word l.val with
  | true =>
    have lr : l.val ≤ r.val := by simpa [d] using span.2
    rw [Nat.min_eq_left lr, Nat.max_eq_right lr]
    constructor
    · by_contra! late
      have backwards := weak_order_on_run order sameJ (s := markerPoint j) (u := l.castSucc)
        (by simp [markerPoint]) (by simp)
        (by simpa [markerPoint] using Nat.succ_le_of_lt late)
      exact (not_lt_of_ge (by simpa [jDir, d] using backwards))
        (by simpa [gapLeft, d] using after)
    · by_contra! early
      have backwards := weak_order_on_run order (span.1.symm.trans sameJ.symm)
        (s := r.succ) (u := markerPoint j) (by simp) (by simp [markerPoint])
        (by simpa [markerPoint] using Nat.succ_le_succ early)
      exact (not_lt_of_ge (by simpa [← direction, d] using backwards))
        (by simpa [gapRight, ← direction, d] using before)
  | false =>
    have rl : r.val ≤ l.val := by simpa [d] using span.2
    rw [Nat.min_eq_right rl, Nat.max_eq_left rl]
    constructor
    · by_contra! late
      have backwards := weak_order_on_run order (sameJ.trans span.1) (s := markerPoint j) (u := r.castSucc)
        (by simp [markerPoint]) (by simp)
        (by simpa [markerPoint] using Nat.succ_le_of_lt late)
      exact (not_lt_of_ge (by simpa [jDir, d] using backwards))
        (by simpa [gapRight, ← direction, d] using before)
    · by_contra! early
      have backwards := weak_order_on_run order sameJ.symm
        (s := l.succ) (u := markerPoint j) (by simp) (by simp [markerPoint])
        (by simpa [markerPoint] using Nat.succ_le_succ early)
      exact (not_lt_of_ge (by simpa [d] using backwards))
        (by simpa [gapLeft, d] using after)

namespace AcceptedGap

variable {word : List Junction} {exterior : WordPoint word}
variable {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
variable {x : WordPoint word → Nat}

private theorem incident_wall_bound (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {s : WordPoint word} {d : Bool} {up down : Fin (word.length + 1)}
    (read : incidentGaps word s = some (d, up, down)) (above : Bool) :
    let g := if above then up else down
    if d then x (gapLeft word g) ≤ x s ∧ x s < x (gapRight word g)
    else x (gapLeft word g) < x s ∧ x s ≤ x (gapRight word g) := by
  let g := if above then up else down
  have pos : wallPosition g d true = 2 * s.val := (incident_wall_position read above).1
  have same : s = if d then gapLeft word g else gapRight word g := by
    apply Fin.ext
    cases side : goingRight word g.val <;> cases d <;>
      simp [wallPosition, side, gapLeft, gapRight] at pos ⊢ <;> omega
  have span := order _ _ (.gap g)
  change (if d then x (gapLeft word g) ≤ x s ∧ x s < x (gapRight word g)
    else x (gapLeft word g) < x s ∧ x s ≤ x (gapRight word g))
  rw [same]
  cases d
  · exact ⟨span, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, span⟩

private theorem TreePort.wall_bound (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    (a : TreePort t) (above : Bool) {g : Fin (word.length + 1)} (finite : a.openedMouth.wallGap above = some g) :
    if a.openedMouth.rightward then
      x (gapLeft word g) ≤ x a.cut.candidate.station ∧ x a.cut.candidate.station < x (gapRight word g)
    else x (gapLeft word g) < x a.cut.candidate.station ∧ x a.cut.candidate.station ≤ x (gapRight word g) := by
  obtain ⟨⟨d, up, down⟩, read⟩ := a.cut.incidentGaps_some
  have mouthRead := a.openedMouth_read
  have lo := incident_wall_bound order read false
  have hi := incident_wall_bound order read true
  have contact (g : Fin (word.length + 1)) (whereFrom : a.cut.state.gluing.topGap = some g ∨
      a.cut.state.gluing.bottomGap = some g) (dir : Bool) :
      if dir then x (gapLeft word g) ≤ x a.cut.candidate.station ∧ x a.cut.candidate.station < x (gapRight word g)
      else x (gapLeft word g) < x a.cut.candidate.station ∧ x a.cut.candidate.station ≤ x (gapRight word g) := by
    have inside := Horizontal.contact_in_gap order a.1.property whereFrom
    cases dir
    · exact ⟨inside.1, inside.2.le⟩
    · exact ⟨inside.1.le, inside.2⟩
  cases kind : a.cut.port a.2 <;> cases above <;>
    simp [mouth, read, kind] at mouthRead <;>
    rw [← mouthRead] at finite ⊢ <;>
    simp only [Mouth.wallGap, ite_false, ite_true, Bool.false_eq_true] at finite ⊢
  · exact contact g (Or.inl finite) d
  · cases Option.some.inj finite
    exact hi
  · cases Option.some.inj finite
    exact lo
  · exact contact g (Or.inr finite) d
  · exact contact g (Or.inl finite) (!d)
  · exact contact g (Or.inr finite) (!d)

/-- Every finite slot is a station and lies on the appropriate side of
the opposite endpoint of its wall's marker gap. -/
theorem Slot.wall_bound (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    (a : Slot t) (above : Bool) {g : Fin (word.length + 1)} (finite : a.mouth.wallGap above = some g) :
    ∃ s : {s // IsStation word s}, a.station? = some s ∧
      if a.mouth.rightward then x (gapLeft word g) ≤ x s.val ∧ x s.val < x (gapRight word g)
      else x (gapLeft word g) < x s.val ∧ x s.val ≤ x (gapRight word g) := by
  cases a with
  | port p => exact ⟨_, rfl, p.wall_bound order above finite⟩
  | inner j =>
    refine ⟨_, rfl, ?_⟩
    have op : g = if above then j.lowerGap else j.upperGap := by
      cases above <;> exact (Option.some.inj finite).symm
    rw [op]
    cases above
    · exact incident_wall_bound order j.read true
    · exact incident_wall_bound order j.read false
  | leftExterior | rightExterior => cases above <;> contradiction

theorem Slot.wall_in_run_span (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    (a : Slot t) (above : Bool) {g : Fin (word.length + 1)} (finite : a.mouth.wallGap above = some g) :
    ∃ s : {s // IsStation word s}, a.station? = some s ∧
      x (runLeftPoint g).val ≤ x s.val ∧ x s.val ≤ x (runRightPoint g).val := by
  obtain ⟨s, point, bounds⟩ := a.wall_bound order above finite
  obtain ⟨before, after⟩ := Horizontal.gap_in_run_span order g
  refine ⟨s, point, ?_⟩
  cases d : a.mouth.rightward <;> simp only [d, Bool.false_eq_true, ite_false, ite_true] at bounds
  · exact ⟨before.trans bounds.1.le, bounds.2.trans after⟩
  · exact ⟨before.trans bounds.1, bounds.2.le.trans after⟩

/-- The upper wall state at a slot is either absent at an incident
endpoint or is the coverage and balance stored at an interior cut. -/
theorem Slot.upper_state (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    (a : Slot t) {s : {s // IsStation word s}} (whereAt : a.station? = some s)
    {g : Fin (word.length + 1)} (top : a.mouth.upper = some g) :
    (a.state = none ∧ s.val = (if a.mouth.rightward then runLeftPoint g else runRightPoint g).val) ∨
      (∃ v : {v // t.Contains v},
        ((Prepared.all word exterior).get v.val).candidate.station = s.val ∧
        a.state = some ⟨((Prepared.all word exterior).get v.val).state.covered,
          ((Prepared.all word exterior).get v.val).state.gluing.difference⟩ ∧
        x (runLeftPoint g).val < x s.val ∧ x s.val < x (runRightPoint g).val) := by
  cases a with
  | inner j =>
    cases whereAt
    have eq : j.upperGap = g := Option.some.inj top
    subst g
    exact Or.inl ⟨rfl, by
      have atEnd := incidentGaps_at_run_end j.read true
      cases dir : j.innerMouth.rightward <;> simpa [Slot.mouth, dir] using atEnd⟩
  | leftExterior | rightExterior => contradiction
  | port p =>
    cases whereAt
    obtain ⟨⟨d, up, down⟩, read⟩ := p.cut.incidentGaps_some
    have mouthRead := p.openedMouth_read
    have contact (finite : p.cut.state.gluing.topGap = some g) :
        x (runLeftPoint g).val < x p.cut.candidate.station ∧ x p.cut.candidate.station < x (runRightPoint g).val := by
      obtain ⟨lo, hi⟩ := Horizontal.contact_in_gap order p.1.property (Or.inl finite)
      obtain ⟨le, ge⟩ := Horizontal.gap_in_run_span order g
      exact ⟨le.trans_lt lo, hi.trans_le ge⟩
    cases kind : p.cut.port p.2 with
    | lower =>
      have eq : g = down := by
        change p.openedMouth.upper = some g at top
        simp [GluingCandidate.mouth, read, kind] at mouthRead
        rw [← mouthRead] at top
        exact (Option.some.inj top).symm
      subst g
      exact Or.inl ⟨by simp [Slot.state, endpointState, kind], by
        have atEnd := incidentGaps_at_run_end read false
        have shape := mouthRead
        simp [GluingCandidate.mouth, read, kind] at shape
        have direction : p.openedMouth.rightward = d := congrArg Mouth.rightward shape.symm
        rw [Slot.mouth, direction]
        cases d <;> exact atEnd⟩
    | upper | opposite =>
      have finite : p.cut.state.gluing.topGap = some g := by
        change p.openedMouth.upper = some g at top
        simp [GluingCandidate.mouth, read, kind] at mouthRead
        rw [← mouthRead] at top
        exact top
      refine Or.inr ⟨p.1, rfl, ?_, contact finite⟩
      change endpointState p.cut.state (p.cut.port p.2) = some ⟨p.cut.state.covered, p.cut.state.gluing.difference⟩
      rw [kind]
      rfl

/-- Every marker read on a finite wall lies strictly inside the
horizontal extent of its checked gap. -/
theorem FacingLink.marker_between_stations (valid : HiddenTree.ValidTree (searchOracles word exterior caps) t)
    (order : ∀ a b, Horizontal.Before t a b → x a < x b) (link : FacingLink t) (above : Bool)
    {l r : Fin (word.length + 1)} (left : link.left.mouth.wallGap above = some l)
    (right : link.right.mouth.wallGap above = some r) {rays : List Ray}
    (read : runSlice word l r = some rays) {j : Fin word.length} (mem : j ∈ sliceIndices word l r) :
    ∃ s u : {s // IsStation word s}, link.left.station? = some s ∧ link.right.station? = some u ∧
      x s.val < x (markerPoint j) ∧ x (markerPoint j) < x u.val := by
  obtain ⟨top, bot, readStrip⟩ := link.read valid
  obtain ⟨dLeft, dRight, _⟩ := readStrip_fields readStrip
  obtain ⟨s, atLeft, leftBound⟩ := link.left.wall_bound order above left
  obtain ⟨u, atRight, rightBound⟩ := link.right.wall_bound order above right
  obtain ⟨before, after⟩ := Horizontal.marker_between_wall_gaps order read mem
  simp only [dLeft, dRight, Bool.false_eq_true, ite_false, ite_true] at leftBound rightBound
  exact ⟨s, u, atLeft, atRight, leftBound.2.trans_le before, after.trans_lt rightBound.1⟩

/-- The wall slice contains all rays of its run between the two slot stations. -/
theorem FacingLink.mem_wall_slice (valid : HiddenTree.ValidTree (searchOracles word exterior caps) t)
    (order : ∀ a b, Horizontal.Before t a b → x a < x b) (link : FacingLink t) (above : Bool)
    {l r : Fin (word.length + 1)} (left : link.left.mouth.wallGap above = some l)
    (right : link.right.mouth.wallGap above = some r)
    {s u : {s // IsStation word s}} (atLeft : link.left.station? = some s) (atRight : link.right.station? = some u)
    {j : Fin word.length} (ray : (toRay word[j.val]).isSome = true) (run : gapRun word j.castSucc = gapRun word l)
    (after : x s.val < x (markerPoint j)) (before : x (markerPoint j) < x u.val) :
    j ∈ sliceIndices word l r := by
  obtain ⟨top, bot, read⟩ := link.read valid
  obtain ⟨dLeft, dRight, _⟩ := readStrip_fields read
  obtain ⟨s', atLeft', leftBound⟩ := link.left.wall_bound order above left
  obtain ⟨u', atRight', rightBound⟩ := link.right.wall_bound order above right
  cases Option.some.inj (atLeft'.symm.trans atLeft)
  cases Option.some.inj (atRight'.symm.trans atRight)
  simp only [dLeft, dRight, Bool.false_eq_true, ite_false, ite_true] at leftBound rightBound
  have span := readStrip_wall_spans read
  have wall : WallSpan word (some l) (some r) := by
    cases above
    · rw [← left, ← right]
      exact span.1
    · rw [← left, ← right]
      exact span.2
  exact Horizontal.mem_wall_slice_of_between order wall ray run (leftBound.1.trans_lt after)
    (before.trans_le rightBound.2)

end AcceptedGap
end MapFolding.GluingCandidate
