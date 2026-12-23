import MapFolding.TwoCeilingTurnExterior

/-! A ray with no private gap through its abscissa splits a terminal
exterior into a pair of turn intervals. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting RayParity StackAssembly TunnelInsertion TunnelWallOrder

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

/-- The exterior has one ray, away from the lower ceiling's incident cuts,
and no private exterior gap goes through that ray's abscissa. -/
def ExteriorSingleSeparatingRay (x : WordPoint w → Nat) (outer inner : Gap w) : Prop :=
  ∃ j : Fin w.length,
    (j.val < min outer.val inner.val ∨ max outer.val inner.val ≤ j.val) ∧
    (w.get j).switchWalls = true ∧ ¬ GapIncident inner j ∧
    (∀ k : Fin w.length, (k.val < min outer.val inner.val ∨ max outer.val inner.val ≤ k.val) →
      k ≠ j → (w.get k).switchWalls = false) ∧
    ∀ p : Gap w, (p.val < min outer.val inner.val ∨ max outer.val inner.val < p.val) →
      ¬ InGap x (markerPoint j) p

/-- Visibility to the lower ceiling certifies separation by the only
exterior ray. A lower private gap through that ray would block it. -/
theorem ExteriorSingleSeparatingRay.of_visible (order : WordDrawingOrder x h)
    (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    {outer inner : Gap w} {j : Fin w.length}
    (exterior : j.val < min outer.val inner.val ∨ max outer.val inner.val ≤ j.val)
    (visible : VisibleToGap x h j inner)
    (onlyTurns : ∀ k : Fin w.length, (k.val < min outer.val inner.val ∨ max outer.val inner.val ≤ k.val) →
      k ≠ j → (w.get k).switchWalls = false)
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner)) :
    ExteriorSingleSeparatingRay x outer inner := by
  refine ⟨j, exterior, visible.1, ?_, onlyTurns, ?_⟩
  · intro incident
    have through := visible.2.1
    rcases marker_at_end_of_incident_gap (x := x) incident with lo | hi
    · exact through.1.ne lo.symm
    · exact through.2.ne hi
  · intro p exteriorP through
    have outerNe : p ≠ outer := fun eq => (eq ▸ exteriorP).elim
      (Nat.not_lt_of_ge (min_le_left ..)) (Nat.not_lt_of_ge (le_max_left ..))
    have innerNe : p ≠ inner := fun eq => (eq ▸ exteriorP).elim
      (Nat.not_lt_of_ge (min_le_right ..)) (Nat.not_lt_of_ge (le_max_right ..))
    have above := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 visible.1 through
    have span := Horizontal.gap_in_run_span_of_gaps order.gaps p
    exact visible.2.2.2 ⟨p, above, below p outerNe innerNe,
      span.1.trans through.1.le, through.2.le.trans span.2⟩

/-- The gap lies on the specified geometric side of the given abscissa. -/
def OnRaySide (x : WordPoint w → Nat) (line : Nat) (right : Bool) (p : Gap w) : Prop :=
  if right then line ≤ x (gapLeft w p) else x (gapRight w p) ≤ line

theorem OnRaySide.direction_at_port {j : Fin w.length} {p : Gap w} {right : Bool}
    (order : WordDrawingOrder x h)
    (side : OnRaySide x (x (markerPoint j)) right p) :
    (gapLeft w p = markerPoint j → right = true) ∧
    (gapRight w p = markerPoint j → right = false) := by
  have width := order.gaps p
  cases right <;> simp only [OnRaySide, Bool.false_eq_true, ↓reduceIte] at side
  · exact ⟨fun atL => False.elim (width.not_ge (atL ▸ side)), fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun atR => False.elim (width.not_ge (atR ▸ side))⟩

theorem OnRaySide.at_incident {j : Fin w.length} {p : Gap w} {line : Nat} {right : Bool}
    (order : WordDrawingOrder x h) (incident : GapIncident p j)
    (side : OnRaySide x line right p) :
    if right then line ≤ x (markerPoint j) else x (markerPoint j) ≤ line := by
  have width := order.gaps p
  have ends := marker_at_end_of_incident_gap (x := x) incident
  cases right <;> simp only [OnRaySide, Bool.false_eq_true, ↓reduceIte] at side ⊢ <;> omega

theorem OnRaySide.no_overlap {p q : Gap w} {line : Nat} {right : Bool}
    (hp : OnRaySide x line right p) (hq : OnRaySide x line (!right) q) : ¬ GapOverlap x p q := by
  cases right <;> simp only [OnRaySide, GapOverlap, Bool.false_eq_true, Bool.not_false,
    Bool.not_true, ↓reduceIte] at * <;> omega

private theorem sides_of_no_through {j : Fin w.length} {p : Gap w}
    (no : ¬ InGap x (markerPoint j) p) : ∃ right, OnRaySide x (x (markerPoint j)) right p := by
  by_cases left : x (gapRight w p) ≤ x (markerPoint j)
  · exact ⟨false, left⟩
  · exact ⟨true, Nat.le_of_not_gt (fun right => no ⟨right, Nat.lt_of_not_ge left⟩)⟩

theorem sides_at_exterior_ray {j : Fin w.length}
    (ray : (w.get j).switchWalls = true) :
    OnRaySide x (x (markerPoint j)) (!goingRight w j.val) j.castSucc ∧
      OnRaySide x (x (markerPoint j)) (goingRight w j.val) j.succ := by
  have same : goingRight w j.castSucc.val = goingRight w j.succ.val :=
    congrArg (fun r : RunIndex w => r.val % 2 == 0) (ray_same_run j ray)
  change goingRight w j.val = goingRight w (j.val + 1) at same
  cases go : goingRight w j.val <;>
    simp only [OnRaySide, gapLeft, gapRight, Fin.val_castSucc, Fin.val_succ, go, ← same,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨le_rfl, le_rfl⟩

/-- An interval stays on one side of a ray if its columns do not pass
through the ray and its internal junctions have different abscissas. -/
theorem onRaySide_iff_of_interval (order : WordDrawingOrder x h) {j : Fin w.length}
    {p q : Gap w} (le : p ≤ q) (right : Bool)
    (noThrough : ∀ a : Gap w, p ≤ a → a ≤ q → ¬ InGap x (markerPoint j) a)
    (distinct : ∀ k : Fin w.length, p ≤ k.castSucc → k.succ ≤ q →
      x (markerPoint k) ≠ x (markerPoint j)) :
    OnRaySide x (x (markerPoint j)) right p ↔ OnRaySide x (x (markerPoint j)) right q := by
  have neighbors {k : Fin w.length} (different : x (markerPoint k) ≠ x (markerPoint j))
      (left : ¬ InGap x (markerPoint j) k.castSucc) (after : ¬ InGap x (markerPoint j) k.succ) :
      OnRaySide x (x (markerPoint j)) right k.castSucc ↔
        OnRaySide x (x (markerPoint j)) right k.succ := by
    obtain ⟨a, ha⟩ := sides_of_no_through left
    obtain ⟨b, hb⟩ := sides_of_no_through after
    have decideSide {g : Gap w} (incident : GapIncident g k) {s : Bool}
        (hs : OnRaySide x (x (markerPoint j)) s g) : s = decide (x (markerPoint j) < x (markerPoint k)) := by
      have marker := hs.at_incident order incident
      cases s
      · exact (decide_eq_false (Nat.not_lt_of_ge marker)).symm
      · exact (decide_eq_true (lt_of_le_of_ne marker different.symm)).symm
    have same := (decideSide (Or.inl rfl) ha).trans (decideSide (Or.inr rfl) hb).symm
    subst b
    by_cases atRight : right = a
    · subst right
      exact iff_of_true ha hb
    · have other : right = !a := by cases right <;> cases a <;> simp_all
      subst right
      exact iff_of_false (fun bad => (ha.no_overlap bad) ⟨order.gaps _, order.gaps _⟩)
        (fun bad => (hb.no_overlap bad) ⟨order.gaps _, order.gaps _⟩)
  induction q using Fin.induction with
  | zero =>
    rw [le_antisymm le (Fin.zero_le _)]
  | succ k ih =>
    by_cases same : p = k.succ
    · rw [same]
    · have earlier : p ≤ k.castSucc := by
        have ne := Fin.val_injective.ne same
        change p.val ≤ k.val + 1 at le
        change p.val ≠ k.val + 1 at ne
        exact show p.val ≤ k.val by omega
      exact (ih earlier (fun a ap aq => noThrough a ap (aq.trans k.castSucc_le_succ))
        (fun l before after => distinct l before (after.trans k.castSucc_le_succ))).trans
        (neighbors (distinct k earlier le_rfl) (noThrough _ earlier k.castSucc_le_succ) (noThrough _ le le_rfl))

theorem marker_ne_of_turn_ray (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    {j k : Fin w.length} (turn : (w.get k).switchWalls = false) (ray : (w.get j).switchWalls = true) :
    x (markerPoint k) ≠ x (markerPoint j) := by
  have atStation : IsStation w (markerPoint k) := by
    have index : (markerPoint k).val - 1 = k.val := by simp [markerPoint]
    rw [IsStation, index, List.getElem?_eq_getElem k.isLt]
    change w[k.val].switchWalls = false at turn
    cases tag : w[k.val] <;> simp [tag, Junction.switchWalls] at turn ⊢
  exact fun eq => markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
    (stations atStation eq ▸ atStation)

/-- A turn interval stays on one side of a ray if none of its columns
passes through the ray. -/
theorem onRaySide_iff_of_turn_interval (order : WordDrawingOrder x h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    {j : Fin w.length} (ray : (w.get j).switchWalls = true)
    {p q : Gap w} (le : p ≤ q) (right : Bool)
    (noThrough : ∀ a : Gap w, p ≤ a → a ≤ q → ¬ InGap x (markerPoint j) a)
    (turns : ∀ k : Fin w.length, p ≤ k.castSucc → k.succ ≤ q →
      (w.get k).switchWalls = false) :
    OnRaySide x (x (markerPoint j)) right p ↔ OnRaySide x (x (markerPoint j)) right q :=
  onRaySide_iff_of_interval order le right noThrough
    (fun k lo hi => marker_ne_of_turn_ray (fun {_ _} => stations) (turns k lo hi) ray)

/-- Two rays at distinct abscissas separating the same turn interval
use opposite folded pages. -/
theorem opposite_pages_of_separating_ray_pair (order : WordDrawingOrder x h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    {j k : Fin w.length} (before : j < k)
    (rayJ : (w.get j).switchWalls = true) (rayK : (w.get k).switchWalls = true)
    (separate : x (markerPoint j) ≠ x (markerPoint k))
    (turns : ∀ l : Fin w.length, j < l → l < k → (w.get l).switchWalls = false)
    (noThrough : ∀ p : Gap w, j.succ ≤ p → p ≤ k.castSucc →
      ¬ InGap x (markerPoint j) p ∧ ¬ InGap x (markerPoint k) p) :
    j.val % 2 ≠ k.val % 2 := by
  have interval : j.succ ≤ k.castSucc := before
  have internal (l : Fin w.length) (lo : j.succ ≤ l.castSucc) (hi : l.succ ≤ k.castSucc) :
      (w.get l).switchWalls = false := turns l lo hi
  have left := (onRaySide_iff_of_turn_interval order (fun {_ _} => stations) rayJ interval
    (goingRight w j.val) (fun p lo hi => (noThrough p lo hi).1) internal).mp
      (sides_at_exterior_ray (x := x) rayJ).2
  have right := (onRaySide_iff_of_turn_interval order (fun {_ _} => stations) rayK interval
    (!goingRight w k.val) (fun p lo hi => (noThrough p lo hi).2) internal).mpr
      (sides_at_exterior_ray (x := x) rayK).1
  have leftEnd := left.at_incident order (show GapIncident k.castSucc k from Or.inl rfl)
  have rightEnd := right.at_incident order (show GapIncident j.succ j from Or.inr rfl)
  have directions : goingRight w j.val = goingRight w k.val := by
    cases dj : goingRight w j.val <;> cases dk : goingRight w k.val <;>
      simp only [dj, dk, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at leftEnd rightEnd ⊢ <;>
      omega
  have phase := phase_of_turn_interval interval internal
  have next : goingRight w j.succ.val = goingRight w j.val :=
    congrArg (fun r : RunIndex w => r.val % 2 == 0) (ray_same_run j rayJ).symm
  unfold rightEndParity at phase
  rw [next, directions] at phase
  cases go : goingRight w k.val <;> simp only [Fin.val_castSucc, Fin.val_succ,
    go, Bool.false_eq_true, ↓reduceIte] at phase <;> omega

end MapFolding.ComponentAssembly.TwoCeilingCut
