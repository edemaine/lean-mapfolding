import MapFolding.RootedInteriorCeilings

/-! A separating ray can join two turn orders without either block
having to rise to the ray or to a ceiling. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting DiagramSeparator StackAssembly TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- A ray in the lower ceiling's prefix separates the private exterior
gaps. The private gaps beyond the upper ceiling are on the near side. -/
def HasSeparatedTurnExteriorBeforeCeilings (x : WordPoint w → Nat) (g q : Gap w) : Prop :=
  q.val + 1 < g.val ∧ ∃ j : Fin w.length,
    j.val + 1 < q.val ∧ (w.get j).switchWalls = true ∧
    (∀ k : Fin w.length, (k.val < q.val ∨ g.val ≤ k.val) → k ≠ j →
      (w.get k).switchWalls = false) ∧
    (∀ p : Gap w, p ≤ j.castSucc → OnRaySide x (x (markerPoint j)) (!goingRight w j.val) p) ∧
    (∀ p : Gap w, (j.succ ≤ p ∧ p < q) ∨ g < p →
      OnRaySide x (x (markerPoint j)) (goingRight w j.val) p)

/-- For a single separating ray, the side of the first gap after the
upper ceiling determines the side of that entire exterior suffix. -/
theorem HasSeparatedTurnExteriorBeforeCeilings.of_separating_ray
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    (space : q.val + 1 < g.val) {j : Fin w.length} (before : j.val + 1 < q.val)
    (ray : (w.get j).switchWalls = true)
    (turns : ∀ k : Fin w.length, (k.val < q.val ∨ g.val ≤ k.val) → k ≠ j →
      (w.get k).switchWalls = false)
    (noThrough : ∀ p : Gap w, (p < q ∨ g < p) → ¬ InGap x (markerPoint j) p)
    (suffix : ∀ p : Gap w, p.val = g.val + 1 →
      OnRaySide x (x (markerPoint j)) (goingRight w j.val) p) :
    HasSeparatedTurnExteriorBeforeCeilings x g q := by
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  have sides := sides_at_exterior_ray (x := x) ray
  refine ⟨space, j, before, ray, turns, ?_, ?_⟩
  · intro p far
    apply (onRaySide_iff_of_turn_interval order (fun {_ _} => stations) ray far (!goingRight w j.val)
      (fun a _ hi => noThrough a (Or.inl (show a.val < q.val by
        have atA : a.val ≤ j.val := hi
        omega))) ?_).mpr sides.1
    intro k _ hi
    have early : k.val + 1 ≤ j.val := hi
    exact turns k (Or.inl (by omega)) (fun eq => by rw [eq] at early; omega)
  · intro p loc
    rcases loc with ⟨later, early⟩ | late
    · apply (onRaySide_iff_of_turn_interval order (fun {_ _} => stations) ray later (goingRight w j.val)
        (fun a _ hi => noThrough a (Or.inl (hi.trans_lt early))) ?_).mp sides.2
      intro k lo hi
      have low : j.val + 1 ≤ k.val := lo
      have high : k.val + 1 ≤ p.val := hi
      exact turns k (Or.inl (Nat.lt_of_succ_le (high.trans (le_of_lt early))))
        (fun eq => by rw [eq] at low; omega)
    · let first : Gap w := ⟨g.val + 1, Nat.lt_of_le_of_lt late p.isLt⟩
      have firstLe : first ≤ p := late
      apply (onRaySide_iff_of_turn_interval order (fun {_ _} => stations) ray firstLe (goingRight w j.val)
        (fun a lo _ => noThrough a (Or.inr (Nat.lt_of_succ_le lo))) ?_).mp (suffix first rfl)
      intro k lo _
      have later : g.val + 1 ≤ k.val := lo
      exact turns k (Or.inr (Nat.le_of_succ_le later)) (fun eq => by rw [eq] at later; omega)

/-- Sweep both sides of a separating ray and insert the far block at its
exposed port. Only the near block contains the two ceilings. -/
theorem enclosed_exterior_order_of_turn_partition {exterior : Finset (Gap w)}
    (split : ExteriorRayPartition (w := w) exterior q g)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (overlap : GapOverlap x q g) (apartPorts : ¬ (q.val + 1 = g.val ∨ g.val + 1 = q.val))
    (nearTurns : ∀ k, RetainedCut (insert g split.near) k → (w.get k).switchWalls = false)
    (farTurns : ∀ k, RetainedCut split.far k → (w.get k).switchWalls = false)
    {nearParity farParity : Nat}
    (nearPhase : ∀ p ∈ insert g split.near, rightEndParity w p = nearParity)
    (farPhase : ∀ p ∈ split.far, rightEndParity w p = farParity)
    {side : Bool}
    (nearSide : ∀ p ∈ split.near, p ≠ q → OnRaySide x (x (markerPoint split.ray)) side p)
    (farSide : ∀ p ∈ split.far, OnRaySide x (x (markerPoint split.ray)) (!side) p)
    (first : Bool) :
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p s, p ∈ exterior → s ∈ exterior → h (gapRun w p) < h (gapRun w s) →
        GapOverlap x p s → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord s)) ∧
      ∀ p ∈ exterior, p ≠ g → p ≠ q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q) := by
  let primary := insert g split.near
  let j := split.ray
  let leaves (k : Fin w.length) := k = j
  have isRay {k : Fin w.length} (leaving : leaves k) : (w.get k).switchWalls = true := by
    change k = j at leaving
    rw [leaving]
    exact split.rayKind
  have nearLeaves (k : Fin w.length) (leaving : leaves k) : ¬ RetainedCut primary k :=
    fun kept => Bool.false_ne_true ((nearTurns k kept).symm.trans (isRay leaving))
  have farLeaves (k : Fin w.length) (leaving : leaves k) : ¬ RetainedCut split.far k :=
    fun kept => Bool.false_ne_true ((farTurns k kept).symm.trans (isRay leaving))
  have noOuter (p : Gap w) (pm : p ∈ split.near ∪ split.far) : p ≠ g :=
    fun eq => split.outerAbsent (Eq.subst (motive := fun a => a ∈ split.near ∪ split.far) eq pm)
  have farNotNear : split.farPort ∉ primary := fun fm =>
    (Finset.mem_insert.mp fm).elim (noOuter _ (Finset.mem_union.mpr (Or.inr split.farMem)))
      (fun nm => Finset.disjoint_left.mp split.apart nm split.farMem)
  have nearNotFar : split.nearPort ∉ split.far := fun fm =>
    Finset.disjoint_left.mp split.apart split.nearMem fm
  have nearContact : GapIncident split.nearPort j :=
    split.ports.elim (fun ends => Or.inl ends.1.symm) (fun ends => Or.inr ends.2.symm)
  have farContact : GapIncident split.farPort j :=
    split.ports.elim (fun ends => Or.inr ends.2.symm) (fun ends => Or.inl ends.1.symm)
  have nearTurnSite {k : Fin w.length} (kept : RetainedCut primary k) :
      ∃ p ∈ split.near, p ≠ q ∧ GapIncident p k := by
    by_contra! missing
    have atPort {p : Gap w} (pm : p ∈ primary) (incident : GapIncident p k) : p = g ∨ p = q := by
      rcases Finset.mem_insert.mp pm with eq | near
      · exact Or.inl eq
      · exact Or.inr (by_contra fun ne => missing p near ne incident)
    have left := atPort kept.1 (Or.inl rfl)
    have right := atPort kept.2 (Or.inr rfl)
    rcases left with eq | eq <;> rcases right with next | next <;>
      have l := congrArg Fin.val eq <;> have r := congrArg Fin.val next <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at l r <;> omega
  have nearClear {k p l} (leaving : leaves k) (pm : p ∈ primary) (contact : GapIncident p k)
      (kept : RetainedCut primary l) (_ : k.val % 2 = l.val % 2) :
      (gapLeft w p = markerPoint k → x (markerPoint k) ≤ x (markerPoint l)) ∧
      (gapRight w p = markerPoint k → x (markerPoint l) ≤ x (markerPoint k)) := by
    change k = j at leaving
    subst k
    have atP : p = split.nearPort := by
      rcases split.ports with ⟨left, right⟩ | ⟨left, right⟩
      · exact contact.elim (fun eq => eq.trans left) (fun eq => (farNotNear ((eq.trans right) ▸ pm)).elim)
      · exact contact.elim (fun eq => (farNotNear ((eq.trans left) ▸ pm)).elim) (fun eq => eq.trans right)
    obtain ⟨s, sm, ne, atS⟩ := nearTurnSite kept
    rw [atP]
    exact clear_of_side order atS (nearSide _ split.nearMem split.portDifferent) (nearSide s sm ne)
  have farClear {k p l} (leaving : leaves k) (pm : p ∈ split.far) (contact : GapIncident p k)
      (kept : RetainedCut split.far l) (_ : k.val % 2 = l.val % 2) :
      (gapLeft w p = markerPoint k → x (markerPoint k) ≤ x (markerPoint l)) ∧
      (gapRight w p = markerPoint k → x (markerPoint l) ≤ x (markerPoint k)) := by
    change k = j at leaving
    subst k
    have atP : p = split.farPort := by
      rcases split.ports with ⟨left, right⟩ | ⟨left, right⟩
      · exact contact.elim (fun eq => (nearNotFar ((eq.trans left) ▸ pm)).elim) (fun eq => eq.trans right)
      · exact contact.elim (fun eq => eq.trans left) (fun eq => (nearNotFar ((eq.trans right) ▸ pm)).elim)
    rw [atP]
    exact clear_of_side order (show GapIncident l.castSucc l from Or.inl rfl)
      (farSide _ split.farMem) (farSide _ kept.1)
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  obtain ⟨baseForest, baseContains, belowInner, belowOuter⟩ :=
    exists_turn_forest_enclosing_two_ceilings (leaves := leaves) order injective checked
      nearTurns nearLeaves nearPhase low below overlap nearClear
  obtain ⟨farForest, farContains, _⟩ := exists_turn_forest_of_ports_clear_of_same_page_turns
    (leaves := leaves) order injective (fun {_ _} => stations) checked farTurns farLeaves farPhase
    none (fun no => nomatch no) farClear
  obtain ⟨base, baseNests, baseFree, baseInside⟩ :=
    baseContains.exists_wall_order_preserving_forest (first := first) nearTurns nearLeaves
  obtain ⟨far, farNests, farFree⟩ := farContains.exists_wall_order (first := first) farTurns farLeaves
  exact exists_enclosed_order_of_separated_ray_partition split low below base far baseNests farNests
    (fun p pm ne => baseInside (belowInner (Finset.mem_insert_of_mem pm)
      (noOuter p (Finset.mem_union.mpr (Or.inl pm))) ne (Finset.mem_insert_of_mem split.innerMem)))
    (fun p pm => baseInside (belowOuter (Finset.mem_insert_of_mem pm)
      (noOuter p (Finset.mem_union.mpr (Or.inl pm))) (Finset.mem_insert_self _ _)))
    (baseFree j rfl nearContact (Finset.mem_insert_of_mem split.nearMem))
    (farFree j rfl farContact split.farMem)
    (fun pm ne sm => (nearSide _ pm ne).no_overlap (farSide _ sm))

/-- A prefix ray separates two exterior pieces that the turn sweep joins. -/
theorem enclosed_exterior_order_of_separated_turn_prefix (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (parity : q.val % 2 ≠ g.val % 2)
    (shape : HasSeparatedTurnExteriorBeforeCeilings x g q) (first : Bool) :
    let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w q.val)
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p s, p ∈ exterior → s ∈ exterior → h (gapRun w p) < h (gapRun w s) →
        GapOverlap x p s → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord s)) ∧
      ∀ p ∈ exterior, p ≠ g → p ≠ q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q) := by
  obtain ⟨space, j, before, ray, turns, farSide, nearSide⟩ := shape
  let split := cut.prefixRayPartition order space j before ray
  let primary := insert g split.near
  have nearIndex (p : Gap w) : p ∈ split.near ↔ (j.val + 1 ≤ p.val ∧ p.val ≤ q.val) ∨ g.val < p.val := by
    simp only [split, prefixRayPartition, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have nearIndex' (p : Gap w) : p ∈ primary ↔ j.val < p.val ∧ (p.val ≤ q.val ∨ g.val ≤ p.val) := by
    change p ∈ insert g split.near ↔ _
    rw [Finset.mem_insert, nearIndex, ← Fin.val_inj]
    omega
  have farIndex (p : Gap w) : p ∈ split.far ↔ p.val ≤ j.val := Finset.mem_Iic
  have nearRetained {k : Fin w.length} (kept : RetainedCut primary k) :
      j.val < k.val ∧ (k.val < q.val ∨ g.val ≤ k.val) := by
    have left := (nearIndex' k.castSucc).mp kept.1
    have right := (nearIndex' k.succ).mp kept.2
    simp only [Fin.val_castSucc, Fin.val_succ] at left right
    omega
  have farRetained {k : Fin w.length} (kept : RetainedCut split.far k) : k.val < j.val :=
    (farIndex k.succ).mp kept.2
  have nearTurns (k : Fin w.length) (kept : RetainedCut primary k) : (w.get k).switchWalls = false :=
    turns k (nearRetained kept).2 (Fin.val_injective.ne_iff.mp (nearRetained kept).1.ne')
  have farTurns (k : Fin w.length) (kept : RetainedCut split.far k) : (w.get k).switchWalls = false :=
    turns k (Or.inl ((farRetained kept).trans (Nat.lt_of_succ_lt before)))
      (Fin.val_injective.ne_iff.mp (farRetained kept).ne)
  have same : rightEndParity w q = rightEndParity w g := by
    have opposite := cut.swap.opposite_directions order
    cases left : goingRight w q.val <;> cases right : goingRight w g.val <;>
      simp [rightEndParity, left, right] at opposite ⊢ <;> omega
  have nearPhase (p : Gap w) (pm : p ∈ primary) : rightEndParity w p = rightEndParity w q := by
    obtain ⟨after, left | right⟩ := (nearIndex' p).mp pm
    · exact phase_of_turn_interval left fun k lo hi => nearTurns k
        ⟨(nearIndex' _).mpr ⟨after.trans_le lo, Or.inl (k.castSucc_le_succ.trans hi)⟩,
          (nearIndex' _).mpr ⟨after.trans_le (lo.trans k.castSucc_le_succ), Or.inl hi⟩⟩
    · have gAfter : j.val < g.val := by omega
      exact (phase_of_turn_interval right fun k lo _ => nearTurns k
        ⟨(nearIndex' _).mpr ⟨gAfter.trans_le lo, Or.inr lo⟩,
          (nearIndex' _).mpr ⟨gAfter.trans_le (lo.trans k.castSucc_le_succ),
            Or.inr (lo.trans k.castSucc_le_succ)⟩⟩).symm.trans same.symm
  have farPhase (p : Gap w) (pm : p ∈ split.far) : rightEndParity w p = rightEndParity w j.castSucc :=
    phase_of_turn_interval ((farIndex p).mp pm) fun k _ hi =>
      farTurns k ⟨(farIndex _).mpr (k.castSucc_le_succ.trans hi), (farIndex _).mpr hi⟩
  exact enclosed_exterior_order_of_turn_partition split order injective checked low below
    cut.overlap.symm (by omega) nearTurns farTurns nearPhase farPhase
    (fun p pm ne => by
      have loc := (nearIndex p).mp pm
      have diff := Fin.val_injective.ne ne
      have privateP : (j.succ ≤ p ∧ p < q) ∨ g < p := by
        change (j.val + 1 ≤ p.val ∧ p.val < q.val) ∨ g.val < p.val
        omega
      exact nearSide p privateP)
    (fun p pm => farSide p ((farIndex p).mp pm)) first

theorem exists_layout_of_separated_turn_prefix_at_ceilings (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (exterior : ∃ (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1))
      (short : List Junction), HasExteriorWallOrder e x h g q short)
    (shape : HasSeparatedTurnExteriorBeforeCeilings x g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨e, short, fits⟩ := exterior
  have details := fits
  obtain ⟨_, _, _, _, _, _, _, parity, _⟩ := details
  have room : 2 ≤ q.val := by
    obtain ⟨_, j, before, _⟩ := shape
    omega
  apply cut.exists_layout_of_rising_cut_with_exterior_room order injective low below fits
    (Nat.lt_of_succ_lt shape.1) (Or.inl room) (first := first)
  intro heading
  unfold HasEnclosedExteriorWallOrder
  rw [← heading]
  exact cut.enclosed_exterior_order_of_separated_turn_prefix order injective checked low below parity.symm shape

end MapFolding.ComponentAssembly.TwoCeilingCut
