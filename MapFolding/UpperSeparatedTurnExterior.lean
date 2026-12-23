import MapFolding.SeparatedTurnExterior

/-! A separating ray beyond the upper ceiling of a rising cut. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting DiagramSeparator StackAssembly TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- A ray in the upper ceiling's suffix separates the private exterior
gaps on that suffix from the two ceilings and their other private gaps. -/
def HasSeparatedTurnExteriorAfterUpperCeiling (x : WordPoint w → Nat) (g q : Gap w) : Prop :=
  q.val + 1 < g.val ∧ ∃ j : Fin w.length,
    g.val < j.val ∧ (w.get j).switchWalls = true ∧
    (∀ k : Fin w.length, (k.val < q.val ∨ g.val ≤ k.val) → k ≠ j →
      (w.get k).switchWalls = false) ∧
    (∀ p : Gap w, j.succ ≤ p → OnRaySide x (x (markerPoint j)) (goingRight w j.val) p) ∧
    (∀ p : Gap w, (g < p ∧ p ≤ j.castSucc) ∨ p < q →
      OnRaySide x (x (markerPoint j)) (!goingRight w j.val) p)

private def suffixRayPartition (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h)
    (space : q.val + 1 < g.val) (j : Fin w.length) (after : g.val < j.val)
    (ray : (w.get j).switchWalls = true) :
    ExteriorRayPartition (w := w) (DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w q.val)) q g := by
  let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p)
    (cut := 2 * cut.left + 1) (!goingRight w q.val)
  let near := Finset.univ.filter fun p : Gap w => (g < p ∧ p ≤ j.castSucc) ∨ p ≤ q
  let far := Finset.Ici j.succ
  have outside (p : Gap w) : p ∈ exterior ↔ p.val ≤ q.val ∨ g.val ≤ p.val := by
    have other : (!goingRight w q.val) ≠ goingRight w q.val := by cases goingRight w q.val <;> decide
    change p ∈ DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.swap.left + 1) (!goingRight w q.val) ↔ _
    rw [DiagramCut.mem_pieceColumns, cut.swap.doubled_hasGap_iff order (Nat.lt_of_succ_lt space),
      ite_eq_right other]
  have nearIff (p : Gap w) : p ∈ near ↔ (g.val < p.val ∧ p.val ≤ j.val) ∨ p.val ≤ q.val := by
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have farIff (p : Gap w) : p ∈ far ↔ j.val + 1 ≤ p.val := Finset.mem_Ici
  have mainIff (p : Gap w) : p ∈ insert g near ↔
      p.val ≤ j.val ∧ (p.val ≤ q.val ∨ g.val ≤ p.val) := by
    rw [Finset.mem_insert, nearIff, ← Fin.val_inj]
    omega
  refine {
    near := near
    far := far
    ray := j
    nearPort := j.castSucc
    farPort := j.succ
    nearMem := (nearIff _).mpr (Or.inl ⟨after, le_rfl⟩)
    farMem := (farIff _).mpr le_rfl
    innerMem := (nearIff _).mpr (Or.inr le_rfl)
    portDifferent := fun eq => by
      have index := congrArg Fin.val eq
      simp only [Fin.val_castSucc] at index
      omega
    outerAbsent := ?_
    apart := ?_
    partition := ?_
    rayKind := ray
    ports := Or.inl ⟨rfl, rfl⟩
    classify := ?_
  }
  · intro mem
    rw [Finset.mem_union, nearIff, farIff] at mem
    omega
  · refine Finset.disjoint_left.mpr (fun p np fp => ?_)
    have n := (nearIff p).mp np
    have f := (farIff p).mp fp
    omega
  · ext p
    rw [Finset.mem_union, mainIff, farIff, outside]
    omega
  · intro k kept
    rcases eq_or_ne k j with rfl | different
    · exact Or.inl rfl
    have left := (outside k.castSucc).mp kept.1
    have right := (outside k.succ).mp kept.2
    have ne : k.val ≠ j.val := Fin.val_injective.ne different
    rcases lt_or_gt_of_ne ne with earlier | later
    · exact Or.inr (Or.inl ⟨(mainIff _).mpr ⟨earlier.le, left⟩,
        (mainIff _).mpr ⟨earlier, right⟩⟩)
    · exact Or.inr (Or.inr ⟨(farIff _).mpr later, (farIff _).mpr (Nat.le_trans later (Nat.le_succ _))⟩)

theorem enclosed_exterior_order_of_separated_turn_suffix (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (parity : q.val % 2 ≠ g.val % 2)
    (shape : HasSeparatedTurnExteriorAfterUpperCeiling x g q) (first : Bool) :
    let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w q.val)
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p s, p ∈ exterior → s ∈ exterior → h (gapRun w p) < h (gapRun w s) →
        GapOverlap x p s → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord s)) ∧
      ∀ p ∈ exterior, p ≠ g → p ≠ q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q) := by
  obtain ⟨space, j, after, ray, turns, farSide, nearSide⟩ := shape
  let split := cut.suffixRayPartition order space j after ray
  let primary := insert g split.near
  have nearIndex (p : Gap w) : p ∈ split.near ↔ (g.val < p.val ∧ p.val ≤ j.val) ∨ p.val ≤ q.val := by
    simp only [split, suffixRayPartition, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have nearIndex' (p : Gap w) : p ∈ primary ↔ p.val ≤ j.val ∧ (p.val ≤ q.val ∨ g.val ≤ p.val) := by
    change p ∈ insert g split.near ↔ _
    rw [Finset.mem_insert, nearIndex, ← Fin.val_inj]
    omega
  have farIndex (p : Gap w) : p ∈ split.far ↔ j.val + 1 ≤ p.val := Finset.mem_Ici
  have nearTurns (k : Fin w.length) (kept : RetainedCut primary k) : (w.get k).switchWalls = false := by
    have left := (nearIndex' k.castSucc).mp kept.1
    have right := (nearIndex' k.succ).mp kept.2
    simp only [Fin.val_castSucc, Fin.val_succ] at left right
    exact turns k (by omega) (fun eq => by rw [eq] at right; omega)
  have farTurns (k : Fin w.length) (kept : RetainedCut split.far k) : (w.get k).switchWalls = false := by
    have left : j.val + 1 ≤ k.val := (farIndex k.castSucc).mp kept.1
    exact turns k (Or.inr (by omega)) (fun eq => by rw [eq] at left; omega)
  have same : rightEndParity w q = rightEndParity w g := by
    have opposite := cut.swap.opposite_directions order
    cases left : goingRight w q.val <;> cases right : goingRight w g.val <;>
      simp [rightEndParity, left, right] at opposite ⊢ <;> omega
  have nearPhase (p : Gap w) (pm : p ∈ primary) : rightEndParity w p = rightEndParity w q := by
    obtain ⟨before, left | right⟩ := (nearIndex' p).mp pm
    · have qBefore : q.val ≤ j.val := by omega
      exact phase_of_turn_interval left fun k _ hi => nearTurns k
        ⟨(nearIndex' _).mpr ⟨(Fin.le_def.mp (k.castSucc_le_succ.trans hi)).trans qBefore,
            Or.inl (k.castSucc_le_succ.trans hi)⟩,
          (nearIndex' _).mpr ⟨(Fin.le_def.mp hi).trans qBefore, Or.inl hi⟩⟩
    · exact (phase_of_turn_interval right fun k lo hi => nearTurns k
        ⟨(nearIndex' _).mpr ⟨(Fin.le_def.mp (k.castSucc_le_succ.trans hi)).trans before, Or.inr lo⟩,
          (nearIndex' _).mpr ⟨(Fin.le_def.mp hi).trans before, Or.inr (lo.trans k.castSucc_le_succ)⟩⟩).symm.trans same.symm
  have farPhase (p : Gap w) (pm : p ∈ split.far) : rightEndParity w p = rightEndParity w j.succ :=
    (phase_of_turn_interval ((farIndex p).mp pm) fun k lo _ =>
      farTurns k ⟨(farIndex _).mpr lo, (farIndex _).mpr (lo.trans k.castSucc_le_succ)⟩).symm
  exact enclosed_exterior_order_of_turn_partition split order injective checked low below
    cut.overlap.symm (by omega) nearTurns farTurns nearPhase farPhase
    (fun p pm ne => by
      have loc := (nearIndex p).mp pm
      have diff := Fin.val_injective.ne ne
      exact nearSide p (show (g.val < p.val ∧ p.val ≤ j.val) ∨ p.val < q.val by omega))
    (fun p pm => by
      change OnRaySide x (x (markerPoint j)) (!(!goingRight w j.val)) p
      rw [Bool.not_not]
      exact farSide p ((farIndex p).mp pm)) first

theorem exists_layout_of_separated_turn_suffix_after_upper_ceiling (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (exterior : ∃ (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1))
      (short : List Junction), HasExteriorWallOrder e x h g q short)
    (room : 0 < q.val) (shape : HasSeparatedTurnExteriorAfterUpperCeiling x g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨e, short, fits⟩ := exterior
  have details := fits
  obtain ⟨_, _, _, _, _, _, _, parity, _⟩ := details
  have suffix : g.val + 2 ≤ w.length := by
    obtain ⟨_, j, after, _⟩ := shape
    have := j.isLt
    omega
  apply cut.exists_layout_of_rising_cut_with_exterior_room order injective low below fits
    (Nat.lt_of_succ_lt shape.1) (Or.inr ⟨room, suffix⟩) (first := first)
  intro heading
  unfold HasEnclosedExteriorWallOrder
  rw [← heading]
  exact cut.enclosed_exterior_order_of_separated_turn_suffix order injective checked low below parity.symm shape

end MapFolding.ComponentAssembly.TwoCeilingCut
