import MapFolding.TwoCeilingRisingAssembly

/-! Assemble an enclosed exterior against a double capped interior. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram DiagramSeparator StackAssembly TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

private theorem cast_coord {first : Bool} {a b : Finset (Gap w)}
    (eq : a = b) (order : PartialWallOrder first w.get a) :
    (eq ▸ order : PartialWallOrder first w.get b).coord = order.coord := by
  cases eq
  rfl

private theorem cast_exposed {first : Bool} {a b : Finset (Gap w)}
    (eq : a = b) (order : PartialWallOrder first w.get a) {page : Nat} {p : Wall w.length}
    (exposure : order.Exposed page p) : (eq ▸ order : PartialWallOrder first w.get b).Exposed page p := by
  cases eq
  exact exposure

/-- Two interior caps expose both ports. The exterior can lie under
the lower ceiling even when the upper ceiling is an interior gap. -/
theorem exists_layout_of_double_capped_interior_and_enclosed_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    {e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)} {short : List Junction}
    (fits : HasExteriorWallOrder e x h g q short) (rise : e.entering.height < e.leaving.height)
    (budget : InteriorCapsFit e .both) (cover : cut.HasEnclosedExteriorWallOrder h e) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨words, _, _, _, long, _, ports, parity, heightL, heightR, heading, _, insideCols, _, _, insideOrders⟩ := fits
  have atPorts : words.leftPort = q ∧ words.rightPort = g := by
    rcases ports with ⟨left, right⟩ | ports
    · rw [left] at heightL
      rw [right] at heightR
      exact ((heightL.trans_lt (rise.trans_eq heightR.symm)).trans low).false.elim
    · exact ports
  have before : q < g := by
    rw [← atPorts.1, ← atPorts.2]
    change words.before.length < words.before.length + words.excursion.length
    omega
  have direction : goingRight w q.val = e.entering.forward := by rwa [atPorts.1] at heading
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  let inward := e.entering.forward
  let piece (side : Bool) := DiagramCut.pieceColumns (x := y) (cut := line) side
  have inEq : words.interiorInterval.columns = piece inward := insideCols
  obtain ⟨inside, inBound, inNested, inExposed⟩ := insideOrders rise .both budget first
  obtain ⟨outside, outBound, outNested, outEnclosed⟩ := cover first
  let wall (side : Bool) : PartialWallOrder first w.get (piece side) :=
    if eq : side = inward then
      (inEq.trans (congrArg piece eq.symm)) ▸ inside
    else
      (congrArg piece (Bool.eq_not_iff.mpr eq).symm) ▸ outside
  have insideWall : wall inward = (inEq ▸ inside : PartialWallOrder first w.get (piece inward)) := by
    simp [wall]
  have outsideWall : wall (!inward) = outside := by
    have different : (!inward) ≠ inward := by cases inward <;> decide
    simp [wall, different]
  have insideRead : (wall inward).coord = inside.coord := by
    rw [insideWall]
    exact cast_coord inEq inside
  have outsideRead : (wall (!inward)).coord = outside.coord := congrArg PartialWallOrder.coord outsideWall
  have inPiece {p : Gap w} (pm : DiagramCut.HasGap y line inward p) :
      p ∈ words.interiorInterval.columns := inEq.symm ▸ DiagramCut.mem_pieceColumns.mpr pm
  have outPiece {p : Gap w} (pm : DiagramCut.HasGap y line (!inward) p) : p ∈ piece (!inward) :=
    DiagramCut.mem_pieceColumns.mpr pm
  apply cut.swap.exists_layout_of_exposed_cut_orders order injective before parity.symm
    (Or.inl ⟨rfl, rfl⟩) low wall
  · intro side p pm
    by_cases eq : side = inward
    · subst side
      rw [insideRead]
      exact inBound p (inPiece pm)
    · rw [Bool.eq_not_iff.mpr eq, outsideRead]
      exact outBound p
  · intro side p r pm rm lt ov
    by_cases eq : side = inward
    · subst side
      rw [insideRead]
      exact inNested p r (inPiece pm) (inPiece rm) lt ov
    · rw [Bool.eq_not_iff.mpr eq] at pm rm ⊢
      rw [outsideRead]
      exact outNested p r (outPiece pm) (outPiece rm) lt ov
  · left
    rw [direction]
    intro p pm pq pg
    rw [outsideRead]
    exact outEnclosed p (outPiece pm) pg pq
  · rw [direction, insideWall]
    have index : q.val = words.before.length := (congrArg Fin.val atPorts.1).symm
    rw [show (q.val + 1) % 2 = (words.before.length + 1) % 2 from congrArg (fun n : Nat => (n + 1) % 2) index]
    rintro ⟨tag, p⟩ which
    apply cast_exposed inEq inside
    change p = q ∨ p = g at which
    rcases which with left | right
    · rw [left, ← atPorts.1]
      exact (inExposed tag).1 (by decide)
    · rw [right, ← atPorts.2]
      exact (inExposed tag).2 rfl

/-- When both exterior pieces consist of turns, their joint sweep
supplies the enclosed order for a double capped interior. -/
theorem exists_layout_of_double_capped_interior_and_exterior_turns (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)} {short : List Junction}
    (fits : HasExteriorWallOrder e x h g q short) (rise : e.entering.height < e.leaving.height)
    (budget : InteriorCapsFit e .both) (turns : ExteriorTurnsOnly g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  apply cut.exists_layout_of_double_capped_interior_and_enclosed_exterior order injective low fits rise budget
    (first := first)
  obtain ⟨words, _, _, _, long, _, ports, parity, heightL, heightR, heading, _⟩ := fits
  have atPorts : words.leftPort = q ∧ words.rightPort = g := by
    rcases ports with ⟨left, right⟩ | ports
    · rw [left] at heightL
      rw [right] at heightR
      exact ((heightL.trans_lt (rise.trans_eq heightR.symm)).trans low).false.elim
    · exact ports
  have gap : q.val + 1 < g.val := by
    rw [← atPorts.1, ← atPorts.2]
    change words.before.length + 1 < words.before.length + words.excursion.length
    omega
  have before : q < g := Nat.lt_of_succ_lt gap
  have direction : goingRight w q.val = e.entering.forward := by rwa [atPorts.1] at heading
  unfold HasEnclosedExteriorWallOrder
  rw [← direction]
  dsimp only
  intro start
  have retained (j : Fin w.length) (keep : RetainedCut (DiagramCut.pieceColumns
      (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) (!goingRight w q.val)) j) :
      (w.get j).switchWalls = false := by
    have outside (p : Gap w) (pm : p ∈ DiagramCut.pieceColumns (x := fun p => 2 * x p)
        (cut := 2 * cut.left + 1) (!goingRight w q.val)) : p.val ≤ q.val ∨ g.val ≤ p.val := by
      have other : (!goingRight w q.val) ≠ goingRight w q.val := by cases goingRight w q.val <;> decide
      have mem := DiagramCut.mem_pieceColumns.mp pm
      change DiagramCut.HasGap (fun p => 2 * x p) (2 * cut.swap.left + 1) (!goingRight w q.val) p at mem
      rwa [cut.swap.doubled_hasGap_iff order before, ite_eq_right other] at mem
    have left := outside j.castSucc keep.1
    have right := outside j.succ keep.2
    simp only [Fin.val_castSucc, Fin.val_succ] at left right
    apply turns j
    have le : q.val ≤ g.val := Nat.le_of_lt before
    rw [min_eq_right le, max_eq_left le]
    omega
  exact cut.swap.enclosed_exterior_order_of_two_turn_chains order injective checked before parity.symm
    (Or.inl ⟨rfl, rfl⟩) low below retained start

end MapFolding.ComponentAssembly.TwoCeilingCut
