import MapFolding.TwoCeilingCuts
import MapFolding.CeilingCutRestriction

/-! Conditions under which the two pieces of a cut through two ceilings
can be assembled. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram StackAssembly

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {a b : Gap w}

/-- At the fresh coordinate of the doubled cut, the two ceilings are
the only common columns. -/
theorem doubled_straddles_iff (cut : TwoCeilingCut x a b) (p : Gap w) :
    DiagramCut.Straddles (fun s => 2 * x s) (2 * cut.left + 1) p ↔ p = a ∨ p = b := by
  constructor
  · intro common
    by_contra misses
    have outside := cut.excludes p (fun eq => misses (Or.inl eq)) (fun eq => misses (Or.inr eq))
    simp only [DiagramCut.Straddles] at common
    omega
  · rintro (rfl | rfl)
    · have atCut := cut.insideFirst
      simp only [DiagramCut.Straddles]
      omega
    · have atCut := cut.insideSecond
      simp only [DiagramCut.Straddles]
      omega

/-- Junctions between the two cut gaps are on the interior side,
with the others on the exterior side. -/
theorem doubled_junction_side (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h)
    (before : a < b) (j : Fin w.length) :
    DiagramCut.junctionSide (fun s => 2 * x s) (2 * cut.left + 1) j =
      if a.val ≤ j.val ∧ j.val < b.val then goingRight w a.val else !goingRight w a.val := by
  have side := cut.word_point_le_iff order before (markerPoint j)
  change x (markerPoint j) ≤ cut.left ↔ _ at side
  have index : (markerPoint j).val = j.val + 1 := rfl
  unfold DiagramCut.junctionSide
  cases dir : goingRight w a.val <;> by_cases inside : a.val ≤ j.val ∧ j.val < b.val <;>
    simp only [dir, inside, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at side ⊢
  · exact decide_eq_false (by omega)
  · exact decide_eq_true (by omega)
  · exact decide_eq_true (by omega)
  · exact decide_eq_false (by omega)

/-- After doubling, the interior piece retains exactly the interval
of gaps from the entering ceiling through the leaving ceiling. The
exterior retains its prefix and suffix, including both ceiling gaps. -/
theorem doubled_hasGap_iff (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h)
    (before : a < b) (side : Bool) (p : Gap w) :
    DiagramCut.HasGap (fun s => 2 * x s) (2 * cut.left + 1) side p ↔
      if side = goingRight w a.val then a.val ≤ p.val ∧ p.val ≤ b.val
      else p.val ≤ a.val ∨ b.val ≤ p.val := by
  have earlier := cut.word_point_le_iff order before p.castSucc
  have later := cut.word_point_le_iff order before p.succ
  change x p.castSucc ≤ cut.left ↔ _ at earlier
  change x p.succ ≤ cut.left ↔ _ at later
  have ordered := order.gaps p
  have ab : a.val < b.val := before
  cases side <;> cases entry : goingRight w a.val <;> cases point : goingRight w p.val <;>
    simp only [DiagramCut.HasGap, gapLeft, gapRight, entry, point, Bool.false_eq_true,
      Bool.true_eq_false, ite_false, ite_true, Fin.val_castSucc, Fin.val_succ] at earlier later ordered ⊢ <;>
    omega

/-- The two pieces fit together if both expose the common walls on
the complementary pages. Exterior enclosure by the lower common
tunnel also gives the required exterior exposure. -/
theorem exists_layout_of_common_wall_exposure (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h)
    (inj : Function.Injective h) (before : a < b) (opposite : a.val % 2 ≠ b.val % 2)
    {inner outer : Gap w} (pair : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (low : h (gapRun w inner) < h (gapRun w outer)) {first : Bool}
    (orders : DiagramCut.Orders first (fun s => 2 * x s) h (2 * cut.left + 1))
    (outside : (∀ p, DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!goingRight w a.val) p →
      p ≠ a → p ≠ b → InsideTunnel
        (wallInterval (orders.rank (!goingRight w a.val)) p)
        (wallInterval (orders.rank (!goingRight w a.val)) inner)) ∨
      ∀ p : Wall w.length, DiagramCut.Straddles (fun t => 2 * x t) (2 * cut.left + 1) p.2 →
        orders.PageExposedInPiece (!goingRight w a.val) (a.val % 2) p)
    (insideExposed : ∀ p : Wall w.length, DiagramCut.Straddles (fun t => 2 * x t) (2 * cut.left + 1) p.2 →
      orders.PageExposedInPiece (goingRight w a.val) ((a.val + 1) % 2) p) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  let inward := goingRight w a.val
  let protect (page : Nat) := if page = a.val % 2 then !inward else inward
  have doubled : WordDrawingOrder y h := doubled_drawing_order order
  have commonI : DiagramCut.Straddles y line inner :=
    (cut.doubled_straddles_iff inner).mpr (pair.elim (fun eq => Or.inl eq.1) (fun eq => Or.inr eq.1))
  have commonO : DiagramCut.Straddles y line outer :=
    (cut.doubled_straddles_iff outer).mpr (pair.elim (fun eq => Or.inr eq.2) (fun eq => Or.inl eq.2))
  have innerMember (s : Bool) : DiagramCut.HasGap y line s inner := by
    cases s
    · exact commonI.1
    · exact commonI.2
  have outerMember (s : Bool) : DiagramCut.HasGap y line s outer := by
    cases s
    · exact commonO.1
    · exact commonO.2
  have innermost {p : Gap w} (common : DiagramCut.Straddles y line p) (different : inner ≠ p) :
      h (gapRun w inner) < h (gapRun w p) := by
    rcases pair with ⟨ia, ob⟩ | ⟨ib, oa⟩
    · rcases (cut.doubled_straddles_iff p).mp common with rfl | rfl
      · exact (different ia).elim
      · exact ob ▸ low
    · rcases (cut.doubled_straddles_iff p).mp common with rfl | rfl
      · exact oa ▸ low
      · exact (different ib).elim
  have away (j : Fin w.length) : y (markerPoint j) ≠ line := by unfold y line; omega
  have orderedPorts : a.val < b.val := before
  have clear : orders.LinksClearCommonWalls protect := by
    intro j protects tag
    let side := DiagramCut.junctionSide y line j
    have cutSide : side = if a.val ≤ j.val ∧ j.val < b.val then inward else !inward :=
      cut.doubled_junction_side order before j
    have difference : inward ≠ !inward := by cases inward <;> decide
    have pageCase : (a.val ≤ j.val ∧ j.val < b.val ∧ j.val % 2 ≠ a.val % 2) ∨
        (¬ (a.val ≤ j.val ∧ j.val < b.val) ∧ j.val % 2 = a.val % 2) := by
      change side = protect (j.val % 2) at protects
      rw [cutSide] at protects
      by_cases interior : a.val ≤ j.val ∧ j.val < b.val <;>
        by_cases page : j.val % 2 = a.val % 2 <;>
        simp [protect, interior, page, difference, difference.symm] at protects ⊢
    have leftA : j.castSucc ≠ a := by
      intro eq
      have value : j.val = a.val := congrArg Fin.val eq
      omega
    have leftB : j.castSucc ≠ b := by
      intro eq
      have value : j.val = b.val := congrArg Fin.val eq
      omega
    have rightA : j.succ ≠ a := by
      intro eq
      have value : j.val + 1 = a.val := congrArg Fin.val eq
      omega
    have rightB : j.succ ≠ b := by
      intro eq
      have value : j.val + 1 = b.val := congrArg Fin.val eq
      omega
    refine ⟨fun has => ((cut.doubled_straddles_iff _).mp has).elim leftA leftB,
      fun has => ((cut.doubled_straddles_iff _).mp has).elim rightA rightB, ?_⟩
    rintro ⟨upper, p⟩ shared
    by_cases page : j.val % 2 = a.val % 2
    · have outsideSide : side = !inward := by simpa [protect, page] using protects
      rcases outside with outsideInside | outsideExposed
      · obtain ⟨keepL, keepR⟩ := DiagramCut.junction_gaps (away j) doubled.gaps
        change DiagramCut.HasGap y line side j.castSucc at keepL
        change DiagramCut.HasGap y line side j.succ at keepR
        have nestedL := outsideInside j.castSucc (outsideSide ▸ keepL) leftA leftB
        have nestedR := outsideInside j.succ (outsideSide ▸ keepR) rightA rightB
        change InsideTunnel (wallInterval (orders.rank (!inward)) j.castSucc)
          (wallInterval (orders.rank (!inward)) inner) at nestedL
        change InsideTunnel (wallInterval (orders.rank (!inward)) j.succ)
          (wallInterval (orders.rank (!inward)) inner) at nestedR
        have nestedOuter := orders.contains (!inward) (innerMember _) (outerMember _) low
          (DiagramCut.straddling_overlap commonI commonO)
        have atPort : p = inner ∨ p = outer := by
          have eq := (cut.doubled_straddles_iff p).mp shared
          rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact eq
          · exact eq.symm
        have iOrder := orders.ordered (!inward) inner (innerMember (!inward))
        have lOrder := orders.ordered (!inward) j.castSucc (outsideSide ▸ keepL)
        have rOrder := orders.ordered (!inward) j.succ (outsideSide ▸ keepR)
        simp only [InsideTunnel, wallInterval, Fin.lt_def] at nestedL nestedR nestedOuter iOrder lOrder rOrder
        change ¬ TunnelWallOrder.BetweenWalls ((orders.rank side (tag, j.castSucc)).val)
          ((orders.rank side (tag ^^ (w.get j).switchWalls, j.succ)).val)
          ((orders.rank side (upper, p)).val)
        rw [outsideSide]
        rcases atPort with rfl | rfl <;> cases tag <;> cases upper <;> cases read : (w.get j).switchWalls <;>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, TunnelWallOrder.BetweenWalls] <;>
          omega
      · change ¬ TunnelWallOrder.BetweenWalls (orders.rank side (link w.get j tag).1).val
          (orders.rank side (link w.get j tag).2).val (orders.rank side (upper, p)).val
        rw [outsideSide]
        exact outsideExposed (upper, p) shared j outsideSide page tag
    · have insideSide : side = inward := by simpa [protect, page] using protects
      have otherPage : j.val % 2 = (a.val + 1) % 2 := by omega
      change ¬ TunnelWallOrder.BetweenWalls
        (orders.rank side (link w.get j tag).1).val (orders.rank side (link w.get j tag).2).val
        (orders.rank side (upper, p)).val
      rw [insideSide]
      exact insideExposed (upper, p) shared j insideSide otherPage tag
  obtain ⟨layout, nested, _, _⟩ := orders.exists_layout_of_links_clear_common_walls
    doubled.gaps inj away clear commonI innermost
  refine ⟨layout, fun p q lt overlap => nested p q lt ?_⟩
  exact ⟨Nat.mul_lt_mul_of_pos_left overlap.1 (by decide),
    Nat.mul_lt_mul_of_pos_left overlap.2 (by decide)⟩

theorem exists_layout_of_exposed_inner_piece (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h)
    (inj : Function.Injective h) (before : a < b) (opposite : a.val % 2 ≠ b.val % 2)
    {inner outer : Gap w} (pair : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (low : h (gapRun w inner) < h (gapRun w outer)) {first : Bool}
    (orders : DiagramCut.Orders first (fun s => 2 * x s) h (2 * cut.left + 1))
    (outsideInside : ∀ p, DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!goingRight w a.val) p →
      p ≠ a → p ≠ b → InsideTunnel
        (wallInterval (orders.rank (!goingRight w a.val)) p)
        (wallInterval (orders.rank (!goingRight w a.val)) inner))
    (insideExposed : ∀ p : Wall w.length, DiagramCut.Straddles (fun t => 2 * x t) (2 * cut.left + 1) p.2 →
      orders.PageExposedInPiece (goingRight w a.val) ((a.val + 1) % 2) p) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  exact cut.exists_layout_of_common_wall_exposure order inj before opposite pair low orders
    (Or.inl outsideInside) insideExposed

set_option maxHeartbeats 450000 in
/-- Join the partial wall orders when their links expose the common
walls on the required pages. -/
theorem exists_layout_of_exposed_cut_orders (cut : TwoCeilingCut x a b)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (before : a < b)
    (opposite : a.val % 2 ≠ b.val % 2) {inner outer : Gap w}
    (pair : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (low : h (gapRun w inner) < h (gapRun w outer)) {first : Bool}
    (wall : ∀ s, TunnelInsertion.PartialWallOrder first w.get
      (DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) s))
    (bounded : ∀ s (p : Wall w.length), DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s p.2 →
      (wall s).coord p < 2 * (w.length + 1))
    (nested : ∀ s {p q : Gap w},
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s p →
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s q →
      h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval (wall s).coord p) (coordinateInterval (wall s).coord q))
    (outside : (∀ p,
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!goingRight w a.val) p →
      p ≠ a → p ≠ b → InsideTunnel
        (coordinateInterval (wall (!goingRight w a.val)).coord p)
        (coordinateInterval (wall (!goingRight w a.val)).coord inner)) ∨
      ∀ p : Wall w.length, p.2 = a ∨ p.2 = b →
        (wall (!goingRight w a.val)).Exposed (a.val % 2) p)
    (insideExposed : ∀ p : Wall w.length, p.2 = a ∨ p.2 = b →
      (wall (goingRight w a.val)).Exposed ((a.val + 1) % 2) p) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  let inward := goingRight w a.val
  have doubled : WordDrawingOrder y h := doubled_drawing_order order
  have away (j : Fin w.length) : y (markerPoint j) ≠ line := by unfold y line; omega
  obtain ⟨orders, reads⟩ := DiagramCut.Orders.of_partial_wall_orders doubled.gaps away wall bounded
    (height := h) (by
      intro s p q pm qm lt overlap
      apply nested s pm qm lt
      unfold GapOverlap y at overlap
      unfold GapOverlap
      omega)
  have innerCommon : DiagramCut.Straddles y line inner := (cut.doubled_straddles_iff inner).mpr
    (pair.elim (fun eq => Or.inl eq.1) (fun eq => Or.inr eq.1))
  have transfer (s : Bool) (parity : Nat)
      (exposed : ∀ p : Wall w.length, p.2 = a ∨ p.2 = b → (wall s).Exposed parity p) :
      ∀ p : Wall w.length, DiagramCut.Straddles y line p.2 → orders.PageExposedInPiece s parity p := by
    intro p common j side page tag
    have piece := DiagramCut.junction_gaps (away j) doubled.gaps
    change DiagramCut.junctionSide y line j = s at side
    rw [side] at piece
    have keep : TunnelInsertion.RetainedCut (DiagramCut.pieceColumns (x := y) (cut := line) s) j :=
      ⟨DiagramCut.mem_pieceColumns.mpr piece.1, DiagramCut.mem_pieceColumns.mpr piece.2⟩
    change ¬ TunnelWallOrder.BetweenWalls
      (orders.rank s (link w.get j tag).1).val
      (orders.rank s (link w.get j tag).2).val (orders.rank s p).val
    have port : DiagramCut.HasGap y line s p.2 := by
      cases s
      · exact common.1
      · exact common.2
    rw [reads s (link w.get j tag).1 piece.1,
      reads s (link w.get j tag).2 piece.2, reads s p port]
    exact exposed p ((cut.doubled_straddles_iff _).mp common) j keep page tag
  apply cut.exists_layout_of_common_wall_exposure order inj before opposite pair low orders
  · rcases outside with outsideInside | outsideExposed
    · apply Or.inl
      intro p member pa pb
      have innerOutside : DiagramCut.HasGap y line (!inward) inner := by
        cases dir : inward
        · exact innerCommon.2
        · exact innerCommon.1
      rw [wallInterval, wallInterval, reads (!inward) (false, p) member, reads (!inward) (true, p) member,
        reads (!inward) (false, inner) innerOutside, reads (!inward) (true, inner) innerOutside]
      exact outsideInside p member pa pb
    · exact Or.inr (transfer (!inward) (a.val % 2) outsideExposed)
  · exact transfer inward ((a.val + 1) % 2) insideExposed

theorem exists_layout_of_exposed_partial_orders (cut : TwoCeilingCut x a b)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (before : a < b)
    (opposite : a.val % 2 ≠ b.val % 2) {inner outer : Gap w}
    (pair : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (low : h (gapRun w inner) < h (gapRun w outer)) {first : Bool}
    (wall : ∀ s, TunnelInsertion.PartialWallOrder first w.get
      (DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) s))
    (bounded : ∀ s (p : Wall w.length), DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s p.2 →
      (wall s).coord p < 2 * (w.length + 1))
    (nested : ∀ s {p q : Gap w},
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s p →
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s q →
      h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval (wall s).coord p) (coordinateInterval (wall s).coord q))
    (outsideInside : ∀ p,
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!goingRight w a.val) p →
      p ≠ a → p ≠ b → InsideTunnel
        (coordinateInterval (wall (!goingRight w a.val)).coord p)
        (coordinateInterval (wall (!goingRight w a.val)).coord inner))
    (insideExposed : ∀ p : Wall w.length, p.2 = a ∨ p.2 = b →
      (wall (goingRight w a.val)).Exposed ((a.val + 1) % 2) p) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  exact cut.exists_layout_of_exposed_cut_orders order inj before opposite pair low wall bounded nested
    (Or.inl outsideInside) insideExposed

set_option maxHeartbeats 450000 in
/-- If the outer common tunnel is terminal and all exterior private
tunnels nest inside the inner common tunnel, only the inner walls
need to be exposed by the interior order. -/
theorem exists_layout_of_enclosed_exterior (cut : TwoCeilingCut x a b)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (before : a < b)
    (opposite : a.val % 2 ≠ b.val % 2) {inner outer : Gap w}
    (pair : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (terminal : outer.val = 0 ∨ outer.val = w.length)
    (low : h (gapRun w inner) < h (gapRun w outer)) {first : Bool}
    (wall : ∀ s, TunnelInsertion.PartialWallOrder first w.get
      (DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) s))
    (bounded : ∀ s (p : Wall w.length), DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s p.2 →
      (wall s).coord p < 2 * (w.length + 1))
    (nested : ∀ s {p q : Gap w},
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s p →
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) s q →
      h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval (wall s).coord p) (coordinateInterval (wall s).coord q))
    (outsideInside : ∀ p,
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!goingRight w a.val) p →
      p ≠ a → p ≠ b → InsideTunnel
        (coordinateInterval (wall (!goingRight w a.val)).coord p)
        (coordinateInterval (wall (!goingRight w a.val)).coord inner))
    (insideExposed : ∀ tag : Bool,
      (wall (goingRight w a.val)).Exposed ((a.val + 1) % 2) (tag, inner)) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  let inward := goingRight w a.val
  have doubled : WordDrawingOrder y h := doubled_drawing_order order
  have away (j : Fin w.length) : y (markerPoint j) ≠ line := by unfold y line; omega
  obtain ⟨orders, reads⟩ := DiagramCut.Orders.of_partial_wall_orders doubled.gaps away wall bounded
    (height := h) (by
      intro s p q pm qm lt overlap
      apply nested s pm qm lt
      unfold GapOverlap y at overlap
      unfold GapOverlap
      omega)
  have innerCommon : DiagramCut.Straddles y line inner := (cut.doubled_straddles_iff inner).mpr
    (pair.elim (fun eq => Or.inl eq.1) (fun eq => Or.inr eq.1))
  have innerMem (s : Bool) : DiagramCut.HasGap y line s inner := by
    cases s
    · exact innerCommon.1
    · exact innerCommon.2
  have innermost {p : Gap w} (common : DiagramCut.Straddles y line p) (different : inner ≠ p) :
      h (gapRun w inner) < h (gapRun w p) := by
    rcases pair with ⟨ia, ob⟩ | ⟨ib, oa⟩
    · rcases (cut.doubled_straddles_iff p).mp common with rfl | rfl
      · exact (different ia).elim
      · exact ob ▸ low
    · rcases (cut.doubled_straddles_iff p).mp common with rfl | rfl
      · exact oa ▸ low
      · exact (different ib).elim
  have sides (j : Fin w.length) :
      DiagramCut.junctionSide y line j = if a.val ≤ j.val ∧ j.val < b.val then inward else !inward :=
    cut.doubled_junction_side order before j
  have sideNe : inward ≠ !inward := by cases inward <;> decide
  have interior (j : Fin w.length) (side : DiagramCut.junctionSide y line j = inward) :
      a.val ≤ j.val ∧ j.val < b.val := by
    by_contra outside
    rw [sides, ite_eq_right outside] at side
    exact sideNe side.symm
  have exterior (j : Fin w.length) (side : DiagramCut.junctionSide y line j = !inward) :
      ¬ (a.val ≤ j.val ∧ j.val < b.val) := by
    intro inside
    rw [sides, ite_eq_left inside] at side
    exact sideNe side
  have insidePages (j : Fin w.length) (side : DiagramCut.junctionSide y line j = inward)
      (parity : j.val % 2 ≠ a.val % 2) : j.castSucc ≠ inner ∧ j.succ ≠ inner := by
    have range := interior j side
    constructor <;> intro eq
    · have val : j.val = inner.val := congrArg Fin.val eq
      rcases pair with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at val <;> omega
    · have val : j.val + 1 = inner.val := congrArg Fin.val eq
      rcases pair with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at val <;> omega
  have outsidePages (j : Fin w.length) (side : DiagramCut.junctionSide y line j = !inward)
      (parity : j.val % 2 = a.val % 2) : j.castSucc ≠ inner ∧ j.succ ≠ inner := by
    have range := exterior j side
    have between : a.val < b.val := before
    constructor <;> intro eq
    · have val : j.val = inner.val := congrArg Fin.val eq
      rcases pair with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at val <;> omega
    · have val : j.val + 1 = inner.val := congrArg Fin.val eq
      rcases pair with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at val <;> omega
  have exceptOuter (j : Fin w.length) (side : DiagramCut.junctionSide y line j = !inward) :
      j.castSucc ≠ outer ∧ j.succ ≠ outer := by
    have range := exterior j side
    have between : a.val < b.val := before
    have bound := j.isLt
    constructor <;> intro eq
    · have val : j.val = outer.val := congrArg Fin.val eq
      rcases pair with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq] at val terminal <;> omega
    · have val : j.val + 1 = outer.val := congrArg Fin.val eq
      rcases pair with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq] at val terminal <;> omega
  have confined {p : Gap w} (pm : DiagramCut.HasGap y line (!inward) p) (other : p ≠ outer) (tag : Bool) :
      (orders.rank (!inward) (false, inner)).val ≤ (orders.rank (!inward) (tag, p)).val ∧
        (orders.rank (!inward) (tag, p)).val ≤ (orders.rank (!inward) (true, inner)).val := by
    have iOrder := orders.ordered (!inward) inner (innerMem (!inward))
    by_cases eq : p = inner
    · subst p
      cases tag
      · exact ⟨le_rfl, iOrder.le⟩
      · exact ⟨iOrder.le, le_rfl⟩
    have pa : p ≠ a := fun atA => pair.elim (fun ia => eq (atA.trans ia.1.symm))
      (fun oa => other (atA.trans oa.2.symm))
    have pb : p ≠ b := fun atB => pair.elim (fun ob => other (atB.trans ob.2.symm))
      (fun ib => eq (atB.trans ib.1.symm))
    have nesting := outsideInside p pm pa pb
    change (wall (!inward)).coord (false, inner) < (wall (!inward)).coord (false, p) ∧
      (wall (!inward)).coord (true, p) < (wall (!inward)).coord (true, inner) at nesting
    rw [← reads (!inward) (false, p) pm, ← reads (!inward) (true, p) pm,
      ← reads (!inward) (false, inner) (innerMem _), ← reads (!inward) (true, inner) (innerMem _)] at nesting
    have pOrder := orders.ordered (!inward) p pm
    simp only [Fin.lt_def] at pOrder
    cases tag <;> omega
  obtain ⟨layout, compatible⟩ := orders.exists_layout_of_links_within_inner
    doubled.gaps inj away innerCommon innermost inward (by
      intro j side tag
      obtain ⟨left, right⟩ := DiagramCut.junction_gaps (away j) doubled.gaps
      rw [side] at left right
      obtain ⟨pl, pr⟩ := exceptOuter j side
      exact ⟨confined left pl _, confined right pr _⟩) (by
      intro page
      by_cases eq : page = a.val % 2
      · exact Or.inl (fun j side parity => outsidePages j side (parity.trans eq))
      · refine Or.inr ⟨fun j side parity => insidePages j side (fun e => eq (parity.symm.trans e)), ?_⟩
        intro tag j side parity label
        obtain ⟨left, right⟩ := DiagramCut.junction_gaps (away j) doubled.gaps
        rw [side] at left right
        let e := link w.get j label
        change ¬ TunnelWallOrder.BetweenWalls (orders.rank inward e.1).val
          (orders.rank inward e.2).val (orders.rank inward (tag, inner)).val
        rw [reads inward e.1 left, reads inward e.2 right, reads inward (tag, inner) (innerMem inward)]
        exact insideExposed tag j ⟨DiagramCut.mem_pieceColumns.mpr left, DiagramCut.mem_pieceColumns.mpr right⟩
          (by omega) label)
  refine ⟨layout, fun p q lt overlap => compatible p q lt ?_⟩
  exact ⟨Nat.mul_lt_mul_of_pos_left overlap.1 (by decide),
    Nat.mul_lt_mul_of_pos_left overlap.2 (by decide)⟩

end MapFolding.ComponentAssembly.TwoCeilingCut
