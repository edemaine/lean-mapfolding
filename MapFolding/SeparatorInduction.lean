import MapFolding.ExteriorCapOrders

/-! The size induction handles both single-gap cuts and rising rightward returns. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram DiagramSeparator

/-- A two-ray separator whose first crossing goes right and lies below the return run. -/
def HasRisingRightExcursion {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ line, DiagramSeparator x line ∧ (raysAt x line).card = 2 ∧
    ∃ excursion : TwoRayExcursion (drawWord x h) line,
      excursion.entering.forward = true ∧ excursion.entering.height < excursion.leaving.height

theorem HasRisingRightExcursion.exists_layout {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (hasExcursion : HasRisingRightExcursion x h)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  obtain ⟨line, separator, two, ⟨pre, middle, post, a, b, drawn, enter, leave, apart, fresh⟩, forward, rise⟩ :=
    hasExcursion
  let runs := pre ++ a :: (middle ++ b :: post)
  have drawn : drawWord x h = runs := drawn
  have valid : check runs = true := drawn ▸ checked
  have freshRuns : line ∉ stationAbscissas runs := drawn ▸ fresh
  have bounded (r : Run) (mem : r ∈ runs) : r.right ≤ Finset.univ.sup x := by
    obtain ⟨g, _, _, right⟩ := drawWord_run_span_of_gaps order.gaps (drawn.symm ▸ mem)
    exact right.trans_le (Finset.le_sup (Finset.mem_univ (runRightPoint g).val))
  have read : w = word runs := (word_drawWord_of_order order).symm.trans (congrArg word drawn)
  have assemble {v : List Junction} (read : v = word runs)
      (xs : WordPoint v → Nat) (hs : RunIndex v → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs) (draw : drawWord xs hs = runs)
      (sep : DiagramSeparator xs line) (rays : (raysAt xs line).card = 2)
      (ih : ∀ u : List Junction, drawingSize u < drawingSize v → CompatibleDrawingOrders u) :
      ∃ layout : TunnelWallOrder first v.get, RespectsTunnelNesting layout xs hs := by
    subst v
    apply exists_layout_of_right_excursion_of_fewer_rays ord inj draw valid sep rays bounded
      enter leave apart freshRuns forward rise _ first
    intro u len fewer
    exact ih u (by dsimp only [drawingSize, runs]; omega)
  exact assemble read x h order injective drawn separator two smaller

/-- The residual construction in the size induction concerns only drawings
without an interior single-gap cut or a rising rightward return. -/
def RemainingCutFreeDrawingOrders (w : List Junction) : Prop :=
  ∀ (x : WordPoint w → Nat) (h : RunIndex w → Nat),
    WordDrawingOrder x h → Function.Injective h →
    (∀ {s t}, IsStation w s → x s = x t → s = t) →
    check (drawWord x h) = true →
    (∀ g : Gap w, 0 < g.val → g.val < w.length → ¬ Nonempty (CeilingCut x g)) →
    ¬ HasRisingRightExcursion x h →
    ∀ first, ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

theorem compatibleDrawingOrders_of_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_cut_free_size_induction
  intro n smaller w fits x h order injective stations checked noCut first
  classical
  have ih (u : List Junction) (less : drawingSize u < drawingSize w) : CompatibleDrawingOrders u :=
    smaller u (less.trans_le fits)
  by_cases excursion : HasRisingRightExcursion x h
  · exact excursion.exists_layout order injective checked ih first
  · exact step w ih x h order injective (fun {_ _} => stations) checked noCut excursion first

theorem solveAssignment_sound_of_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_of_compatible_drawing_orders (compatibleDrawingOrders_of_remaining_cut_free_induction step)

end MapFolding.ComponentAssembly
