import MapFolding.SeparatorInductionShortWest

/-! The size induction handles single-gap cuts and two-ray separators. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion DiagramSeparator
open SeparatorInductionInternal

theorem separator_avoids_stations_at_ray {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (rayPresent : (raysAt x line).Nonempty) :
    line ∉ stationAbscissas (drawWord x h) := by
  obtain ⟨j, member⟩ := rayPresent
  obtain ⟨ray, atLine⟩ := mem_raysAt.mp member
  rw [drawWord_stations]
  intro equal
  obtain ⟨p, station, eq⟩ := List.mem_map.mp equal
  have isStation := mem_stationIndices_iff.mp station
  exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
    ((stations isStation (eq.trans atLine.symm)) ▸ isStation)

theorem exists_layout_of_compatible_prefix {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} {first : Bool}
    (interval : JunctionInterval v.length w.length)
    (starts : interval.start = 0) (letters : interval.letters v.get = w.get)
    (levels : ∀ g, hs (gapRun v (interval.gap g)) = 2 * h (gapRun w g) + 1)
    (bounds : ∀ g, xs (gapLeft v (interval.gap g)) = 3 * x (gapLeft w g) ∧
      xs (gapRight v (interval.gap g)) = 3 * x (gapRight w g))
    (layout : TunnelWallOrder first v.get) (nesting : RespectsTunnelNesting layout xs hs) :
    ∃ out : TunnelWallOrder first w.get, RespectsTunnelNesting out x h := by
  classical
  let retained := PartialWallOrder.restrict layout interval.columns
  let restricted := interval.restrictPartialWallOrder retained
  obtain ⟨out, compare⟩ := restricted.complete (fun g => Finset.mem_univ g)
  have phase : tunnelPhase first v.get (interval.gap 0) = first := by
    have zero : interval.gap 0 = 0 := Fin.ext (by
      change interval.start + 0 = 0
      simpa using starts)
    rw [zero, tunnelPhase_zero]
  have compatible :
      ∀ g k : Gap w, h (gapRun w g) < h (gapRun w k) → GapOverlap x g k →
        InsideTunnel (wallInterval out.wallRank g) (wallInterval out.wallRank k) := by
    intro g k lower overlap
    have inside := nesting (interval.gap g) (interval.gap k)
      (by rw [levels g, levels k]; omega)
      (by
        unfold GapOverlap
        rw [(bounds g).1, (bounds g).2, (bounds k).1, (bounds k).2]
        exact ⟨by have l := overlap.1; omega, by have l := overlap.2; omega⟩)
    exact ⟨(compare (Finset.mem_univ _) (Finset.mem_univ _)).mpr inside.1,
      (compare (Finset.mem_univ _) (Finset.mem_univ _)).mpr inside.2⟩
  have result : ∃ layout : TunnelWallOrder (tunnelPhase first v.get (interval.gap 0)) (interval.letters v.get),
      ∀ g k : Gap w, h (gapRun w g) < h (gapRun w k) → GapOverlap x g k →
        InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k) :=
    ⟨out, compatible⟩
  rw [phase, letters] at result
  exact result

set_option maxHeartbeats 550000 in
/-- A falling two-ray return can use reversal directly or after adding a
west turn at the final station. Both caps still decrease the original
induction size. -/
theorem exists_layout_of_falling_excursion {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    (excursion : TwoRayExcursion (drawWord x h) line)
    (fall : excursion.leaving.height < excursion.entering.height)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let runs := drawWord x h
  have nonempty : runs ≠ [] := fun eq => by rw [show drawWord x h = [] from eq] at checked; contradiction
  let last := runs.getLast nonempty
  have final : runs.dropLast ++ [last] = runs := List.dropLast_append_getLast nonempty
  have ends : (runs.getLast?.map Run.forward).getD false = last.forward := by
    rw [List.getLast?_eq_some_getLast nonempty]
    rfl
  by_cases direct : excursion.entering.forward ≠ last.forward
  · exact exists_layout_of_falling_excursion_by_reversal separator two order checked excursion
      (ends.symm ▸ direct) fall (fun u le => smaller u (by omega)) first
  have aligned : excursion.entering.forward = last.forward := not_ne_iff.mp direct
  let cap := shortWestRun last
  let padded := runs.map spaceForTurn ++ [cap]
  let v := word padded
  have checkedPadded : check padded = true ∧ v = w ++ [.west] := by
    have original : check (runs.dropLast ++ [last]) = true := final.symm ▸ checked
    have extra := check_append_short_west original
    have eq : runs.dropLast ++ [last] = drawWord x h := final
    simpa [eq, padded, v, cap, spaceForTurn, shortWestRun, word_drawWord_of_order order] using extra
  obtain ⟨valid, read⟩ := checkedPadded
  obtain ⟨xs, hs, ord, inj, stations, drawn⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨interval, start, letters, levels, bounds, capBounds, counts⟩ :=
    indexed_shortWest_geometry order ord last drawn read
  have capApart : cap.right < 3 * line ∨ 3 * line < cap.left := by
    apply shortWestRun_apart
    intro eq
    have fresh := excursion.fresh
    apply fresh
    change line ∈ stationAbscissas runs
    rw [← final]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨last, by simp, eq⟩)
  have sep : DiagramSeparator xs (3 * line) := by
    refine ⟨ord.gaps, fun q => ?_⟩
    by_cases old : q.val ≤ w.length
    · let g : Gap w := ⟨q.val, by omega⟩
      have eq : q = interval.gap g := Fin.ext (by
        change q.val = interval.start + q.val
        simp [start])
      rw [eq, (bounds g).1, (bounds g).2]
      exact (separator.separated g).imp (fun le => by omega) (fun le => by omega)
    · have length := congrArg List.length read
      simp only [List.length_append, List.length_singleton] at length
      have eq : q = Fin.last v.length := Fin.ext (by
        change q.val = v.length
        have qBound : q.val < v.length + 1 := q.isLt
        omega)
      rw [eq, capBounds.1, capBounds.2]
      exact capApart.imp Nat.le_of_lt Nat.le_of_lt
  have rays := (counts line).trans two
  have fresh := separator_avoids_stations_at_ray (h := hs) (fun {_ _} => stations)
    (Finset.card_pos.mp (by rw [rays]; decide))
  have paddedExcursion :
      ∃ shape : TwoRayExcursion (drawWord xs hs) (3 * line),
        shape.entering.forward ≠ ((drawWord xs hs).getLast?.map Run.forward).getD false ∧
          shape.leaving.height < shape.entering.height := by
    obtain ⟨pre, middle, post, a, b, split, aCross, bCross, apart, _⟩ := excursion
    have split : runs = pre ++ a :: (middle ++ b :: post) := split
    let before := pre.map spaceForTurn
    let inside := middle.map spaceForTurn
    let after := post.map spaceForTurn ++ [cap]
    have parts : drawWord xs hs = before ++ spaceForTurn a :: (inside ++ spaceForTurn b :: after) := by
      rw [drawn]
      change runs.map spaceForTurn ++ [cap] = _
      rw [split]
      simp [before, inside, after, List.map_append, List.append_assoc]
    have boundary (r : Run) (cross : r.left < line ∧ line < r.right) :
        (spaceForTurn r).left < 3 * line ∧ 3 * line < (spaceForTurn r).right := by
      rw [(spaceForTurn_bounds r).1, (spaceForTurn_bounds r).2.1]
      omega
    have disjoint (r : Run) (mem : r ∈ before ++ inside ++ after) :
        r.right < 3 * line ∨ 3 * line < r.left := by
      have eq : before ++ inside ++ after = (pre ++ middle ++ post).map spaceForTurn ++ [cap] := by
        simp [before, inside, after, List.map_append, List.append_assoc]
      rw [eq, List.mem_append] at mem
      rcases mem with earlier | tip
      · obtain ⟨s, source, rfl⟩ := List.mem_map.mp earlier
        rw [(spaceForTurn_bounds s).1, (spaceForTurn_bounds s).2.1]
        exact (apart s source).imp (fun lt => by omega) (fun lt => by omega)
      · obtain rfl := List.mem_singleton.mp tip
        exact capApart
    refine ⟨⟨before, inside, after, spaceForTurn a, spaceForTurn b, parts,
      boundary a aCross, boundary b bCross, disjoint, fresh⟩, ?_, ?_⟩
    · change (spaceForTurn a).forward ≠ ((drawWord xs hs).getLast?.map Run.forward).getD false
      rw [(spaceForTurn_bounds a).2.2, aligned, drawn]
      change last.forward ≠ ((runs.map spaceForTurn ++ [cap]).getLast?.map Run.forward).getD false
      simp [cap, shortWestRun_forward]
    · change 2 * b.height + 1 < 2 * a.height + 1
      have lt : b.height < a.height := fall
      omega
  obtain ⟨shape, heading, drops⟩ := paddedExcursion
  have size : drawingSize v = drawingSize w + 1 := by
    simp [read, drawingSize, Junction.switchWalls, Nat.add_right_comm]
  obtain ⟨layout, nesting⟩ := exists_layout_of_falling_excursion_by_reversal sep rays ord (drawn.symm ▸ valid)
    shape heading drops (fun u le => smaller u (by
      change drawingSize u + 2 ≤ drawingSize v at le
      omega)) first
  exact exists_layout_of_compatible_prefix interval start letters levels bounds layout nesting

/-- A two-ray separator can be handled inside the size induction for
either direction and either relative height of its crossing runs. -/
theorem exists_layout_of_two_ray_separator {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨excursion⟩ := separator.exists_twoRayExcursion order injective (fun {_ _} => stations) checked two
  have different : excursion.entering.height ≠ excursion.leaving.height := by
    obtain ⟨pre, middle, post, a, b, split, _, _, _, _⟩ := excursion
    have nd := heights_nodup_of_check (split ▸ checked)
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at nd
    exact fun eq => nd.2.1.1 (List.mem_append_right _ (List.mem_cons.mpr (Or.inl eq)))
  rcases lt_or_gt_of_ne different with rise | fall
  · by_cases right : excursion.entering.forward = true
    · have rising : HasRisingRightExcursion x h := ⟨line, separator, two, excursion, right, rise⟩
      exact rising.exists_layout order injective checked (fun u le => smaller u (by omega)) first
    · apply exists_layout_after_excursion_reversal separator two order checked excursion _ first
      intro v xs hs atX ord inj valid cut rays shape size enter leave _
      have drops : shape.leaving.height < shape.entering.height := by rwa [enter, leave]
      exact exists_layout_of_falling_excursion cut rays ord valid shape drops
        (fun u less => smaller u (less.trans_eq size)) false
  · exact exists_layout_of_falling_excursion separator two order checked excursion fall smaller first

/-- The residual construction in the size induction concerns drawings
without an interior single-gap cut or a two-ray separator. -/
def RemainingCutFreeDrawingOrders (w : List Junction) : Prop :=
  ∀ (x : WordPoint w → Nat) (h : RunIndex w → Nat),
    WordDrawingOrder x h → Function.Injective h →
    (∀ {s t}, IsStation w s → x s = x t → s = t) →
    check (drawWord x h) = true →
    (∀ g : Gap w, 0 < g.val → g.val < w.length → ¬ Nonempty (CeilingCut x g)) →
    (∀ line, DiagramSeparator x line → (raysAt x line).card ≠ 2) →
    ∀ first, ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

theorem compatibleDrawingOrders_of_refined_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_refined_cut_free_induction
  intro w smaller x h order injective stations checked noCut first
  classical
  have ih (u : List Junction) (less : drawingSize u < drawingSize w) : CompatibleDrawingOrders u :=
    smaller u (drawingInductionSize_lt_of_drawingSize_lt less)
  by_cases separator : ∃ line, DiagramSeparator x line ∧ (raysAt x line).card = 2
  · obtain ⟨_, cut, rays⟩ := separator
    exact exists_layout_of_two_ray_separator cut rays order injective (fun {_ _} => stations) checked ih first
  · exact step w smaller x h order injective (fun {_ _} => stations) checked noCut
      (fun line cut rays => separator ⟨line, cut, rays⟩) first

theorem compatibleDrawingOrders_of_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w :=
  compatibleDrawingOrders_of_refined_remaining_cut_free_induction
    (fun w prior => step w (fun u lt => prior u (drawingInductionSize_lt_of_drawingSize_lt lt)))

theorem solveAssignment_sound_of_remaining_cut_free_induction
    (step : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingCutFreeDrawingOrders w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_of_compatible_drawing_orders (compatibleDrawingOrders_of_remaining_cut_free_induction step)

/-- After handling single-gap cuts and two-ray separators, the component
obligation only concerns components with at least five gaps, internal
rays, and two disjoint pairs. A separator through a ray in any remaining
drawing carries at least three rays. -/
theorem compatibleDrawingOrders_of_large_uncut_component_induction
    (remaining : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      ∀ (first : Bool) (x : WordPoint w → Nat) (h : RunIndex w → Nat),
      ∀ (order : WordDrawingOrder x h) (injective : Function.Injective h),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : check (drawWord x h) = true),
      (∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) →
      (∀ line, DiagramSeparator x line → (raysAt x line).Nonempty → 3 ≤ (raysAt x line).card) →
      ∀ (blocks : Blocks first x),
      (∀ a b : Gap w, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) =
          topComponent checked (gapSegment order injective b)) →
      ∀ i, 4 < (blocks.columns i).card → blocks.HasTwoDisjointPairs i →
        ¬ blocks.InternalTurns i →
        (∀ g ∈ blocks.columns i,
          (∀ p ∈ blocks.columns i, p ≠ g → h (gapRun w p) < h (gapRun w g)) →
          0 < g.val → g.val < w.length → GapCovered x h g) →
        blocks.HasLocalOrderWithOppositeInterfaces h i) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_remaining_cut_free_induction
  intro w smaller x h order injective stations checked noCut noTwo first
  apply exists_layout_of_large_uncut_component_orders first order injective (fun {_ _} => stations) checked noCut
  intro blocks top i large pairs rays covered
  have many : 1 < w.length := by
    classical
    have card := Finset.card_le_univ (blocks.columns i)
    rw [Fintype.card_fin] at card
    omega
  have three (line : Nat) (separator : DiagramSeparator x line) (someRay : (raysAt x line).Nonempty) :
      3 ≤ (raysAt x line).card := by
    obtain ⟨j, mem⟩ := someRay
    obtain ⟨ray, atLine⟩ := mem_raysAt.mp mem
    have shown : DiagramSeparator x (x (markerPoint j)) := atLine.symm ▸ separator
    have two := shown.two_le_rays_of_no_interior_cut (fun {_ _} => stations) ray many noCut
    rw [atLine] at two
    have notTwo := noTwo line separator
    omega
  exact remaining w smaller first x h order injective (fun {_ _} => stations) checked noCut three
    blocks top i large pairs rays covered

end MapFolding.ComponentAssembly
