import MapFolding.FinalCeilingOrdersFinalGap

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly TunnelInsertion
  DiagramSeparator RayFaceAccounting RayMatching

/-- The initial ceiling uses the same attachment constructions after reversal. -/
theorem exists_layout_of_initial_gap_of_attachment_anchor_or_turn {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (initial : turn.castSucc = 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (attachCases : (((∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.succ k) ∨
      EndpointCeilingAnchor x h turn turn.castSucc turn.succ) ∨
      EndpointTurnExposure x h turn turn.castSucc turn.succ)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj, e, points, valid, _, read, _,
    idx, pointData, geometry⟩ := exists_indexed_reversal_geometry order injective checked drawn
  let v := word (pre ++ [last])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let g := Fin.last v.length
  have root : e 0 = g := Fin.ext (by rw [idx]; simp [g, length])
  have level (p : Gap w) : hs (gapRun v (e p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (geometry p).1
  have topHeight (p : Gap v) (ne : p ≠ g) : hs (gapRun v p) < hs (gapRun v g) := by
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [← root, level, level]
    exact highest q (fun equal => ne (equal ▸ root))
  have preserves := (reversed_gap_span_parity (0 : Gap w) e points bound mirror pointData geometry).2.2.2.2
  have unmarked := FinalCeilingOrdersInternal.unmarked_of_connected_highest ord inj valid topHeight (by
    intro p
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [← root]
    exact (preserves q 0).2.mpr (within q))
  let j := reverseIndex length turn
  have attach : j.castSucc = e turn.succ := Fin.ext (by
    simp only [j, reverseIndex_val, idx, Fin.val_castSucc, Fin.val_succ])
  have roof : j.succ = e turn.castSucc := Fin.ext (by
    simp only [j, reverseIndex_val, idx, Fin.val_castSucc, Fin.val_succ]
    have := turn.isLt
    omega)
  have turnLast : j.succ = g := roof.trans (congrArg e initial |>.trans root)
  have crosses (p q : Gap w) : GapOverlap xs (e p) (e q) ↔ GapOverlap x p q :=
    (preserves p q).1
  have pathReverse {p q : Gap w} (path : Rising x h p q) : Rising xs hs (e p) (e q) := by
    induction path with
    | single edge => exact .single ⟨(crosses _ _).mpr edge.1, by rw [level, level]; exact edge.2⟩
    | tail _ edge ih => exact .tail ih ⟨(crosses _ _).mpr edge.1, by rw [level, level]; exact edge.2⟩
  have left (u : Fin w.length) : (reverseIndex length u).castSucc = e u.succ := Fin.ext (by
    simp only [reverseIndex_val, idx, Fin.val_castSucc, Fin.val_succ])
  have right (u : Fin w.length) : (reverseIndex length u).succ = e u.castSucc := Fin.ext (by
    simp only [reverseIndex_val, idx, Fin.val_castSucc, Fin.val_succ]
    have := u.isLt
    omega)
  have samePage (u : Fin w.length) (side : (reverseIndex length u).val % 2 = j.val % 2) :
      u.val % 2 = turn.val % 2 := by
    simp only [j, reverseIndex_val] at side
    have := u.isLt
    have := turn.isLt
    omega
  have reverseLabel (u : Fin w.length) :
      v.get (reverseIndex length u) = (w.get u).reverseTurn := by
    let r := reverseIndex length u
    have index : w.length - 1 - r.val = u.val := by
      rw [reverseIndex_val]
      have := u.isLt
      omega
    have letter : v[r.val] = w[u.val].reverseTurn := by
      rw [List.getElem_of_eq (show v = reverseWord w from read)]
      simp only [reverseWord, List.getElem_map, List.getElem_reverse]
      congr 1
      exact congrArg w.get (Fin.ext (by simpa only [List.length_reverse] using index))
    exact letter
  have reverseRay (u : Fin w.length) :
      (v.get (reverseIndex length u)).switchWalls = (w.get u).switchWalls :=
    (congrArg Junction.switchWalls (reverseLabel u)).trans (Junction.switchWalls_reverseTurn _)
  have reverseExposure {p : Gap w} {u : Fin w.length} (free : GapExposesLink x h p u) :
      GapExposesLink xs hs (e p) (reverseIndex length u) := by
    unfold GapExposesLink at free ⊢
    rw [left, right]
    rcases free with pass | ⟨l, r⟩ | ⟨l, r⟩ | rayPair
    · refine Or.inl ?_
      have marker : markerPoint (reverseIndex length u) = points (markerPoint u) := by
        apply Fin.ext
        simp only [reverseIndex, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply,
          Fin.val_cast, Fin.val_rev, markerPoint, Fin.val_castSucc, Fin.val_succ, (pointData _).1]
        have := u.isLt
        omega
      have markerBound : x (markerPoint u) ≤ bound := pass.2.le.trans (geometry p).2.2.1
      rw [marker]
      exact (inGap_iff_of_reversal_geometry order injective ord inj e bound mirror geometry
        (pointData (markerPoint u)).2 markerBound p).mpr pass
    · exact Or.inr (Or.inl ⟨pathReverse r, pathReverse l⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨pathReverse r, pathReverse l⟩))
    · obtain ⟨r, far, host, rayU, rayR, opposite, ⟨q, endSide, above⟩, along, apart⟩ := rayPair
      have reverseEnd (i : Fin w.length) (side : Bool) :
          rayEnd (reverseIndex length i) (!side) = e (rayEnd i side) := by
        cases side
        · exact right i
        · exact left i
      refine Or.inr (Or.inr (Or.inr ⟨reverseIndex length r, !far, !host,
        (reverseRay u).trans rayU, (reverseRay r).trans rayR, ?_, ?_, ?_, ?_⟩))
      · intro first
        rw [reverse_ray_end_below length w.get v.get reverseLabel first u rayU far,
          reverse_ray_end_below length w.get v.get reverseLabel first r rayR host]
        exact opposite _
      · refine ⟨e q, !endSide, ?_⟩
        rw [reverseEnd]
        exact pathReverse above
      · rw [reverseEnd, reverseEnd]
        exact along.imp (congrArg e) pathReverse
      · have placed := apart.imp (congrArg e) pathReverse
        simpa only [← reverseEnd r (!host)] using placed
  have reverseTurnExposure (exposure : EndpointTurnExposure x h turn turn.castSucc turn.succ) :
      EndpointTurnExposure xs hs j j.succ j.castSucc := by
    obtain ⟨guard, outer, inner, old, page, turnLabel, ends, band, portIn, encloses, separates⟩ := exposure
    have pageReverse : (reverseIndex length guard).val % 2 = j.val % 2 := by
      simp only [j, reverseIndex_val]
      have := guard.isLt
      have := turn.isLt
      omega
    refine ⟨reverseIndex length guard, e outer, e inner,
      fun eq => old ((reverseIndex length).injective eq), pageReverse, (reverseRay guard).trans turnLabel,
      ?_, pathReverse band, ?_, ?_, ?_⟩
    · rw [left, right]
      exact ends.elim
        (fun e' => Or.inr ⟨congrArg e e'.2, congrArg e e'.1⟩)
        (fun e' => Or.inl ⟨congrArg e e'.2, congrArg e e'.1⟩)
    · rw [attach]
      exact pathReverse portIn
    · intro p retained notOuter
      obtain ⟨q, rfl⟩ := e.surjective p
      rw [roof] at retained
      exact pathReverse (encloses q (fun eq => retained (congrArg e eq)) (fun eq => notOuter (congrArg e eq)))
    · intro k kept notGuard side
      obtain ⟨r, rfl⟩ := (reverseIndex length).surjective k
      have parted := separates r (fun eq => kept (congrArg (reverseIndex length) eq))
        (fun eq => notGuard (congrArg (reverseIndex length) eq)) (samePage r side)
      have reverseSeparation {p q : Gap w} (apart : SeparatedByRay x h p q) :
          SeparatedByRay xs hs (e p) (e q) := by
        obtain ⟨r, ray, otherSide⟩ := apart
        refine ⟨reverseIndex length r, (reverseRay r).trans ray, ?_⟩
        rw [left, right]
        exact otherSide.elim
          (fun s => Or.inr ⟨s.1.imp (congrArg e) pathReverse, s.2.imp (congrArg e) pathReverse⟩)
          (fun s => Or.inl ⟨s.1.imp (congrArg e) pathReverse, s.2.imp (congrArg e) pathReverse⟩)
      have reverseNonNesting {a b : Gap w} (cert : GapCannotNest x h turn a b) :
          GapCannotNest xs hs j (e a) (e b) := by
        let rev := reverseIndex length
        have beforeReverse (f : Bool) (k : Fin w.length) :
            traversalBefore (!f) (rev k) = e (traversalBefore f k) := by
          cases f
          · exact left k
          · exact right k
        have afterReverse (f : Bool) (k : Fin w.length) :
            traversalAfter (!f) (rev k) = e (traversalAfter f k) := by
          cases f
          · exact right k
          · exact left k
        have retained {k : Fin w.length} (old : k ≠ turn) : rev k ≠ j :=
          fun eq => old ((reverseIndex length).injective eq)
        have sharedPage {r s : Fin w.length} (page : r.val % 2 = s.val % 2) :
            (rev r).val % 2 = (rev s).val % 2 := by
          simp only [rev, reverseIndex_val]
          have := r.isLt
          have := s.isLt
          omega
        induction cert with
        | separated apart => exact .separated (reverseSeparation apart)
        | reversedContainment rise => exact .reversedContainment (pathReverse rise)
        | ofInside rise _ ih => exact .ofInside (pathReverse rise) ih
        | turn s r host sOld rOld page sTurn rRay arms atRay l rr =>
          refine .turn (rev s) (rev r) (e host) (retained sOld) (retained rOld) (sharedPage page)
            ((reverseRay s).trans sTurn) ((reverseRay r).trans rRay) ?_ ?_ ?_ ?_
          · rw [left, right]
            exact arms.elim (fun e' => Or.inr ⟨congrArg e e'.2, congrArg e e'.1⟩)
              (fun e' => Or.inl ⟨congrArg e e'.2, congrArg e e'.1⟩)
          · rw [left, right]
            exact atRay.elim (fun eq => Or.inr (congrArg e eq)) (fun eq => Or.inl (congrArg e eq))
          · rw [left]
            exact pathReverse rr
          · rw [right]
            exact pathReverse l
        | oppositeTurns forward k t s r probeCut kOld tOld sOld rOld vOld sequence ray labels tTurn sTurn
            vNe page probe aIn bIn cIn dIn atQ =>
          have pattern : ConsecutiveFour (!forward) (rev k) (rev t) (rev s) (rev r) := by
            have := k.isLt
            have := t.isLt
            have := s.isLt
            have := r.isLt
            cases forward <;>
              simp only [ConsecutiveFour, rev, reverseIndex_val, Bool.not_true, Bool.not_false,
                Bool.false_eq_true, ite_true, ite_false] at sequence ⊢ <;> omega
          have readLabel (i : Fin w.length) : v.get (rev i) = (w.get i).reverseTurn := by
            let ri := rev i
            have index : w.length - 1 - ri.val = i.val := by
              rw [reverseIndex_val]
              have := i.isLt
              omega
            change v[ri.val] = _
            rw [List.getElem_of_eq (show v = reverseWord w from read)]
            simp only [reverseWord, List.getElem_map, List.getElem_reverse]
            congr 1
            exact congrArg w.get (Fin.ext (by simpa only [List.length_reverse] using index))
          have sameLabels : v.get (rev k) = v.get (rev r) ∨
              ∃ next : Fin v.length, next ≠ j ∧ ConsecutiveJunctions (!forward) (rev r) next ∧
                v.get (rev r) = v.get next ∧ (v.get (rev r)).switchWalls = true := by
            rcases labels with same | ⟨next, nextOld, follows, same, isRay⟩
            · exact Or.inl ((readLabel k).trans ((congrArg Junction.reverseTurn same).trans (readLabel r).symm))
            · refine Or.inr ⟨rev next, retained nextOld, ?_,
                (readLabel r).trans ((congrArg Junction.reverseTurn same).trans (readLabel next).symm),
                (reverseRay r).trans isRay⟩
              have := r.isLt
              have := next.isLt
              cases forward <;>
                simp only [ConsecutiveJunctions, rev, reverseIndex_val, Bool.not_true, Bool.not_false,
                  Bool.false_eq_true, ite_true, ite_false] at follows ⊢ <;> omega
          refine .oppositeTurns (!forward) (rev k) (rev t) (rev s) (rev r) (rev probeCut)
            (retained kOld) (retained tOld) (retained sOld) (retained rOld) (retained vOld)
            pattern ((reverseRay k).trans ray) sameLabels ((reverseRay t).trans tTurn) ((reverseRay s).trans sTurn)
            (fun eq => vNe ((reverseIndex length).injective eq)) (sharedPage page) ?_ ?_ ?_ ?_ ?_ ?_
          · rw [left, right, beforeReverse]
            exact probe.elim (fun e' => Or.inr ⟨congrArg e e'.2, congrArg e e'.1⟩)
              (fun e' => Or.inl ⟨congrArg e e'.2, congrArg e e'.1⟩)
          · rw [left, afterReverse]
            exact pathReverse bIn
          · rw [right, afterReverse]
            exact pathReverse aIn
          · rw [left, afterReverse]
            exact pathReverse dIn
          · rw [right, afterReverse]
            exact pathReverse cIn
          · rw [beforeReverse]
            exact congrArg e atQ
      rw [left, right]
      exact parted.elim (fun l => Or.inr (reverseNonNesting l)) (fun r => Or.inl (reverseNonNesting r))
  have reverseAttachment (attachCases : (((∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.succ k) ∨
      EndpointCeilingAnchor x h turn turn.castSucc turn.succ)) :
      ((∀ p : Gap v, p ≠ j.succ → p ≠ j.castSucc → GapOverlap xs p j.succ →
        Rising xs hs p j.castSucc) ∨
      ∀ k : Fin v.length, k ≠ j → k.val % 2 = j.val % 2 →
        GapExposesLink xs hs j.castSucc k) ∨
      EndpointCeilingAnchor xs hs j j.succ j.castSucc := by
    rcases attachCases with (paths | exposure) | ⟨q, different, encloses, overlaps, links⟩
    · refine Or.inl (Or.inl fun p notRoof notPort overlap => ?_)
      obtain ⟨q, rfl⟩ := e.surjective p
      rw [attach] at notPort ⊢
      rw [roof] at notRoof overlap
      exact pathReverse (paths q (fun eq => notRoof (congrArg e eq)) (fun eq => notPort (congrArg e eq))
        ((crosses _ _).mp overlap))
    · refine Or.inl (Or.inr fun k different side => ?_)
      obtain ⟨u, rfl⟩ := (reverseIndex length).surjective k
      rw [attach]
      exact reverseExposure (exposure u (fun eq => different (congrArg (reverseIndex length) eq)) (samePage u side))
    · refine Or.inr ⟨e q, ?_, ?_, ?_, ?_⟩
      · rw [roof]
        exact fun eq => different (e.injective eq)
      · rw [attach]
        exact pathReverse encloses
      · intro p ne ov
        obtain ⟨r, rfl⟩ := e.surjective p
        rw [roof] at ne ov
        exact (overlaps r (fun eq => ne (congrArg e eq)) ((crosses _ _).mp ov)).imp
          (congrArg e) pathReverse
      · intro k ne parity
        obtain ⟨u, rfl⟩ := (reverseIndex length).surjective k
        have regions := links u
          (fun heq => ne (congrArg (reverseIndex length) heq)) (samePage u parity)
        rw [attach]
        unfold GapLinkRegionAgreement at regions ⊢
        rw [left, right]
        rcases regions with ⟨⟨neL, neR⟩, free⟩ | ⟨endL, ownR, aroundR⟩ | ⟨endR, ownL, aroundL⟩
        · refine Or.inl ⟨⟨fun eq => neR (e.injective eq), fun eq => neL (e.injective eq)⟩, ?_⟩
          rcases free with ⟨portFree, qFree⟩ | ⟨ray, host⟩ | ⟨l, r⟩ | ⟨l, r⟩
          · exact Or.inl ⟨reverseExposure portFree, reverseExposure qFree⟩
          · exact Or.inr (Or.inl ⟨(reverseRay u).trans ray, host.elim
              (fun l => Or.inr (pathReverse l)) (fun r => Or.inl (pathReverse r))⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨pathReverse l, pathReverse r⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨pathReverse l, pathReverse r⟩))
        · exact Or.inr (Or.inr ⟨congrArg e endL, pathReverse ownR, pathReverse aroundR⟩)
        · exact Or.inr (Or.inl ⟨congrArg e endR, pathReverse ownL, pathReverse aroundL⟩)
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nesting⟩ := exists_layout_of_final_gap_of_attachment_anchor_or_turn
    ord inj valid turnLast topHeight unmarked
    (attachCases.elim (fun cases => Or.inl (reverseAttachment cases)) (fun turns => Or.inr (reverseTurnExposure turns))) (fun u lt => smaller u (lt.trans_eq size)) first
  exact exists_layout_of_reversed_nesting read e idx level (fun p q => (crosses p q).mpr) layout nesting first

/-- The initial ceiling uses the same attachment constructions after reversal. -/
theorem exists_layout_of_initial_gap_of_attachment_or_anchor {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (initial : turn.castSucc = 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (attachCases : ((∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.succ k) ∨
      EndpointCeilingAnchor x h turn turn.castSucc turn.succ)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_initial_gap_of_attachment_anchor_or_turn order injective checked initial highest within
    (Or.inl attachCases) smaller first

/-- The initial ceiling uses the same attachment constructions after reversal. -/
theorem exists_layout_of_initial_gap_of_attachment {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (initial : turn.castSucc = 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (attachCases : (∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.succ k)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_initial_gap_of_attachment_or_anchor order injective checked initial highest within
    (Or.inl attachCases) smaller first

/-- Reversing the drawing transports the rising paths to its initial attachment. -/
theorem exists_layout_of_initial_gap_with_rising_paths_to_attachment {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (initial : turn.castSucc = 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (paths : ∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_initial_gap_of_attachment order injective checked initial highest within
    (Or.inl paths) smaller first

end MapFolding.ComponentAssembly
