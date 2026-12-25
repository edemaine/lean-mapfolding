import MapFolding.FinalCeilingOrdersFinalGapHelpers

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly TunnelInsertion
  DiagramSeparator RayFaceAccounting RayMatching

/-- Insert a highest final turn using its port, an exposed page, an enclosing anchor, or a protecting turn. -/
theorem exists_layout_of_final_gap_of_attachment_anchor_or_turn {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (attach : (((∀ p : Gap w, p ≠ turn.succ → p ≠ turn.castSucc → GapOverlap x p turn.succ →
      Rising x h p turn.castSucc) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.castSucc k) ∨
      EndpointCeilingAnchor x h turn turn.succ turn.castSucc) ∨
      EndpointTurnExposure x h turn turn.succ turn.castSucc)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let g := Fin.last w.length
  let roof := gapSegment order injective g
  obtain ⟨past, last, drawn, atLast, lastHighest⟩ :=
    FinalCeilingOrdersInternal.final_run_of_unmarked_highest_gap order injective checked highest unmarked
  have lastUnmarked : last.marks = [] := atLast ▸ unmarked
  have nonempty : past ≠ [] := by
    intro empty
    have read := (word_drawWord_of_order order).symm.trans (congrArg word drawn)
    simp [empty, word, lastUnmarked] at read
    exact (read ▸ turn).elim0
  let v := word past
  have valid : check (past ++ [last]) = true := drawn ▸ checked
  have readWhole : w = word (past ++ [last]) :=
    (word_drawWord_of_order order).symm.trans (congrArg word drawn)
  have read : w = v ++ [.west] := by
    have append := word_snoc_unmarked past.dropLast (past.getLast nonempty) last lastUnmarked
    rw [List.dropLast_append_getLast nonempty, ite_eq_right (lastHighest _ (List.getLast_mem nonempty)).not_gt] at append
    exact readWhole.trans append
  have length : v.length + 1 = w.length := by rw [read]; simp
  have size : drawingSize v < drawingSize w := by rw [read]; simp [drawingSize, Junction.switchWalls]
  have top : roof.IsTop := by
    intro t under
    obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).surjective t
    by_contra ne
    have different : p ≠ g := fun eq => ne (by rw [eq])
    have low := highest p different
    have le := under.height_le
    rw [Segment.height, Segment.height, gapSegment_height, gapSegment_height] at le
    exact low.not_ge le
  let mapped := cast (congrArg Segment drawn) roof
  have carryTop {rs ts : List Run} (eq : rs = ts) (s : Segment rs) (top : s.IsTop) :
      (cast (congrArg Segment eq) s).IsTop := by cases eq; exact top
  have mappedTop := carryTop drawn roof top
  have mappedRun : mapped.run = last := by
    have preserved {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
    exact (preserved drawn roof).trans atLast
  have maximal := CeilingCut.maximal_unmarked_final_run lastUnmarked mapped mappedRun mappedTop
  obtain ⟨xs, hs, ord, inj, drawing, stations, validPrefix, geom⟩ :=
    CeilingCut.exists_indexed_prefix_of_top_terminal_run valid nonempty lastUnmarked maximal
  let embed := FinalCeilingOrdersInternal.prefixEmbed length
  have embedVal (p : Gap v) : (embed p).val = p.val := rfl
  have embedLast : embed (Fin.last v.length) = turn.castSucc := Fin.ext (by
    have atEnd := congrArg Fin.val terminal
    simp only [Fin.val_succ, Fin.val_last] at atEnd
    rw [embedVal, Fin.val_last, Fin.val_castSucc]
    omega)
  have embedNe (p : Gap v) : embed p ≠ g := by
    intro eq
    have val := congrArg Fin.val eq
    rw [embedVal, Fin.val_last] at val
    omega
  have isPrefix (p : Gap w) (ne : p ≠ g) : ∃ q, embed q = p := by
    have i : p.val < w.length := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt)
      (fun eq => ne (Fin.ext eq))
    exact ⟨⟨p.val, by omega⟩, Fin.ext rfl⟩
  have prefixGeometry (p : Gap v) :
      hs (gapRun v p) = h (gapRun w (embed p)) ∧
      xs (gapLeft v p) = x (gapLeft w (embed p)) ∧ xs (gapRight v p) = x (gapRight w (embed p)) ∧
      xs p.succ = x (embed p).succ := by
    let q := (embed p).cast (congrArg (fun u : List Junction => u.length + 1) readWhole)
    have carry := (CeilingCut.cast_gapSegment_eq_ofColumn order injective valid drawn (embed p)).symm
    change Segment.ofColumn valid q = _ at carry
    have data := (geom p q rfl).trans carry
    let attrs {rs : List Run} (s : Segment rs) :=
      (s.height, s.left, s.right, s.traversalEndpoints.2)
    have castPreserves {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        attrs (cast (congrArg Segment eq) s) = attrs s := by cases eq; rfl
    have attributes := congrArg (fun s : Segment (past ++ [last]) => attrs s) data
    change attrs (cast (congrArg Segment drawing) (gapSegment ord inj p)) =
      attrs (cast (congrArg Segment drawn) (gapSegment order injective (embed p))) at attributes
    rw [castPreserves drawing, castPreserves drawn] at attributes
    exact ⟨by simpa only [attrs, Segment.height, gapSegment_height] using congrArg Prod.fst attributes,
      congrArg (fun t => t.2.1) attributes, congrArg (fun t => t.2.2.1) attributes,
      by simpa only [attrs, gapSegment_traversalEndpoints ord inj validPrefix,
        gapSegment_traversalEndpoints order injective checked] using congrArg (fun t => t.2.2.2) attributes⟩
  obtain ⟨before, nested⟩ := smaller v size xs hs ord inj (fun {_ _} => stations) validPrefix first
  have orderPreserved {a b : Gap v} (lt : h (gapRun w (embed a)) < h (gapRun w (embed b)))
      (ov : GapOverlap x (embed a) (embed b)) :
      InsideTunnel (wallInterval before.wallRank a) (wallInterval before.wallRank b) := by
    apply nested a b (by rwa [(prefixGeometry a).1, (prefixGeometry b).1])
    unfold GapOverlap
    rwa [(prefixGeometry a).2.1, (prefixGeometry a).2.2.1, (prefixGeometry b).2.1, (prefixGeometry b).2.2.1]
  have nestAlong {p q : Gap w} (path : Rising x h p q) : ∀ a b : Gap v, embed a = p → embed b = q →
      InsideTunnel (wallInterval before.wallRank a) (wallInterval before.wallRank b) := by
    induction path with
    | single edge =>
      intro a b atA atB
      apply orderPreserved <;> rw [atA, atB]
      exacts [edge.2, edge.1]
    | @tail mid q path edge ih =>
      intro a b atA atB
      have midOld : mid ≠ g := by
        intro isTop
        have below := edge.2
        rw [isTop, ← atB] at below
        exact below.not_gt (highest _ (embedNe b))
      obtain ⟨c, atC⟩ := isPrefix mid midOld
      have firstBox := ih a c atA atC
      have secondBox := orderPreserved (atC.symm ▸ atB.symm ▸ edge.2) (atC.symm ▸ atB.symm ▸ edge.1)
      exact ⟨secondBox.1.trans firstBox.1, firstBox.2.trans secondBox.2⟩
  let needs (p : Gap v) := GapOverlap x (embed p) g
  let port := Fin.last v.length
  let cut := FinalCeilingOrdersInternal.prefixCutMap length
  have endVal : turn.val = v.length := by
    have ends := congrArg Fin.val embedLast
    simpa only [embedVal, Fin.val_last, Fin.val_castSucc] using ends.symm
  have oldCut (k : Fin v.length) : cut k ≠ turn := by
    intro eq
    exact k.isLt.ne ((congrArg Fin.val eq).trans endVal)
  have cutSide (k : Fin v.length) (side : k.val % 2 = v.length % 2) :
      (cut k).val % 2 = turn.val % 2 := by simpa only [cut, FinalCeilingOrdersInternal.prefixCutMap, Fin.val_cast, Fin.val_castSucc, endVal] using side
  have left (k : Fin v.length) : embed k.castSucc = (cut k).castSucc := Fin.ext rfl
  have right (k : Fin v.length) : embed k.succ = (cut k).succ := Fin.ext rfl
  have cutLabel (k : Fin v.length) : w.get (cut k) = v.get k := by
    change w.get (k.castSucc.cast length) = v.get k
    simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
    rw [List.getElem_of_eq read, List.getElem_append_left k.isLt]
  have attachPrefix :
      before.TerminalPageExposed ∨
      (∀ i : Gap v, needs i → i ≠ port →
        InsideTunnel (wallInterval before.wallRank i) (wallInterval before.wallRank port)) ∨
      ∃ q : Gap v, InsideTunnel (wallInterval before.wallRank port) (wallInterval before.wallRank q) ∧
        (∀ i : Gap v, needs i → i = q ∨
          InsideTunnel (wallInterval before.wallRank i) (wallInterval before.wallRank q)) ∧
        ∀ k : Fin v.length, k.val % 2 = v.length % 2 →
          ∀ a b, let e := link v.get k b
            BetweenOuterSlot (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, q)).val a ↔
              TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, port)).val := by
    by_cases turnExposure : EndpointTurnExposure x h turn turn.succ turn.castSucc
    · exact Or.inl (FinalCeilingOrdersInternal.exposedFromTurn_aux order terminal highest read length before nestAlong turnExposure)
    replace attach := attach.resolve_right turnExposure
    rcases attach with (paths | exposure) | ⟨q, older, reaches, enclosing, links⟩
    · refine Or.inr (Or.inl fun i overlaps notPort => ?_)
      have different : embed i ≠ turn.castSucc := by
        intro eq
        have val := congrArg Fin.val (eq.trans embedLast.symm)
        exact notPort (Fin.ext (by simpa only [embedVal] using val))
      have path := paths _ ((embedNe i).trans_eq terminal.symm) different (terminal.symm ▸ overlaps)
      exact nestAlong path i port rfl embedLast
    · refine Or.inl fun k side a b => ?_
      have free := exposure (cut k) (oldCut k) (cutSide k side)
      exact FinalCeilingOrdersInternal.freeInPrefix_aux ord inj (fun _ _ => stations) validPrefix before nested read length endVal
        prefixGeometry nestAlong port k (show GapExposesLink x h (embed port) (cut k) from embedLast.symm ▸ free) a b
    · obtain ⟨base, rfl⟩ := isPrefix q (older.trans_eq terminal)
      have inner := nestAlong reaches port base embedLast rfl
      refine Or.inr (Or.inr ⟨base, inner, ?_, ?_⟩)
      · intro i overlap
        rcases enclosing _ ((embedNe i).trans_eq terminal.symm) (terminal.symm ▸ overlap) with eq | path
        · exact Or.inl (Fin.ext (congrArg (fun p : Gap w => p.val) eq))
        · exact Or.inr (nestAlong path i base rfl rfl)
      · intro k side a b
        have relation := links (cut k) (oldCut k) (cutSide k side)
        rcases relation with ⟨⟨neL, neR⟩, equal⟩ | ⟨endL, ownR, aroundR⟩ | ⟨endR, ownL, aroundL⟩
        · rcases equal with ⟨portFree, baseFree⟩ | ⟨ray, sameHost⟩ | straddles
          · have atLeft : base ≠ k.castSucc := fun eq => neL ((congrArg embed eq).trans (left k))
            have atRight : base ≠ k.succ := fun eq => neR ((congrArg embed eq).trans (right k))
            let e := link v.get k b
            have ne₁ : (before.wallRank e.1).val ≠ (before.wallRank (a, base)).val :=
              fun eq => atLeft.symm (congrArg Prod.snd (before.distinct (Fin.ext eq)))
            have ne₂ : (before.wallRank e.2).val ≠ (before.wallRank (a, base)).val :=
              fun eq => atRight.symm (congrArg Prod.snd (before.distinct (Fin.ext eq)))
            exact (betweenOuterSlot_iff_of_ne a ne₁ ne₂).trans
              (iff_of_false
                (FinalCeilingOrdersInternal.freeInPrefix_aux ord inj (fun _ _ => stations) validPrefix before nested read length endVal
                  prefixGeometry nestAlong base k baseFree a b)
                (FinalCeilingOrdersInternal.freeInPrefix_aux ord inj (fun _ _ => stations) validPrefix before nested read length endVal
                  prefixGeometry nestAlong port k (show GapExposesLink x h (embed port) (cut k) from embedLast.symm ▸ portFree) a b))
          · rw [cutLabel k] at ray
            rcases sameHost with host | host
            · have fits := nestAlong host base k.castSucc rfl (left k)
              exact before.betweenOuterSlot_iff_at_ray_of_inside ray (Or.inl rfl)
                ⟨fits.1.trans inner.1, inner.2.trans fits.2⟩ fits a b
            · have fits := nestAlong host base k.succ rfl (right k)
              exact before.betweenOuterSlot_iff_at_ray_of_inside ray (Or.inr rfl)
                ⟨fits.1.trans inner.1, inner.2.trans fits.2⟩ fits a b
          · rcases straddles with ⟨l, r⟩ | ⟨l, r⟩
            · exact FinalCeilingOrdersInternal.betweenOuterSlot_of_band before inner true rfl rfl
                (nestAlong l k.castSucc port (left k) embedLast) (nestAlong r base k.succ rfl (right k)) a b
            · exact FinalCeilingOrdersInternal.betweenOuterSlot_of_band before inner false rfl rfl
                (nestAlong l k.succ port (right k) embedLast) (nestAlong r base k.castSucc rfl (left k)) a b
        · have eq : k.castSucc = base := Fin.ext (congrArg (fun p : Gap w => p.val) ((left k).trans endL.symm))
          exact FinalCeilingOrdersInternal.betweenOuterSlot_of_end before true eq rfl (nestAlong aroundR port k.succ embedLast (right k))
            (nestAlong ownR k.succ base (right k) rfl) a b
        · have eq : k.succ = base := Fin.ext (congrArg (fun p : Gap w => p.val) ((right k).trans endR.symm))
          exact FinalCeilingOrdersInternal.betweenOuterSlot_of_end before false rfl eq (nestAlong aroundL port k.castSucc embedLast (left k))
            (nestAlong ownL k.castSucc base (left k) rfl) a b
  have letters : (fun i : Fin v.length => w.get (i.castSucc.cast length)) = v.get := funext cutLabel
  have west := (highest_column_incident_turns order highest).1 turn terminal
  have terminalLetter : (Fin.last v.length).cast length = turn := Fin.ext (by
    have both := congrArg Fin.val embedLast
    simpa only [embedVal, Fin.val_last, Fin.val_castSucc, Fin.val_cast] using both)
  obtain ⟨full, compare, preserves⟩ := FinalCeilingOrdersInternal.wordBefore_aux before needs attachPrefix length w.get letters (terminalLetter.symm ▸ west)
  refine ⟨full, fun p q low ov => ?_⟩
  have pOld : p ≠ g := by
    intro eq
    subst p
    have ne : q ≠ g := by
      intro eq
      rw [eq] at low
      exact (lt_irrefl _) low
    exact low.not_gt (highest _ ne)
  obtain ⟨a, rfl⟩ := isPrefix p pOld
  by_cases qRoot : q = g
  · subst q
    exact preserves a ov
  · obtain ⟨b, rfl⟩ := isPrefix q qRoot
    have inside := orderPreserved low ov
    exact ⟨(compare (false, b) (false, a)).mpr inside.1,
      (compare (true, a) (true, b)).mpr inside.2⟩

/-- Insert a highest final turn using its port, an exposed page, or an enclosing anchor. -/
theorem exists_layout_of_final_gap_of_attachment_or_anchor {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (attach : ((∀ p : Gap w, p ≠ turn.succ → p ≠ turn.castSucc → GapOverlap x p turn.succ →
      Rising x h p turn.castSucc) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.castSucc k) ∨
      EndpointCeilingAnchor x h turn turn.succ turn.castSucc)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_final_gap_of_attachment_anchor_or_turn order injective checked terminal highest unmarked
    (Or.inl attach) smaller first

/-- A highest final turn extends an exposed prefix or attaches beside its terminal walls. -/
theorem exists_layout_of_final_gap_of_attachment {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (attach : (∀ p : Gap w, p ≠ turn.succ → p ≠ turn.castSucc → GapOverlap x p turn.succ →
      Rising x h p turn.castSucc) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.castSucc k)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_final_gap_of_attachment_or_anchor order injective checked terminal highest unmarked
    (Or.inl attach) smaller first

/-- A highest final turn can be reinserted when every gap it overlaps
already has to nest inside its attaching gap in the shorter drawing. -/
theorem exists_layout_of_final_gap_with_rising_paths_to_attachment {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (paths : ∀ p : Gap w, p ≠ turn.succ → p ≠ turn.castSucc → GapOverlap x p turn.succ →
      Rising x h p turn.castSucc)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_final_gap_of_attachment order injective checked terminal highest unmarked
    (Or.inl paths) smaller first

end MapFolding.ComponentAssembly
