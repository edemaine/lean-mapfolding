import MapFolding.CeilingCutInduction

/-! Transport gap geometry, overlap components and partial wall orders
along a reversal of the centerline traversal. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction} {columns : Finset (Column n)}

@[simp] private theorem mem_reversed_columns (p : Column n) :
    p.rev ∈ columns.map Fin.revPerm.toEmbedding ↔ p ∈ columns := by
  constructor
  · intro h
    obtain ⟨q,qm,eq⟩ := Finset.mem_map.mp h
    change q.rev = p.rev at eq
    exact (Fin.rev_injective eq) ▸ qm
  · intro h
    exact Finset.mem_map.mpr ⟨p,h,rfl⟩

private theorem retained_reversed {j : Fin n} (kept : RetainedCut columns j) :
    RetainedCut (columns.map Fin.revPerm.toEmbedding) j.rev := by
  simpa only [RetainedCut,← Fin.rev_succ,← Fin.rev_castSucc,mem_reversed_columns] using kept.symm

private theorem reverse_parity_of_eq {j k : Fin n} (same : j.val % 2 = k.val % 2) :
    j.rev.val % 2 = k.rev.val % 2 := by
  have hj := j.isLt
  have hk := k.isLt
  simp only [Fin.val_rev]
  omega

/-- Pull back a partial wall order from the reversed word and reverse
the indices without changing the wall coordinates. -/
def PartialWallOrder.ofReversed
    (order : PartialWallOrder (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn)
      (columns.map Fin.revPerm.toEmbedding)) : PartialWallOrder first word columns where
  coord p := order.coord (p.1,p.2.rev)
  distinct := by
    intro p pm q qm eq
    have same : (p.1,p.2.rev) = (q.1,q.2.rev) :=
      order.distinct (x₁ := (p.1,p.2.rev)) (x₂ := (q.1,q.2.rev))
        ((mem_reversed_columns p.2).mpr pm) ((mem_reversed_columns q.2).mpr qm) eq
    have first : p.1 = q.1 := (Prod.mk.inj same).1
    have second : p.2 = q.2 := Fin.rev_injective (Prod.mk.inj same).2
    exact Prod.ext first second
  ordered p pm := order.ordered p.rev ((mem_reversed_columns p).mpr pm)
  laminar pm qm ne := order.laminar ((mem_reversed_columns _).mpr pm)
    ((mem_reversed_columns _).mpr qm) (Fin.rev_injective.ne ne)
  step := by
    intro j kept
    have reversed := order.step j.rev (retained_reversed kept)
    change TunnelStep (word j.rev.rev).reverseTurn
      (tunnelPhase (tunnelPhase first word (Fin.last n)) (fun k => (word k.rev).reverseTurn) j.rev.castSucc)
      (coordinateInterval order.coord j.rev.castSucc) (coordinateInterval order.coord j.rev.succ) at reversed
    rw [phase_reverse,Fin.rev_castSucc,Fin.rev_rev,tunnelPhase_succ] at reversed
    change TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (coordinateInterval order.coord j.castSucc.rev) (coordinateInterval order.coord j.succ.rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    cases kind : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
      simpa [kind,phase,Junction.reverseTurn,Junction.switchWalls,TunnelStep] using reversed
  links := by
    intro j k hj hk ne same a b
    have old := order.links j.rev k.rev (retained_reversed hj) (retained_reversed hk)
      (Fin.rev_injective.ne ne) (reverse_parity_of_eq same)
      (a ^^ (word j).switchWalls) (b ^^ (word k).switchWalls)
    simp only [linkCrosses,link,Fin.rev_rev,Junction.switchWalls_reverseTurn,Fin.rev_castSucc,Fin.rev_succ,
      Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Alternates,min_comm,max_comm] at old ⊢
    exact old

/-- Exposure on a folded side is preserved by reversing a partial
order and the cut index that selects the side. -/
theorem PartialWallOrder.exposed_ofReversed
    (order : PartialWallOrder (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn)
      (columns.map Fin.revPerm.toEmbedding)) {j : Fin n} {p : Wall n}
    (exposed : order.Exposed (j.rev.val % 2) (p.1,p.2.rev)) :
    order.ofReversed.Exposed (j.val % 2) p := by
  intro k kept same b
  have old := exposed k.rev (retained_reversed kept) (reverse_parity_of_eq same) (b ^^ (word k).switchWalls)
  simp only [link,Fin.rev_rev,Junction.switchWalls_reverseTurn,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,
    PartialWallOrder.ofReversed,Fin.rev_castSucc,Fin.rev_succ,BetweenWalls] at old ⊢
  simpa only [or_comm] using old

/-- Reversal of indices between equal-length words. -/
def reverseIndex {m n : Nat} (length : m = n) : Fin n ≃ Fin m :=
  Fin.revPerm.trans (finCongr length.symm)

@[simp] theorem reverseIndex_val {m n : Nat} (length : m = n) (p : Fin n) :
    (reverseIndex length p).val = n - (p.val + 1) := by
  change p.rev.val = _
  exact Fin.val_rev p

theorem reverseIndex_castSucc {m n : Nat} (length : m = n) (j : Fin n) :
    reverseIndex (congrArg (·+1) length) j.castSucc = (reverseIndex length j).succ := by
  subst m
  exact Fin.rev_castSucc j

theorem reverseIndex_succ {m n : Nat} (length : m = n) (j : Fin n) :
    reverseIndex (congrArg (·+1) length) j.succ = (reverseIndex length j).castSucc := by
  subst m
  exact Fin.rev_succ j

/-- Pull back an order from a reversed word presented with a different
length expression. -/
theorem PartialWallOrder.exists_of_reversed_read {m : Nat} (length : m = n)
    {reversed : Fin m → Junction} {retained : Finset (Column m)}
    (letters : ∀ j : Fin n, reversed (reverseIndex length j) = (word j).reverseTurn)
    (image : columns.map (reverseIndex (congrArg (·+1) length)).toEmbedding = retained)
    (order : PartialWallOrder (tunnelPhase first word (Fin.last n)) reversed retained) :
    ∃ out : PartialWallOrder first word columns,
      (∀ p : Wall n, out.coord p = order.coord (p.1,reverseIndex (congrArg (·+1) length) p.2)) ∧
      ∀ (j : Fin n) (p : Wall n),
        order.Exposed ((reverseIndex length j).val % 2) (p.1,reverseIndex (congrArg (·+1) length) p.2) →
        out.Exposed (j.val % 2) p := by
  subst m
  have read : reversed = (fun j : Fin n => (word j.rev).reverseTurn) := by
    funext j
    have same := letters j.rev
    simpa only [reverseIndex,Equiv.trans_apply,Fin.revPerm_apply,finCongr_apply,Fin.cast_refl,Fin.rev_rev,id] using same
  subst reversed
  subst retained
  exact ⟨order.ofReversed,fun _ => rfl,fun _ _ => order.exposed_ofReversed⟩

end MapFolding.TunnelInsertion

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly TunnelInsertion

/-- Traversal reversal transports the run list and indexed gaps,
preserving heights and possibly reflecting the coordinates. -/
theorem exists_indexed_reversal_geometry_with_runs
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail) :
    ∃ (pre : List Run) (last : Run) (bound : Nat) (mirror : Bool)
      (xs : WordPoint (RayDiagram.word (pre ++ [last])) → Nat)
      (hs : RunIndex (RayDiagram.word (pre ++ [last])) → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
      (e : Gap word ≃ Gap (RayDiagram.word (pre ++ [last])))
      (points : WordPoint word ≃ WordPoint (RayDiagram.word (pre ++ [last]))),
      check (drawWord xs hs) = true ∧ drawWord xs hs = pre ++ [last] ∧
      pre ++ [last] = reverseRuns (head :: tail) bound mirror ∧
      RayDiagram.word (pre ++ [last]) = reverseWord word ∧
      (last.marks = [] ↔ head.marks = []) ∧
      (∀ p : Gap word, (e p).val = word.length - p.val) ∧
      (∀ p : WordPoint word, (points p).val = word.length + 1 - p.val ∧
        xs (points p) = if mirror then bound - x p else x p) ∧
      ∀ p : Gap word,
        (gapSegment ord inj (e p)).height = (gapSegment order injective p).height ∧
        let a := gapSegment order injective p
        let b := gapSegment ord inj (e p)
        a.left ≤ bound ∧ a.right ≤ bound ∧
        (b.left,b.right) = if mirror then (bound - a.right,bound - a.left) else (a.left,a.right) := by
  have full : check (head :: tail) = true := drawing ▸ checked
  obtain ⟨pre,last,bound,mirror,valid,reversed,read,marks,within,data⟩ :=
    exists_check_reverseRuns_with_traversalData full
  let short := RayDiagram.word (pre ++ [last])
  have readInput : RayDiagram.word (head :: tail) = word := by rw [← drawing,word_drawWord_of_order order]
  have readShort : short = reverseWord word := read.trans (congrArg reverseWord readInput)
  have length : short.length = word.length := by rw [readShort]; simp
  obtain ⟨xs,hs,ord,inj,_,output⟩ := exists_indexed_drawing_of_check valid
  let e : Gap word ≃ Gap short := Fin.revPerm.trans (finCongr (congrArg (·+1) length.symm))
  have idx (p : Gap word) : (e p).val = word.length - p.val := by
    change p.rev.val = word.length - p.val
    rw [Fin.val_rev]
    omega
  have atIndex (p : Gap word) : (word.length - (e p).val) = p.val := by
    rw [idx]
    have := p.isLt
    omega
  have atColumn {runs : List Run} (ok : check runs = true) (p : Gap (RayDiagram.word runs)) :
      ((Segment.all runs).map (fun s => (s.height,s.traversalEndpoints)))[p.val]? =
        some ((Segment.ofColumn ok p).height,(Segment.ofColumn ok p).traversalEndpoints) := by
    have nonempty : runs ≠ [] := by
      intro eq
      simp [eq,check,simpleCenterline] at ok
    have bound : p.val < (Segment.all runs).length := by
      rw [Segment.all_length nonempty]
      exact p.isLt
    rw [List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  have castData {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      let t := cast (congrArg Segment eq) s
      (t.height,t.traversalEndpoints) = (s.height,s.traversalEndpoints) := by cases eq; rfl
  have fromInput (p : Gap word) :
      ((Segment.all (head :: tail)).map (fun s => (s.height,s.traversalEndpoints)))[p.val]? =
        some ((gapSegment order injective p).height,(gapSegment order injective p).traversalEndpoints) := by
    let q : Gap (RayDiagram.word (head :: tail)) := Fin.cast (congrArg (fun w => w.length+1) readInput.symm) p
    have eq := CeilingCut.cast_gapSegment_eq_ofColumn order injective full drawing p
    change cast (congrArg Segment drawing) (gapSegment order injective p) = Segment.ofColumn full q at eq
    have dat := castData drawing (gapSegment order injective p)
    rw [eq] at dat
    exact (atColumn full q).trans (congrArg some dat)
  have fromOutput (q : Gap short) :
      ((Segment.all (pre ++ [last])).map (fun s => (s.height,s.traversalEndpoints)))[q.val]? =
        some ((gapSegment ord inj q).height,(gapSegment ord inj q).traversalEndpoints) := by
    have eq := CeilingCut.cast_gapSegment_eq_ofColumn ord inj valid output q
    have dat := castData output (gapSegment ord inj q)
    rw [eq] at dat
    exact (atColumn valid q).trans (congrArg some dat)
  let points : WordPoint word ≃ WordPoint short :=
    Fin.revPerm.trans (finCongr (congrArg (·+2) length.symm))
  have pointIndex (p : WordPoint word) : (points p).val = word.length + 1 - p.val := by
    change p.rev.val = word.length + 1 - p.val
    rw [Fin.val_rev]
    omega
  have mappedData (p : Gap word) :
      let a := gapSegment order injective p
      let b := gapSegment ord inj (e p)
      (b.height,b.traversalEndpoints) =
        (a.height,(if mirror then bound-a.traversalEndpoints.2 else a.traversalEndpoints.2),
          (if mirror then bound-a.traversalEndpoints.1 else a.traversalEndpoints.1)) := by
    let a := gapSegment order injective p
    let b := gapSegment ord inj (e p)
    have tuple := congrArg (fun vs : List (Nat × Nat × Nat) => vs[(e p).val]?) data
    have len : (Segment.all (head :: tail)).length = word.length + 1 :=
      (Segment.all_length (by simp)).trans (congrArg (fun w => w.length + 1) readInput)
    have indexBound : (e p).val < (Segment.all (head :: tail)).length := by rw [len,← length]; exact (e p).isLt
    rw [fromOutput,List.getElem?_reverse (by simpa only [List.length_map] using indexBound),
      List.length_map,List.length_map,len,Nat.add_sub_cancel,atIndex,List.getElem?_map,fromInput] at tuple
    have agree := Option.some.inj tuple
    change (b.height,b.traversalEndpoints) =
      (a.height,(if mirror then bound-a.traversalEndpoints.2 else a.traversalEndpoints.2),
        (if mirror then bound-a.traversalEndpoints.1 else a.traversalEndpoints.1)) at agree
    exact agree
  have mappedPoint (p : WordPoint word) : xs (points p) = if mirror then bound - x p else x p := by
    have endpoints (q : Gap word) :
        xs (e q).castSucc = (if mirror then bound - x q.succ else x q.succ) ∧
        xs (e q).succ = (if mirror then bound - x q.castSucc else x q.castSucc) := by
      have entries : (gapSegment ord inj (e q)).traversalEndpoints =
          ((if mirror then bound - (gapSegment order injective q).traversalEndpoints.2
            else (gapSegment order injective q).traversalEndpoints.2),
          (if mirror then bound - (gapSegment order injective q).traversalEndpoints.1
            else (gapSegment order injective q).traversalEndpoints.1)) := congrArg Prod.snd (mappedData q)
      rw [gapSegment_traversalEndpoints ord inj (output.symm ▸ valid),
        gapSegment_traversalEndpoints order injective checked] at entries
      exact ⟨congrArg Prod.fst entries,congrArg Prod.snd entries⟩
    by_cases finish : p.val = word.length + 1
    · let q := Fin.last word.length
      have here : p = q.succ := Fin.ext finish
      have eq : points p = (e q).castSucc := by
        apply Fin.ext
        rw [pointIndex,Fin.val_castSucc,idx]
        change word.length+1-p.val = word.length-word.length
        omega
      exact eq.symm ▸ (here.symm ▸ (endpoints q).1)
    · let q : Gap word := ⟨p.val,by have := p.isLt; omega⟩
      have here : p = q.castSucc := Fin.ext rfl
      have eq : points p = (e q).succ := by
        apply Fin.ext
        simp only [pointIndex,Fin.val_succ,idx]
        change word.length + 1 - p.val = word.length - p.val + 1
        have := q.isLt
        change p.val < word.length + 1 at this
        omega
      exact eq.symm ▸ (here.symm ▸ (endpoints q).2)
  refine ⟨pre,last,bound,mirror,xs,hs,ord,inj,e,points,output.symm ▸ valid,output,reversed,readShort,marks,
    idx,fun p => ⟨pointIndex p,mappedPoint p⟩,?_⟩
  intro p
  let a := gapSegment order injective p
  let b := gapSegment ord inj (e p)
  have agree := mappedData p
  have bounded : a.left ≤ bound ∧ a.right ≤ bound := by
    obtain ⟨left,right⟩ := Run.segment_endpoints_mem a.segmentMem
    have mem : a.run ∈ head :: tail := drawing ▸ a.runMem
    exact ⟨within a.run mem _ left,within a.run mem _ right⟩
  refine ⟨congrArg Prod.fst agree,bounded.1,bounded.2,?_⟩
  have minmax {runs : List Run} (ok : check runs = true) (s : Segment runs) :
      min s.traversalEndpoints.1 s.traversalEndpoints.2 = s.left ∧
      max s.traversalEndpoints.1 s.traversalEndpoints.2 = s.right := by
    have wid := (s.nonempty ok).le
    cases dir : s.run.forward <;> simp [traversalEndpoints,dir,min_eq_left wid,max_eq_right wid,
      min_eq_right wid,max_eq_left wid]
  have aEnds := minmax checked a
  have bEnds := minmax (output.symm ▸ valid) b
  have pts : b.traversalEndpoints = (if mirror then bound-a.traversalEndpoints.2 else a.traversalEndpoints.2,
      if mirror then bound-a.traversalEndpoints.1 else a.traversalEndpoints.1) := congrArg Prod.snd agree
  rw [pts] at bEnds
  cases mirror
  · simp only [Bool.false_eq_true,ite_false] at bEnds ⊢
    rw [min_comm,max_comm,aEnds.1,aEnds.2] at bEnds
    exact Prod.ext bEnds.1.symm bEnds.2.symm
  · simp only [ite_true] at bEnds ⊢
    have width := a.nonempty checked
    obtain ⟨lo,hi⟩ := bounded
    cases dir : a.run.forward <;> simp only [traversalEndpoints,dir,Bool.false_eq_true,ite_false,ite_true] at bEnds
    all_goals
      have le : bound-a.right ≤ bound-a.left := by omega
      simp only [min_eq_left le,max_eq_right le,min_eq_right le,max_eq_left le] at bEnds
      exact Prod.ext bEnds.1.symm bEnds.2.symm

/-- Traversal reversal transports indexed gaps, preserving heights and
possibly reflecting their coordinates. -/
theorem exists_indexed_reversal_geometry
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail) :
    ∃ (pre : List Run) (last : Run) (bound : Nat) (mirror : Bool)
      (xs : WordPoint (RayDiagram.word (pre ++ [last])) → Nat)
      (hs : RunIndex (RayDiagram.word (pre ++ [last])) → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
      (e : Gap word ≃ Gap (RayDiagram.word (pre ++ [last])))
      (points : WordPoint word ≃ WordPoint (RayDiagram.word (pre ++ [last]))),
      check (drawWord xs hs) = true ∧ drawWord xs hs = pre ++ [last] ∧
      RayDiagram.word (pre ++ [last]) = reverseWord word ∧
      (last.marks = [] ↔ head.marks = []) ∧
      (∀ p : Gap word, (e p).val = word.length - p.val) ∧
      (∀ p : WordPoint word, (points p).val = word.length + 1 - p.val ∧
        xs (points p) = if mirror then bound - x p else x p) ∧
      ∀ p : Gap word,
        (gapSegment ord inj (e p)).height = (gapSegment order injective p).height ∧
        let a := gapSegment order injective p
        let b := gapSegment ord inj (e p)
        a.left ≤ bound ∧ a.right ≤ bound ∧
        (b.left,b.right) = if mirror then (bound - a.right,bound - a.left) else (a.left,a.right) := by
  obtain ⟨pre,last,bound,mirror,xs,hs,ord,inj,e,points,valid,output,_,read,marks,index,pointData,gaps⟩ :=
    exists_indexed_reversal_geometry_with_runs order injective checked drawing
  exact ⟨pre,last,bound,mirror,xs,hs,ord,inj,e,points,valid,output,read,marks,index,pointData,gaps⟩

set_option maxHeartbeats 800000 in
/-- Reversal preserves maximality and transports the folded sides of
the two extremes of every overlap component. -/
theorem reversed_gap_span_parity
    {word short : List Junction} {x : WordPoint word → Nat} {xs : WordPoint short → Nat}
    {height : RunIndex word → Nat} {hs : RunIndex short → Nat}
    {order : WordDrawingOrder x height} {ord : WordDrawingOrder xs hs}
    {injective : Function.Injective height} {inj : Function.Injective hs}
    (g : Gap word) (e : Gap word ≃ Gap short) (points : WordPoint word ≃ WordPoint short)
    (bound : Nat) (mirror : Bool)
    (pointData : ∀ p : WordPoint word, (points p).val = word.length + 1 - p.val ∧
      xs (points p) = if mirror then bound - x p else x p)
    (gapData : ∀ p : Gap word,
      (gapSegment ord inj (e p)).height = (gapSegment order injective p).height ∧
      let a := gapSegment order injective p
      let b := gapSegment ord inj (e p)
      a.left ≤ bound ∧ a.right ≤ bound ∧
      (b.left,b.right) = if mirror then (bound-a.right,bound-a.left) else (a.left,a.right)) :
    ((gapSegment order injective g).IsTop → (gapSegment ord inj (e g)).IsTop) ∧
    ((gapSegment ord inj (e g)).SpanSidesOpposite → (gapSegment order injective g).SpanSidesOpposite) ∧
    ((gapSegment ord inj (e g)).spanLeft =
      if mirror then bound - (gapSegment order injective g).spanRight else (gapSegment order injective g).spanLeft) ∧
    ((gapSegment ord inj (e g)).spanRight =
      if mirror then bound - (gapSegment order injective g).spanLeft else (gapSegment order injective g).spanRight) ∧
    ∀ p q : Gap word,
      ((gapSegment ord inj (e p)).Overlaps (gapSegment ord inj (e q)) ↔
        (gapSegment order injective p).Overlaps (gapSegment order injective q)) ∧
      ((gapSegment ord inj (e p)).Within (gapSegment ord inj (e q)) ↔
        (gapSegment order injective p).Within (gapSegment order injective q)) := by
  let left := Equiv.ofBijective (gapSegment order injective) (gapSegment_bijective order injective)
  let right := Equiv.ofBijective (gapSegment ord inj) (gapSegment_bijective ord inj)
  let f := left.symm.trans (e.trans right)
  let root := gapSegment order injective g
  have applyGap (p : Gap word) : f (gapSegment order injective p) = gapSegment ord inj (e p) := by
    change f (left p) = right (e p)
    simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply]
  have geometry (s : Segment (drawWord x height)) : (f s).height = s.height ∧
      s.left ≤ bound ∧ s.right ≤ bound ∧
      ((f s).left,(f s).right) = if mirror then (bound-s.right,bound-s.left) else (s.left,s.right) := by
    obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 s
    rw [applyGap]
    exact gapData p
  have overlaps (s t : Segment (drawWord x height)) : (f s).Overlaps (f t) ↔ s.Overlaps t := by
    obtain ⟨_,sl,sr,sd⟩ := geometry s
    obtain ⟨_,tl,tr,td⟩ := geometry t
    unfold Overlaps
    cases mirror <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at sd td <;> omega
  have contains (s t : Segment (drawWord x height)) : (f s).Within (f t) ↔ s.Within t := by
    have edge (h : Nat) (a b : Segment (drawWord x height)) :
        (f a).OverlapsBelow h (f b) ↔ a.OverlapsBelow h b := by
      simp only [OverlapsBelow,(geometry a).1,(geometry b).1,overlaps]
    simp only [Within,ConnectedBelow,(geometry s).1,(geometry t).1]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · intro path
      have back (a b : Segment (drawWord xs hs)) (step : a.OverlapsBelow t.height b) :
          (f.symm a).OverlapsBelow t.height (f.symm b) :=
        (edge t.height _ _).mp (by simpa only [Equiv.apply_symm_apply] using step)
      simpa only [Function.onFun,Equiv.symm_apply_apply] using
        Relation.ReflTransGen.lift f.symm (fun {_ _} step => back _ _ step) (f s) (f t) path
    · intro path
      exact Relation.ReflTransGen.lift f (fun {_ _} step => (edge t.height _ _).mpr step) s t path
  have spans :
      (f root).spanLeft = (if mirror then bound-root.spanRight else root.spanLeft) ∧
      (f root).spanRight = (if mirror then bound-root.spanLeft else root.spanRight) := by
    obtain ⟨sl,slIn,slEdge⟩ := root.spanLeft_attained
    obtain ⟨sr,srIn,srEdge⟩ := root.spanRight_attained
    have rootLeft : root.spanLeft ≤ bound := slEdge ▸ (geometry sl).2.1
    have rootRight : root.spanRight ≤ bound := srEdge ▸ (geometry sr).2.2.1
    have extremes (s : Segment (drawWord x height)) (inside : s.Within root) :
        (if mirror then bound-root.spanRight else root.spanLeft) ≤ (f s).left ∧
        (f s).right ≤ (if mirror then bound-root.spanLeft else root.spanRight) := by
      have box := span_bounds inside
      obtain ⟨_,left,right,edges⟩ := geometry s
      cases mirror <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at edges ⊢ <;> omega
    have spanLeft : (f root).spanLeft = if mirror then bound-root.spanRight else root.spanLeft := by
      apply le_antisymm
      · cases m : mirror
        · have eq : (f sl).left = root.spanLeft := by
            simpa only [m,Bool.false_eq_true,ite_false,Prod.fst,slEdge] using
              congrArg Prod.fst (geometry sl).2.2.2
          exact ((span_bounds ((contains sl root).mpr slIn)).1).trans_eq eq
        · have eq : (f sr).left = bound - root.spanRight := by
            simpa only [m,ite_true,Prod.fst,srEdge] using congrArg Prod.fst (geometry sr).2.2.2
          exact ((span_bounds ((contains sr root).mpr srIn)).1).trans_eq eq
      · obtain ⟨t,inside,edge⟩ := (f root).spanLeft_attained
        obtain ⟨s,rfl⟩ := f.surjective t
        exact (extremes s ((contains s root).mp inside)).1.trans_eq edge
    have spanRight : (f root).spanRight = if mirror then bound-root.spanLeft else root.spanRight := by
      apply le_antisymm
      · obtain ⟨t,inside,edge⟩ := (f root).spanRight_attained
        obtain ⟨s,rfl⟩ := f.surjective t
        exact edge.symm.trans_le (extremes s ((contains s root).mp inside)).2
      · cases m : mirror
        · have eq : (f sr).right = root.spanRight := by
            simpa only [m,Bool.false_eq_true,ite_false,Prod.snd,srEdge] using
              congrArg Prod.snd (geometry sr).2.2.2
          exact eq.symm.trans_le (span_bounds ((contains sr root).mpr srIn)).2
        · have eq : (f sl).right = bound - root.spanLeft := by
            simpa only [m,ite_true,Prod.snd,slEdge] using congrArg Prod.snd (geometry sl).2.2.2
          exact eq.symm.trans_le (span_bounds ((contains sl root).mpr slIn)).2
    exact ⟨spanLeft,spanRight⟩
  have atRoot : f root = gapSegment ord inj (e g) := applyGap g
  rw [← atRoot]
  refine ⟨?_,?_,spans.1,spans.2,?_⟩
  · intro top t under
    obtain ⟨s,rfl⟩ := f.surjective t
    exact congrArg f (top s ((contains root s).mp under))
  · intro parity a b atA atB
    obtain ⟨spanLeft,spanRight⟩ := spans
    have aIndex := (pointData a).1
    have bIndex := (pointData b).1
    have aBound := a.isLt
    have bBound := b.isLt
    have aPos := (pointData a).2
    have bPos := (pointData b).2
    cases mirror
    · have impossible := parity (points a) (points b)
        (by simpa only [Bool.false_eq_true,ite_false,spanLeft,atA] using aPos)
        (by simpa only [Bool.false_eq_true,ite_false,spanRight,atB] using bPos)
      omega
    · have impossible := parity (points b) (points a)
        (by simpa only [ite_true,spanLeft,atB] using bPos)
        (by simpa only [ite_true,spanRight,atA] using aPos)
      omega

  · intro p q
    rw [← applyGap p,← applyGap q]
    exact ⟨overlaps _ _,contains _ _⟩

/-- Coverage, which concerns unit intervals, reverses along with
the abscissas of the gaps. -/
theorem gapCovered_of_reversal_geometry
    {word short : List Junction} {x : WordPoint word → Nat} {xs : WordPoint short → Nat}
    {height : RunIndex word → Nat} {hs : RunIndex short → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
    (g : Gap word) (e : Gap word → Gap short) (bound : Nat) (mirror : Bool)
    (gapData : ∀ p : Gap word,
      (gapSegment ord inj (e p)).height = (gapSegment order injective p).height ∧
      let a := gapSegment order injective p
      let b := gapSegment ord inj (e p)
      a.left ≤ bound ∧ a.right ≤ bound ∧
      (b.left,b.right) = if mirror then (bound-a.right,bound-a.left) else (a.left,a.right))
    (covered : GapCovered x height g) :
    GapCovered xs hs (e g) := by
  let seg := gapSegment order injective
  let small := gapSegment ord inj
  intro p lo hi
  change (small (e g)).left ≤ xs p at lo
  change xs p < (small (e g)).right at hi
  obtain ⟨gLevel,gLeft,gRight,gEdges⟩ := gapData g
  change (seg g).left ≤ bound at gLeft
  change (seg g).right ≤ bound at gRight
  change ((small (e g)).left,(small (e g)).right) =
    (if mirror then (bound-(seg g).right,bound-(seg g).left) else ((seg g).left,(seg g).right)) at gEdges
  let t := if mirror then bound - xs p - 1 else xs p
  have loOld : (seg g).left ≤ t := by
    cases mirror <;> simp only [t,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at gEdges ⊢ <;> omega
  have hiOld : t < (seg g).right := by
    cases mirror <;> simp only [t,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at gEdges ⊢ <;> omega
  obtain ⟨q,low,left,right⟩ := exists_lower_gap_covering order injective covered (t := t) loOld hiOld
  obtain ⟨qLevel,qLeft,qRight,qEdges⟩ := gapData q
  change (seg q).left ≤ bound at qLeft
  change (seg q).right ≤ bound at qRight
  change ((small (e q)).left,(small (e q)).right) =
    (if mirror then (bound-(seg q).right,bound-(seg q).left) else ((seg q).left,(seg q).right)) at qEdges
  have below : (small (e q)).height < (small (e g)).height := by
    rw [qLevel,gLevel]
    simpa only [seg,Segment.height,gapSegment_height] using low
  change (seg q).left ≤ t at left
  change t < (seg q).right at right
  have lower : (small (e q)).left ≤ xs p := by
    cases mirror <;> simp only [t,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at gEdges qEdges left right ⊢ <;> omega
  have upper : xs p < (small (e q)).right := by
    cases mirror <;> simp only [t,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at gEdges qEdges left right ⊢ <;> omega
  have run := Horizontal.gap_in_run_span_of_gaps ord.gaps (e q)
  exact ⟨e q,by simpa only [small,Segment.height,gapSegment_height] using below,
    run.1.trans lower,upper.trans_le run.2⟩

/-- Coverage, which concerns unit intervals, reverses along with
the abscissas of the gaps. -/
theorem gapCovered_iff_of_reversal_geometry
    {word short : List Junction} {x : WordPoint word → Nat} {xs : WordPoint short → Nat}
    {height : RunIndex word → Nat} {hs : RunIndex short → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
    (g : Gap word) (e : Gap word ≃ Gap short) (bound : Nat) (mirror : Bool)
    (gapData : ∀ p : Gap word,
      (gapSegment ord inj (e p)).height = (gapSegment order injective p).height ∧
      let a := gapSegment order injective p
      let b := gapSegment ord inj (e p)
      a.left ≤ bound ∧ a.right ≤ bound ∧
      (b.left,b.right) = if mirror then (bound-a.right,bound-a.left) else (a.left,a.right))
    : GapCovered xs hs (e g) ↔ GapCovered x height g := by
  let seg := gapSegment order injective
  let small := gapSegment ord inj
  constructor
  · intro covered
    have reverseData (q : Gap short) :
        (seg (e.symm q)).height = (small q).height ∧
        (small q).left ≤ bound ∧ (small q).right ≤ bound ∧
        ((seg (e.symm q)).left,(seg (e.symm q)).right) =
          if mirror then (bound-(small q).right,bound-(small q).left) else ((small q).left,(small q).right) := by
      obtain ⟨p,rfl⟩ := e.surjective q
      obtain ⟨level,left,right,edges⟩ := gapData p
      rw [Equiv.symm_apply_apply]
      change (seg p).left ≤ bound at left
      change (seg p).right ≤ bound at right
      refine ⟨level.symm,?_⟩
      change ((small (e p)).left,(small (e p)).right) =
        (if mirror then (bound-(seg p).right,bound-(seg p).left) else ((seg p).left,(seg p).right)) at edges
      cases mirror <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at edges ⊢ <;> omega
    simpa only [Equiv.symm_apply_apply] using
      gapCovered_of_reversal_geometry ord inj order injective (e g) e.symm bound mirror reverseData covered
  · exact gapCovered_of_reversal_geometry order injective ord inj g e bound mirror gapData

/-- A gap maximal below a ceiling remains the root of its lower
component after reversing the drawing. -/
theorem reversed_lower_component_at_root
    {word short : List Junction} {x : WordPoint word → Nat} {xs : WordPoint short → Nat}
    {height : RunIndex word → Nat} {hs : RunIndex short → Nat}
    {order : WordDrawingOrder x height} {ord : WordDrawingOrder xs hs}
    {injective : Function.Injective height} {inj : Function.Injective hs}
    (valid : check (drawWord xs hs) = true)
    (e : Gap word ≃ Gap short) {p g : Gap word} {rg : Gap short} (atRoof : e g = rg)
    (level : ∀ q, (gapSegment ord inj (e q)).height = (gapSegment order injective q).height)
    (preserves : ∀ a b, (gapSegment ord inj (e a)).Within (gapSegment ord inj (e b)) ↔
      (gapSegment order injective a).Within (gapSegment order injective b))
    (low : (gapSegment order injective p).height < (gapSegment order injective g).height)
    (under : (gapSegment order injective p).Within (gapSegment order injective g))
    (maximal : ∀ q, (gapSegment order injective p).Within (gapSegment order injective q) →
      (gapSegment order injective q).height < (gapSegment order injective g).height →
      gapSegment order injective p = gapSegment order injective q) :
    ∃ lower : LowerComponent (gapSegment ord inj rg),
      gapSegment ord inj (e p) = lower.val.ofBelowHeight ∧
      lower.val.ofBelowHeight.Within (gapSegment ord inj rg) := by
  let rev := gapSegment ord inj
  have pBelow : (rev (e p)).height < (rev rg).height := by rw [← atRoof,level,level]; exact low
  obtain ⟨lower,withinLow⟩ := exists_top_belowHeight valid ((rev (e p)).toBelowHeight pBelow)
  have within : (rev (e p)).Within lower.val.ofBelowHeight := by
    simpa only [ofBelowHeight_toBelowHeight] using within_ofBelowHeight_iff.mpr withinLow
  obtain ⟨q,atQ⟩ := (gapSegment_bijective ord inj).2 lower.val.ofBelowHeight
  obtain ⟨r,rfl⟩ := e.surjective q
  have rBelow : (rev (e r)).height < (rev (e g)).height := by
    change (gapSegment ord inj (e r)).height < (rev (e g)).height
    rw [atQ,atRoof]
    exact (mem_belowHeight.mp lower.val.runMem).2
  have pWithin := (preserves p r).mp (atQ.symm ▸ within)
  have pr := gapSegment_injective order injective (maximal r pWithin (by
    rw [← level r,← level g]
    exact rBelow))
  have root : rev (e p) = lower.val.ofBelowHeight := pr.symm ▸ atQ
  have roof : (rev (e p)).Within (rev rg) := atRoof ▸ (preserves p g).mpr under
  exact ⟨lower,root,root ▸ roof⟩


/-- The interior of every gap is carried to its reversed interior. -/
theorem inGap_iff_of_reversal_geometry
    {word short : List Junction} {x : WordPoint word → Nat} {xs : WordPoint short → Nat}
    {height : RunIndex word → Nat} {hs : RunIndex short → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
    (e : Gap word ≃ Gap short) (bound : Nat) (mirror : Bool)
    (gapData : ∀ p : Gap word,
      (gapSegment ord inj (e p)).height = (gapSegment order injective p).height ∧
      let a := gapSegment order injective p
      let b := gapSegment ord inj (e p)
      a.left ≤ bound ∧ a.right ≤ bound ∧
      (b.left,b.right) = if mirror then (bound-a.right,bound-a.left) else (a.left,a.right))
    {t : WordPoint word} {u : WordPoint short}
    (coord : xs u = if mirror then bound - x t else x t)
    (tBound : x t ≤ bound) (g : Gap word) :
    InGap xs u (e g) ↔ InGap x t g := by
  let a := gapSegment order injective g
  let b := gapSegment ord inj (e g)
  obtain ⟨_,left,right,edges⟩ := gapData g
  change a.left ≤ bound at left
  change a.right ≤ bound at right
  change (b.left,b.right) = (if mirror then (bound-a.right,bound-a.left) else (a.left,a.right)) at edges
  change (b.left < xs u ∧ xs u < b.right) ↔ (a.left < x t ∧ x t < a.right)
  cases mirror <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at edges coord <;> omega

end MapFolding.ComponentAssembly
