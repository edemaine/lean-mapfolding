import MapFolding.CapPrefix
import MapFolding.RayChainAssembly
import MapFolding.RayChainBand

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayChain StackAssembly TunnelInsertion TunnelWallOrder

/-- The suffix of a ray chain starting at the initial tunnel gives a
band for an east turn. The first contact of the suffix is on the page
opposite the added turn. -/
private theorem RayChainPartition.exists_cappedEastBand_of_suffix
    {word : List Junction} {first : Bool} {x : WordPoint word → Nat}
    {columns : Finset (Gap word)} {m : Nat} (chain : RayChainPartition first x columns m)
    (layout : TunnelWallOrder first word.get) (strip : EndOrder m chain.advance True False)
    (all : ∀ p, p ∈ columns ↔ p ≠ Fin.last word.length)
    (initial : (0 : Gap word) ∈ columns)
    (across : ∀ {p q : Wall word.length}, p.2 ∈ columns → q.2 ∈ columns →
      chain.index p.2 ≠ chain.index q.2 →
      ((layout.wallRank p).val < (layout.wallRank q).val ↔
        strip.rank (chain.index p.2).val < strip.rank (chain.index q.2).val))
    (root : ∀ p ∈ chain.part (chain.index 0), p ≠ 0 →
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank 0))
    (firstPage : (chain.phase + (chain.index 0).val) % 2 = 0)
    (suffixStart : ∀ i, (chain.index 0).val ≤ i → i < m → (i - (chain.index 0).val) % 2 = 1 →
      ¬ BetweenWalls (strip.rank i) (strip.rank (i+1)) (strip.rank (chain.index 0).val))
    (bandLookup : ∀ i j : Fin (m+1), i < chain.index 0 → chain.index 0 ≤ j →
      (strip.rank i.val < strip.rank j.val ↔ strip.rank i.val < strip.rank (chain.index 0).val))
    (capAttachesFirst : ∀ k : Fin word.length, k.succ = Fin.last word.length →
      chain.index k.castSucc = 0)
    (capPage : ∀ k : Fin word.length, k.succ = Fin.last word.length →
      chain.index 0 = 0 → k.val % 2 = 1) :
    ∃ band, layout.CappedEastBand band := by
  let t := chain.index 0
  let band := columns.filter fun p => t ≤ chain.index p
  let rank (p : Wall word.length) := (layout.wallRank p).val
  have member {p : Gap word} : p ∈ band ↔ p ∈ columns ∧ t ≤ chain.index p := Finset.mem_filter
  have noCap : Fin.last word.length ∉ band := fun mem => ((all _).mp (member.mp mem).1) rfl
  have before {q : Gap word} (qm : q ∈ columns) (outside : q ∉ band) : chain.index q < t :=
    lt_of_not_ge (fun h => outside (member.mpr ⟨qm,h⟩))
  have slots {k : Fin word.length} :
      k.castSucc ∈ columns ∧ (k.succ ∈ columns ∨ k.succ = Fin.last word.length) := by
    refine ⟨(all _).mpr (fun eq => k.isLt.ne (congrArg Fin.val eq)),?_⟩
    by_cases eq : k.succ = Fin.last word.length
    · exact Or.inr eq
    · exact Or.inl ((all _).mpr eq)
  have contact {k : Fin word.length} (kept : RetainedCut columns k)
      (cross : chain.index k.castSucc ≠ chain.index k.succ) :
      ∃ s : Fin m, k.val % 2 = (chain.phase + s.val) % 2 ∧
        ((chain.index k.castSucc = s.castSucc ∧ chain.index k.succ = s.succ) ∨
         (chain.index k.castSucc = s.succ ∧ chain.index k.succ = s.castSucc)) := by
    obtain ⟨s,_,left,right,_,side,_⟩ := chain.contacts k kept cross
    refine ⟨s,side,?_⟩
    cases d : goingRight word k.val <;> simp [leftTunnelColumn,rightTunnelColumn,d] at left right
    · exact Or.inr ⟨right,left⟩
    · exact Or.inl ⟨left,right⟩
  have roofComparison {p : Gap word} (pm : p ∈ columns) (own : chain.index p = t) (ne : p ≠ 0) (a : Bool) :
      rank (false,0) < rank (a,p) ∧ rank (a,p) < rank (true,0) := by
    obtain ⟨lo,hi⟩ := root p (chain.mem_part.mpr ⟨pm,own⟩) ne
    have ordered : rank (false,p) < rank (true,p) := layout.ordered p
    cases a
    · exact ⟨lo,ordered.trans hi⟩
    · exact ⟨lo.trans ordered,hi⟩
  have endEven (s : Fin m) (page : (chain.phase + s.val) % 2 = 1) :
      ¬ chain.index 0 = s.castSucc := by
    intro eq
    have same : t.val = s.val := congrArg Fin.val eq
    change (chain.phase + t.val) % 2 = 0 at firstPage
    omega
  refine ⟨band,member.mpr ⟨initial,le_rfl⟩,noCap,?_,?_,?_,?_⟩
  · intro q notMem notCap
    have qm := (all _).mpr notCap
    have early := before qm notMem
    have ne : strip.rank (chain.index q).val ≠ strip.rank t.val :=
      fun eq => early.ne (Fin.ext (strip.distinct (by omega) (by have := t.isLt; omega) eq))
    rcases lt_or_gt_of_ne ne with order | order
    · left
      intro p pm
      obtain ⟨pm,late⟩ := member.mp pm
      exact (across qm pm (early.trans_le late).ne).mpr ((bandLookup _ _ early late).mpr order)
    · right
      intro p pm
      obtain ⟨pm,late⟩ := member.mp pm
      have diff := (early.trans_le late).ne
      have neq : strip.rank (chain.index q).val ≠ strip.rank (chain.index p).val :=
        fun eq => diff (Fin.ext (strip.distinct (by have := (chain.index q).isLt; omega)
          (by have := (chain.index p).isLt; omega) eq))
      have gt : strip.rank (chain.index p).val < strip.rank (chain.index q).val :=
        lt_of_le_of_ne (le_of_not_gt (fun h => order.not_gt ((bandLookup _ _ early late).mp h))) neq.symm
      exact (across pm qm diff.symm).mpr gt
  · intro k page b e memL memR a
    let p := e.1
    let q := e.2
    let port : Wall word.length := (a,0)
    obtain ⟨pm,pLate⟩ := member.mp memL
    obtain ⟨qm,qLate⟩ := member.mp memR
    have kept : RetainedCut columns k := ⟨pm,qm⟩
    change ¬ BetweenWalls (rank p) (rank q) (rank port)
    by_cases same : chain.index p.2 = chain.index q.2
    · by_cases atT : chain.index p.2 = t
      · have notZeroL : p.2 ≠ 0 := by
          intro eq
          have zero : k.val = 0 := congrArg Fin.val eq
          omega
        have notZeroR : q.2 ≠ 0 := Fin.succ_ne_zero k
        have pl := roofComparison (p := p.2) pm atT notZeroL p.1
        have qr := roofComparison (p := q.2) qm (same.symm.trans atT) notZeroR q.1
        change rank (false,0) < rank p ∧ rank p < rank (true,0) at pl
        change rank (false,0) < rank q ∧ rank q < rank (true,0) at qr
        change ¬ BetweenWalls (rank p) (rank q) (rank (a,0))
        cases a <;> unfold BetweenWalls <;> omega
      · have other : chain.index q.2 ≠ t := same ▸ atT
        have pLo : rank p < rank port ↔
            strip.rank (chain.index p.2).val < strip.rank t.val := across pm initial atT
        have pHi : rank port < rank p ↔
            strip.rank t.val < strip.rank (chain.index p.2).val := across initial pm (Ne.symm atT)
        have qLo : rank q < rank port ↔
            strip.rank (chain.index q.2).val < strip.rank t.val := across qm initial other
        have qHi : rank port < rank q ↔
            strip.rank t.val < strip.rank (chain.index q.2).val := across initial qm (Ne.symm other)
        unfold BetweenWalls
        rw [pLo,pHi,qLo,qHi,same]
        omega
    · obtain ⟨s,side,ends⟩ := contact kept same
      have sPage : (chain.phase+s.val)%2=1 := side.symm.trans page
      have bounds : t.val < s.val := by
        have neq := endEven s sPage
        have different : t.val ≠ s.val := fun eq => neq (Fin.ext eq)
        change t.val ≤ (chain.index k.castSucc).val at pLate
        change t.val ≤ (chain.index k.succ).val at qLate
        rcases ends with ⟨l,r⟩ | ⟨r,l⟩
        · rw [l] at pLate
          exact lt_of_le_of_ne pLate different
        · rw [l] at qLate
          exact lt_of_le_of_ne qLate different
      have parity : (s.val-t.val)%2=1 := by
        change (chain.phase+t.val)%2=0 at firstPage
        omega
      have free := suffixStart s.val bounds.le s.isLt parity
      have notLeft : s.castSucc ≠ t := fun eq => bounds.ne ((congrArg Fin.val eq).symm)
      have notRight : s.succ ≠ t := by
        intro eq
        have val := congrArg Fin.val eq
        change s.val+1=t.val at val
        omega
      have neL : chain.index p.2 ≠ t :=
        ends.elim (fun ends => ends.1.symm ▸ notLeft) (fun ends => ends.1.symm ▸ notRight)
      have neR : chain.index q.2 ≠ t :=
        ends.elim (fun ends => ends.2.symm ▸ notRight) (fun ends => ends.2.symm ▸ notLeft)
      unfold BetweenWalls
      rw [across pm initial neL,across initial qm neR.symm,across qm initial neR,across initial pm neL.symm]
      change ¬ BetweenWalls (strip.rank (chain.index k.castSucc).val) (strip.rank (chain.index k.succ).val) (strip.rank t.val)
      rcases ends with ⟨l,r⟩ | ⟨r,l⟩
      · simpa only [l,r,Fin.val_castSucc,Fin.val_succ] using free
      · simpa only [r,l,Fin.val_castSucc,Fin.val_succ,BetweenWalls,or_comm] using free
  · intro k page b e p q endpoints pm qm
    have pm' := member.mp pm
    have portIndex : chain.index p.2 = t := by
      rcases slots (k := k) with ⟨left,right | cap⟩
      · have retained : RetainedCut columns k := ⟨left,right⟩
        have outside : q.2 ∈ columns := by
          rcases endpoints with ⟨_,rfl⟩ | ⟨_,rfl⟩
          · exact right
          · exact left
        have early := before outside qm
        have cross : chain.index k.castSucc ≠ chain.index k.succ := by
          intro same
          have eq : chain.index p.2 = chain.index q.2 := by
            rcases endpoints with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact same
            · exact same.symm
          exact (early.not_ge (eq ▸ pm'.2))
        obtain ⟨s,_,ends⟩ := contact retained cross
        have lo : (chain.index q.2).val < t.val := early
        have hi : t.val ≤ (chain.index p.2).val := pm'.2
        have positions :
            (chain.index p.2 = s.castSucc ∧ chain.index q.2 = s.succ) ∨
            (chain.index p.2 = s.succ ∧ chain.index q.2 = s.castSucc) := by
          rcases endpoints with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ends
          · exact ends.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
        have next : (chain.index q.2).val + 1 = (chain.index p.2).val ∨
            (chain.index p.2).val + 1 = (chain.index q.2).val := by
          rcases positions with ⟨pAt,qAt⟩ | ⟨pAt,qAt⟩
          · rw [pAt,qAt]
            exact Or.inr rfl
          · rw [pAt,qAt]
            exact Or.inl rfl
        exact Fin.ext (by omega)
      · rcases endpoints with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · have eq := capAttachesFirst k cap
          have le : t ≤ 0 := eq ▸ pm'.2
          exact eq.trans (Fin.le_antisymm le (Fin.zero_le t)).symm
        · exact (noCap (cap ▸ pm)).elim
    have ne : p.2 ≠ 0 := by
      rcases endpoints with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · intro eq
        have zero : k.val = 0 := congrArg Fin.val eq
        omega
      · exact Fin.succ_ne_zero k
    exact roofComparison (p := p.2) pm'.1 portIndex ne p.1
  · intro k page
    rcases slots (k := k) with ⟨left,right | cap⟩
    · by_cases same : chain.index k.castSucc = chain.index k.succ
      · simp only [member,left,right,same,true_and]
      · obtain ⟨s,side,ends⟩ := contact ⟨left,right⟩ same
        have avoid : ¬ s.val + 1 = t.val := by
          change (chain.phase+t.val)%2=0 at firstPage
          omega
        simp only [member,left,right,true_and,Fin.le_def]
        rcases ends with ⟨l,r⟩ | ⟨r,l⟩ <;>
          simp only [l,r,Fin.val_castSucc,Fin.val_succ] <;> omega
    · rw [cap]
      constructor
      · intro mem
        have eq := capAttachesFirst k cap
        have h : t ≤ 0 := eq ▸ (member.mp mem).2
        have zero : t = 0 := Fin.le_antisymm h (Fin.zero_le t)
        have odd := capPage k cap zero
        omega
      · exact fun bad => (noCap bad).elim

/-- Assemble the lower ray components in an order with a contiguous
suffix, cap them, and use the suffix interval for an initial east turn. -/
theorem RayChainPartition.prepend_east_to_capped_chain
    {word : List Junction} {first : Bool} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {columns : Finset (Gap word)} {m : Nat} (chain : RayChainPartition first x columns m)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (children : ∀ i, chain.ChildOrder height i)
    (all : ∀ p, p ∈ columns ↔ p ≠ Fin.last word.length)
    (initial : (0 : Gap word) ∈ columns)
    (initialRoot : ∀ p ∈ chain.part (chain.index 0), p ≠ 0 →
      InsideTunnel (coordinateInterval (children (chain.index 0)).order.coord p)
        (coordinateInterval (children (chain.index 0)).order.coord 0))
    (firstPage : (chain.phase + (chain.index 0).val) % 2 = 0)
    {last : Fin word.length} (lastCut : last.succ = Fin.last word.length)
    (west : word.get last = .west) (lastPort : chain.index last.castSucc = 0)
    (lastPage : last.val % 2 = (chain.phase + 1) % 2)
    (lastExposed : ∀ a : Bool, (children 0).order.Exposed (last.val % 2) (a,last.castSucc))
    (strip : EndOrder m chain.advance True False)
    (suffixStart : ∀ i, (chain.index 0).val ≤ i → i < m → (i - (chain.index 0).val) % 2 = 1 →
      ¬ BetweenWalls (strip.rank i) (strip.rank (i+1)) (strip.rank (chain.index 0).val))
    (bandLookup : ∀ i j : Fin (m+1), i < chain.index 0 → chain.index 0 ≤ j →
      (strip.rank i.val < strip.rank j.val ↔ strip.rank i.val < strip.rank (chain.index 0).val)) :
    ∃ layout : TunnelWallOrder first (Fin.cases .east word.get), layout.InitialWallsSameRegion ∧
      ∀ p ≠ Fin.last (word.length+1), InsideTunnel (wallInterval layout.wallRank p)
        (wallInterval layout.wallRank (Fin.last (word.length+1))) := by
  let g := Fin.last word.length
  obtain ⟨lower,_,within,across,start,_,_⟩ :=
    chain.assemble_with_rank_comparisons order injective children strip
  have off : g ∉ columns := fun h => ((all _).mp h) rfl
  have part : last.castSucc ∈ chain.part 0 :=
    chain.mem_part.mpr ⟨(all _).mpr (fun eq => last.isLt.ne (congrArg Fin.val eq)), lastPort⟩
  have isLast (k : Fin word.length) (inc : IncidentCut columns g k) : k = last := by
    rcases inc with ⟨eq,_⟩ | ⟨eq,_⟩
    · exact (k.isLt.ne (congrArg Fin.val eq)).elim
    · exact Fin.succ_injective _ (eq.trans lastCut.symm)
  have directions : EnclosingTurns columns g word.get := by
    intro k inc
    rw [isLast k inc]
    have ne : last.castSucc ≠ g := fun eq => last.isLt.ne (congrArg Fin.val eq)
    rwa [ite_eq_right ne]
  have fixed {k : Fin word.length} (inc : IncidentCut columns g k) : portColumn g k = last.castSucc := by
    rw [isLast k inc]
    exact ite_eq_right (fun eq => last.isLt.ne (congrArg Fin.val eq))
  obtain ⟨upper,preserved,encloses⟩ := (outermost_extension_iff_exposed lower off directions).mpr (by
    intro j k inc kept page a b
    have eq := isLast j inc
    rw [fixed inc]
    subst j
    have available : lower.Exposed (last.val % 2) (a,last.castSucc) := by
      rw [lastPage]
      exact start part trivial (lastPage ▸ lastExposed a)
    exact available k kept page.symm b)
  have active (q : Gap word) : q ∈ insert g columns := by
    by_cases eq : q = g
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert.mpr (Or.inr ((all _).mpr eq))
  obtain ⟨layout,compare⟩ := upper.complete active
  have cap (p : Gap word) (ne : p ≠ g) :
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank g) := by
    have limits := encloses p ((all _).mpr ne)
    exact ⟨(compare (active g) (active p)).mpr limits.1,
      (compare (active p) (active g)).mpr limits.2⟩
  have localAcross {p q : Wall word.length} (pm : p.2 ∈ columns) (qm : q.2 ∈ columns)
      (apart : chain.index p.2 ≠ chain.index q.2) :
      ((layout.wallRank p).val < (layout.wallRank q).val ↔
        strip.rank (chain.index p.2).val < strip.rank (chain.index q.2).val) :=
    (compare (active p.2) (active q.2)).trans ((preserved pm qm).trans (across apart))
  have localRoot (q : Gap word) (qm : q ∈ chain.part (chain.index 0)) (ne : q ≠ 0) :
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank 0) := by
    have limits := initialRoot q qm ne
    have qc := (chain.mem_part.mp qm).1
    have initialPart : (0 : Gap word) ∈ chain.part (chain.index 0) := chain.mem_part.mpr ⟨initial,rfl⟩
    refine ⟨(compare (active 0) (active q)).mpr ((preserved initial qc).mpr ?_),
      (compare (active q) (active 0)).mpr ((preserved qc initial).mpr ?_)⟩
    · exact (within _ initialPart qm).mpr limits.1
    · exact (within _ qm initialPart).mpr limits.2
  obtain ⟨band,fit⟩ := chain.exists_cappedEastBand_of_suffix layout strip all initial localAcross localRoot
    firstPage suffixStart bandLookup (fun k atEnd => by
      have eq : k = last := Fin.succ_injective _ (atEnd.trans lastCut.symm)
      exact eq.symm ▸ lastPort)
    (fun k atEnd atZero => by
      have eq : k = last := Fin.succ_injective _ (atEnd.trans lastCut.symm)
      subst k
      have phase : chain.phase % 2 = 0 := by simpa [atZero] using firstPage
      omega)
  obtain ⟨lo,hi,slots⟩ := fit.exists_slots cap
  exact layout.prepend_east_of_capped_slots cap slots

end MapFolding.ComponentAssembly
