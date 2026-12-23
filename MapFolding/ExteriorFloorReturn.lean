import MapFolding.ExteriorTerminalProjection
import MapFolding.TerminalReturnIndexed
import MapFolding.WordReversal

/-! Contract a return occurring entirely within the exterior floor. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching StackAssembly RayProjection

/-- A signed shortcut for an exterior floor return before checking crossings. -/
structure ExteriorFloorReturnStep {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) (cut entry border : Fin w.length) (r : Ray) : Prop where
  ordered : cut < entry
  page : cut.val%2 = entry.val%2
  phase : (tunnelPhase first w.get cut.castSucc ^^ r.junction.switchWalls) =
    tunnelPhase first w.get entry.succ
  step : TunnelStep r.junction (tunnelPhase first w.get cut.castSucc)
    (wallInterval layout.wallRank cut.castSucc) (wallInterval layout.wallRank entry.succ)
  rays : ∀ k : Fin w.length, cut ≤ k → k ≤ entry → (w.get k).switchWalls = true
  bridge_of_crossing : ∀ k : Fin w.length, (k < cut ∨ entry < k) → k.val%2 = entry.val%2 →
    ∀ a b, (let e := link w.get k a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,cut.castSucc)).val (layout.wallRank (!b,entry.succ)).val) →
    layout.JoinsTunnelInteriors k border

/-- The two replacement links of a floor shortcut cross a surviving
same-page link at the indicated cut. -/
def ExteriorFloorCrossingAt {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) (cut entry k : Fin w.length) : Prop :=
  (k < cut ∨ entry < k) ∧ k.val%2 = entry.val%2 ∧
    ∃ a b, let e := link w.get k a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,cut.castSucc)).val (layout.wallRank (!b,entry.succ)).val

/-- An exterior floor returning through an opposite ray can be shortened
using the balance of the intervening floor rays, unless a retained link
crosses the new ray. -/
theorem exterior_floor_return_shortens_or_has_crossing_ray
    {w : List Junction} {first : Bool} {floorPrefix ending : List Ray}
    {layout : TunnelWallOrder first w.get} {entry : Fin w.length}
    {terminal : JunctionInterval w.length ending.length} {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) entry terminal edge floorPrefix)
    (aligned : TerminalDepartureAlignment layout entry (terminal.junction edge))
    (entryRay : (w.get entry).switchWalls = true)
    (departureRay : (w.get (terminal.junction edge)).switchWalls = true)
    (j : Fin intervals.priorRays.reverse.length)
    (route : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun intervals.priorRays intervals.prior).takePrefix j.val j.isLt.le) layout.reverse)
    (start : route.host 0 = Fin.last intervals.tailRays.reverse.length)
    (finish : route.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length)
    (page : ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev.val%2 =
      (terminal.junction edge).val%2)
    (inner : InsideTunnel
      (wallInterval layout.wallRank ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev.castSucc)
      (wallInterval layout.wallRank (terminal.junction edge).castSucc)) :
    let cut := ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev
    ∃ r : Ray, balance (intervals.priorRays.reverse.take j.val) = r.turn ∧
      ExteriorFloorReturnStep layout cut entry (terminal.junction edge) r ∧
      ((let reduced := w.take cut.val ++ r.junction :: w.drop (entry.val+1)
        reduced.length < w.length ∧
          ∃ shorter : TunnelWallOrder first reduced.get,
            ∃ col : Fin (reduced.length+1) → Fin (w.length+1),
              (∀ p, (col p).val = if p.val ≤ cut.val then p.val else p.val + (entry.val-cut.val)) ∧
              ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
                layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2)) ∨
        ∃ k : Fin w.length, ExteriorFloorCrossingAt layout cut entry k ∧
          layout.JoinsTunnelInteriors k (terminal.junction edge) ∧
          ∀ z : Fin w.length, ExteriorFloorCrossingAt layout cut entry z → z ≤ k) := by
  let ex := (reverseRayRun intervals.priorRays intervals.prior).junction j
  let cut := ex.rev
  let border := terminal.junction edge
  let word := fun k : Fin w.length => (w.get k.rev).reverseTurn
  let prior := reverseRayRun intervals.priorRays intervals.prior
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let block := intervals.priorRays.reverse.take j.val
  have len : block.length = j.val := List.length_take_of_le j.isLt.le
  let middle : JunctionInterval w.length block.length := ⟨prior.start,by
    rw [len]
    exact (Nat.add_le_add_left j.isLt.le _).trans prior.fits⟩
  let innerRoute : outer.RayProjection middle layout.reverse := route.reindex rfl len.symm rfl rfl
  have innerHost (i : Fin (block.length+1)) :
      (innerRoute.host i).val = (route.host (i.cast (congrArg (·+1) len))).val :=
    route.reindex_host_val rfl len.symm rfl rfl i
  have innerStart : innerRoute.host 0 = Fin.last intervals.tailRays.reverse.length := Fin.ext (by
    rw [innerHost,Fin.cast_zero,start])
  have innerFinish : innerRoute.host (Fin.last block.length) = Fin.last intervals.tailRays.reverse.length := Fin.ext (by
    rw [innerHost,Fin.cast_last,finish])
  have outerReads (i : Fin intervals.tailRays.reverse.length) :
      word (outer.junction i) = (intervals.tailRays.reverse.get i).junction :=
    reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads i
  have middleReads (i : Fin block.length) :
      word (middle.junction i) = (block.get i).junction := by
    let atPrior : Fin intervals.priorRays.reverse.length := i.castLE (len.trans_le j.isLt.le)
    rw [show middle.junction i = prior.junction atPrior from rfl]
    rw [show word (prior.junction atPrior) = _ from reverseRayRun_read _ _ intervals.priorReads atPrior]
    exact congrArg Ray.junction List.getElem_take.symm
  obtain ⟨outerEnd,entryAt,entryPage,before,phase⟩ := reversed_tail_boundary intervals.tail intervals.prior layout
    intervals.tailAt intervals.priorAt entryRay departureRay aligned.page aligned.inner aligned.innerPhase
  have exitAt : middle.start + block.length = ex.val := by
    change prior.start+block.length = prior.start+j.val
    rw [len]
  have exitPage : border.rev.val%2 = ex.val%2 := by
    have borderFits := border.isLt
    have cutFits := ex.isLt
    change ex.rev.val%2 = border.val%2 at page
    simp only [Fin.val_rev] at page ⊢
    omega
  have departureBack : (word border.rev).switchWalls = true := by
    simpa only [word,Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
  have entryBack : (word entry.rev).switchWalls = true := by
    simpa only [word,Fin.rev_rev,Junction.switchWalls_reverseTurn] using entryRay
  have exitBack : (word ex).switchWalls = true := by
    rw [show word ex = _ from reverseRayRun_read _ _ intervals.priorReads j]
    cases intervals.priorRays.reverse.get j <;> rfl
  have after : InsideTunnel (wallInterval layout.reverse.wallRank ex.succ)
      (wallInterval layout.reverse.wallRank border.rev.succ) := by
    change InsideTunnel (wallInterval layout.wallRank ex.succ.rev)
      (wallInterval layout.wallRank border.rev.succ.rev)
    simpa only [Fin.rev_succ,Fin.rev_rev] using inner
  obtain ⟨r,weight,backPhase,backStep⟩ := indexed_terminal_return_step outer middle layout.reverse
    outerReads middleReads outerEnd entryAt exitAt entryPage exitPage departureBack entryBack exitBack
    phase innerRoute innerStart innerFinish before after
  have priorOrder : entry.rev < ex := by
    change prior.start = entry.rev.val+1 at entryAt
    change prior.start+block.length = ex.val at exitAt
    change entry.rev.val < ex.val
    omega
  have cutOrder : cut < entry := by
    simpa only [cut,Fin.rev_rev] using Fin.rev_lt_rev.mpr priorOrder
  have isRay : r.junction.switchWalls = true := by cases r <;> rfl
  have switched : (!tunnelPhase first w.get entry.succ) = tunnelPhase first w.get cut.castSucc := by
    simpa only [phase_reverse,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev,isRay,Bool.xor_true,cut] using backPhase
  have phaseForward : (tunnelPhase first w.get cut.castSucc ^^ r.junction.switchWalls) =
      tunnelPhase first w.get entry.succ := by
    rw [isRay,Bool.xor_true,← switched,Bool.not_not]
  have stepOnOld : TunnelStep r.junction (tunnelPhase first w.get entry.succ)
      (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank cut.castSucc) := by
    simpa only [phase_reverse,reverse,wallInterval,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev,cut] using backStep
  have stepForward : TunnelStep r.junction (tunnelPhase first w.get cut.castSucc)
      (wallInterval layout.wallRank cut.castSucc) (wallInterval layout.wallRank entry.succ) := by
    rw [← switched]
    cases r <;> cases side : tunnelPhase first w.get entry.succ <;> rw [side] at stepOnOld <;> exact stepOnOld
  have gapBefore : middle.gap 0 = entry.rev.succ := Fin.ext entryAt
  have gapAfter : middle.gap (Fin.last block.length) = ex.castSucc := Fin.ext exitAt
  have outerGap : outer.gap (Fin.last intervals.tailRays.reverse.length) = border.rev.castSucc := Fin.ext outerEnd
  have bridgeOfCrossing (k : Fin w.length) (retained : k < cut ∨ entry < k)
      (samePage : k.val%2 = entry.val%2) (a b : Bool)
      (cross : let e := link w.get k a
        Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,cut.castSucc)).val (layout.wallRank (!b,entry.succ)).val) :
      layout.JoinsTunnelInteriors k border := by
    have neCut : k ≠ cut := retained.elim (·.ne) (fun h => (cutOrder.trans h).ne')
    have neEntry : k ≠ entry := retained.elim (fun h => (h.trans cutOrder).ne) (·.ne')
    have backPage : k.rev.val%2 = entry.rev.val%2 := by
      have := k.isLt
      have := entry.isLt
      simp only [Fin.val_rev]
      omega
    have crossed : let e := link word k.rev (a ^^ (w.get k).switchWalls)
        Alternates (layout.reverse.wallRank e.1).val (layout.reverse.wallRank e.2).val
          (layout.reverse.wallRank (!b,entry.rev.castSucc)).val
          (layout.reverse.wallRank (b,ex.succ)).val := by
      dsimp only at cross ⊢
      simp only [reverse,link,word,Fin.rev_rev,Junction.switchWalls_reverseTurn,Bool.xor_assoc,
        Bool.xor_self,Bool.xor_false,Fin.rev_succ,Fin.rev_castSucc,show ex.succ.rev = cut.castSucc from
          Fin.rev_succ _]
      unfold Alternates at cross ⊢
      rw [Nat.min_comm _ (layout.wallRank (a,k.castSucc)).val,
        Nat.max_comm _ (layout.wallRank (a,k.castSucc)).val,
        Nat.min_comm _ (layout.wallRank (b,cut.castSucc)).val,
        Nat.max_comm _ (layout.wallRank (b,cut.castSucc)).val]
      exact cross
    have bridge := (crossing_return_shortcut_requires_bridge layout.reverse
      (Fin.rev_injective.ne neEntry) (by simpa only [cut,Fin.rev_rev] using Fin.rev_injective.ne neCut)
      backPage (backPage.trans (entryPage.symm.trans exitPage)) departureBack entryBack exitBack before
      (by simpa only [ContainsGap,innerStart,outerGap,gapBefore] using innerRoute.contains 0)
      (by simpa only [ContainsGap,innerFinish,outerGap,gapAfter] using innerRoute.contains (Fin.last block.length))
      after crossed).2
    change (InsideTunnel (wallInterval layout.wallRank k.rev.castSucc.rev)
          (wallInterval layout.wallRank border.rev.castSucc.rev) ∧
        InsideTunnel (wallInterval layout.wallRank k.rev.succ.rev)
          (wallInterval layout.wallRank border.rev.succ.rev)) ∨
        (InsideTunnel (wallInterval layout.wallRank k.rev.castSucc.rev)
            (wallInterval layout.wallRank border.rev.succ.rev) ∧
          InsideTunnel (wallInterval layout.wallRank k.rev.succ.rev)
            (wallInterval layout.wallRank border.rev.castSucc.rev)) at bridge
    simp only [Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev] at bridge
    exact bridge.imp And.symm And.symm
  have blockRays (k : Fin w.length) (lo : cut ≤ k) (hi : k ≤ entry) : (w.get k).switchWalls = true := by
    rcases hi.lt_or_eq with earlier | rfl
    · have cutAt : cut = intervals.prior.junction (j.cast List.length_reverse).rev := by
        change ex.rev = _
        rw [show ex = _ from reverseRayRun_junction _ _ _,Fin.rev_rev]
      have starts : intervals.prior.start ≤ k.val := by
        rw [cutAt] at lo
        exact (Nat.le_add_right _ _).trans lo
      let atPrior : Fin intervals.priorRays.length := ⟨k.val-intervals.prior.start,by
        have fits := intervals.priorAt
        change k.val < entry.val at earlier
        omega⟩
      have atK : intervals.prior.junction atPrior = k := Fin.ext (by
        change intervals.prior.start+(k.val-intervals.prior.start) = k.val
        omega)
      rw [← atK,intervals.priorReads]
      cases intervals.priorRays.get atPrior <;> rfl
    · exact entryRay
  refine ⟨r,weight,⟨cutOrder,page.trans aligned.page,phaseForward,stepForward,blockRays,bridgeOfCrossing⟩,?_⟩
  classical
  by_cases blocked : ∃ k : Fin w.length, ExteriorFloorCrossingAt layout cut entry k
  · let choices := Finset.univ.filter (ExteriorFloorCrossingAt layout cut entry)
    have nonempty : choices.Nonempty := by
      obtain ⟨k,atK⟩ := blocked
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,atK⟩⟩
    let k := choices.max' nonempty
    have atK : ExteriorFloorCrossingAt layout cut entry k :=
      (Finset.mem_filter.mp (Finset.max'_mem choices nonempty)).2
    obtain ⟨retained,samePage,a,b,crosses⟩ := atK
    exact Or.inr ⟨k,⟨retained,samePage,a,b,crosses⟩,bridgeOfCrossing k retained samePage a b crosses,
      fun z atZ => Finset.le_max' choices z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,atZ⟩)⟩
  · have clear := exists_order_of_indexed_shortcut layout cutOrder (page.trans aligned.page) r.junction
      phaseForward stepForward (fun k retained side a b cross =>
        blocked ⟨k,retained,side.trans (page.trans aligned.page),a,b,
          by simpa only [isRay,Bool.xor_true] using cross⟩)
    rw [List.ofFn_get] at clear
    refine Or.inl ⟨?_,clear⟩
    have entryFits := entry.isLt
    have order : cut.val < entry.val := cutOrder
    change (w.take cut.val ++ r.junction :: w.drop (entry.val+1)).length < w.length
    simp only [List.length_append,List.length_cons,List.length_take,List.length_drop]
    omega

end MapFolding.GluingCandidate
