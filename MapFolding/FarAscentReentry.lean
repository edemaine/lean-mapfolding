import MapFolding.FarTerminalFloorBoundary

/-! Relate a matching far floor exit to the first re-entry into the ascent. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

/-- The side of the re-entry determines the inner tunnel of the ascent
that it enters directly from the exterior. -/
def AscentReentryTunnels {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (cut : Fin w.length) : Prop :=
  (cut.val%2 = d.pos.v.val%2 ∧ d.pos.d.ContainsGap d.layout 0 cut.succ) ∨
  (cut.val%2 = d.pos.u.val%2 ∧ InsideTunnel (wallInterval d.layout.wallRank cut.succ)
    (wallInterval d.layout.wallRank d.pos.u.castSucc))

theorem UnmarkedAscentExteriorData.ascent_reentry_tunnels
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {cut : Fin w.length}
    (later : d.pos.v < cut) (ray : (w.get cut).switchWalls = true)
    (after : InsideTunnel (wallInterval d.layout.wallRank cut.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    (before : ¬ InsideTunnel (wallInterval d.layout.wallRank cut.castSucc)
      (wallInterval d.layout.wallRank d.pos.v.castSucc)) :
    AscentReentryTunnels d cut := by
  by_cases page : d.pos.v.val%2 = cut.val%2
  · have begins : d.pos.d.gap 0 = d.pos.v.succ := Fin.ext (by simpa [gap] using d.pos.dBeg)
    exact Or.inl ⟨page.symm,by simpa only [ContainsGap,begins] using
      d.layout.enters_inner_tunnel_of_east_reentry later.ne page d.pos.vKind ray after before⟩
  · have starts := d.pos.cBeg
    have ends := d.pos.cEnd
    simp only [List.length_nil,Nat.add_zero] at ends
    have westAt : d.pos.u.succ = d.pos.v.castSucc := Fin.ext (starts.symm.trans ends)
    have westBefore : d.pos.u < cut := by
      have order : d.pos.v.val < cut.val := later
      change d.pos.u.val < cut.val
      omega
    have westPage : d.pos.u.val%2 = cut.val%2 := by omega
    have turn : (w.get d.pos.u).switchWalls = false := by rw [d.pos.uKind]; rfl
    have rule := TunnelForest.turn_ray_regions d.layout westBefore.ne westPage turn ray
    simp only [turnInner,turnOuter,d.pos.uKind,reduceCtorEq,ite_false,westAt] at rule
    exact Or.inr ⟨westPage.symm,((rule.resolve_right (fun h => before h.1)).2.resolve_left
      (fun h => h after))⟩

/-- The first terminal ray after departure that enters the ascent. -/
def FirstAscentReentryBefore {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry : Fin w.length) : Prop :=
  let border := d.terminal.junction d.departure.edge
  let t := wallInterval d.layout.wallRank
  ∃ cut : Fin w.length, border < cut ∧ cut < reentry ∧
    (∀ k : Fin w.length, border < k → k < cut → ¬ InsideTunnel (t k.succ) (t d.pos.v.castSucc)) ∧
    ¬ InsideTunnel (t cut.castSucc) (t d.pos.v.castSucc) ∧ AscentReentryTunnels d cut

theorem UnmarkedAscentExteriorData.first_ascent_reentry_before
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {reentry : Fin w.length}
    (later : d.terminal.junction d.departure.edge < reentry)
    (held : InsideTunnel (wallInterval d.layout.wallRank reentry.castSucc)
      (wallInterval d.layout.wallRank d.pos.v.castSucc)) :
    FirstAscentReentryBefore d reentry := by
  classical
  let border := d.terminal.junction d.departure.edge
  let t := wallInterval d.layout.wallRank
  have order : border.val < reentry.val := later
  let earlier : Finset (Fin w.length) := Finset.univ.filter fun k =>
    border < k ∧ k < reentry ∧ InsideTunnel (t k.succ) (t d.pos.v.castSucc)
  have beforeCut (k : Fin w.length) (positive : 0 < k.val) :
      ∃ p : Fin w.length, p.val+1 = k.val ∧ p.succ = k.castSucc := by
    let p : Fin w.length := ⟨k.val-1, (Nat.sub_le _ _).trans_lt k.isLt⟩
    have atP : p.val+1 = k.val := by dsimp only [p]; omega
    exact ⟨p,atP,Fin.ext atP⟩
  obtain ⟨p,atP,eqP⟩ := beforeCut reentry (by omega)
  have beforeP : border < p := by
    have ge : border ≤ p := by change border.val ≤ p.val; omega
    refine lt_of_le_of_ne ge ?_
    intro eq
    apply d.departure.outside
    change InsideTunnel (t border.succ) (t d.pos.v.castSucc)
    rwa [eq,eqP]
  have pEarlier : p ∈ earlier := by
    have pBefore : p < reentry := by change p.val < reentry.val; omega
    simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and,eqP]
    exact ⟨beforeP,pBefore,held⟩
  have nonempty : earlier.Nonempty := ⟨p,pEarlier⟩
  let cut := earlier.min' nonempty
  obtain ⟨afterBorder,beforeReentry,inside⟩ : border < cut ∧ cut < reentry ∧
      InsideTunnel (t cut.succ) (t d.pos.v.castSucc) := by
    simpa only [earlier,Finset.mem_filter,Finset.mem_univ,true_and] using earlier.min'_mem nonempty
  have minimal (k : Fin w.length) (later : border < k) (smaller : k < cut)
      (held : InsideTunnel (t k.succ) (t d.pos.v.castSucc)) : False := by
    have member : k ∈ earlier := by
      simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨later,smaller.trans beforeReentry,held⟩
    exact (not_lt_of_ge (earlier.min'_le k member)) smaller
  have cutOrder : border.val < cut.val := afterBorder
  obtain ⟨pred,atPred,eqPred⟩ := beforeCut cut (by omega)
  have outside : ¬ InsideTunnel (t cut.castSucc) (t d.pos.v.castSucc) := by
    intro wrong
    have ge : border ≤ pred := by change border.val ≤ pred.val; omega
    rcases eq_or_lt_of_le ge with eq | earlier
    · apply d.departure.outside
      change InsideTunnel (t border.succ) (t d.pos.v.castSucc)
      rwa [eq,eqPred]
    · have shorter : pred < cut := by change pred.val < cut.val; omega
      exact minimal pred earlier shorter (eqPred.symm ▸ wrong)
  have starts := d.terminalStart
  have startsDescent := d.pos.dBeg
  have endsDescent := d.outerEnd
  have ascentBefore : d.pos.v < cut := by
    have borderAt : border.val = d.terminal.start+d.departure.edge.val := rfl
    change d.pos.v.val < cut.val
    omega
  have ray : (w.get cut).switchWalls = true := ray_at_between d.terminal d.terminalReads cut
    ((Nat.le_add_right _ _).trans cutOrder.le) (by rw [d.terminal_finishes_word]; exact cut.isLt)
  exact ⟨cut,afterBorder,beforeReentry,minimal,outside,d.ascent_reentry_tunnels ascentBefore ray inside outside⟩


/-- When the approach to the far re-entry encloses the ascent, the
terminal turn's outer tunnel lies inside the inner tunnel on that page. -/
def FarReentryEnclosesAscent {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry : Fin w.length) : Prop :=
  let t := wallInterval d.layout.wallRank
  InsideTunnel (t d.pos.v.castSucc) (t reentry.castSucc) ∧
    ((reentry.val%2 = d.pos.v.val%2 ∧ InsideTunnel (t d.finalEast.castSucc) (t d.pos.v.succ)) ∨
     (reentry.val%2 = d.pos.u.val%2 ∧ InsideTunnel (t d.finalEast.castSucc) (t d.pos.u.castSucc)))

private theorem FarTerminalFloorRay.far_enclosure
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {cut reentry : Fin w.length}
    (pair : FarTerminalFloorRay d cut reentry)
    (page : reentry.val%2 = d.finalEast.val%2)
    (reentryIn : InsideTunnel (wallInterval d.layout.wallRank reentry.succ)
      (wallInterval d.layout.wallRank d.finalEast.castSucc))
    (arrival : InsideTunnel (wallInterval d.layout.wallRank reentry.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    (encloses : InsideTunnel (wallInterval d.layout.wallRank d.pos.v.castSucc)
      (wallInterval d.layout.wallRank reentry.castSucc))
    (enters : AscentReentryTunnels d reentry) : FarReentryEnclosesAscent d reentry := by
  let t := wallInterval d.layout.wallRank
  have beforeIn : InsideTunnel (t cut.castSucc) (t d.pos.v.castSucc) :=
    ⟨arrival.1.trans pair.insideBefore.1,pair.insideBefore.2.trans arrival.2⟩
  have floorInFar : InsideTunnel (t cut.castSucc) (t d.finalEast.castSucc) :=
    ⟨reentryIn.1.trans pair.insideBefore.1,pair.insideBefore.2.trans reentryIn.2⟩
  have hostContainsFar {host : Fin (w.length+1)}
      (floorIn : InsideTunnel (t cut.castSucc) (t host))
      (afterIn : InsideTunnel (t cut.succ) (t host)) :
      InsideTunnel (t d.finalEast.castSucc) (t host) := by
    have different : d.finalEast.castSucc ≠ host := by
      rintro rfl
      exact pair.outsideDescent afterIn
    have width : (t cut.castSucc).1 < (t cut.castSucc).2 := d.layout.ordered _
    rcases d.layout.laminar different with below | above | within | contains
    · exact False.elim (Nat.lt_asymm ((floorInFar.2.trans below).trans floorIn.1) width)
    · exact False.elim (Nat.lt_asymm ((floorIn.2.trans above).trans floorInFar.1) width)
    · exact within
    · exact False.elim (pair.outsideDescent ⟨contains.1.trans afterIn.1,afterIn.2.trans contains.2⟩)
  refine ⟨encloses,?_⟩
  rcases enters with ⟨atEast,near⟩ | ⟨atWest,underWest⟩
  · have before : cut < d.pos.v := by
      have near := d.pos.cBeg
      have far := d.pos.cEnd
      have onFloor : cut.val < d.pos.u.val := pair.beforeWest
      change cut.val < d.pos.v.val
      omega
    have turn : (w.get d.pos.v).switchWalls = false := by rw [d.pos.vKind]; rfl
    have follows := d.layout.ray_stays_in_turn_inner before.ne' (atEast.symm.trans (pair.page.trans page.symm).symm)
      turn pair.ray (by simpa only [turnOuter,d.pos.vKind,ite_true] using beforeIn)
      (by simpa only [turnOuter,d.pos.vKind,ite_true] using pair.insideAscent)
    have initial : d.pos.d.gap 0 = d.pos.v.succ := Fin.ext (by simpa [gap] using d.pos.dBeg)
    have inNear : InsideTunnel (t cut.castSucc) (t d.pos.v.succ) := by
      rw [ContainsGap,initial] at near
      exact ⟨near.1.trans pair.insideBefore.1,pair.insideBefore.2.trans near.2⟩
    have afterNear := follows.mp (by simpa only [turnInner,d.pos.vKind,ite_true] using inNear)
    exact Or.inl ⟨atEast,hostContainsFar inNear (by simpa only [turnInner,d.pos.vKind,ite_true] using afterNear)⟩
  · have adjacent : d.pos.u.succ = d.pos.v.castSucc := Fin.ext (by simpa using d.pos.cBeg.symm.trans d.pos.cEnd)
    have notEast : w.get d.pos.u ≠ .east := by rw [d.pos.uKind]; decide
    have turn : (w.get d.pos.u).switchWalls = false := by rw [d.pos.uKind]; rfl
    have follows := d.layout.ray_stays_in_turn_inner pair.beforeWest.ne'
      (atWest.symm.trans (pair.page.trans page.symm).symm) turn pair.ray
      (by simpa only [turnOuter,notEast,ite_false,adjacent] using beforeIn)
      (by simpa only [turnOuter,notEast,ite_false,adjacent] using pair.insideAscent)
    have inWest : InsideTunnel (t cut.castSucc) (t d.pos.u.castSucc) :=
      ⟨underWest.1.trans pair.insideBefore.1,pair.insideBefore.2.trans underWest.2⟩
    have afterWest := follows.mp (by simpa only [turnInner,notEast,ite_false] using inWest)
    exact Or.inr ⟨atWest,hostContainsFar inWest (by simpa only [turnInner,notEast,ite_false] using afterWest)⟩

/-- A matching far floor exit either has an earlier passage into the
ascent, or the approach to its far re-entry encloses the whole ascent. -/
def FarAscentReentry {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry : Fin w.length) : Prop :=
  FirstAscentReentryBefore d reentry ∨ FarReentryEnclosesAscent d reentry

theorem FarTerminalFloorRay.ascent_reentry
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {cut reentry : Fin w.length}
    (pair : FarTerminalFloorRay d cut reentry) (later : d.terminal.junction d.departure.edge < reentry)
    (ray : (w.get reentry).switchWalls = true)
    (page : reentry.val%2 = d.finalEast.val%2)
    (reentryIn : InsideTunnel (wallInterval d.layout.wallRank reentry.succ)
      (wallInterval d.layout.wallRank d.finalEast.castSucc))
    (arrival : InsideTunnel (wallInterval d.layout.wallRank reentry.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc)) :
    FarAscentReentry d reentry := by
  let t := wallInterval d.layout.wallRank
  have afterAscent : d.pos.v < reentry := by
    have begins := d.pos.dBeg
    have outer := d.outerEnd
    have terminal := d.terminalStart
    have laterAt : d.terminal.start+d.departure.edge.val < reentry.val := later
    change d.pos.v.val < reentry.val
    omega
  have distinct : reentry.castSucc ≠ d.pos.v.castSucc :=
    fun eq => afterAscent.ne' (Fin.castSucc_injective _ eq)
  have width : (t cut.succ).1 < (t cut.succ).2 := d.layout.ordered _
  rcases d.layout.laminar distinct with below | above | inside | encloses
  · exfalso
    exact Nat.lt_asymm ((pair.insideAfter.2.trans below).trans pair.insideAscent.1) width
  · exfalso
    exact Nat.lt_asymm ((pair.insideAscent.2.trans above).trans pair.insideAfter.1) width
  · exact Or.inl (d.first_ascent_reentry_before later inside)
  · exact Or.inr (pair.far_enclosure page reentryIn arrival encloses
      (d.ascent_reentry_tunnels afterAscent ray arrival (fun inside => Nat.lt_asymm inside.1 encloses.1)))

end MapFolding.GluingCandidate
