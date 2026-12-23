import MapFolding.TerminalReturnShortcut
import MapFolding.ShortcutWord
import MapFolding.TerminalReentryMatch

/-! Test a near-descent shortcut against the retained links. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

/-- A shortcut connecting the exterior sides of an earlier return
through the ascent has no crossing with the later terminal shortcut. -/
def ClearsEarlierAscentReturns {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor : Fin w.length) : Prop :=
  ∀ entry exit : Fin w.length, entry < exit → exit.succ < reentry.castSucc →
    entry.val%2 = d.pos.v.val%2 → exit.val%2 = d.pos.v.val%2 →
    (w.get entry).switchWalls = true → (w.get exit).switchWalls = true →
    InsideTunnel (wallInterval d.layout.wallRank entry.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc) →
    InsideTunnel (wallInterval d.layout.wallRank exit.castSucc)
      (wallInterval d.layout.wallRank d.pos.v.castSucc) →
    ∀ a b c : Bool, ¬ Alternates (d.layout.wallRank (a,reentry.castSucc)).val
      (d.layout.wallRank (!a,anchor.succ)).val (d.layout.wallRank (b,entry.castSucc)).val
      (d.layout.wallRank (c,exit.succ)).val

/-- A same-page link at a cut outside the terminal return crosses a
proposed replacement link. -/
def NearTerminalCrossingAt {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor k : Fin w.length) : Prop :=
  (k < reentry ∨ anchor < k) ∧ k.val%2 = d.pos.v.val%2 ∧
    ∃ a b, let e := link w.get k a
      Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
        (d.layout.wallRank (b,reentry.castSucc)).val (d.layout.wallRank (!b,anchor.succ)).val

/-- A retained same-page link crosses the proposed terminal shortcut.
A crossing ray must reach from the descent to the exterior of the ascent. -/
def RetainedNearTerminalCrossing {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor : Fin w.length) : Prop :=
  ∃ k : Fin w.length, (k < reentry ∨ anchor < k) ∧ k.val%2 = d.pos.v.val%2 ∧
    let t := wallInterval d.layout.wallRank
    ((InsideTunnel (t k.castSucc) (t d.pos.v.succ) ∧ ¬ InsideTunnel (t k.succ) (t d.pos.v.succ)) ∨
      (¬ InsideTunnel (t k.castSucc) (t d.pos.v.succ) ∧ InsideTunnel (t k.succ) (t d.pos.v.succ))) ∧
    ((w.get k).switchWalls = true →
      (InsideTunnel (t k.castSucc) (t d.pos.v.succ) ∧ ¬ InsideTunnel (t k.succ) (t d.pos.v.castSucc)) ∨
        (¬ InsideTunnel (t k.castSucc) (t d.pos.v.castSucc) ∧ InsideTunnel (t k.succ) (t d.pos.v.succ))) ∧
    ∃ a b, let e := link w.get k a
      Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
        (d.layout.wallRank (b,reentry.castSucc)).val (d.layout.wallRank (!b,anchor.succ)).val

/-- The near-end shortcut preserves the retained wall order, or some
retained same-page link crosses it. Any crossing ray joins the first
descent tunnel to the exterior of the ascent. -/
def NearTerminalShortcutOutcome {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor : Fin w.length) (label : Ray) : Prop :=
  (let reduced := w.take reentry.val ++ label.junction :: w.drop (anchor.val+1)
   ∃ shorter : TunnelWallOrder d.first reduced.get,
     ∃ col : Fin (reduced.length+1) → Fin (w.length+1),
       (∀ p, (col p).val = if p.val ≤ reentry.val then p.val else p.val + (anchor.val-reentry.val)) ∧
       ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
         d.layout.wallRank (a.1,col a.2) < d.layout.wallRank (b.1,col b.2)) ∧
      ClearsEarlierAscentReturns d reentry anchor ∧
      (∀ k, ¬ NearTerminalCrossingAt d reentry anchor k) ∨
  RetainedNearTerminalCrossing d reentry anchor

theorem UnmarkedAscentExteriorData.near_terminal_shortcut_or_crossing
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {reentry anchor : Fin w.length}
    (ordered : reentry < anchor)
    (reentryPage : reentry.val%2 = d.pos.v.val%2) (anchorPage : anchor.val%2 = d.pos.v.val%2)
    (enterRay : (w.get reentry).switchWalls = true) (leaveRay : (w.get anchor).switchWalls = true)
    (phase : tunnelPhase d.first w.get reentry.castSucc = tunnelPhase d.first w.get anchor.castSucc)
    (starts : InsideTunnel (wallInterval d.layout.wallRank reentry.succ) (wallInterval d.layout.wallRank d.pos.v.succ))
    (ends : InsideTunnel (wallInterval d.layout.wallRank anchor.castSucc) (wallInterval d.layout.wallRank d.pos.v.succ))
    (outsideReentry : ¬ InsideTunnel (wallInterval d.layout.wallRank reentry.castSucc)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    (outsideAnchor : ¬ InsideTunnel (wallInterval d.layout.wallRank anchor.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    {label : Ray}
    (step : TunnelStep label.junction (tunnelPhase d.first w.get reentry.castSucc)
      (wallInterval d.layout.wallRank reentry.castSucc) (wallInterval d.layout.wallRank anchor.succ)) :
    NearTerminalShortcutOutcome d reentry anchor label := by
  classical
  by_cases obstruction : ∃ k, NearTerminalCrossingAt d reentry anchor k
  · obtain ⟨k,retained,page,a,b,crosses⟩ := obstruction
    have neEntry : k ≠ reentry := retained.elim (·.ne) (fun h => (ordered.trans h).ne')
    have neExit : k ≠ anchor := retained.elim (fun h => (h.trans ordered).ne) (·.ne')
    have underAscent {p : Fin (w.length+1)}
        (held : InsideTunnel (wallInterval d.layout.wallRank p)
          (wallInterval d.layout.wallRank d.pos.v.succ)) :
        InsideTunnel (wallInterval d.layout.wallRank p) (wallInterval d.layout.wallRank d.pos.v.castSucc) := by
      have east := d.layout.step d.pos.v
      rw [d.pos.vKind] at east
      exact ⟨east.1.trans held.1,held.2.trans east.2⟩
    have one := crossing_exterior_return_has_one_endpoint_inside d.layout neEntry neExit
      (page.trans reentryPage.symm) (page.trans anchorPage.symm) enterRay leaveRay
      (fun h => outsideReentry (underAscent h)) (fun h => outsideAnchor (underAscent h)) starts ends crosses
    refine Or.inr ⟨k,retained,page,one,?_,a,b,crosses⟩
    intro ray
    have turn : (w.get d.pos.v).switchWalls = false := by rw [d.pos.vKind]; rfl
    have neTurn : d.pos.v ≠ k := fun eq => by rw [← eq,turn] at ray; contradiction
    have stays left right := d.layout.ray_stays_in_turn_inner neTurn page.symm turn ray left right
    rcases one with ⟨inside,outside⟩ | ⟨outside,inside⟩
    · refine Or.inl ⟨inside,fun otherInside => outside ?_⟩
      have rule := stays
        (by simpa only [turnOuter,d.pos.vKind,ite_true] using underAscent inside)
        (by simpa only [turnOuter,d.pos.vKind,ite_true] using otherInside)
      simpa only [turnInner,d.pos.vKind,ite_true] using rule.mp
        (by simpa only [turnInner,d.pos.vKind,ite_true] using inside)
    · refine Or.inr ⟨fun otherInside => outside ?_,inside⟩
      have rule := stays
        (by simpa only [turnOuter,d.pos.vKind,ite_true] using otherInside)
        (by simpa only [turnOuter,d.pos.vKind,ite_true] using underAscent inside)
      simpa only [turnInner,d.pos.vKind,ite_true] using rule.mpr
        (by simpa only [turnInner,d.pos.vKind,ite_true] using inside)
  · have isRay : label.junction.switchWalls = true := by cases label <;> rfl
    have follows : (tunnelPhase d.first w.get reentry.castSucc ^^ label.junction.switchWalls) =
        tunnelPhase d.first w.get anchor.succ := by
      rw [phase,tunnelPhase_succ,isRay,leaveRay]
    have outcome :=
      exists_order_of_indexed_shortcut d.layout ordered (reentryPage.trans anchorPage.symm)
        label.junction follows step
        (fun k retained page a b crosses => obstruction
          ⟨k,retained,page.trans reentryPage,a,b,by simpa only [isRay,Bool.xor_true] using crosses⟩)
    rw [List.ofFn_get] at outcome
    refine Or.inl ⟨outcome,?_,fun k h => obstruction ⟨k,h⟩⟩
    intro entry exit order before pageEntry pageExit rayEntry rayExit insideEntry insideExit a b c
    have beforeEntry : entry < reentry := by
      change entry.val < exit.val at order
      change exit.val+1 < reentry.val at before
      change entry.val < reentry.val
      omega
    have beforeExit : exit < reentry := by
      change exit.val+1 < reentry.val at before
      exact Nat.lt_of_succ_lt before
    have beforeAnchor : exit.succ < anchor.succ := by
      change exit.val+1 < reentry.val at before
      change reentry.val < anchor.val at ordered
      change exit.val+1 < anchor.val+1
      omega
    have clear {k : Fin w.length} (earlier : k < reentry) (page : k.val%2 = d.pos.v.val%2) (z : Bool) :
        let e := link w.get k z
        ¬ Alternates (d.layout.wallRank (a,reentry.castSucc)).val (d.layout.wallRank (!a,anchor.succ)).val
          (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val := by
      dsimp only
      intro crosses
      exact obstruction ⟨k,Or.inl earlier,page,z,a,Or.symm crosses⟩
    exact ray_return_shortcut_clear_of_exterior_chord d.layout order before beforeAnchor
      rayEntry rayExit outsideReentry outsideAnchor insideEntry insideExit a (!a)
      (clear beforeEntry pageEntry) (clear beforeExit pageExit) b c

end MapFolding.GluingCandidate
