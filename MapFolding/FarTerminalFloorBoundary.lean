import MapFolding.RetargetedTurnCrossing
import MapFolding.ExteriorCrossingRuns

/-! Classify a far re-entry by the end of the original floor projection. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

/-- A floor exit ray that matches the far re-entry with the two
incident tunnels nested in reverse order. -/
structure FarTerminalFloorRay {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (cut reentry : Fin w.length) : Prop where
  onFloor : d.pos.b.start ≤ cut.val
  beforeWest : cut < d.pos.u
  insideAscent : InsideTunnel (wallInterval d.layout.wallRank cut.succ)
    (wallInterval d.layout.wallRank d.pos.v.castSucc)
  outsideDescent : ¬ InsideTunnel (wallInterval d.layout.wallRank cut.succ)
    (wallInterval d.layout.wallRank d.finalEast.castSucc)
  page : cut.val%2 = d.finalEast.val%2
  ray : (w.get cut).switchWalls = true
  labels : w.get cut = w.get reentry
  phase : tunnelPhase d.first w.get cut.castSucc = tunnelPhase d.first w.get reentry.succ
  insideAfter : InsideTunnel (wallInterval d.layout.wallRank cut.succ)
    (wallInterval d.layout.wallRank reentry.castSucc)
  insideBefore : InsideTunnel (wallInterval d.layout.wallRank cut.castSucc)
    (wallInterval d.layout.wallRank reentry.succ)

/-- The end of the original floor projection blocks the retargeting
or supplies a matching floor exit. -/
def FarTerminalFloorBoundary {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry : Fin w.length) : Prop :=
  ∃ cut : Fin w.length, cut.val ≤ d.pos.u.val ∧ cut.val%2 = d.finalEast.val%2 ∧
    (FarTerminalFloorRay d cut reentry ∨
      ∃ a b, let e := link w.get cut a
        Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
          (d.layout.wallRank (b,d.finalEast.castSucc)).val (d.layout.wallRank (b,reentry.succ)).val)

theorem UnmarkedAscentExteriorData.far_terminal_floor_boundary
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {reentry : Fin w.length}
    (after : d.finalEast < reentry) (page : reentry.val%2 = d.finalEast.val%2)
    (ray : (w.get reentry).switchWalls = true)
    (reentryIn : d.pos.d.ContainsGap d.layout (Fin.last (d.before ++ [d.last]).length) reentry.succ)
    (floor : UnmarkedFloorProjection d.pos.d d.suffix.floor d.layout d.finalEast) :
    FarTerminalFloorBoundary d reentry := by
  let cut := floor.exit
  let t := wallInterval d.layout.wallRank
  have cutAt : cut.val = d.suffix.floor.start+floor.count := floor.exitAt
  have atWest : cut.val ≤ d.pos.u.val := by
    have ends := d.suffix.finish
    have within := floor.within
    omega
  have eastAt := d.pos.dBeg
  have descentEnd := d.outerEnd
  have ascentAt := d.pos.cBeg
  have ascentEnd := d.pos.cEnd
  simp only [List.length_nil,Nat.add_zero] at ascentEnd
  have westBefore : d.pos.u < d.finalEast := by
    change d.pos.u.val < d.finalEast.val
    omega
  have cutBefore : cut < d.finalEast := lt_of_le_of_lt atWest westBefore
  have oldFar : d.pos.d.gap (Fin.last (d.before ++ [d.last]).length) = d.finalEast.castSucc :=
    Fin.ext d.outerEnd
  have arrival : InsideTunnel (t reentry.succ) (t d.finalEast.castSucc) := by
    rw [← oldFar]
    exact reentryIn
  have eastTurn : InsideTunnel (t d.finalEast.succ) (t d.finalEast.castSucc) := by
    simpa only [TunnelStep,d.finalKind] using d.layout.step d.finalEast
  have inside : InsideTunnel (t cut.castSucc) (t d.finalEast.castSucc) :=
    ⟨eastTurn.1.trans floor.finalInside.1,floor.finalInside.2.trans eastTurn.2⟩
  have descentRays (j : Fin (d.before ++ [d.last]).length) :
      (w.get (d.pos.d.junction j)).switchWalls = true := by
    rw [d.pos.readD]
    cases (d.before ++ [d.last]).get j <;> rfl
  have atCut : cut.val%2 = d.finalEast.val%2 := floor.exitPage
  refine ⟨cut,atWest,atCut,?_⟩
  by_cases west : cut = d.pos.u
  · have eastAtWest : d.pos.v.castSucc = d.pos.u.succ := Fin.ext (ascentEnd.symm.trans ascentAt)
    have outer : InsideTunnel (t d.finalEast.castSucc) (t d.pos.u.succ) := by
      rw [← oldFar,← eastAtWest]
      exact floor.hosts_inside_ascent descentRays d.pos.vKind d.pos.dBeg d.suffix.inside _
    have westPage : d.pos.u.val%2 = reentry.val%2 := by rw [← west,atCut,page]
    have westInside : InsideTunnel (t d.pos.u.castSucc) (t d.finalEast.castSucc) := by
      rw [← west]
      exact inside
    obtain ⟨b,links⟩ := d.layout.west_crosses_east_retarget (westBefore.trans after)
      westPage d.pos.uKind ray westInside outer arrival
    exact Or.inr ⟨b,b,by simpa only [west] using links⟩
  · have strictlyBefore : cut < d.pos.u := lt_of_le_of_ne (show cut ≤ d.pos.u from atWest) west
    have floorRays (j : Fin d.suffix.rays.length) :
        (w.get (d.suffix.floor.junction j)).switchWalls = true := by
      rw [d.suffix.reads]
      cases d.suffix.rays.get j <;> rfl
    have floorRay : (w.get cut).switchWalls = true := by
      let j : Fin d.suffix.rays.length := ⟨floor.count,by
        have ends := d.suffix.finish
        change cut.val < d.pos.u.val at strictlyBefore
        omega⟩
      have eq : cut = d.suffix.floor.junction j := Fin.ext cutAt
      rw [eq]
      exact floorRays j
    have outside : ¬ InsideTunnel (t cut.succ) (t d.finalEast.castSucc) := by
      intro held
      have walls := floor.exitWalls false
      rw [oldFar] at walls
      have width : (t cut.succ).1 < (t cut.succ).2 := d.layout.ordered _
      change (t cut.succ).1 < (t d.finalEast.castSucc).1 ∨
        (t d.finalEast.castSucc).2 < (t cut.succ).1 at walls
      rcases walls with below | above
      · exact Nat.lt_asymm below held.1
      · exact Nat.lt_asymm above (width.trans held.2)
    rcases d.layout.floor_ray_at_east_retarget cutBefore after atCut page.symm floorRay ray
      inside outside arrival with nested | crosses
    · have onFloor : d.pos.b.start ≤ cut.val := by
        have begins := d.suffix.offset
        omega
      let p : Fin (d.suffix.rays.length+1) := ⟨floor.count,Nat.lt_succ_of_le floor.within⟩
      have floorPort : d.suffix.floor.gap p = cut.castSucc := Fin.ext cutAt.symm
      have sameParity : p.val%2 = (d.before ++ [d.last]).length%2 := by
        have side := floor.sameStart
        change floor.count%2 = _
        omega
      have floorPhase : tunnelPhase d.first w.get cut.castSucc =
          tunnelPhase d.first w.get d.finalEast.castSucc := by
        rw [← floorPort,← oldFar,RayProjection.phase_along_ray_run d.suffix.floor floorRays,
          RayProjection.phase_along_ray_run d.pos.d descentRays,← floor.phase,sameParity,Fin.val_last]
      have terminalAt := d.terminalStart
      have terminalEnd := d.terminal_finishes_word
      have ordered : d.finalEast.val < reentry.val := after
      let q : Fin (d.ending.length+1) := ⟨reentry.val+1-d.terminal.start,by
        have bound := reentry.isLt
        omega⟩
      have rightPort : d.terminal.gap q = reentry.succ := Fin.ext (by
        change d.terminal.start+(reentry.val+1-d.terminal.start) = reentry.val+1
        omega)
      have leftPort : d.terminal.gap 0 = d.finalEast.succ := Fin.ext terminalAt
      have even : q.val%2 = 0 := by
        change (reentry.val+1-d.terminal.start)%2 = 0
        omega
      have terminalRays (j : Fin d.ending.length) : (w.get (d.terminal.junction j)).switchWalls = true := by
        rw [d.terminalReads]
        cases d.ending.get j <;> rfl
      have arrivalPhase : tunnelPhase d.first w.get reentry.succ =
          tunnelPhase d.first w.get d.finalEast.castSucc := by
        rw [← rightPort,RayProjection.phase_along_ray_run d.terminal terminalRays,leftPort,
          tunnelPhase_succ,d.finalKind]
        simp [even,Junction.switchWalls]
      have reversePhase : tunnelPhase d.first w.get cut.succ = tunnelPhase d.first w.get reentry.castSucc := by
        have toggled := arrivalPhase
        rw [tunnelPhase_succ,ray,Bool.xor_true] at toggled
        rw [tunnelPhase_succ,floorRay,Bool.xor_true,floorPhase,← toggled,Bool.not_not]
      have inAscent : InsideTunnel (t cut.succ) (t d.pos.v.castSucc) := by
        have ends := d.suffix.finish
        change cut.val < d.pos.u.val at strictlyBefore
        let j : Fin (d.suffix.rays.length+1) := ⟨floor.count+1,by omega⟩
        have eq : d.suffix.floor.gap j = cut.succ := Fin.ext (by
          change d.suffix.floor.start+(floor.count+1) = cut.val+1
          omega)
        rw [← eq]
        exact d.suffix.inside j
      exact Or.inl ⟨onFloor,strictlyBefore,inAscent,outside,atCut,floorRay,
        ray_label_eq_of_reversed_nested_tunnels d.layout floorRay ray reversePhase nested.2 nested.1,
        floorPhase.trans arrivalPhase.symm,nested.2,nested.1⟩
    · exact Or.inr crosses

end MapFolding.GluingCandidate
