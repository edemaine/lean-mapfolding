import MapFolding.EastTurnRetarget

/-! Identify a west turn that necessarily blocks a far retargeting. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly

/-- A retained west turn blocks a new east turn when its two tunnels
straddle the original outer tunnel and the re-entry ray is on its page. -/
theorem west_crosses_east_retarget
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {west east entry : Fin n} (before : west < entry)
    (page : west.val%2 = entry.val%2)
    (westKind : word west = .west) (entryRay : (word entry).switchWalls = true)
    (westInner : InsideTunnel (wallInterval layout.wallRank west.castSucc)
      (wallInterval layout.wallRank east.castSucc))
    (westOuter : InsideTunnel (wallInterval layout.wallRank east.castSucc)
      (wallInterval layout.wallRank west.succ))
    (arrival : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank east.castSucc)) :
    ∃ b, let e := link word west b
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,east.castSucc)).val (layout.wallRank (b,entry.succ)).val := by
  let t := wallInterval layout.wallRank
  have arrives : InsideTunnel (t entry.succ) (t west.succ) :=
    ⟨westOuter.1.trans arrival.1,arrival.2.trans westOuter.2⟩
  have turn : (word west).switchWalls = false := by rw [westKind]; rfl
  have regions := TunnelForest.turn_ray_regions layout before.ne page turn entryRay
  simp [turnInner,turnOuter,westKind] at regions
  have noEnclosing (encloses : InsideTunnel (t west.castSucc) (t entry.succ)) : False := by
    have ordered : (t west.castSucc).1 < (t west.castSucc).2 := layout.ordered _
    rcases regions with direct | bands
    · exact Nat.lt_asymm encloses.1 (direct.2.resolve_left (fun h => h arrives)).1
    · rcases bands.2.2 with ⟨_,below⟩ | ⟨_,above⟩
      · exact Nat.lt_asymm below (ordered.trans encloses.2)
      · exact Nat.lt_asymm above (encloses.1.trans ordered)
  have distinct : entry.succ ≠ west.castSucc := by
    have vals : west.val < entry.val := before
    intro eq
    have h := congrArg Fin.val eq
    simp only [Fin.val_succ,Fin.val_castSucc] at h
    omega
  have crossesLow (closer : (t west.castSucc).1 < (t entry.succ).1) :
      Alternates (layout.wallRank (false,west.castSucc)).val (layout.wallRank (false,west.succ)).val
        (layout.wallRank (false,east.castSucc)).val (layout.wallRank (false,entry.succ)).val := by
    have a := westOuter.1
    have b := westInner.1
    change Alternates (t west.castSucc).1 (t west.succ).1 (t east.castSucc).1 (t entry.succ).1
    unfold Alternates
    rw [min_eq_right (a.trans b).le,max_eq_left (a.trans b).le,
      min_eq_left (b.trans closer).le,max_eq_right (b.trans closer).le]
    exact Or.inl ⟨a,b,closer⟩
  have crossesHigh (closer : (t entry.succ).2 < (t west.castSucc).2) :
      Alternates (layout.wallRank (true,west.castSucc)).val (layout.wallRank (true,west.succ)).val
        (layout.wallRank (true,east.castSucc)).val (layout.wallRank (true,entry.succ)).val := by
    have a := westOuter.2
    have b := westInner.2
    change Alternates (t west.castSucc).2 (t west.succ).2 (t east.castSucc).2 (t entry.succ).2
    unfold Alternates
    rw [min_eq_left (b.trans a).le,max_eq_right (b.trans a).le,
      min_eq_right (closer.trans b).le,max_eq_left (closer.trans b).le]
    exact Or.inr ⟨closer,b,a⟩
  have ordered : (t west.castSucc).1 < (t west.castSucc).2 := layout.ordered _
  rcases layout.laminar distinct with low | high | within | encloses
  · exact ⟨true,by simpa only [link,turn,Bool.xor_false] using crossesHigh (low.trans ordered)⟩
  · exact ⟨false,by simpa only [link,turn,Bool.xor_false] using crossesLow (ordered.trans high)⟩
  · exact ⟨false,by simpa only [link,turn,Bool.xor_false] using crossesLow within.1⟩
  · exact (noEnclosing encloses).elim


/-- An earlier ray leaving the turn's outer tunnel either fits both
tunnels of the far re-entry in reverse order or blocks the retargeting. -/
theorem floor_ray_at_east_retarget
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {floor east entry : Fin n} (before : floor < east) (later : east < entry)
    (page : floor.val%2 = east.val%2) (entryPage : east.val%2 = entry.val%2)
    (floorRay : (word floor).switchWalls = true) (entryRay : (word entry).switchWalls = true)
    (floorIn : InsideTunnel (wallInterval layout.wallRank floor.castSucc)
      (wallInterval layout.wallRank east.castSucc))
    (floorOut : ¬ InsideTunnel (wallInterval layout.wallRank floor.succ)
      (wallInterval layout.wallRank east.castSucc))
    (arrives : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank east.castSucc)) :
    (InsideTunnel (wallInterval layout.wallRank floor.castSucc) (wallInterval layout.wallRank entry.succ) ∧
      InsideTunnel (wallInterval layout.wallRank floor.succ) (wallInterval layout.wallRank entry.castSucc)) ∨
    ∃ a b, let e := link word floor a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,east.castSucc)).val (layout.wallRank (b,entry.succ)).val := by
  classical
  by_cases crossing : ∃ a b, let e := link word floor a
    Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
      (layout.wallRank (b,east.castSucc)).val (layout.wallRank (b,entry.succ)).val
  · exact Or.inr crossing
  · let t := wallInterval layout.wallRank
    have clear (p q : Bool) :
        ¬ Alternates (wallOf (t east.castSucc) p) (wallOf (t entry.succ) p)
          (wallOf (t floor.castSucc) q) (wallOf (t floor.succ) (!q)) := by
      intro h
      apply crossing
      refine ⟨q,p,?_⟩
      have swapped : Alternates (wallOf (t floor.castSucc) q) (wallOf (t floor.succ) (!q))
          (wallOf (t east.castSucc) p) (wallOf (t entry.succ) p) := Or.symm h
      cases p <;> cases q <;>
        simpa only [link,floorRay,Bool.xor_true,Bool.not_false,Bool.not_true,t,wallOf,wallInterval,
          Bool.false_eq_true,ite_false,ite_true] using swapped
    have apartEast := separated_cuts before.ne page
    have apartEntry := separated_cuts (before.trans later).ne (page.trans entryPage)
    have regions := (turn_ray_links_noncrossing_iff arrives (layout.ordered entry.succ)
      (layout.ordered floor.castSucc) (layout.ordered floor.succ)
      (layout.laminar apartEast.1) (layout.laminar apartEntry.2.1)
      (layout.laminar apartEast.2.2.1) (layout.laminar apartEntry.2.2.2)).mp clear
    have fits := ((regions.resolve_right (fun h => floorOut h.2.1)).1.resolve_left (fun h => h floorIn))
    have across := ray_interiors_iff_of_noncrossing (before.trans later).ne' (page.trans entryPage).symm
      entryRay layout.ordered layout.laminar (layout.step entry)
      (layout.links entry floor (before.trans later).ne' (page.trans entryPage).symm)
    refine Or.inl ⟨fits,((across.mp (Or.inr fits)).resolve_right fun inArrival => floorOut ?_)⟩
    exact ⟨arrives.1.trans inArrival.1,inArrival.2.trans arrives.2⟩

end MapFolding.TunnelWallOrder
