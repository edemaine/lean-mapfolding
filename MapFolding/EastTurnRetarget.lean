import MapFolding.TerminalReturnShortcut
import MapFolding.ShortcutWord

/-! Retarget an east turn to the inner tunnel of a later re-entry ray. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly JunctionInterval

/-- A ray on an east turn's page that enters the outer tunnel from
outside must enter its inner tunnel. -/
theorem enters_inner_tunnel_of_east_reentry
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {east entry : Fin n} (different : east ≠ entry) (page : east.val%2 = entry.val%2)
    (eastKind : word east = .east) (ray : (word entry).switchWalls = true)
    (inside : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank east.castSucc))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank east.castSucc)) :
    InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank east.succ) := by
  have turn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have regions := TunnelForest.turn_ray_regions layout different page turn ray
  simp only [turnOuter,turnInner,eastKind,ite_true] at regions
  exact ((regions.resolve_right (fun h => outside h.1)).2.resolve_left (fun h => h inside))

/-- A retained link obstructing the retargeted east turn crosses
between the original inner tunnel and the exterior of the outer
tunnel. -/
theorem crossing_east_retarget_requires_old_inner
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {east entry kept : Fin n} (eastEntry : east < entry) (eastKept : kept ≠ east) (entryKept : kept ≠ entry)
    (onPage : kept.val%2 = east.val%2) (entryPage : east.val%2 = entry.val%2)
    (eastKind : word east = .east) (entryRay : (word entry).switchWalls = true)
    (inside : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank east.castSucc))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank east.castSucc))
    {a b : Bool}
    (crosses : let e := link word kept a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,east.castSucc)).val (layout.wallRank (b,entry.succ)).val) :
    let t := wallInterval layout.wallRank
    (InsideTunnel (t kept.castSucc) (t east.succ) ∧ ¬ InsideTunnel (t kept.succ) (t east.castSucc)) ∨
      (¬ InsideTunnel (t kept.castSucc) (t east.castSucc) ∧ InsideTunnel (t kept.succ) (t east.succ)) := by
  let e := link word kept a
  let t := wallInterval layout.wallRank
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have nested := layout.enters_inner_tunnel_of_east_reentry eastEntry.ne entryPage eastKind entryRay inside outside
  have diff {j : Fin n} (ne : kept ≠ j) (same : kept.val%2 = j.val%2) (p q : Bool) :
      kept.val+p.toNat ≠ j.val+q.toNat := by
    have neVal := Fin.val_injective.ne ne
    cases p <;> cases q <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have rankNe {p q : Wall n} (ne : p.2.val ≠ q.2.val) : (layout.wallRank p).val ≠ (layout.wallRank q).val :=
    fun eq => ne (congrArg (fun v : Wall n => v.2.val) (layout.distinct (Fin.ext eq)))
  have aligned : kept.val%2 = entry.val%2 := onPage.trans entryPage
  have rankLeft (p : Bool) : (layout.wallRank e.1).val ≠
      (layout.wallRank (b,if p then east.succ else east.castSucc)).val := by
    cases p
    · exact rankNe (diff eastKept onPage false false)
    · exact rankNe (diff eastKept onPage false true)
  have rankRight (p : Bool) : (layout.wallRank e.2).val ≠
      (layout.wallRank (b,if p then east.succ else east.castSucc)).val := by
    cases p
    · exact rankNe (diff eastKept onPage true false)
    · exact rankNe (diff eastKept onPage true true)
  have entryLeft : (layout.wallRank e.1).val ≠ (layout.wallRank (b,entry.succ)).val :=
    rankNe (diff entryKept aligned false true)
  have entryRight : (layout.wallRank e.2).val ≠ (layout.wallRank (b,entry.succ)).val :=
    rankNe (diff entryKept aligned true true)
  have retainPre := not_alternates_iff_between_walls (rankLeft false) entryLeft (rankRight false) entryRight
  have retainInner := not_alternates_iff_between_walls entryLeft (rankLeft true) entryRight (rankRight true)
  have old := layout.same_side_link_between eastKept onPage a b
  simp only [link,eastTurn,Bool.xor_false] at old
  have crossingInner : Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
      (layout.wallRank (b,entry.succ)).val (layout.wallRank (b,east.succ)).val := by
    by_contra clear
    exact (retainPre.mpr (old.trans (retainInner.mp clear).symm)) crosses
  have someInner := crossing_shortcut_requires_endpoint_inside layout
    (show kept.castSucc ≠ east.succ from Fin.ne_of_val_ne (diff eastKept onPage false true))
    (show kept.succ ≠ east.succ from Fin.ne_of_val_ne (diff eastKept onPage true true)) nested crossingInner
  have notBoth (left : InsideTunnel (t kept.castSucc) (t east.succ))
      (right : InsideTunnel (t kept.succ) (t east.succ)) : False := by
    have viaRay := layout.same_side_link_between entryKept aligned a (!b)
    simp only [link,entryRay,Bool.xor_true,Bool.not_not] at viaRay
    have exitApart := disjoint_of_leaving_host layout inside outside ((ray_tunnels_disjoint layout entryRay).symm)
    have hiOuter : InsideTunnel (t east.succ) (t east.castSucc) := by
      simpa only [eastKind,TunnelStep] using layout.step east
    have wallInside {p : Fin (n+1)} (held : InsideTunnel (t p) (t east.succ)) (z : Bool) :
        (t east.succ).1 < (layout.wallRank (z,p)).val ∧
          (layout.wallRank (z,p)).val < (t east.succ).2 := by
      have width := layout.ordered p
      cases z <;> simp only [t,InsideTunnel,wallInterval,Fin.lt_def] at * <;> omega
    have l := wallInside left a
    have r := wallInside right (a ^^ (word kept).switchWalls)
    have notAtInner : ¬ BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,east.succ)).val := by
      intro h
      cases b <;> simp only [t,e,link,BetweenWalls,wallInterval] at l r h <;> omega
    have notAtOuter : ¬ BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (!b,entry.castSucc)).val := by
      have ordered : (t entry.castSucc).1 < (t entry.castSucc).2 := layout.ordered _
      have exterior : (layout.wallRank (!b,entry.castSucc)).val < (t east.succ).1 ∨
          (t east.succ).2 < (layout.wallRank (!b,entry.castSucc)).val := by
        cases b <;> rcases exitApart with apart | apart <;>
          simp only [t,BelowTunnel,InsideTunnel,wallInterval,Bool.not_false,Bool.not_true]
            at hiOuter ordered apart ⊢ <;> omega
      intro held
      change BetweenWalls _ _ _ at held
      simp only [e,link,BetweenWalls] at held
      omega
    exact (retainInner.mpr (iff_of_false (fun h => notAtOuter (viaRay.mpr h)) notAtInner)) crossingInner
  have eastStep := layout.step east
  rw [eastKind] at eastStep
  have underOuter {p : Fin (n+1)} (nested : InsideTunnel (t p) (t east.succ)) :
      InsideTunnel (t p) (t east.castSucc) :=
    ⟨eastStep.1.trans nested.1,nested.2.trans eastStep.2⟩
  cases ray : (word kept).switchWalls
  · have turn := layout.turn_inner_inside kept ray
    have choice (h : InsideTunnel (t (turnInner word kept)) (t east.succ)) :
        InsideTunnel (t (turnOuter word kept)) (t east.succ) ∨
          InsideTunnel (t east.castSucc) (t (turnOuter word kept)) := by
      simpa only [turnInner,turnOuter,eastKind,ite_true] using
        layout.same_side_nested_turns_outer_choice eastKept.symm onPage.symm eastTurn ray
          (by simpa only [turnInner,eastKind,ite_true] using h)
    have atInner : InsideTunnel (t (turnInner word kept)) (t east.succ) := by
      cases kind : word kept <;>
          simp [kind,turnInner,turnOuter,Junction.switchWalls] at ray turn ⊢
      · exact someInner.elim (fun h => ⟨h.1.trans turn.1,turn.2.trans h.2⟩) id
      · exact someInner.elim id (fun h => ⟨h.1.trans turn.1,turn.2.trans h.2⟩)
    have outerApart (notOuter : ¬ InsideTunnel (t (turnOuter word kept)) (t east.succ)) :
        ¬ InsideTunnel (t (turnOuter word kept)) (t east.castSucc) := by
      intro buried
      exact Nat.lt_asymm buried.1 ((choice atInner).resolve_left notOuter).1
    cases kind : word kept <;>
        simp [kind,turnInner,turnOuter,Junction.switchWalls] at ray atInner outerApart
    · exact Or.inr ⟨outerApart (fun h => notBoth h atInner),atInner⟩
    · exact Or.inl ⟨atInner,outerApart (notBoth atInner)⟩
  · have stays (left : InsideTunnel (t kept.castSucc) (t east.castSucc))
        (right : InsideTunnel (t kept.succ) (t east.castSucc)) :
        InsideTunnel (t kept.castSucc) (t east.succ) ↔ InsideTunnel (t kept.succ) (t east.succ) := by
      simpa only [turnInner,eastKind,ite_true] using
        layout.ray_stays_in_turn_inner eastKept.symm onPage.symm eastTurn ray
          (by simpa only [turnOuter,eastKind,ite_true] using left)
          (by simpa only [turnOuter,eastKind,ite_true] using right)
    rcases someInner with left | right
    · exact Or.inl ⟨left,fun h => notBoth left ((stays (underOuter left) h).mp left)⟩
    · exact Or.inr ⟨fun h => notBoth ((stays h (underOuter right)).mpr right) right,right⟩

end MapFolding.TunnelWallOrder

namespace MapFolding.TunnelWallOrder

open StackAssembly JunctionInterval

/-- Retargeting a terminal east turn either retains the order of the
surviving walls or has a retained link connecting the old inner tunnel
to the exterior of the old outer tunnel. -/
theorem east_retarget_or_crossing {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) {east entry : Fin w.length}
    (ordered : east < entry) (page : east.val%2 = entry.val%2)
    (eastKind : w.get east = .east)
    (rays : ∀ k : Fin w.length, east < k → k ≤ entry → (w.get k).switchWalls = true)
    (inside : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank east.castSucc))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank east.castSucc)) :
    (let reduced := w.take east.val ++ Junction.east :: w.drop (entry.val+1)
     ∃ shorter : TunnelWallOrder first reduced.get,
       ∃ col : Fin (reduced.length+1) → Fin (w.length+1),
         (∀ p, (col p).val = if p.val ≤ east.val then p.val else p.val + (entry.val-east.val)) ∧
         ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
           layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2)) ∨
    (∃ k : Fin w.length, (k < east ∨ entry < k) ∧ k.val%2 = east.val%2 ∧
      (let t := wallInterval layout.wallRank
       (InsideTunnel (t k.castSucc) (t east.succ) ∧ ¬ InsideTunnel (t k.succ) (t east.castSucc)) ∨
         (¬ InsideTunnel (t k.castSucc) (t east.castSucc) ∧ InsideTunnel (t k.succ) (t east.succ))) ∧
      ∃ a b, let e := link w.get k a
        Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,east.castSucc)).val (layout.wallRank (b,entry.succ)).val) := by
  classical
  by_cases crossing : ∃ k : Fin w.length, (k < east ∨ entry < k) ∧ k.val%2 = east.val%2 ∧
    ∃ a b, let e := link w.get k a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,east.castSucc)).val (layout.wallRank (b,entry.succ)).val
  · obtain ⟨k,kept,side,a,b,crosses⟩ := crossing
    have neEast : k ≠ east := kept.elim (·.ne) (fun h => (ordered.trans h).ne')
    have neEntry : k ≠ entry := kept.elim (fun h => (h.trans ordered).ne) (·.ne')
    exact Or.inr ⟨k,kept,side,layout.crossing_east_retarget_requires_old_inner ordered neEast neEntry
      side page eastKind (rays entry ordered le_rfl) inside outside crosses,a,b,crosses⟩
  · have order : east.val < entry.val := ordered
    let length := entry.val-east.val
    let middle : JunctionInterval w.length length := ⟨east.val+1,by
      have bound := entry.isLt
      dsimp only [length]
      omega⟩
    have liesIn (j : Fin length) : east < middle.junction j ∧ middle.junction j ≤ entry := by
      have bound := j.isLt
      change j.val < entry.val-east.val at bound
      change east.val < east.val+1+j.val ∧ east.val+1+j.val ≤ entry.val
      omega
    have middleRays (j : Fin length) : (w.get (middle.junction j)).switchWalls = true :=
      rays _ (liesIn j).1 (liesIn j).2
    have begins : middle.gap 0 = east.succ := Fin.ext (by simp [middle,gap])
    have ends : middle.gap (Fin.last length) = entry.succ := Fin.ext (by
      change east.val+1+length = entry.val+1
      dsimp only [length]
      omega)
    have even : length%2 = 0 := by dsimp only [length]; omega
    have phase : (tunnelPhase first w.get east.castSucc ^^ Junction.east.switchWalls) =
        tunnelPhase first w.get entry.succ := by
      rw [← ends,RayProjection.phase_along_ray_run middle middleRays,begins,tunnelPhase_succ,eastKind]
      simp [even,Junction.switchWalls]
    have result := exists_order_of_indexed_shortcut layout ordered page .east phase
      (show TunnelStep .east _ _ _ from inside)
      (fun k kept side a b crosses => crossing ⟨k,kept,side,a,b,
        by simpa only [Junction.switchWalls,Bool.xor_false] using crosses⟩)
    rw [List.ofFn_get] at result
    exact Or.inl result

end MapFolding.TunnelWallOrder
