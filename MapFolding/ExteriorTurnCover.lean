import MapFolding.RaySlotAssembly

/-! A ray can meet an enclosing turn on the same folded page. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

private theorem same_cover_of_laminar_intervals {u v p q : Nat × Nat}
    (uWidth : u.1 < u.2) (vWidth : v.1 < v.2) (pWidth : p.1 < p.2) (qWidth : q.1 < q.2)
    (vInside : InsideTunnel v u) (pInside : InsideTunnel p u) (relative : LaminarTunnels p v)
    (lo : ¬ Alternates u.1 v.1 p.1 q.2) (hi : ¬ Alternates u.2 v.2 p.2 q.1)
    (loDistinct : u.1 ≠ q.2 ∧ v.1 ≠ q.2) (hiDistinct : u.2 ≠ q.1 ∧ v.2 ≠ q.1) :
    (BetweenWalls u.1 v.1 p.1 ↔ BetweenWalls u.1 v.1 p.2) ∧
      (BetweenWalls u.2 v.2 p.1 ↔ BetweenWalls u.2 v.2 p.2) := by
  rcases relative with left | right | inside | surrounds <;>
    simp only [InsideTunnel, BelowTunnel, Alternates, BetweenWalls] at * <;> omega

/-- If the near port lies inside a turn's enclosing tunnel, both port
walls have the same relation to each turn link on the ray's page. The
turn cannot close around a tunnel strictly inside the near port, since
its two links would then force the ray's far walls into reverse order. -/
theorem PartialWallOrder.same_cover_of_enclosing_turn
    {n : Nat} {first : Bool} {word : Fin n → Junction} {columns : Finset (Column n)}
    (old : PartialWallOrder first word columns) {j k : Fin n} {port far outer child : Column n}
    (rayKept : RetainedCut columns j) (turnKept : RetainedCut columns k)
    (different : k ≠ j) (page : k.val % 2 = j.val % 2)
    (ray : (word j).switchWalls = true)
    (rayPorts : (j.castSucc = port ∧ j.succ = far) ∨ (j.castSucc = far ∧ j.succ = port))
    (turnPorts : (k.castSucc = outer ∧ k.succ = child) ∨ (k.castSucc = child ∧ k.succ = outer))
    (inside : InsideTunnel (coordinateInterval old.coord port) (coordinateInterval old.coord outer))
    (childInside : InsideTunnel (coordinateInterval old.coord child) (coordinateInterval old.coord outer))
    (b : Bool) :
    let e := link word k b
    BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (false, port)) ↔
      BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (true, port)) := by
  have portMem : port ∈ columns := rayPorts.elim (fun eq => eq.1 ▸ rayKept.1) (fun eq => eq.2 ▸ rayKept.2)
  have farMem : far ∈ columns := rayPorts.elim (fun eq => eq.2 ▸ rayKept.2) (fun eq => eq.1 ▸ rayKept.1)
  have outerMem : outer ∈ columns := turnPorts.elim (fun eq => eq.1 ▸ turnKept.1) (fun eq => eq.2 ▸ turnKept.2)
  have childMem : child ∈ columns := turnPorts.elim (fun eq => eq.2 ▸ turnKept.2) (fun eq => eq.1 ▸ turnKept.1)
  have turn : (word k).switchWalls = false := by
    let left := coordinateInterval old.coord k.castSucc
    let right := coordinateInterval old.coord k.succ
    have leftWidth : left.1 < left.2 := old.ordered _ turnKept.1
    have rightWidth : right.1 < right.2 := old.ordered _ turnKept.2
    have nested : InsideTunnel left right ∨ InsideTunnel right left := by
      rcases turnPorts with ⟨l, r⟩ | ⟨l, r⟩
      · exact Or.inr (by simpa only [left, right, l, r] using childInside)
      · exact Or.inl (by simpa only [left, right, l, r] using childInside)
    have step : TunnelStep (word k) (tunnelPhase first word k.castSucc) left right := old.step k turnKept
    cases kind : word k <;> cases phase : tunnelPhase first word k.castSucc <;>
      simp only [kind, phase, TunnelStep, Junction.switchWalls, Bool.false_eq_true, ↓reduceIte] at step ⊢ <;>
      simp only [InsideTunnel, BelowTunnel] at nested step <;> omega
  have distinctColumns {a c : Column n} (ak : a = k.castSucc ∨ a = k.succ) (cj : c = j.castSucc ∨ c = j.succ) :
      a ≠ c := by
    obtain ⟨hc, hs, sc, ss⟩ := separated_cuts different page
    rcases ak with rfl | rfl <;> rcases cj with rfl | rfl <;> assumption
  have portAt : port = j.castSucc ∨ port = j.succ := rayPorts.elim (fun p => Or.inl p.1.symm) (fun p => Or.inr p.2.symm)
  have farAt : far = j.castSucc ∨ far = j.succ := rayPorts.elim (fun p => Or.inr p.2.symm) (fun p => Or.inl p.1.symm)
  have outerAt : outer = k.castSucc ∨ outer = k.succ :=
    turnPorts.elim (fun p => Or.inl p.1.symm) (fun p => Or.inr p.2.symm)
  have childAt : child = k.castSucc ∨ child = k.succ :=
    turnPorts.elim (fun p => Or.inr p.2.symm) (fun p => Or.inl p.1.symm)
  have distinctRanks {a c : Column n} (am : a ∈ columns) (cm : c ∈ columns) (ne : a ≠ c) (s t : Bool) :
      old.coord (s, a) ≠ old.coord (t, c) := fun eq => ne (congrArg Prod.snd (old.distinct am cm eq))
  have avoids (a tag : Bool) : ¬ Alternates (old.coord (tag, outer)) (old.coord (tag, child))
      (old.coord (a, port)) (old.coord (!a, far)) := by
    rcases turnPorts with ⟨outerL, childR⟩ | ⟨childL, outerR⟩ <;>
      rcases rayPorts with ⟨portL, farR⟩ | ⟨farL, portR⟩
    · simpa only [linkCrosses, link, turn, ray, Bool.xor_false, Bool.xor_true, outerL, childR, portL, farR]
        using old.links k j turnKept rayKept different page tag a
    · simpa only [linkCrosses, link, turn, ray, Bool.xor_false, Bool.xor_true, Bool.not_not,
        outerL, childR, farL, portR, Alternates, min_comm, max_comm]
        using old.links k j turnKept rayKept different page tag (!a)
    · simpa only [linkCrosses, link, turn, ray, Bool.xor_false, Bool.xor_true,
        childL, outerR, portL, farR, Alternates, min_comm, max_comm]
        using old.links k j turnKept rayKept different page tag a
    · simpa only [linkCrosses, link, turn, ray, Bool.xor_false, Bool.xor_true, Bool.not_not,
        childL, outerR, farL, portR, Alternates, min_comm, max_comm]
        using old.links k j turnKept rayKept different page tag (!a)
  have together := same_cover_of_laminar_intervals (u := coordinateInterval old.coord outer)
    (v := coordinateInterval old.coord child) (p := coordinateInterval old.coord port)
    (q := coordinateInterval old.coord far) (old.ordered _ outerMem) (old.ordered _ childMem)
    (old.ordered _ portMem) (old.ordered _ farMem) childInside inside
    (old.laminar portMem childMem (distinctColumns childAt portAt).symm) (avoids false false) (avoids true true)
    ⟨distinctRanks outerMem farMem (distinctColumns outerAt farAt) false true,
      distinctRanks childMem farMem (distinctColumns childAt farAt) false true⟩
    ⟨distinctRanks outerMem farMem (distinctColumns outerAt farAt) true false,
      distinctRanks childMem farMem (distinctColumns childAt farAt) true false⟩
  have symmetric (tag : Bool) (a : Bool) :
      BetweenWalls (old.coord (tag, child)) (old.coord (tag, outer)) (old.coord (a, port)) ↔
        BetweenWalls (old.coord (tag, outer)) (old.coord (tag, child)) (old.coord (a, port)) := or_comm
  rcases turnPorts with ⟨left, right⟩ | ⟨left, right⟩ <;> cases b <;>
    simp only [link, left, right, turn, Bool.xor_false]
  · simpa only [coordinateInterval] using together.1
  · simpa only [coordinateInterval] using together.2
  · rw [symmetric false false, symmetric false true]
    exact together.1
  · rw [symmetric true false, symmetric true true]
    exact together.2

end MapFolding.TunnelInsertion
