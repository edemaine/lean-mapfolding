import MapFolding.WallSlot

/-! Join two retained wall orders at a single ray by placing one in a
slot adjacent to the ray's port in the other. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}
variable {primary secondary : Finset (Column n)}

/-- At the base port, a retained link may enclose both walls. The
inserted order occupies one slot, so both base walls must have the
same covering relation to each link on the ray's page. -/
theorem exists_order_of_one_ray_of_same_cover (base : PartialWallOrder first word primary)
    (inserted : PartialWallOrder first word secondary)
    (apart : Disjoint primary secondary) {j : Fin n} {p q : Column n}
    (hp : p ∈ primary) (hq : q ∈ secondary)
    (ports : (j.castSucc = p ∧ j.succ = q) ∨ (j.castSucc = q ∧ j.succ = p))
    (ray : (word j).switchWalls = true)
    (cuts : ∀ k, RetainedCut (primary ∪ secondary) k →
      k = j ∨ RetainedCut primary k ∨ RetainedCut secondary k)
    (baseTogether : ∀ k, RetainedCut primary k → k.val % 2 = j.val % 2 → ∀ b,
      let e := link word k b
      BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (false, p)) ↔
        BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (true, p)))
    (insertedFree : ∀ a, inserted.Exposed (j.val % 2) (a, q)) :
    ∃ out : PartialWallOrder first word (primary ∪ secondary),
      (∀ w, out.coord w < 2 * (n + 1)) ∧
      (∀ {a b}, a ∈ primary → b ∈ primary →
        InsideTunnel (coordinateInterval base.coord a) (coordinateInterval base.coord b) →
        InsideTunnel (coordinateInterval out.coord a) (coordinateInterval out.coord b)) ∧
      (∀ {a b}, a ∈ secondary → b ∈ secondary →
        InsideTunnel (coordinateInterval inserted.coord a) (coordinateInterval inserted.coord b) →
        InsideTunnel (coordinateInterval out.coord a) (coordinateInterval out.coord b)) ∧
      (∀ {a b}, a ∈ secondary → b ∈ primary →
        InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord b) →
        InsideTunnel (coordinateInterval out.coord a) (coordinateInterval out.coord b)) ∧
      ∀ {page wall}, wall.2 ∈ primary → page ≠ j.val % 2 →
        base.Exposed page wall → out.Exposed page wall := by
  let above := (word j == .south) ^^ (tunnelPhase first word j.castSucc ^^ decide (j.castSucc = p))
  let s := portSlot base.coord p above
  obtain ⟨placement⟩ := WallSlot.nonempty base inserted apart s
  have linkStep : TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (coordinateInterval placement.coord j.castSucc) (coordinateInterval placement.coord j.succ) := by
    have place := placement.outside_port hp hq (above := above) rfl
    rcases ports with ⟨left, right⟩ | ⟨left, right⟩
    · rw [← left, ← right] at place
      unfold above at place
      simp only [left, decide_true] at place
      cases kind : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
        simp_all [TunnelStep, Junction.switchWalls]
    · have neq : j.castSucc ≠ p := fun eq => Finset.disjoint_left.mp apart (eq.symm ▸ hp) (left.symm ▸ hq)
      rw [← left, ← right] at place
      unfold above at place
      simp only [neq, decide_false] at place
      cases kind : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
        simp_all [TunnelStep, Junction.switchWalls]
  have joining {k : Fin n} (ne : j ≠ k) (page : j.val % 2 = k.val % 2) (a b : Bool)
      (kept : RetainedCut primary k ∨ RetainedCut secondary k) :
      ¬ linkCrosses placement.coord (link word j a) (link word k b) := by
    have noCover {c d : Bool} :
        ¬ linkCrosses placement.coord ((c, p), (d, q)) (link word k b) := by
      rcases kept with inBase | inInserted
      · obtain ⟨ll, lr, rl, rr⟩ := separated_cuts ne page
        have different : p ≠ k.castSucc ∧ p ≠ k.succ := by
          rcases ports with ⟨left, _⟩ | ⟨_, right⟩
          · exact left ▸ ⟨ll, lr⟩
          · exact right ▸ ⟨rl, rr⟩
        have together := baseTogether k inBase page.symm b
        let e := link word k b
        have agrees (u v : Bool) : BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (u, p)) ↔
            BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (v, p)) := by
          cases u <;> cases v
          · exact Iff.rfl
          · exact together
          · exact together.symm
          · exact Iff.rfl
        exact placement.joining_base_of_same_cover hp hq (above := above) rfl inBase different (agrees c above)
      · exact placement.joining_inserted hp hq inInserted (insertedFree d k inInserted page.symm b)
    rcases ports with ⟨left, right⟩ | ⟨left, right⟩
    · simpa only [link, left, right] using (noCover (c := a) (d := a ^^ (word j).switchWalls))
    · simpa only [linkCrosses, link, left, right, Alternates, min_comm, max_comm] using
        (noCover (c := a ^^ (word j).switchWalls) (d := a))
  let out : PartialWallOrder first word (primary ∪ secondary) :=
    { coord := placement.coord
      distinct := placement.distinct.injOn
      ordered := by
        intro k hk
        rcases Finset.mem_union.mp hk with inBase | inInserted
        · exact (placement.base_lt inBase inBase).mpr (base.ordered k inBase)
        · exact (placement.inserted_lt inInserted inInserted).mpr (inserted.ordered k inInserted)
      laminar := by
        intro a b ha hb ne
        rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · simpa only [LaminarTunnels, placement.base_below ha hb, placement.base_below hb ha,
            placement.base_inside ha hb, placement.base_inside hb ha] using base.laminar ha hb ne
        · exact (placement.mixed_laminar hb ha).symm
        · exact placement.mixed_laminar ha hb
        · simpa only [LaminarTunnels, placement.inserted_below ha hb, placement.inserted_below hb ha,
            placement.inserted_inside ha hb, placement.inserted_inside hb ha] using inserted.laminar ha hb ne
      step := by
        intro k hk
        rcases cuts k hk with rfl | inBase | inInserted
        · exact linkStep
        · exact placement.base_step inBase
        · exact placement.inserted_step inInserted
      links := by
        intro k l hk hl ne page a b
        rcases cuts k hk with rfl | inBaseK | inInsertedK
        · exact joining ne page a b ((cuts l hl).resolve_left ne.symm)
        · rcases cuts l hl with rfl | inBaseL | inInsertedL
          · exact fun cross => joining ne.symm page.symm b a (Or.inl inBaseK) ((linkCrosses_comm ..).mp cross)
          · exact placement.base_links inBaseK inBaseL ne page a b
          · exact placement.mixed_links inBaseK inInsertedL a b
        · rcases cuts l hl with rfl | inBaseL | inInsertedL
          · exact fun cross => joining ne.symm page.symm b a (Or.inr inInsertedK) ((linkCrosses_comm ..).mp cross)
          · exact fun cross => placement.mixed_links inBaseL inInsertedK b a ((linkCrosses_comm ..).mp cross)
          · exact placement.inserted_links inInsertedK inInsertedL ne page a b }
  refine ⟨out, placement.bounded, fun ha hb => (placement.base_inside ha hb).mpr,
    fun ha hb => (placement.inserted_inside ha hb).mpr,
    (fun ha hb => placement.inside_of_encloses_port hp ha hb (above := above) rfl), ?_⟩
  intro page wall hw otherPage free k kept samePage b
  rcases cuts k kept with rfl | inBase | inInserted
  · exact (otherPage samePage.symm).elim
  · exact fun inside => free k inBase samePage b
      ((placement.base_between_iff inBase.1 inBase.2 hw).mp inside)
  · exact placement.base_outside_inserted inInserted.1 inInserted.2 hw

theorem exists_order_of_one_ray (base : PartialWallOrder first word primary)
    (inserted : PartialWallOrder first word secondary)
    (apart : Disjoint primary secondary) {j : Fin n} {p q : Column n}
    (hp : p ∈ primary) (hq : q ∈ secondary)
    (ports : (j.castSucc = p ∧ j.succ = q) ∨ (j.castSucc = q ∧ j.succ = p))
    (ray : (word j).switchWalls = true)
    (cuts : ∀ k, RetainedCut (primary ∪ secondary) k →
      k = j ∨ RetainedCut primary k ∨ RetainedCut secondary k)
    (baseFree : ∀ a, base.Exposed (j.val % 2) (a, p))
    (insertedFree : ∀ a, inserted.Exposed (j.val % 2) (a, q)) :
    ∃ out : PartialWallOrder first word (primary ∪ secondary),
      (∀ w, out.coord w < 2 * (n + 1)) ∧
      (∀ {a b}, a ∈ primary → b ∈ primary →
        InsideTunnel (coordinateInterval base.coord a) (coordinateInterval base.coord b) →
        InsideTunnel (coordinateInterval out.coord a) (coordinateInterval out.coord b)) ∧
      (∀ {a b}, a ∈ secondary → b ∈ secondary →
        InsideTunnel (coordinateInterval inserted.coord a) (coordinateInterval inserted.coord b) →
        InsideTunnel (coordinateInterval out.coord a) (coordinateInterval out.coord b)) ∧
      (∀ {a b}, a ∈ secondary → b ∈ primary →
        InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord b) →
        InsideTunnel (coordinateInterval out.coord a) (coordinateInterval out.coord b)) ∧
      ∀ {page wall}, wall.2 ∈ primary → page ≠ j.val % 2 →
        base.Exposed page wall → out.Exposed page wall :=
  exists_order_of_one_ray_of_same_cover base inserted apart hp hq ports ray cuts
    (fun k kept page b => ⟨fun inside => (baseFree false k kept page b inside).elim,
      fun inside => (baseFree true k kept page b inside).elim⟩) insertedFree

end MapFolding.TunnelInsertion
