import MapFolding.TerminalTailMatching

/-! Classify the end of the backward projection of the exterior floor. -/

namespace MapFolding.JunctionInterval

open TunnelWallOrder RayProjection

/-- Two same-direction ray connections between corresponding nested
tunnels have different labels if their starting phases are opposite. -/
private theorem ray_ne_of_nested_tunnels_and_opposite_phase
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {outer inner : Fin n} (outerRay : (word outer).switchWalls = true)
    (phase : tunnelPhase first word inner.castSucc = !tunnelPhase first word outer.castSucc)
    (left : InsideTunnel (wallInterval layout.wallRank inner.castSucc)
      (wallInterval layout.wallRank outer.castSucc))
    (right : InsideTunnel (wallInterval layout.wallRank inner.succ)
      (wallInterval layout.wallRank outer.succ)) :
    word inner ≠ word outer := by
  intro same
  have a := layout.step outer
  have b := layout.step inner
  have lo := layout.ordered inner.castSucc
  have hi := layout.ordered inner.succ
  rw [phase,same] at b
  generalize word outer = letter at a b outerRay
  generalize tunnelPhase first word outer.castSucc = face at a b
  cases letter <;> cases face <;> simp_all only [Junction.switchWalls,TunnelStep,
    Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,
    InsideTunnel,BelowTunnel,wallInterval] <;> omega

/-- At the near boundary, a floor ray that leaves the terminal tail returns
to the other tunnel of the departure ray. Its label is opposite. -/
theorem exterior_floor_returns_through_opposite_ray
    {n a b : Nat} {first : Bool} {word : Fin n → Junction}
    (outer : JunctionInterval n a) (middle : JunctionInterval n b)
    (layout : TunnelWallOrder first word)
    (middleRays : ∀ j, (word (middle.junction j)).switchWalls = true)
    {border : Fin n} (outerEnd : outer.start+a = border.val) (borderRay : (word border).switchWalls = true)
    (beforeMiddle : border.val < middle.start)
    (startSide : middle.start%2 = (border.val+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) = tunnelPhase first word border.castSucc)
    {edge : Fin b} (page : border.val%2 = (middle.junction edge).val%2)
    (inside : outer.ContainsGap layout (Fin.last a) (middle.junction edge).castSucc)
    (leaves : ¬ outer.ContainsGap layout (Fin.last a) (middle.junction edge).succ) :
    InsideTunnel (wallInterval layout.wallRank (middle.junction edge).succ) (wallInterval layout.wallRank border.succ) ∧
      word (middle.junction edge) ≠ word border := by
  let cut := middle.junction edge
  have port : outer.gap (Fin.last a) = border.castSucc := Fin.ext outerEnd
  have distinct : border ≠ cut := Fin.ne_of_lt (by change border.val < middle.start+edge.val; omega)
  have across := ray_interiors_iff_of_noncrossing distinct page borderRay layout.ordered layout.laminar
    (layout.step border) (layout.links _ _ distinct page)
  have left : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
      (wallInterval layout.wallRank border.castSucc) := by
    simpa only [ContainsGap,port] using inside
  have right := (across.mp (Or.inl left)).resolve_left (by simpa only [ContainsGap,port] using leaves)
  have odd : edge.val%2 = 1 := by
    change border.val%2 = (middle.start+edge.val)%2 at page
    omega
  have phase : tunnelPhase first word cut.castSucc = !tunnelPhase first word border.castSucc := by
    change tunnelPhase first word (middle.junction edge).castSucc = _
    rw [← middle.gap_castSucc,phase_along_ray_run middle middleRays,startPhase]
    simp only [Fin.val_castSucc,odd,decide_true,Bool.xor_true]
  exact ⟨right,ray_ne_of_nested_tunnels_and_opposite_phase layout borderRay phase left right⟩

/-- An exterior floor either reaches the terminal end, fits entirely
before that end, or returns past the departure through an opposite ray. -/
theorem tail_projection_reaches_or_floor_stops_at_departure
    {n a b : Nat} {first : Bool} {word : Fin n → Junction}
    (outer : JunctionInterval n a) (middle : JunctionInterval n b)
    (layout : TunnelWallOrder first word) (marked : 0 < a)
    (outerRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j, (word (middle.junction j)).switchWalls = true)
    {border : Fin n} (outerEnd : outer.start+a = border.val) (borderRay : (word border).switchWalls = true)
    (beforeMiddle : border.val < middle.start)
    (startSide : middle.start%2 = (border.val+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) = tunnelPhase first word border.castSucc)
    (begins : outer.ContainsGap layout (Fin.last a) (middle.gap 0)) :
    outer.ReachesFarEnd middle layout ∨
      (∃ route : outer.RayProjection middle layout, route.host 0 = Fin.last a ∧ ∀ p, route.host p ≠ 0) ∨
      ∃ edge : Fin b, ∃ route : outer.RayProjection (middle.takePrefix edge.val edge.isLt.le) layout,
        route.host 0 = Fin.last a ∧ (∀ p, route.host p ≠ 0) ∧ route.host (Fin.last edge.val) = Fin.last a ∧
        (middle.junction edge).val%2 = border.val%2 ∧
        InsideTunnel (wallInterval layout.wallRank (middle.junction edge).succ)
          (wallInterval layout.wallRank border.succ) ∧
        word (middle.junction edge) ≠ word border := by
  obtain ⟨k,within,route,start,stops⟩ :=
    exists_maximal_backward_ray_projection_with_near_stop outer middle layout marked outerRays
      (by omega) begins
  by_cases reached : ∃ p, route.host p = 0
  · obtain ⟨p,finish⟩ := reached
    have size : p.val ≤ k := Nat.le_of_lt_succ p.isLt
    let limited := route.takePrefix p.val size
    refine Or.inl ⟨p.val,size.trans within,limited,start,?_⟩
    change route.host (Fin.last p.val |>.castLE (Nat.succ_le_succ size)) = 0
    rw [show (Fin.last p.val).castLE (Nat.succ_le_succ size) = p from Fin.ext rfl]
    exact finish
  push_neg at reached
  rcases stops with rfl | ⟨edge,rfl,⟨far,_,_⟩ | ⟨near,onPage,leaves⟩⟩
  · exact Or.inr (Or.inl ⟨route,start,reached⟩)
  · exact (reached _ far).elim
  · have held := route.contains (Fin.last edge.val)
    change outer.ContainsGap layout (route.host (Fin.last edge.val)) (middle.junction edge).castSucc at held
    rw [near] at held
    have samePage : border.val%2 = (middle.junction edge).val%2 := outerEnd ▸ onPage
    obtain ⟨inside,opposite⟩ := exterior_floor_returns_through_opposite_ray outer middle layout
      middleRays outerEnd borderRay beforeMiddle startSide startPhase samePage held leaves
    exact Or.inr (Or.inr ⟨edge,route,start,reached,near,samePage.symm,inside,opposite⟩)

end MapFolding.JunctionInterval
