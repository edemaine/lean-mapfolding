import MapFolding.StackAssembly

/-! Restrictions on crease links across rays and turns sharing an outer tunnel. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly

variable {n : Nat} {first : Bool} {word : Fin n → Junction}

private theorem turn_band_link_iff (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (page : j.val % 2 = k.val % 2)
    (turn : (word j).switchWalls = false) {outer inner : Fin (n + 1)}
    (ends : (j.castSucc = outer ∧ j.succ = inner) ∨
      (j.castSucc = inner ∧ j.succ = outer))
    (a b : Bool) :
    let lo := if a then inner else outer
    let hi := if a then outer else inner
    let e := link word k b
    BetweenWalls (layout.wallRank (a,lo)).val (layout.wallRank (a,hi)).val (layout.wallRank e.1).val ↔
      BetweenWalls (layout.wallRank (a,lo)).val (layout.wallRank (a,hi)).val (layout.wallRank e.2).val := by
  have eq := layout.link_between_iff different page a b
  dsimp only at eq
  simp only [turn, Bool.xor_false] at eq
  rcases ends with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] at eq <;> cases a <;>
    simp only [link, BetweenWalls, Bool.false_eq_true, ite_false, ite_true] at eq ⊢ <;> tauto

/-- The two links of a turn divide its outer tunnel into three intervals.
A link contained in the outer tunnel that has an endpoint outside the
inner tunnel cannot pass between the walls of that inner tunnel. -/
theorem walls_exposed_of_turn_bands (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (page : j.val % 2 = k.val % 2)
    (turn : (word j).switchWalls = false) {outer inner port : Fin (n + 1)}
    (ends : (j.castSucc = outer ∧ j.succ = inner) ∨
      (j.castSucc = inner ∧ j.succ = outer))
    (band : InsideTunnel (wallInterval layout.wallRank inner) (wallInterval layout.wallRank outer))
    (portInside : InsideTunnel (wallInterval layout.wallRank port) (wallInterval layout.wallRank inner))
    (left : InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank outer))
    (right : InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank outer))
    (outside : (¬ InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank inner)) ∨
      (¬ InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank inner)))
    (a b : Bool) :
    let e := link word k b
    ¬ BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
      (layout.wallRank (a, port)).val := by
  let lo (g : Fin (n + 1)) := (layout.wallRank (false, g)).val
  let hi (g : Fin (n + 1)) := (layout.wallRank (true, g)).val
  let x := (layout.wallRank (b, k.castSucc)).val
  let y := (layout.wallRank (b ^^ (word k).switchWalls, k.succ)).val
  have separated := separated_cuts different page
  have lne : k.castSucc ≠ inner := by
    rcases ends with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact separated.2.2.1.symm
    · exact separated.1.symm
  have rne : k.succ ≠ inner := by
    rcases ends with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact separated.2.2.2.symm
    · exact separated.2.1.symm
  have notInside (g : Fin (n + 1)) (ne : g ≠ inner)
      (outside : ¬ InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank inner))
      (side : Bool) :
      (layout.wallRank (side, g)).val < lo inner ∨ hi inner < (layout.wallRank (side, g)).val := by
    have forms := layout.laminar ne
    change LaminarTunnels (lo g, hi g) (lo inner, hi inner) at forms
    change ¬ (lo inner < lo g ∧ hi g < hi inner) at outside
    have good : lo g < hi g := layout.ordered g
    rcases forms with below | above | inside | contains <;>
      simp only [BelowTunnel, InsideTunnel] at *
    · cases side <;> change _ < lo inner ∨ hi inner < _ <;> first
        | exact Or.inl (good.trans below)
        | exact Or.inl below
    · cases side <;> change _ < lo inner ∨ hi inner < _ <;> first
        | exact Or.inr above
        | exact Or.inr (above.trans good)
    · exact (outside inside).elim
    · cases side <;> first | exact Or.inl contains.1 | exact Or.inr contains.2
  have lower : BetweenWalls (lo outer) (lo inner) x ↔
      BetweenWalls (lo outer) (lo inner) y := by
    simpa only [lo, x, y, link, Bool.false_eq_true, ite_false] using
      layout.turn_band_link_iff different page turn ends false b
  have upper : BetweenWalls (hi inner) (hi outer) x ↔
      BetweenWalls (hi inner) (hi outer) y := by
    simpa only [hi, x, y, link, ite_true] using layout.turn_band_link_iff different page turn ends true b
  have bounds (g : Fin (n + 1)) {host : Fin (n + 1)}
      (inside : InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank host))
      (side : Bool) :
      lo host < (layout.wallRank (side, g)).val ∧ (layout.wallRank (side, g)).val < hi host := by
    change lo host < lo g ∧ hi g < hi host at inside
    have good : lo g < hi g := layout.ordered g
    cases side
    · exact ⟨inside.1, good.trans inside.2⟩
    · exact ⟨inside.1.trans good, inside.2⟩
  have xb := bounds _ left b
  have yb := bounds _ right (b ^^ (word k).switchWalls)
  have atPort := bounds _ portInside a
  change ¬ BetweenWalls x y (layout.wallRank (a, port)).val
  change lo outer < lo inner ∧ hi inner < hi outer at band
  unfold BetweenWalls at lower upper ⊢
  rcases outside with l | r
  · rcases notInside _ lne l b with h | h <;> omega
  · rcases notInside _ rne r (b ^^ (word k).switchWalls) with h | h <;> omega

/-- If both ray gaps are inside a turn on the same page, neither ray
gap can enclose the inner tunnel of that turn. The ray links must stay
in their respective intervals between the turn links. -/
theorem turn_inner_not_inside_ray_gap (layout : TunnelWallOrder first word)
    {j k : Fin n} (ne : j ≠ k) (page : j.val % 2 = k.val % 2)
    (turn : (word j).switchWalls = false) (ray : (word k).switchWalls = true)
    {outer inner : Fin (n + 1)}
    (ends : (j.castSucc = outer ∧ j.succ = inner) ∨
      (j.castSucc = inner ∧ j.succ = outer))
    (left : InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank outer))
    (right : InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank outer))
    {p : Fin (n + 1)} (incident : p = k.castSucc ∨ p = k.succ) :
    ¬ InsideTunnel (wallInterval layout.wallRank inner) (wallInterval layout.wallRank p) := by
  let lo (g : Fin (n + 1)) := (layout.wallRank (false, g)).val
  let hi (g : Fin (n + 1)) := (layout.wallRank (true, g)).val
  have lower (b : Bool) : BetweenWalls (lo outer) (lo inner) (layout.wallRank (b, k.castSucc)).val ↔
      BetweenWalls (lo outer) (lo inner) (layout.wallRank (!b, k.succ)).val := by
    simpa only [lo, link, ray, Bool.xor_true, Bool.false_eq_true, ite_false] using
      layout.turn_band_link_iff ne page turn ends false b
  have upper (b : Bool) : BetweenWalls (hi inner) (hi outer) (layout.wallRank (b, k.castSucc)).val ↔
      BetweenWalls (hi inner) (hi outer) (layout.wallRank (!b, k.succ)).val := by
    simpa only [hi, link, ray, Bool.xor_true, ite_true] using layout.turn_band_link_iff ne page turn ends true b
  have apart : BelowTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank k.succ) ∨
      BelowTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank k.castSucc) := by
    have step := layout.step k
    cases jn : word k <;> simp [jn, Junction.switchWalls] at ray
    all_goals
      cases phase : tunnelPhase first word k.castSucc <;>
        simp [jn, phase, TunnelStep] at step <;>
        first | exact Or.inl step | exact Or.inr step
  have lo0 := lower false
  have lo1 := lower true
  have hi0 := upper false
  have hi1 := upper true
  have width := layout.ordered inner
  have leftOrdered := layout.ordered k.castSucc
  have rightOrdered := layout.ordered k.succ
  intro nests
  rcases incident with rfl | rfl <;>
    rcases apart with lr | rl <;>
    simp only [lo, hi, Bool.not_true, Bool.not_false, BetweenWalls, BelowTunnel,
      InsideTunnel, wallInterval] at * <;> omega

/-- A same-page link with both incident tunnels inside a turn's outer
tunnel respects the two sides of the inner tunnel. -/
theorem turn_bands_same_side (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (page : j.val % 2 = k.val % 2)
    (turn : (word j).switchWalls = false) {outer inner : Fin (n + 1)}
    (ends : (j.castSucc = outer ∧ j.succ = inner) ∨ (j.castSucc = inner ∧ j.succ = outer))
    (band : InsideTunnel (wallInterval layout.wallRank inner) (wallInterval layout.wallRank outer))
    (left : InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank outer))
    (right : InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank outer)) :
    ((BelowTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank inner)) ↔
      BelowTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank inner)) ∧
    (BelowTunnel (wallInterval layout.wallRank inner) (wallInterval layout.wallRank k.castSucc) ↔
      BelowTunnel (wallInterval layout.wallRank inner) (wallInterval layout.wallRank k.succ)) := by
  have less0 := layout.turn_band_link_iff different page turn ends false false
  have less1 := layout.turn_band_link_iff different page turn ends false true
  have more0 := layout.turn_band_link_iff different page turn ends true false
  have more1 := layout.turn_band_link_iff different page turn ends true true
  have l := layout.ordered k.castSucc
  have r := layout.ordered k.succ
  cases ray : (word k).switchWalls <;>
    simp only [BelowTunnel, InsideTunnel, wallInterval, link, ray, Bool.xor_true, Bool.xor_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_true, ite_false, BetweenWalls] at less0 less1 more0 more1 band left right ⊢ <;>
    exact ⟨by omega, by omega⟩

/-- A link on a ray's page that starts inside one of the ray tunnels
must end inside one of the two ray tunnels. -/
theorem other_gap_inside_ray_of_same_page (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (page : j.val % 2 = k.val % 2)
    (ray : (word j).switchWalls = true) :
    let a := wallInterval layout.wallRank j.castSucc
    let b := wallInterval layout.wallRank j.succ
    let l := wallInterval layout.wallRank k.castSucc
    let r := wallInterval layout.wallRank k.succ
    (InsideTunnel l a ∨ InsideTunnel l b) ↔ (InsideTunnel r a ∨ InsideTunnel r b) := by
  let lo (g : Fin (n + 1)) := (layout.wallRank (false, g)).val
  let hi (g : Fin (n + 1)) := (layout.wallRank (true, g)).val
  have apart : BelowTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank j.succ) ∨
      BelowTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank j.castSucc) := by
    have step := layout.step j
    cases jn : word j <;> simp [jn, Junction.switchWalls] at ray
    all_goals
      cases phase : tunnelPhase first word j.castSucc <;>
        simp [jn, phase, TunnelStep] at step <;>
        first | exact Or.inl step | exact Or.inr step
  have walls j' {p : Fin (n + 1)} (ne : p ≠ j') (a : Bool) :
      BetweenWalls (lo j') (hi j') (layout.wallRank (a,p)).val ↔
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank j') := by
    have shapes := layout.laminar ne
    have wp := layout.ordered p
    have wj := layout.ordered j'
    rcases shapes with x | x | x | x <;> cases a <;>
      simp only [lo, hi, BelowTunnel, InsideTunnel, wallInterval, BetweenWalls] at * <;> omega
  let a := j.castSucc
  let b := j.succ
  have bridge (s : Bool) :
      (BetweenWalls (lo a) (hi a) (layout.wallRank (s,k.castSucc)).val ∨
       BetweenWalls (lo b) (hi b) (layout.wallRank (s,k.castSucc)).val) ↔
      (BetweenWalls (lo a) (hi a) (layout.wallRank (s ^^ (word k).switchWalls,k.succ)).val ∨
       BetweenWalls (lo b) (hi b) (layout.wallRank (s ^^ (word k).switchWalls,k.succ)).val) := by
    have x := layout.link_between_iff different page false s
    have y := layout.link_between_iff different page true s
    dsimp only at x y
    simp only [ray, Bool.xor_true, Bool.not_true, Bool.not_false] at x y
    have aWidth := layout.ordered a
    have bWidth := layout.ordered b
    have separated := separated_cuts different page
    have wallNe {p q : Fin (n+1)} (ne : p ≠ q) (c d : Bool) :
        (layout.wallRank (c,p)).val ≠ (layout.wallRank (d,q)).val :=
      fun eq => ne (congrArg Prod.snd (layout.distinct (Fin.ext eq)))
    have noL₁ := wallNe separated.1.symm s true
    have noL₂ := wallNe separated.2.2.1.symm s false
    have noR₁ := wallNe separated.2.1.symm (s ^^ (word k).switchWalls) true
    have noR₂ := wallNe separated.2.2.2.symm (s ^^ (word k).switchWalls) false
    have noL₃ := wallNe separated.1.symm s false
    have noL₄ := wallNe separated.2.2.1.symm s true
    have noR₃ := wallNe separated.2.1.symm (s ^^ (word k).switchWalls) false
    have noR₄ := wallNe separated.2.2.2.symm (s ^^ (word k).switchWalls) true
    rcases apart with ordered | ordered <;>
      simp only [lo, hi, a, b, BelowTunnel, wallInterval, BetweenWalls] at * <;> omega
  have ends := separated_cuts different page
  dsimp only
  simpa only [walls _ ends.1.symm, walls _ ends.2.2.1.symm, walls _ ends.2.1.symm,
    walls _ ends.2.2.2.symm, a, b] using bridge false

/-- At two turns from a shared outer tunnel, the neighboring rays
on the opposite folded pages can force the first ray's far tunnel
outside both tunnels of the second ray. -/
private theorem opposite_turns_ray_outside (layout : TunnelWallOrder first word)
    {j t k r : Fin n} (jNe : j ≠ k) (tNe : t ≠ r)
    (jkPage : j.val % 2 = k.val % 2) (trPage : t.val % 2 = r.val % 2)
    (jTurn : (word j).switchWalls = false) (tTurn : (word t).switchWalls = false)
    (kRay : (word k).switchWalls = true) (rRay : (word r).switchWalls = true)
    {outer a b c d : Fin (n + 1)}
    (jEnds : (j.castSucc = outer ∧ j.succ = c) ∨ (j.castSucc = c ∧ j.succ = outer))
    (tEnds : (t.castSucc = outer ∧ t.succ = b) ∨ (t.castSucc = b ∧ t.succ = outer))
    (kEnds : (k.castSucc = a ∧ k.succ = b) ∨ (k.castSucc = b ∧ k.succ = a))
    (rEnds : (r.castSucc = c ∧ r.succ = d) ∨ (r.castSucc = d ∧ r.succ = c))
    (bcNe : b ≠ c)
    (insideA : InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank outer))
    (insideB : InsideTunnel (wallInterval layout.wallRank b) (wallInterval layout.wallRank outer))
    (insideC : InsideTunnel (wallInterval layout.wallRank c) (wallInterval layout.wallRank outer))
    (insideD : InsideTunnel (wallInterval layout.wallRank d) (wallInterval layout.wallRank outer))
    (directions : (
      (BelowTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) ∧
        BelowTunnel (wallInterval layout.wallRank d) (wallInterval layout.wallRank c)) ∨
      (BelowTunnel (wallInterval layout.wallRank b) (wallInterval layout.wallRank a) ∧
        BelowTunnel (wallInterval layout.wallRank c) (wallInterval layout.wallRank d))) ∨
      ∃ (next : Fin n) (far : Fin (n + 1)),
        next ≠ k ∧ next.val % 2 = k.val % 2 ∧ (word next).switchWalls = true ∧
        ((next.castSucc = d ∧ next.succ = far) ∨ (next.castSucc = far ∧ next.succ = d)) ∧
        ((BelowTunnel (wallInterval layout.wallRank d) (wallInterval layout.wallRank c) ∧
          BelowTunnel (wallInterval layout.wallRank d) (wallInterval layout.wallRank far)) ∨
         (BelowTunnel (wallInterval layout.wallRank c) (wallInterval layout.wallRank d) ∧
          BelowTunnel (wallInterval layout.wallRank far) (wallInterval layout.wallRank d)))) :
    ¬ InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank c) ∧
      ¬ InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank d) := by
  let I := wallInterval layout.wallRank
  have compare {p : Fin (n + 1) → Prop} {u v : Fin (n + 1)} {l : Fin n}
      (hl : (l.castSucc = u ∧ l.succ = v) ∨ (l.castSucc = v ∧ l.succ = u))
      (fp : ∀ q, q = l.castSucc ∨ q = l.succ → p q) : p u ∧ p v := by
    rcases hl with ⟨l, r⟩ | ⟨l, r⟩
    · exact ⟨fp u (Or.inl l.symm), fp v (Or.inr r.symm)⟩
    · exact ⟨fp u (Or.inr r.symm), fp v (Or.inl l.symm)⟩
  have bothK : InsideTunnel (I k.castSucc) (I outer) ∧ InsideTunnel (I k.succ) (I outer) := by
    rcases kEnds with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨l.symm ▸ insideA,r.symm ▸ insideB⟩
    · exact ⟨l.symm ▸ insideB,r.symm ▸ insideA⟩
  have bothR : InsideTunnel (I r.castSucc) (I outer) ∧ InsideTunnel (I r.succ) (I outer) := by
    rcases rEnds with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨l.symm ▸ insideC,r.symm ▸ insideD⟩
    · exact ⟨l.symm ▸ insideD,r.symm ▸ insideC⟩
  have cOutsideB := (compare kEnds (fun _ inc =>
    layout.turn_inner_not_inside_ray_gap jNe jkPage jTurn kRay jEnds bothK.1 bothK.2 inc)).2
  have bOutsideC := (compare rEnds (fun _ inc =>
    layout.turn_inner_not_inside_ray_gap tNe trPage tTurn rRay tEnds bothR.1 bothR.2 inc)).1
  have sidesK := layout.turn_bands_same_side jNe jkPage jTurn jEnds insideC bothK.1 bothK.2
  have sidesR := layout.turn_bands_same_side tNe trPage tTurn tEnds insideB bothR.1 bothR.2
  have firstPair : (BelowTunnel (I a) (I c) ↔ BelowTunnel (I b) (I c)) ∧
      (BelowTunnel (I c) (I a) ↔ BelowTunnel (I c) (I b)) := by
    rcases kEnds with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] at sidesK
    · exact sidesK
    · exact ⟨sidesK.1.symm,sidesK.2.symm⟩
  have secondPair : (BelowTunnel (I c) (I b) ↔ BelowTunnel (I d) (I b)) ∧
      (BelowTunnel (I b) (I c) ↔ BelowTunnel (I b) (I d)) := by
    rcases rEnds with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] at sidesR
    · exact sidesR
    · exact ⟨sidesR.1.symm,sidesR.2.symm⟩
  have bc : BelowTunnel (I b) (I c) ∨ BelowTunnel (I c) (I b) := by
    rcases layout.laminar bcNe with below | above | inside | inside
    · exact Or.inl below
    · exact Or.inr above
    · exact (bOutsideC inside).elim
    · exact (cOutsideB inside).elim
  have aWidth := layout.ordered a
  have bWidth := layout.ordered b
  have cWidth := layout.ordered c
  have dWidth := layout.ordered d
  have notC : ¬ InsideTunnel (I a) (I c) := by
    rcases bc with separated | separated <;>
      simp only [I, BelowTunnel, InsideTunnel, wallInterval] at firstPair separated ⊢ <;> omega
  refine ⟨notC, ?_⟩
  rcases directions with ordinary | ⟨next, far, ne, page, ray, ends, direction⟩
  · rcases bc with separated | separated <;> rcases ordinary with dir | dir <;>
      simp only [I, BelowTunnel, InsideTunnel, wallInterval] at firstPair secondPair separated dir ⊢ <;> omega
  · intro inD
    have membership :
        (InsideTunnel (I k.castSucc) (I d) ∨ InsideTunnel (I k.castSucc) (I far)) ↔
        (InsideTunnel (I k.succ) (I d) ∨ InsideTunnel (I k.succ) (I far)) := by
      have h := layout.other_gap_inside_ray_of_same_page ne page ray
      dsimp only at h
      rcases ends with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] at h
      · exact h
      · exact ⟨fun p => (h.mp (p.elim Or.inr Or.inl)).elim Or.inr Or.inl,
          fun p => (h.mpr (p.elim Or.inr Or.inl)).elim Or.inr Or.inl⟩
    have bInFar : InsideTunnel (I b) (I far) := by
      have hd := (compare rEnds (fun _ inc =>
        layout.turn_inner_not_inside_ray_gap tNe trPage tTurn rRay tEnds bothR.1 bothR.2 inc)).2
      rcases kEnds with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] at membership
      · exact (membership.mp (Or.inl inD)).resolve_left hd
      · exact (membership.mpr (Or.inl inD)).resolve_left hd
    rcases bc with separated | separated <;> rcases direction with dir | dir <;>
      simp only [I, BelowTunnel, InsideTunnel, wallInterval] at firstPair secondPair separated dir inD bInFar ⊢ <;>
      omega

private theorem opposite_ray_steps (layout : TunnelWallOrder first word)
    {k r : Fin n} (ray : (word k).switchWalls = true) (same : word k = word r)
    (phase : tunnelPhase first word r.castSucc = !(tunnelPhase first word k.castSucc)) :
    (BelowTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank k.succ) ∧
      BelowTunnel (wallInterval layout.wallRank r.succ) (wallInterval layout.wallRank r.castSucc)) ∨
    (BelowTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank k.castSucc) ∧
      BelowTunnel (wallInterval layout.wallRank r.castSucc) (wallInterval layout.wallRank r.succ)) := by
  have left := layout.step k
  have right := layout.step r
  rw [← same, phase] at right
  cases read : word k <;> simp [read, Junction.switchWalls] at ray
  all_goals
    cases ph : tunnelPhase first word k.castSucc <;>
      simp only [read, ph, Bool.not_true, Bool.not_false, TunnelStep, ite_true, ite_false,
        Bool.false_eq_true] at left right <;>
      first | exact Or.inl ⟨left,right⟩ | exact Or.inr ⟨left,right⟩

private theorem ordered_rays_across_two_turns (layout : TunnelWallOrder first word)
    {k t j r : Fin n} (indices : k.val + 1 = t.val ∧ t.val + 1 = j.val ∧ j.val + 1 = r.val)
    (ray : (word k).switchWalls = true) (same : word k = word r)
    (tTurn : (word t).switchWalls = false) (jTurn : (word j).switchWalls = false) :
    (BelowTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank k.succ) ∧
      BelowTunnel (wallInterval layout.wallRank r.succ) (wallInterval layout.wallRank r.castSucc)) ∨
    (BelowTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank k.castSucc) ∧
      BelowTunnel (wallInterval layout.wallRank r.castSucc) (wallInterval layout.wallRank r.succ)) := by
  have kToT : k.succ = t.castSucc := Fin.ext indices.1
  have tToJ : t.succ = j.castSucc := Fin.ext indices.2.1
  have jToR : j.succ = r.castSucc := Fin.ext indices.2.2
  have phase : tunnelPhase first word r.castSucc = !(tunnelPhase first word k.castSucc) := by
    rw [← jToR, tunnelPhase_succ, jTurn, Bool.xor_false, ← tToJ, tunnelPhase_succ, tTurn,
      Bool.xor_false, ← kToT, tunnelPhase_succ, ray, Bool.xor_true]
  exact layout.opposite_ray_steps ray same phase

end MapFolding.TunnelWallOrder

namespace MapFolding

/-- The next junction in the selected traversal. -/
def ConsecutiveJunctions {n : Nat} (forward : Bool) (a b : Fin n) : Prop :=
  if forward then a.val + 1 = b.val else b.val + 1 = a.val

/-- The junctions are successive along one of the two traversals. -/
def ConsecutiveFour {n : Nat} (forward : Bool) (a b c d : Fin n) : Prop :=
  if forward then a.val + 1 = b.val ∧ b.val + 1 = c.val ∧ c.val + 1 = d.val
  else d.val + 1 = c.val ∧ c.val + 1 = b.val ∧ b.val + 1 = a.val

/-- The gap before a junction in the selected traversal. -/
def traversalBefore {n : Nat} (forward : Bool) (j : Fin n) : Fin (n + 1) :=
  if forward then j.castSucc else j.succ

/-- The gap after a junction in the selected traversal. -/
def traversalAfter {n : Nat} (forward : Bool) (j : Fin n) : Fin (n + 1) :=
  if forward then j.succ else j.castSucc

namespace TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}

/-- A link ending at the far tunnel of one ray cannot start inside
the nearer tunnel of the other ray. The rays have the same label
and face each other across two turns with a common outer tunnel. -/
theorem not_nested_across_two_turns (layout : TunnelWallOrder first word)
    {k t j r e : Fin n} {forward : Bool} (consecutive : ConsecutiveFour forward k t j r)
    (kRay : (word k).switchWalls = true)
    (labels : word k = word r ∨ ∃ next, ConsecutiveJunctions forward r next ∧
      word r = word next ∧ (word r).switchWalls = true)
    (tTurn : (word t).switchWalls = false) (jTurn : (word j).switchWalls = false)
    (eNe : e ≠ r) (page : r.val % 2 = e.val % 2)
    {p : Fin (n + 1)}
    (probe : (e.castSucc = p ∧ e.succ = traversalBefore forward k) ∨
      (e.castSucc = traversalBefore forward k ∧ e.succ = p))
    (aIn : InsideTunnel (wallInterval layout.wallRank (traversalBefore forward k))
      (wallInterval layout.wallRank (traversalAfter forward t)))
    (bIn : InsideTunnel (wallInterval layout.wallRank (traversalAfter forward k))
      (wallInterval layout.wallRank (traversalAfter forward t)))
    (cIn : InsideTunnel (wallInterval layout.wallRank (traversalBefore forward r))
      (wallInterval layout.wallRank (traversalAfter forward t)))
    (dIn : InsideTunnel (wallInterval layout.wallRank (traversalAfter forward r))
      (wallInterval layout.wallRank (traversalAfter forward t))) :
    ¬ InsideTunnel (wallInterval layout.wallRank p)
      (wallInterval layout.wallRank (traversalBefore forward r)) := by
  let a := traversalBefore forward k
  let b := traversalAfter forward k
  let c := traversalBefore forward r
  let d := traversalAfter forward r
  let o := traversalAfter forward t
  have rRay : (word r).switchWalls = true :=
    labels.elim (fun same => same ▸ kRay) (fun ⟨_,_,_,ray⟩ => ray)
  have kEnds : (k.castSucc = a ∧ k.succ = b) ∨ (k.castSucc = b ∧ k.succ = a) := by
    cases forward <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  have rEnds : (r.castSucc = c ∧ r.succ = d) ∨ (r.castSucc = d ∧ r.succ = c) := by
    cases forward <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  have tEnds : (t.castSucc = o ∧ t.succ = b) ∨ (t.castSucc = b ∧ t.succ = o) := by
    cases forward <;> simp only [ConsecutiveFour, Bool.false_eq_true, ite_true, ite_false] at consecutive
    · exact Or.inl ⟨rfl,Fin.ext consecutive.2.2⟩
    · exact Or.inr ⟨Fin.ext consecutive.1.symm,rfl⟩
  have jEnds : (j.castSucc = o ∧ j.succ = c) ∨ (j.castSucc = c ∧ j.succ = o) := by
    cases forward <;> simp only [ConsecutiveFour, Bool.false_eq_true, ite_true, ite_false] at consecutive
    · exact Or.inr ⟨Fin.ext consecutive.1.symm, Fin.ext consecutive.2.1⟩
    · exact Or.inl ⟨Fin.ext consecutive.2.1.symm,Fin.ext consecutive.2.2⟩
  have kNe : j ≠ k := by
    intro eq
    have same := congrArg Fin.val eq
    cases forward <;> simp only [ConsecutiveFour, Bool.false_eq_true, ite_true, ite_false] at consecutive <;> omega
  have rNe : t ≠ r := by
    intro eq
    have same := congrArg Fin.val eq
    cases forward <;> simp only [ConsecutiveFour, Bool.false_eq_true, ite_true, ite_false] at consecutive <;> omega
  have p₁ : j.val % 2 = k.val % 2 := by
    cases forward <;> simp only [ConsecutiveFour, Bool.false_eq_true, ite_true, ite_false] at consecutive <;> omega
  have p₂ : t.val % 2 = r.val % 2 := by
    cases forward <;> simp only [ConsecutiveFour, Bool.false_eq_true, ite_true, ite_false] at consecutive <;> omega
  have ne : b ≠ c := by
    intro eq
    apply_fun Fin.val at eq
    cases forward <;> simp only [ConsecutiveFour, Bool.false_eq_true, ite_true, ite_false] at consecutive <;>
      simp only [b,c,traversalAfter,traversalBefore,Bool.false_eq_true,ite_false,ite_true,Fin.val_castSucc,Fin.val_succ] at eq <;> omega
  have relative :
      ((BelowTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) ∧
        BelowTunnel (wallInterval layout.wallRank d) (wallInterval layout.wallRank c)) ∨
      (BelowTunnel (wallInterval layout.wallRank b) (wallInterval layout.wallRank a) ∧
        BelowTunnel (wallInterval layout.wallRank c) (wallInterval layout.wallRank d))) ∨
      ∃ (next : Fin n) (far : Fin (n + 1)),
        next ≠ k ∧ next.val % 2 = k.val % 2 ∧ (word next).switchWalls = true ∧
        ((next.castSucc = d ∧ next.succ = far) ∨ (next.castSucc = far ∧ next.succ = d)) ∧
        ((BelowTunnel (wallInterval layout.wallRank d) (wallInterval layout.wallRank c) ∧
          BelowTunnel (wallInterval layout.wallRank d) (wallInterval layout.wallRank far)) ∨
        (BelowTunnel (wallInterval layout.wallRank c) (wallInterval layout.wallRank d) ∧
          BelowTunnel (wallInterval layout.wallRank far) (wallInterval layout.wallRank d))) := by
    rcases labels with same | ⟨next, follows, same, _⟩
    · refine Or.inl ?_
      cases forward
      · have orders := layout.ordered_rays_across_two_turns consecutive rRay same.symm jTurn tTurn
        exact orders.imp (fun e => ⟨e.2,e.1⟩) (fun e => ⟨e.2,e.1⟩)
      · exact layout.ordered_rays_across_two_turns consecutive kRay same tTurn jTurn
    · let far := traversalAfter forward next
      have nextRay : (word next).switchWalls = true := same ▸ rRay
      have skPage : next.val % 2 = k.val % 2 := by
        cases forward <;>
          simp only [ConsecutiveFour, ConsecutiveJunctions, Bool.false_eq_true, ite_true, ite_false]
            at consecutive follows <;> omega
      have skNe : next ≠ k := by
        intro eq
        have same := congrArg Fin.val eq
        cases forward <;>
          simp only [ConsecutiveFour, ConsecutiveJunctions, Bool.false_eq_true, ite_true, ite_false]
            at consecutive follows <;> omega
      refine Or.inr ⟨next, far, skNe, skPage, nextRay, ?_, ?_⟩
      · cases forward
        · exact Or.inr ⟨rfl, Fin.ext follows⟩
        · exact Or.inl ⟨Fin.ext follows.symm, rfl⟩
      · cases forward
        · have join : next.succ = r.castSucc := Fin.ext follows
          have phase : tunnelPhase first word r.castSucc = !(tunnelPhase first word next.castSucc) := by
            rw [← join, tunnelPhase_succ, nextRay, Bool.xor_true]
          have orders := layout.opposite_ray_steps nextRay same.symm phase
          rw [join] at orders
          exact orders.elim (fun e => Or.inr ⟨e.2,e.1⟩) (fun e => Or.inl ⟨e.2,e.1⟩)
        · have join : r.succ = next.castSucc := Fin.ext follows
          have phase : tunnelPhase first word next.castSucc = !(tunnelPhase first word r.castSucc) := by
            rw [← join, tunnelPhase_succ, rRay, Bool.xor_true]
          have orders := layout.opposite_ray_steps rRay same phase
          rw [← join] at orders
          exact orders.elim (fun e => Or.inr e) (fun e => Or.inl e)
  obtain ⟨notC, notD⟩ := layout.opposite_turns_ray_outside kNe rNe p₁ p₂ jTurn tTurn kRay rRay
    jEnds tEnds kEnds rEnds ne aIn bIn cIn dIn relative
  let I := wallInterval layout.wallRank
  have membership :
      (InsideTunnel (I e.castSucc) (I c) ∨ InsideTunnel (I e.castSucc) (I d)) ↔
      (InsideTunnel (I e.succ) (I c) ∨ InsideTunnel (I e.succ) (I d)) := by
    have membership := layout.other_gap_inside_ray_of_same_page eNe.symm page rRay
    dsimp only at membership
    rcases rEnds with ⟨l,r'⟩ | ⟨l,r'⟩ <;> rw [l,r'] at membership
    · exact membership
    · exact ⟨fun h => (membership.mp (h.elim Or.inr Or.inl)).elim Or.inr Or.inl,
        fun h => (membership.mpr (h.elim Or.inr Or.inl)).elim Or.inr Or.inl⟩
  rcases probe with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v] at membership
  · exact fun inC => (membership.mp (Or.inl inC)).elim notC notD
  · exact fun inC => (membership.mpr (Or.inl inC)).elim notC notD

end TunnelWallOrder
end MapFolding
