import MapFolding.TunnelWalls

/-! The side links of a junction divide the wall order into regions.
Noncrossing is equivalent to preserving these regions along every
other link on the same folded side. -/

namespace MapFolding

local instance (a b : Nat × Nat) : Decidable (InsideTunnel a b) := by
  unfold InsideTunnel
  infer_instance

local instance (a b : Nat × Nat) : Decidable (BelowTunnel a b) := by
  unfold BelowTunnel
  infer_instance

/-- The intervals are strictly separated or strictly nested. -/
def LaminarTunnels (a b : Nat × Nat) : Prop :=
  BelowTunnel a b ∨ BelowTunnel b a ∨ InsideTunnel a b ∨ InsideTunnel b a

namespace LaminarTunnels

theorem symm {a b : Nat × Nat} (h : LaminarTunnels a b) : LaminarTunnels b a := by
  unfold LaminarTunnels at *
  tauto

/-- Distinct tunnels that contain a common tunnel are nested. -/
theorem containers_comparable {a b inner : Nat × Nat} (h : LaminarTunnels a b)
    (innerOrdered : inner.1 ≤ inner.2) (inA : InsideTunnel inner a) (inB : InsideTunnel inner b) :
    InsideTunnel a b ∨ InsideTunnel b a := by
  unfold LaminarTunnels BelowTunnel InsideTunnel at *
  omega

/-- Different laminar tunnels have distinct walls. -/
theorem wall_ne {a b : Nat × Nat} (h : LaminarTunnels a b)
    (ao : a.1 < a.2) (bo : b.1 < b.2) (p q : Bool) :
    (if p then a.2 else a.1) ≠ (if q then b.2 else b.1) := by
  unfold LaminarTunnels BelowTunnel InsideTunnel at h
  cases p <;> cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

end LaminarTunnels

/-- With no shared walls, two links are noncrossing exactly when
the endpoints of the second agree on being between the first two. -/
theorem not_alternates_iff_between_walls {a b x y : Nat}
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (byne : b ≠ y) :
    ¬ Alternates a b x y ↔ (TunnelWallOrder.BetweenWalls a b x ↔ TunnelWallOrder.BetweenWalls a b y) := by
  unfold Alternates TunnelWallOrder.BetweenWalls
  by_cases ab : a ≤ b <;> by_cases xy : x ≤ y <;>
    simp only [Nat.min_def, Nat.max_def, ab, xy, ↓reduceIte] <;> omega

/-- Regions cut out by the two links of a nested junction. The inner
tunnel and the exterior of the outer tunnel are in the same region. -/
inductive TurnRegion where
  | lower
  | upper
  | other
  deriving DecidableEq

/-- Locate one of the walls of a third tunnel using its relation to
the inner and outer tunnels of a turn. -/
def TurnRegion.ofTunnel (outer inner t : Nat × Nat) (side : Bool) : TurnRegion :=
  if InsideTunnel t outer then
    if BelowTunnel t inner then .lower
    else if BelowTunnel inner t then .upper
    else if InsideTunnel inner t then if side then .upper else .lower
    else .other
  else .other

/-- Select the lower or upper rank of a tunnel. -/
def wallOf (t : Nat × Nat) (side : Bool) : Nat :=
  if side then t.2 else t.1

private theorem TurnRegion.lower_iff {outer inner t : Nat × Nat}
    (nested : InsideTunnel inner outer) (io : inner.1 < inner.2) (tOrdered : t.1 < t.2)
    (outerLaminar : LaminarTunnels t outer) (innerLaminar : LaminarTunnels t inner) (side : Bool) :
    TurnRegion.ofTunnel outer inner t side = .lower ↔
      TunnelWallOrder.BetweenWalls outer.1 inner.1 (wallOf t side) := by
  simp only [LaminarTunnels, BelowTunnel, InsideTunnel] at outerLaminar innerLaminar nested
  cases side <;> simp only [TurnRegion.ofTunnel, BelowTunnel, InsideTunnel, wallOf, Bool.false_eq_true,
    ↓reduceIte, TunnelWallOrder.BetweenWalls]
  all_goals repeat' split
  all_goals simp; omega

private theorem TurnRegion.upper_iff {outer inner t : Nat × Nat}
    (nested : InsideTunnel inner outer) (io : inner.1 < inner.2) (tOrdered : t.1 < t.2)
    (outerLaminar : LaminarTunnels t outer) (innerLaminar : LaminarTunnels t inner) (side : Bool) :
    TurnRegion.ofTunnel outer inner t side = .upper ↔
      TunnelWallOrder.BetweenWalls outer.2 inner.2 (wallOf t side) := by
  simp only [LaminarTunnels, BelowTunnel, InsideTunnel] at outerLaminar innerLaminar nested
  cases side <;> simp only [TurnRegion.ofTunnel, BelowTunnel, InsideTunnel, wallOf, Bool.false_eq_true,
    ↓reduceIte, TunnelWallOrder.BetweenWalls]
  all_goals repeat' split
  all_goals simp; omega

/-- A link on the same folded side as a turn avoids both turn links
exactly when it stays in one region. The regions use only tunnel
containment and separation. -/
theorem turn_links_noncrossing_iff_region {outer inner t u : Nat × Nat}
    (nested : InsideTunnel inner outer) (io : inner.1 < inner.2) (tOrdered : t.1 < t.2) (uo : u.1 < u.2)
    (tOuter : LaminarTunnels t outer) (tInner : LaminarTunnels t inner)
    (uOuter : LaminarTunnels u outer) (uInner : LaminarTunnels u inner) (p q : Bool) :
    (∀ s, ¬ Alternates (wallOf outer s) (wallOf inner s) (wallOf t p) (wallOf u q)) ↔
      TurnRegion.ofTunnel outer inner t p = TurnRegion.ofTunnel outer inner u q := by
  have oo : outer.1 < outer.2 := Nat.lt_trans nested.1 (Nat.lt_trans io nested.2)
  have transfer (s : Bool) :
      ¬ Alternates (wallOf outer s) (wallOf inner s) (wallOf t p) (wallOf u q) ↔
        (TunnelWallOrder.BetweenWalls (wallOf outer s) (wallOf inner s) (wallOf t p) ↔
          TunnelWallOrder.BetweenWalls (wallOf outer s) (wallOf inner s) (wallOf u q)) :=
    not_alternates_iff_between_walls
      (tOuter.wall_ne tOrdered oo p s).symm (uOuter.wall_ne uo oo q s).symm
      (tInner.wall_ne tOrdered io p s).symm (uInner.wall_ne uo io q s).symm
  rw [show (∀ s, ¬ Alternates (wallOf outer s) (wallOf inner s) (wallOf t p) (wallOf u q)) ↔
      (¬ Alternates (wallOf outer false) (wallOf inner false) (wallOf t p) (wallOf u q) ∧
        ¬ Alternates (wallOf outer true) (wallOf inner true) (wallOf t p) (wallOf u q)) from
    ⟨fun h => ⟨h false, h true⟩, fun h s => by cases s; exact h.1; exact h.2⟩]
  rw [transfer false, transfer true]
  simp only [wallOf, Bool.false_eq_true, ↓reduceIte]
  change ((TunnelWallOrder.BetweenWalls outer.1 inner.1 (wallOf t p) ↔
      TunnelWallOrder.BetweenWalls outer.1 inner.1 (wallOf u q)) ∧
      (TunnelWallOrder.BetweenWalls outer.2 inner.2 (wallOf t p) ↔
        TunnelWallOrder.BetweenWalls outer.2 inner.2 (wallOf u q))) ↔ _
  rw [← TurnRegion.lower_iff nested io tOrdered tOuter tInner p, ← TurnRegion.lower_iff nested io uo uOuter uInner q,
    ← TurnRegion.upper_iff nested io tOrdered tOuter tInner p, ← TurnRegion.upper_iff nested io uo uOuter uInner q]
  cases TurnRegion.ofTunnel outer inner t p <;> cases TurnRegion.ofTunnel outer inner u q <;> simp

/-- The region comparisons simplify when the second junction swaps walls.
Both of its tunnels must avoid the two turn bands, lie below the inner
tunnel in the lower band, or lie above it in the upper band. -/
private theorem turn_regions_agree_on_swapped_links {outer inner t u : Nat × Nat}
    (io : inner.1 < inner.2) (tOrdered : t.1 < t.2) (uOrdered : u.1 < u.2)
    (tInner : LaminarTunnels t inner) (uInner : LaminarTunnels u inner) :
    (∀ s, TurnRegion.ofTunnel outer inner t s = TurnRegion.ofTunnel outer inner u (!s)) ↔
      ((¬ InsideTunnel t outer ∨ InsideTunnel t inner) ∧
        (¬ InsideTunnel u outer ∨ InsideTunnel u inner)) ∨
      (InsideTunnel t outer ∧ InsideTunnel u outer ∧
        ((BelowTunnel t inner ∧ BelowTunnel u inner) ∨ (BelowTunnel inner t ∧ BelowTunnel inner u))) := by
  rw [show (∀ s, TurnRegion.ofTunnel outer inner t s = TurnRegion.ofTunnel outer inner u (!s)) ↔
    (TurnRegion.ofTunnel outer inner t false = TurnRegion.ofTunnel outer inner u true ∧
      TurnRegion.ofTunnel outer inner t true = TurnRegion.ofTunnel outer inner u false) from
    ⟨fun h => ⟨h false, h true⟩, fun h s => by cases s; exact h.1; exact h.2⟩]
  simp only [TurnRegion.ofTunnel, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp_all <;> unfold LaminarTunnels BelowTunnel InsideTunnel at * <;> omega

/-- A ray's two links avoid both links of a turn exactly when its tunnels
occupy the same band or both avoid the bands. Neither ray tunnel can
strictly enclose the turn's inner tunnel while lying inside its outer one. -/
theorem turn_ray_links_noncrossing_iff {outer inner t u : Nat × Nat}
    (nested : InsideTunnel inner outer) (io : inner.1 < inner.2) (tOrdered : t.1 < t.2) (uOrdered : u.1 < u.2)
    (tOuter : LaminarTunnels t outer) (tInner : LaminarTunnels t inner)
    (uOuter : LaminarTunnels u outer) (uInner : LaminarTunnels u inner) :
    (∀ p q, ¬ Alternates (wallOf outer p) (wallOf inner p) (wallOf t q) (wallOf u (!q))) ↔
      ((¬ InsideTunnel t outer ∨ InsideTunnel t inner) ∧
        (¬ InsideTunnel u outer ∨ InsideTunnel u inner)) ∨
      (InsideTunnel t outer ∧ InsideTunnel u outer ∧
        ((BelowTunnel t inner ∧ BelowTunnel u inner) ∨ (BelowTunnel inner t ∧ BelowTunnel inner u))) := by
  rw [← turn_regions_agree_on_swapped_links io tOrdered uOrdered tInner uInner]
  have compare (q : Bool) := turn_links_noncrossing_iff_region nested io tOrdered uOrdered
    tOuter tInner uOuter uInner q (!q)
  exact ⟨fun h q => (compare q).mp (h · q), fun h p q => (compare q).mpr (h q) p⟩

/-- Regions cut out by the two links of a north or south junction. -/
inductive RayRegion where
  | outside
  | between
  | inside
  deriving DecidableEq

/-- Locate one of the walls of a third tunnel relative to two disjoint
tunnels, listed in increasing layer order. -/
def RayRegion.ofTunnel (low high t : Nat × Nat) (side : Bool) : RayRegion :=
  if InsideTunnel t low ∨ InsideTunnel t high then .inside
  else if BelowTunnel low t ∧ BelowTunnel t high then .between
  else if InsideTunnel low t ∧ BelowTunnel t high then if side then .between else .outside
  else if BelowTunnel low t ∧ InsideTunnel high t then if side then .outside else .between
  else .outside

@[simp] theorem RayRegion.ofTunnel_eq_inside (low high t : Nat × Nat) (side : Bool) :
    RayRegion.ofTunnel low high t side = .inside ↔ InsideTunnel t low ∨ InsideTunnel t high := by
  unfold RayRegion.ofTunnel
  split_ifs <;> simp_all

private theorem RayRegion.outer_iff {low high t : Nat × Nat}
    (apart : BelowTunnel low high) (lo : low.1 < low.2) (hi : high.1 < high.2) (tOrdered : t.1 < t.2)
    (tLow : LaminarTunnels t low) (tHigh : LaminarTunnels t high) (side : Bool) :
    RayRegion.ofTunnel low high t side ≠ .outside ↔
      TunnelWallOrder.BetweenWalls low.1 high.2 (wallOf t side) := by
  simp only [LaminarTunnels, BelowTunnel, InsideTunnel] at apart tLow tHigh
  cases side <;> simp only [RayRegion.ofTunnel, InsideTunnel, BelowTunnel, wallOf, Bool.false_eq_true,
    ↓reduceIte, TunnelWallOrder.BetweenWalls]
  all_goals repeat' split
  all_goals simp; omega

private theorem RayRegion.inner_iff {low high t : Nat × Nat}
    (apart : BelowTunnel low high) (lo : low.1 < low.2) (hi : high.1 < high.2) (tOrdered : t.1 < t.2)
    (tLow : LaminarTunnels t low) (tHigh : LaminarTunnels t high) (side : Bool) :
    RayRegion.ofTunnel low high t side = .between ↔
      TunnelWallOrder.BetweenWalls low.2 high.1 (wallOf t side) := by
  simp only [LaminarTunnels, BelowTunnel, InsideTunnel] at apart tLow tHigh
  cases side <;> simp only [RayRegion.ofTunnel, InsideTunnel, BelowTunnel, wallOf, Bool.false_eq_true,
    ↓reduceIte, TunnelWallOrder.BetweenWalls]
  all_goals repeat' split
  all_goals simp; omega

/-- Both links of a north or south junction avoid a same-side link
exactly when the latter stays in one region. -/
theorem ray_links_noncrossing_iff_region {low high t u : Nat × Nat}
    (apart : BelowTunnel low high) (lo : low.1 < low.2) (hi : high.1 < high.2)
    (tOrdered : t.1 < t.2) (uo : u.1 < u.2)
    (tLow : LaminarTunnels t low) (tHigh : LaminarTunnels t high)
    (uLow : LaminarTunnels u low) (uHigh : LaminarTunnels u high) (p q : Bool) :
    (∀ s, ¬ Alternates (wallOf low s) (wallOf high (!s)) (wallOf t p) (wallOf u q)) ↔
      RayRegion.ofTunnel low high t p = RayRegion.ofTunnel low high u q := by
  have transfer (s : Bool) :
      ¬ Alternates (wallOf low s) (wallOf high (!s)) (wallOf t p) (wallOf u q) ↔
        (TunnelWallOrder.BetweenWalls (wallOf low s) (wallOf high (!s)) (wallOf t p) ↔
          TunnelWallOrder.BetweenWalls (wallOf low s) (wallOf high (!s)) (wallOf u q)) :=
    not_alternates_iff_between_walls
      (tLow.wall_ne tOrdered lo p s).symm (uLow.wall_ne uo lo q s).symm
      (tHigh.wall_ne tOrdered hi p (!s)).symm (uHigh.wall_ne uo hi q (!s)).symm
  rw [show (∀ s, ¬ Alternates (wallOf low s) (wallOf high (!s)) (wallOf t p) (wallOf u q)) ↔
      (¬ Alternates (wallOf low false) (wallOf high true) (wallOf t p) (wallOf u q) ∧
        ¬ Alternates (wallOf low true) (wallOf high false) (wallOf t p) (wallOf u q)) from
    ⟨fun h => ⟨h false, h true⟩, fun h s => by cases s; exact h.1; exact h.2⟩]
  have lower := transfer false
  have upper := transfer true
  simp only [Bool.not_false, Bool.not_true] at lower upper
  rw [lower, upper]
  change ((TunnelWallOrder.BetweenWalls low.1 high.2 (wallOf t p) ↔
      TunnelWallOrder.BetweenWalls low.1 high.2 (wallOf u q)) ∧
      (TunnelWallOrder.BetweenWalls low.2 high.1 (wallOf t p) ↔
        TunnelWallOrder.BetweenWalls low.2 high.1 (wallOf u q))) ↔ _
  rw [← RayRegion.outer_iff apart lo hi tOrdered tLow tHigh p, ← RayRegion.outer_iff apart lo hi uo uLow uHigh q,
    ← RayRegion.inner_iff apart lo hi tOrdered tLow tHigh p, ← RayRegion.inner_iff apart lo hi uo uLow uHigh q]
  cases RayRegion.ofTunnel low high t p <;> cases RayRegion.ofTunnel low high u q <;> simp

/-- Neither wall link of one turn crosses either wall link of the other. -/
def TurnLinksNoncrossing (outer inner outer' inner' : Nat × Nat) : Prop :=
  ∀ s t, ¬ Alternates (wallOf outer s) (wallOf inner s) (wallOf outer' t) (wallOf inner' t)

theorem TurnLinksNoncrossing.symm {outer inner outer' inner' : Nat × Nat}
    (h : TurnLinksNoncrossing outer inner outer' inner') :
    TurnLinksNoncrossing outer' inner' outer inner := by
  intro p q
  simpa only [Alternates, or_comm] using h q p

private theorem TurnRegion.agrees_of_nested {outer inner c d : Nat × Nat}
    (nested : InsideTunnel inner outer) (nestedCD : InsideTunnel d c)
    (io : inner.1 < inner.2) (dOrdered : d.1 < d.2)
    (cIn : InsideTunnel c outer) (cInner : LaminarTunnels c inner) (dInner : LaminarTunnels d inner) :
    (∀ s, TurnRegion.ofTunnel outer inner c s = TurnRegion.ofTunnel outer inner d s) ↔
      (InsideTunnel inner c → InsideTunnel inner d) := by
  have dIn : InsideTunnel d outer := ⟨Nat.lt_trans cIn.1 nestedCD.1, Nat.lt_trans nestedCD.2 cIn.2⟩
  constructor
  · intro same band
    have lower : TurnRegion.ofTunnel outer inner c false = .lower := by
      have noLower : ¬ BelowTunnel c inner := by unfold BelowTunnel InsideTunnel at *; omega
      have noUpper : ¬ BelowTunnel inner c := by unfold BelowTunnel InsideTunnel at *; omega
      simp [TurnRegion.ofTunnel, cIn, noLower, noUpper, band]
    have upper : TurnRegion.ofTunnel outer inner c true = .upper := by
      have noLower : ¬ BelowTunnel c inner := by unfold BelowTunnel InsideTunnel at *; omega
      have noUpper : ¬ BelowTunnel inner c := by unfold BelowTunnel InsideTunnel at *; omega
      simp [TurnRegion.ofTunnel, cIn, noLower, noUpper, band]
    obtain ⟨low, high⟩ := And.intro
      ((TurnRegion.lower_iff nested io dOrdered (Or.inr (Or.inr (Or.inl dIn))) dInner false).mp
        ((same false).symm.trans lower))
      ((TurnRegion.upper_iff nested io dOrdered (Or.inr (Or.inr (Or.inl dIn))) dInner true).mp
        ((same true).symm.trans upper))
    simp only [TunnelWallOrder.BetweenWalls, wallOf, Bool.false_eq_true, ↓reduceIte] at low high
    unfold InsideTunnel at *
    omega
  · intro preserves s
    have cBounds : outer.1 < c.1 ∧ c.2 < outer.2 := cIn
    have dBounds : outer.1 < d.1 ∧ d.2 < outer.2 := dIn
    simp only [LaminarTunnels, BelowTunnel, InsideTunnel] at nested nestedCD cInner dInner preserves
    cases s <;> simp only [TurnRegion.ofTunnel, InsideTunnel, BelowTunnel, cBounds, dBounds, ↓reduceIte,
      Bool.false_eq_true]
    all_goals repeat' split
    all_goals simp_all
    all_goals omega

private theorem turn_links_noncrossing_iff_of_outer_inside {outer inner c d : Nat × Nat}
    (nested : InsideTunnel inner outer) (nestedCD : InsideTunnel d c)
    (io : inner.1 < inner.2) (dOrdered : d.1 < d.2)
    (cIn : InsideTunnel c outer) (cInner : LaminarTunnels c inner) (dInner : LaminarTunnels d inner) :
    TurnLinksNoncrossing outer inner c d ↔ (InsideTunnel inner c → InsideTunnel inner d) := by
  have co : c.1 < c.2 := Nat.lt_trans nestedCD.1 (Nat.lt_trans dOrdered nestedCD.2)
  have dIn : InsideTunnel d outer := ⟨Nat.lt_trans cIn.1 nestedCD.1, Nat.lt_trans nestedCD.2 cIn.2⟩
  rw [← TurnRegion.agrees_of_nested nested nestedCD io dOrdered cIn cInner dInner]
  constructor
  · intro links s
    exact (turn_links_noncrossing_iff_region nested io co dOrdered
      (Or.inr (Or.inr (Or.inl cIn))) cInner (Or.inr (Or.inr (Or.inl dIn))) dInner s s).mp
      (fun p => links p s)
  · intro agrees p s
    exact (turn_links_noncrossing_iff_region nested io co dOrdered
      (Or.inr (Or.inr (Or.inl cIn))) cInner (Or.inr (Or.inr (Or.inl dIn))) dInner s s).mpr
      (agrees s) p

private theorem turn_links_noncrossing_of_below {outer inner c d : Nat × Nat}
    (nested : InsideTunnel inner outer) (nestedCD : InsideTunnel d c)
    (io : inner.1 < inner.2) (dOrdered : d.1 < d.2) (below : BelowTunnel outer c) :
    TurnLinksNoncrossing outer inner c d := by
  intro p q
  unfold InsideTunnel BelowTunnel at *
  cases p <;> cases q <;>
    simp only [wallOf, Bool.false_eq_true, ↓reduceIte, Alternates] <;> omega

/-- For two turns on the same folded side, noncrossing depends only on
containment. If the inner tunnel of one turn lies inside the outer
tunnel of the other, which in turn lies inside the first outer tunnel,
then it must also lie inside the second inner tunnel. -/
theorem turn_links_noncrossing_iff_nested {outer inner c d : Nat × Nat}
    (nested : InsideTunnel inner outer) (nestedCD : InsideTunnel d c)
    (io : inner.1 < inner.2) (dOrdered : d.1 < d.2)
    (outerPair : LaminarTunnels outer c)
    (innerC : LaminarTunnels inner c) (dOuter : LaminarTunnels d outer) (innerD : LaminarTunnels inner d) :
    TurnLinksNoncrossing outer inner c d ↔
      (InsideTunnel c outer → InsideTunnel inner c → InsideTunnel inner d) ∧
      (InsideTunnel outer c → InsideTunnel d outer → InsideTunnel d inner) := by
  have both {a b : Nat × Nat} (ab : InsideTunnel a b) : ¬ InsideTunnel b a :=
    fun ba => Nat.lt_asymm ab.1 ba.1
  rcases outerPair with below | above | outerIn | cIn
  · have impossible : ¬ InsideTunnel c outer ∧ ¬ InsideTunnel outer c := by
      unfold InsideTunnel BelowTunnel at *
      omega
    simp [impossible.1, impossible.2, turn_links_noncrossing_of_below nested nestedCD io dOrdered below]
  · have impossible : ¬ InsideTunnel c outer ∧ ¬ InsideTunnel outer c := by
      unfold InsideTunnel BelowTunnel at *
      omega
    simp [impossible.1, impossible.2, (turn_links_noncrossing_of_below nestedCD nested dOrdered io above).symm]
  · have swap : TurnLinksNoncrossing outer inner c d ↔ TurnLinksNoncrossing c d outer inner :=
      ⟨TurnLinksNoncrossing.symm, TurnLinksNoncrossing.symm⟩
    rw [swap, turn_links_noncrossing_iff_of_outer_inside nestedCD nested dOrdered io outerIn
      dOuter.symm innerD]
    simp [outerIn, both outerIn]
  · rw [turn_links_noncrossing_iff_of_outer_inside nested nestedCD io dOrdered cIn innerC.symm innerD.symm]
    simp [cIn, both cIn]

namespace TunnelWallOrder

variable {n : Nat} {word : Fin n → Junction} {first : Bool}

/-- The region containing a wall of column `i` relative to cut `j`. -/
def region (word : Fin n → Junction) (rank : Bool × Fin (n + 1) → Fin (2 * (n + 1)))
    (j : Fin n) (i : Fin (n + 1)) (side : Bool) : TurnRegion ⊕ RayRegion :=
  let l := wallInterval rank j.castSucc
  let r := wallInterval rank j.succ
  let t := wallInterval rank i
  if (word j).switchWalls then
    Sum.inr (if BelowTunnel l r then RayRegion.ofTunnel l r t side else RayRegion.ofTunnel r l t side)
  else
    Sum.inl (if word j = .east then TurnRegion.ofTunnel l r t side else TurnRegion.ofTunnel r l t side)

private theorem wallOf_wallInterval {rank : Bool × Fin (n + 1) → Fin (2 * (n + 1))}
    (i : Fin (n + 1)) (side : Bool) : wallOf (wallInterval rank i) side = (rank (side, i)).val := by
  cases side <;> rfl

private theorem alternates_swap_left (a b c d : Nat) : Alternates a b c d ↔ Alternates b a c d := by
  unfold Alternates
  rw [min_comm a b, max_comm a b]

private theorem ray_tunnel_separation {l r : Nat × Nat} {k : Junction} {phase : Bool}
    (step : TunnelStep k phase l r) (switch : k.switchWalls = true) :
    BelowTunnel l r ∨ BelowTunnel r l := by
  cases k <;> cases phase <;> simp_all [Junction.switchWalls, TunnelStep]

/-- For two distinct cuts on the same folded side, a link from the
second cut avoids both links of the first exactly when its endpoints
are in the same region. The test uses the local tunnel step at the
first cut and laminarity of the incident tunnels. -/
theorem cut_links_noncrossing_iff_region
    {rank : Bool × Fin (n + 1) → Fin (2 * (n + 1))}
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (ordered : ∀ i, rank (false, i) < rank (true, i))
    (laminar : ∀ {a b}, a ≠ b → LaminarTunnels (wallInterval rank a) (wallInterval rank b))
    (step : TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (side : Bool) :
    (∀ s, ¬ Alternates (rank (s, j.castSucc)).val (rank (s ^^ (word j).switchWalls, j.succ)).val
      (rank (side, k.castSucc)).val (rank (side ^^ (word k).switchWalls, k.succ)).val) ↔
    region word rank j k.castSucc side = region word rank j k.succ (side ^^ (word k).switchWalls) := by
  let l := wallInterval rank j.castSucc
  let r := wallInterval rank j.succ
  let t := wallInterval rank k.castSucc
  let u := wallInterval rank k.succ
  let nextSide := side ^^ (word k).switchWalls
  obtain ⟨lt, lu, rt, ru⟩ := separated_cuts different parity
  have tL : LaminarTunnels t l := laminar lt.symm
  have uL : LaminarTunnels u l := laminar lu.symm
  have tR : LaminarTunnels t r := laminar rt.symm
  have uR : LaminarTunnels u r := laminar ru.symm
  have lo : l.1 < l.2 := ordered j.castSucc
  have ro : r.1 < r.2 := ordered j.succ
  have tOrdered : t.1 < t.2 := ordered k.castSucc
  have uOrdered : u.1 < u.2 := ordered k.succ
  by_cases ray : (word j).switchWalls = true
  · simp only [region, ray, ↓reduceIte, Bool.xor_true, Sum.inr.injEq]
    change (∀ s, ¬ Alternates (rank (s, j.castSucc)).val (rank (!s, j.succ)).val
      (rank (side, k.castSucc)).val (rank (nextSide, k.succ)).val) ↔
      (if BelowTunnel l r then RayRegion.ofTunnel l r t side else RayRegion.ofTunnel r l t side) =
      (if BelowTunnel l r then RayRegion.ofTunnel l r u nextSide else RayRegion.ofTunnel r l u nextSide)
    have apart : BelowTunnel l r ∨ BelowTunnel r l := ray_tunnel_separation step ray
    rcases apart with below | above
    · simp only [below, ↓reduceIte]
      simpa only [l, r, t, u, wallOf_wallInterval] using
        ray_links_noncrossing_iff_region below lo ro tOrdered uOrdered tL tR uL uR side nextSide
    · have notBelow : ¬ BelowTunnel l r := by unfold BelowTunnel at above ⊢; omega
      simp only [notBelow, ↓reduceIte]
      rw [← ray_links_noncrossing_iff_region above ro lo tOrdered uOrdered tR tL uR uL side nextSide]
      simp only [l, r, t, u, wallOf_wallInterval]
      constructor
      · intro links s
        rw [alternates_swap_left]
        simpa only [Bool.not_not] using links (!s)
      · intro links s
        rw [alternates_swap_left]
        simpa only [Bool.not_not] using links (!s)
  · have turn : (word j).switchWalls = false := Bool.eq_false_iff.mpr ray
    simp only [region, turn, ↓reduceIte, Bool.false_eq_true, Bool.xor_false, Sum.inl.injEq]
    change (∀ s, ¬ Alternates (rank (s, j.castSucc)).val (rank (s, j.succ)).val
      (rank (side, k.castSucc)).val (rank (nextSide, k.succ)).val) ↔
      (if word j = .east then TurnRegion.ofTunnel l r t side else TurnRegion.ofTunnel r l t side) =
      (if word j = .east then TurnRegion.ofTunnel l r u nextSide else TurnRegion.ofTunnel r l u nextSide)
    by_cases east : word j = .east
    · have nested : InsideTunnel r l := by simpa only [east, TunnelStep] using step
      simp only [east, ↓reduceIte]
      simpa only [l, r, t, u, wallOf_wallInterval] using
        turn_links_noncrossing_iff_region nested ro tOrdered uOrdered tL tR uL uR side nextSide
    · have west : word j = .west := by
        cases h : word j <;> simp_all [Junction.switchWalls]
      have nested : InsideTunnel l r := by simpa only [west, TunnelStep] using step
      simp only [east, ↓reduceIte]
      rw [← turn_links_noncrossing_iff_region nested lo tOrdered uOrdered tR tL uR uL side nextSide]
      simp only [l, r, t, u, wallOf_wallInterval]
      constructor <;> intro links s <;> rw [alternates_swap_left] <;> exact links s

/-- Build a tunnel wall order from local tunnel steps and transport of
regions along links on the same folded side. -/
def of_regions (rank : Bool × Fin (n + 1) → Fin (2 * (n + 1)))
    (ordered : ∀ i, rank (false, i) < rank (true, i))
    (laminar : ∀ {a b}, a ≠ b → LaminarTunnels (wallInterval rank a) (wallInterval rank b))
    (step : ∀ j, TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (transport : ∀ (j k : Fin n), j ≠ k → j.val % 2 = k.val % 2 → ∀ side,
      region word rank j k.castSucc side = region word rank j k.succ (side ^^ (word k).switchWalls)) :
    TunnelWallOrder first word where
  wallRank := rank
  ordered := ordered
  laminar := laminar
  step := step
  distinct := by
    rintro ⟨p, i⟩ ⟨q, j⟩ same
    by_cases eq : i = j
    · subst j
      have order := ordered i
      cases p <;> cases q <;> simp_all
    · have ne := (laminar eq).wall_ne (ordered i) (ordered j) p q
      exact (ne (by simpa only [← wallOf_wallInterval, wallOf] using congrArg Fin.val same)).elim
  links j k distinct parity a b :=
    (cut_links_noncrossing_iff_region distinct parity ordered laminar (step j) b).mpr
      (transport j k distinct parity b) a

/-- The inside column of a turn. -/
def turnInner (word : Fin n → Junction) (j : Fin n) : Fin (n + 1) :=
  if word j = .east then j.succ else j.castSucc

/-- The outside column of a turn. -/
def turnOuter (word : Fin n → Junction) (j : Fin n) : Fin (n + 1) :=
  if word j = .east then j.castSucc else j.succ

theorem turnInner_mem (word : Fin n → Junction) (j : Fin n) :
    turnInner word j = j.castSucc ∨ turnInner word j = j.succ := by
  unfold turnInner
  split <;> simp

theorem turnOuter_mem (word : Fin n → Junction) (j : Fin n) :
    turnOuter word j = j.castSucc ∨ turnOuter word j = j.succ := by
  unfold turnOuter
  split <;> simp

private theorem columns_ne_of_same_side {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    {a b : Fin (n + 1)} (fromJ : a = j.castSucc ∨ a = j.succ) (fromK : b = k.castSucc ∨ b = k.succ) :
    a ≠ b := by
  obtain ⟨_, _, _, _⟩ := separated_cuts different parity
  rcases fromJ with rfl | rfl <;> rcases fromK with rfl | rfl <;> assumption

theorem turn_inner_inside (layout : TunnelWallOrder first word) (j : Fin n)
    (turn : (word j).switchWalls = false) :
    InsideTunnel (wallInterval layout.wallRank (turnInner word j))
      (wallInterval layout.wallRank (turnOuter word j)) := by
  have order := layout.step j
  cases h : word j <;> simp_all [turnInner, turnOuter, Junction.switchWalls, TunnelStep]

/-- A same-side junction cannot move between the union of a ray's two
tunnel interiors and its complement. This constraint follows from the two
ray links and is independent of the order of disjoint tunnels. -/
theorem ray_interiors_iff_of_noncrossing {rank : Bool × Fin (n + 1) → Fin (2 * (n + 1))}
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (ray : (word j).switchWalls = true)
    (ordered : ∀ i, rank (false, i) < rank (true, i))
    (laminar : ∀ {a b}, a ≠ b → LaminarTunnels (wallInterval rank a) (wallInterval rank b))
    (step : TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (links : ∀ a b, ¬ Alternates (rank (a, j.castSucc)).val (rank (a ^^ (word j).switchWalls, j.succ)).val
      (rank (b, k.castSucc)).val (rank (b ^^ (word k).switchWalls, k.succ)).val) :
    (InsideTunnel (wallInterval rank k.castSucc) (wallInterval rank j.castSucc) ∨
      InsideTunnel (wallInterval rank k.castSucc) (wallInterval rank j.succ)) ↔
    (InsideTunnel (wallInterval rank k.succ) (wallInterval rank j.castSucc) ∨
      InsideTunnel (wallInterval rank k.succ) (wallInterval rank j.succ)) := by
  have matchRegion (i : Fin (n + 1)) (s : Bool) :
      region word rank j i s = Sum.inr .inside ↔
        InsideTunnel (wallInterval rank i) (wallInterval rank j.castSucc) ∨
        InsideTunnel (wallInterval rank i) (wallInterval rank j.succ) := by
    by_cases before : BelowTunnel (wallInterval rank j.castSucc) (wallInterval rank j.succ)
    · simp [region, ray, before]
    · simp [region, ray, before, or_comm]
  have same := (cut_links_noncrossing_iff_region different parity ordered laminar step false).mp
    (fun p => links p false)
  rw [← matchRegion _ false, same, matchRegion]

/-- If a turn's inner tunnel lies inside either tunnel of a ray on the
same folded side, its outer tunnel must fit inside that same tunnel. -/
theorem same_side_ray_turn_force_inside (layout : TunnelWallOrder first word) {j k : Fin n}
    (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (ray : (word j).switchWalls = true) (turn : (word k).switchWalls = false)
    {g : Fin (n + 1)} (branch : g = j.castSucc ∨ g = j.succ)
    (inside : InsideTunnel (wallInterval layout.wallRank (turnInner word k)) (wallInterval layout.wallRank g)) :
    InsideTunnel (wallInterval layout.wallRank (turnOuter word k)) (wallInterval layout.wallRank g) := by
  let t := wallInterval layout.wallRank
  let inner := turnInner word k
  let outer := turnOuter word k
  have pair := layout.turn_inner_inside k turn
  have interior := ray_interiors_iff_of_noncrossing different parity ray layout.ordered layout.laminar
    (layout.step j) (layout.links j k different parity)
  have move : (InsideTunnel (t inner) (t j.castSucc) ∨ InsideTunnel (t inner) (t j.succ)) →
      (InsideTunnel (t outer) (t j.castSucc) ∨ InsideTunnel (t outer) (t j.succ)) := by
    by_cases east : word k = .east
    · simpa [t, inner, outer, turnInner, turnOuter, east] using interior.mpr
    · simpa [t, inner, outer, turnInner, turnOuter, east] using interior.mp
  have apart := ray_tunnel_separation (layout.step j) ray
  change BelowTunnel (t j.castSucc) (t j.succ) ∨ BelowTunnel (t j.succ) (t j.castSucc) at apart
  have contradiction (left : InsideTunnel (t inner) (t j.castSucc))
      (right : InsideTunnel (t inner) (t j.succ)) : False := by
    have innerOrdered := layout.ordered inner
    change (t inner).1 < (t inner).2 at innerOrdered
    simp only [InsideTunnel, BelowTunnel] at left right apart
    omega
  have trans {b c : Fin (n + 1)} (ab : InsideTunnel (t inner) (t b)) (bc : InsideTunnel (t b) (t c)) :
      InsideTunnel (t inner) (t c) := ⟨bc.1.trans ab.1, ab.2.trans bc.2⟩
  rcases branch with rfl | rfl
  · exact (move (Or.inl inside)).resolve_right (fun h => contradiction inside (trans pair h))
  · exact (move (Or.inr inside)).resolve_left (fun h => contradiction (trans pair h) inside)

/-- Same-side turns cannot interleave on an ancestor chain. If the
outside of the second turn lies between the two tunnels of the first,
then the inside of the second must still contain the first's inside. -/
theorem same_side_turns_force_inside (layout : TunnelWallOrder first word) {j k : Fin n}
    (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (jTurn : (word j).switchWalls = false) (kTurn : (word k).switchWalls = false)
    (outside : InsideTunnel (wallInterval layout.wallRank (turnOuter word k))
      (wallInterval layout.wallRank (turnOuter word j)))
    (inside : InsideTunnel (wallInterval layout.wallRank (turnInner word j))
      (wallInterval layout.wallRank (turnOuter word k))) :
    InsideTunnel (wallInterval layout.wallRank (turnInner word j))
      (wallInterval layout.wallRank (turnInner word k)) := by
  have pairJ := layout.turn_inner_inside j jTurn
  have pairK := layout.turn_inner_inside k kTurn
  have sameSide (p q : Bool) := layout.links j k different parity p q
  simp only [jTurn, kTurn, Bool.xor_false] at sameSide
  let a := wallInterval layout.wallRank (turnOuter word j)
  let b := wallInterval layout.wallRank (turnInner word j)
  let c := wallInterval layout.wallRank (turnOuter word k)
  let d := wallInterval layout.wallRank (turnInner word k)
  have links : TurnLinksNoncrossing a b c d := by
    intro p q
    simp only [a, b, c, d, turnInner, turnOuter, wallOf_wallInterval]
    by_cases jEast : word j = .east <;> by_cases kEast : word k = .east
    · simpa [jEast, kEast] using sameSide p q
    · simpa [jEast, kEast, Alternates, min_comm, max_comm] using sameSide p q
    · simpa [jEast, kEast, Alternates, min_comm, max_comm] using sameSide p q
    · simpa [jEast, kEast, Alternates, min_comm, max_comm] using sameSide p q
  have distinct {i l : Fin (n + 1)} := columns_ne_of_same_side different parity (a := i) (b := l)
  have ac : LaminarTunnels a c := layout.laminar (distinct (turnOuter_mem word j) (turnOuter_mem word k))
  have bc : LaminarTunnels b c := layout.laminar (distinct (turnInner_mem word j) (turnOuter_mem word k))
  have da : LaminarTunnels d a := layout.laminar (distinct (turnOuter_mem word j) (turnInner_mem word k)).symm
  have bd : LaminarTunnels b d := layout.laminar (distinct (turnInner_mem word j) (turnInner_mem word k))
  have rule := (turn_links_noncrossing_iff_nested pairJ pairK (layout.ordered (turnInner word j))
    (layout.ordered (turnInner word k)) ac bc da bd).mp links
  exact rule.1 outside inside

/-- When the inner tunnels of same-side turns are nested, the whole
second turn lies inside the first inner tunnel or encloses the first
turn. This gives the two possible choices of outer tunnel at a merge. -/
theorem same_side_nested_turns_outer_choice (layout : TunnelWallOrder first word) {j k : Fin n}
    (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (jTurn : (word j).switchWalls = false) (kTurn : (word k).switchWalls = false)
    (nested : InsideTunnel (wallInterval layout.wallRank (turnInner word k))
      (wallInterval layout.wallRank (turnInner word j))) :
    InsideTunnel (wallInterval layout.wallRank (turnOuter word k))
      (wallInterval layout.wallRank (turnInner word j)) ∨
    InsideTunnel (wallInterval layout.wallRank (turnOuter word j))
      (wallInterval layout.wallRank (turnOuter word k)) := by
  have pairJ := layout.turn_inner_inside j jTurn
  have pairK := layout.turn_inner_inside k kTurn
  have distinct {i l : Fin (n + 1)} := columns_ne_of_same_side different parity (a := i) (b := l)
  have h := (layout.laminar (distinct (turnInner_mem word j) (turnOuter_mem word k)) :
    LaminarTunnels (wallInterval layout.wallRank (turnInner word j))
      (wallInterval layout.wallRank (turnOuter word k)))
  rcases LaminarTunnels.containers_comparable h
      (le_of_lt (layout.ordered (turnInner word k))) nested pairK with inside | result
  · have h := (layout.laminar (distinct (turnOuter_mem word j) (turnOuter_mem word k)) :
      LaminarTunnels (wallInterval layout.wallRank (turnOuter word j))
        (wallInterval layout.wallRank (turnOuter word k)))
    rcases LaminarTunnels.containers_comparable h
        (le_of_lt (layout.ordered (turnInner word j))) pairJ inside with result | outside
    · exact Or.inr result
    · have bad := layout.same_side_turns_force_inside different parity jTurn kTurn outside inside
      exact (Nat.lt_asymm bad.1 nested.1).elim
  · exact Or.inl result

/-- A containment requirement derived from initial requirements,
local turns, transitivity, and same-side links. -/
inductive RequiredInside (word : Fin n → Junction) (initial : Fin (n + 1) → Fin (n + 1) → Prop) :
    Fin (n + 1) → Fin (n + 1) → Prop
  | initial {a b} : initial a b → RequiredInside word initial a b
  | turn (j : Fin n) : (word j).switchWalls = false →
      RequiredInside word initial (turnInner word j) (turnOuter word j)
  | trans {a b c} : RequiredInside word initial a b → RequiredInside word initial b c → RequiredInside word initial a c
  | sameSide {j k : Fin n} : j ≠ k → j.val % 2 = k.val % 2 →
      (word j).switchWalls = false → (word k).switchWalls = false →
      RequiredInside word initial (turnOuter word k) (turnOuter word j) →
      RequiredInside word initial (turnInner word j) (turnOuter word k) →
      RequiredInside word initial (turnInner word j) (turnInner word k)
  | rayTurn {j k : Fin n} {g : Fin (n + 1)} : j ≠ k → j.val % 2 = k.val % 2 →
      (word j).switchWalls = true → (word k).switchWalls = false →
      g = j.castSucc ∨ g = j.succ →
      RequiredInside word initial (turnInner word k) g → RequiredInside word initial (turnOuter word k) g

theorem RequiredInside.sound {initial : Fin (n + 1) → Fin (n + 1) → Prop}
    (layout : TunnelWallOrder first word)
    (respects : ∀ {a b}, initial a b → InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b))
    {a b : Fin (n + 1)} (derived : RequiredInside word initial a b) :
    InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) := by
  induction derived with
  | initial given => exact respects given
  | turn j turn => exact layout.turn_inner_inside j turn
  | trans _ _ ab bc => exact ⟨Nat.lt_trans bc.1 ab.1, Nat.lt_trans ab.2 bc.2⟩
  | sameSide different parity jTurn kTurn _ _ outside inside =>
    exact layout.same_side_turns_force_inside different parity jTurn kTurn outside inside
  | rayTurn different parity ray turn branch _ inside =>
    exact layout.same_side_ray_turn_force_inside different parity ray turn branch inside

theorem RequiredInside.no_cycle {initial : Fin (n + 1) → Fin (n + 1) → Prop}
    (layout : TunnelWallOrder first word)
    (respects : ∀ {a b}, initial a b → InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b))
    (a : Fin (n + 1)) : ¬ RequiredInside word initial a a :=
  fun derived => Nat.lt_irrefl _ (derived.sound layout respects).1

theorem preserves_regions (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2) (side : Bool) :
    region word layout.wallRank j k.castSucc side =
      region word layout.wallRank j k.succ (side ^^ (word k).switchWalls) :=
  (cut_links_noncrossing_iff_region different parity layout.ordered layout.laminar (layout.step j) side).mp
    (fun p => layout.links j k different parity p side)

/-- Region transport gives an equivalent static stack specification. -/
theorem flatFoldable_iff_region_order (first : Bool) (word : Fin n → Junction) :
    FlatFoldable (Assignment.fromJunctions first word) ↔
    ∃ rank : Bool × Fin (n + 1) → Fin (2 * (n + 1)),
      (∀ i, rank (false, i) < rank (true, i)) ∧
      (∀ a b, a ≠ b → LaminarTunnels (wallInterval rank a) (wallInterval rank b)) ∧
      (∀ j, TunnelStep (word j) (tunnelPhase first word j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ)) ∧
      ∀ (j k : Fin n), j ≠ k → j.val % 2 = k.val % 2 → ∀ side,
        region word rank j k.castSucc side = region word rank j k.succ (side ^^ (word k).switchWalls) := by
  rw [flatFoldable_iff_tunnelWallOrder]
  constructor
  · rintro ⟨layout⟩
    exact ⟨layout.wallRank, layout.ordered, fun _ _ => layout.laminar, layout.step,
      fun _ _ => layout.preserves_regions⟩
  · rintro ⟨rank, ordered, laminar, steps, regions⟩
    exact ⟨of_regions rank ordered (laminar _ _) steps regions⟩

end TunnelWallOrder

end MapFolding
