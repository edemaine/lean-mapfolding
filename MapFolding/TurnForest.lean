import MapFolding.ForestStack

/-! Same-side turn links depend only on containment. When every
junction is a turn, closing a proposed forest under the containment
rules suffices to recover a static stack. -/

namespace MapFolding.TunnelForest

open TunnelWallOrder StackAssembly

variable {n : Nat} {word : Fin n → Junction} {forest : TunnelForest (Fin (n + 1))}

/-- For nested turns on the same side, the two implications on tunnel
containment characterize noncrossing independently of sibling order. -/
theorem turn_links_noncrossing_iff (coord : Wall n → Nat)
    {j k : Fin n} (jTurn : (word j).switchWalls = false) (kTurn : (word k).switchWalls = false)
    (jInside : InsideTunnel (interval coord (turnInner word j)) (interval coord (turnOuter word j)))
    (kInside : InsideTunnel (interval coord (turnInner word k)) (interval coord (turnOuter word k)))
    (orderedJ : coord (false, turnInner word j) < coord (true, turnInner word j))
    (orderedK : coord (false, turnInner word k) < coord (true, turnInner word k))
    (apart : ∀ {a b}, (a = turnInner word j ∨ a = turnOuter word j) →
      (b = turnInner word k ∨ b = turnOuter word k) →
      LaminarTunnels (interval coord a) (interval coord b)) :
    (∀ a b, ¬ linkCrosses coord (link word j a) (link word k b)) ↔
    (InsideTunnel (interval coord (turnOuter word k)) (interval coord (turnOuter word j)) →
      InsideTunnel (interval coord (turnInner word j)) (interval coord (turnOuter word k)) →
      InsideTunnel (interval coord (turnInner word j)) (interval coord (turnInner word k))) ∧
    (InsideTunnel (interval coord (turnOuter word j)) (interval coord (turnOuter word k)) →
      InsideTunnel (interval coord (turnInner word k)) (interval coord (turnOuter word j)) →
      InsideTunnel (interval coord (turnInner word k)) (interval coord (turnInner word j))) := by
  rw [← turn_links_noncrossing_iff_nested jInside kInside orderedJ orderedK
    (apart (Or.inr rfl) (Or.inr rfl)) (apart (Or.inl rfl) (Or.inr rfl))
    (apart (Or.inr rfl) (Or.inl rfl)).symm (apart (Or.inl rfl) (Or.inl rfl))]
  have wall (g : Fin (n + 1)) (s : Bool) : wallOf (interval coord g) s = coord (s, g) :=
    by cases s <;> rfl
  simp only [TurnLinksNoncrossing, wall, turnOuter, turnInner, linkCrosses, link,
    jTurn, kTurn, Bool.xor_false]
  constructor <;> intro h a b <;>
    by_cases jEast : word j = .east <;> by_cases kEast : word k = .east <;>
    simpa only [jEast, kEast, ↓reduceIte, Alternates, min_comm, max_comm] using h a b

/-- Endpoints of distinct same-side turns belong to distinct columns. -/
theorem separate_turn_columns {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    {p q : Fin (n + 1)} (fromJ : p = turnInner word j ∨ p = turnOuter word j)
    (fromK : q = turnInner word k ∨ q = turnOuter word k) : p ≠ q := by
  obtain ⟨_, _, _, _⟩ := separated_cuts different parity
  by_cases jEast : word j = .east <;> by_cases kEast : word k = .east <;>
    simp only [turnInner, turnOuter, jEast, kEast, ↓reduceIte] at fromJ fromK <;>
    rcases fromJ with rfl | rfl <;> rcases fromK with rfl | rfl <;> assumption

/-- When the containment forest is closed under the turn rules, every
realizing wall order keeps same-side turn links noncrossing. -/
theorem Coordinates.turn_links_noncrossing (coord : forest.Coordinates)
    (closed : ∀ a b, RequiredInside word forest.inside a b → forest.inside a b)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (jTurn : (word j).switchWalls = false) (kTurn : (word k).switchWalls = false) :
    ∀ a b, ¬ linkCrosses coord.wall (link word j a) (link word k b) := by
  apply (turn_links_noncrossing_iff coord.wall jTurn kTurn
    ((coord.inside_iff _ _).mpr (closed _ _ (.turn j jTurn)))
    ((coord.inside_iff _ _).mpr (closed _ _ (.turn k kTurn)))
    (coord.ordered _) (coord.ordered _)
    (fun atJ atK => coord.laminar (separate_turn_columns different parity atJ atK))).mpr
  simp only [coord.inside_iff]
  exact ⟨fun outside inside => closed _ _ (.sameSide different parity jTurn kTurn (.initial outside) (.initial inside)),
    fun outside inside => closed _ _ (.sameSide different.symm parity.symm kTurn jTurn (.initial outside) (.initial inside))⟩

/-- The two tunnels at a same-side ray occupy the same wall band of
a turn, or both avoid its wall bands. -/
theorem turn_ray_regions {first : Bool} (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (turn : (word j).switchWalls = false) (ray : (word k).switchWalls = true) :
    let t := wallInterval layout.wallRank
    let outer := t (turnOuter word j)
    let inner := t (turnInner word j)
    let a := t k.castSucc
    let b := t k.succ
    ((¬ InsideTunnel a outer ∨ InsideTunnel a inner) ∧
      (¬ InsideTunnel b outer ∨ InsideTunnel b inner)) ∨
    (InsideTunnel a outer ∧ InsideTunnel b outer ∧
      ((BelowTunnel a inner ∧ BelowTunnel b inner) ∨ (BelowTunnel inner a ∧ BelowTunnel inner b))) := by
  let t := wallInterval layout.wallRank
  have notEast : word k ≠ .east := by intro h; simp [h, Junction.switchWalls] at ray
  have kInner : turnInner word k = k.castSucc := by simp [turnInner, notEast]
  have kOuter : turnOuter word k = k.succ := by simp [turnOuter, notEast]
  have laminar {p q} (fromJ : p = turnInner word j ∨ p = turnOuter word j) (fromK : q = k.castSucc ∨ q = k.succ) :
      LaminarTunnels (t p) (t q) :=
    layout.laminar (separate_turn_columns different parity fromJ (by simpa only [kInner, kOuter] using fromK))
  have walls (i : Fin (n + 1)) (p : Bool) : wallOf (t i) p = (layout.wallRank (p, i)).val :=
    by cases p <;> rfl
  have noCross (p q : Bool) : ¬ Alternates (wallOf (t (turnOuter word j)) p) (wallOf (t (turnInner word j)) p)
      (wallOf (t k.castSucc) q) (wallOf (t k.succ) (!q)) := by
    have h := layout.links j k different parity p q
    simp only [turn, ray, Bool.xor_false, Bool.xor_true] at h
    by_cases east : word j = .east <;>
      simpa only [walls, turnOuter, turnInner, east, ↓reduceIte, Alternates, min_comm, max_comm] using h
  exact (turn_ray_links_noncrossing_iff (t := t k.castSucc) (u := t k.succ) (layout.turn_inner_inside j turn)
    (layout.ordered _) (layout.ordered _) (layout.ordered _)
    (laminar (Or.inr rfl) (Or.inl rfl)).symm (laminar (Or.inl rfl) (Or.inl rfl)).symm
    (laminar (Or.inr rfl) (Or.inr rfl)).symm (laminar (Or.inl rfl) (Or.inr rfl)).symm).mp noCross

/-- A ray tunnel cannot sit strictly between the inner and outer
tunnels of a turn on the same folded side. -/
theorem turn_ray_forbids_intermediate {first : Bool} (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (turn : (word j).switchWalls = false) (ray : (word k).switchWalls = true)
    {g : Fin (n + 1)} (branch : g = k.castSucc ∨ g = k.succ)
    (outer : InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank (turnOuter word j)))
    (inner : InsideTunnel (wallInterval layout.wallRank (turnInner word j)) (wallInterval layout.wallRank g)) : False := by
  let t := wallInterval layout.wallRank
  have allowed := turn_ray_regions layout different parity turn ray
  have ordered := layout.ordered (turnInner word j)
  change (t (turnInner word j)).1 < (t (turnInner word j)).2 at ordered
  rcases branch with rfl | rfl <;>
    simp only [InsideTunnel, BelowTunnel, t] at allowed outer inner ordered <;> omega

/-- For turn-only words, existence of a stack with prescribed
containments is exactly existence of a containment forest extending
them and closed under the turn rules. Any sibling priorities then work. -/
theorem exists_turn_layout_iff_closed_forest (first : Bool) (word : Fin n → Junction)
    (turns : ∀ j, (word j).switchWalls = false) (initial : Fin (n + 1) → Fin (n + 1) → Prop) :
    (∃ layout : TunnelWallOrder first word, ∀ a b, initial a b →
      InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b)) ↔
    ∃ forest : TunnelForest (Fin (n + 1)),
      (∀ a b, initial a b → forest.inside a b) ∧
      ∀ a b, RequiredInside word forest.inside a b → forest.inside a b := by
  constructor
  · rintro ⟨layout, includes⟩
    exact ⟨ofLayout layout, includes, fun _ _ derived => derived.sound layout id⟩
  · rintro ⟨forest, includes, closed⟩
    obtain ⟨coord, _⟩ := exists_coordinates_of_priority (forest := forest) (priority := Fin.val)
      Fin.val_injective
    have steps (j : Fin n) : TunnelStep (word j) (tunnelPhase first word j.castSucc)
        (coordinateInterval coord.wall j.castSucc) (coordinateInterval coord.wall j.succ) := by
      have nested := (coord.inside_iff _ _).mpr (closed _ _ (.turn j (turns j)))
      have turn := turns j
      cases kind : word j <;> simp_all [Junction.switchWalls, turnInner, turnOuter, TunnelStep, interval, coordinateInterval]
    obtain ⟨layout, compare⟩ := exists_wall_order_of_coordinates coord.wall coord.distinct coord.ordered
      (fun ne => coord.laminar ne) steps
      (fun j k ne parity => coord.turn_links_noncrossing closed ne parity (turns j) (turns k))
    refine ⟨layout, fun a b h => ?_⟩
    have nested := (coord.inside_iff a b).mpr (includes a b h)
    simpa only [InsideTunnel, interval, wallInterval, ← Fin.lt_def, compare] using nested

end MapFolding.TunnelForest
