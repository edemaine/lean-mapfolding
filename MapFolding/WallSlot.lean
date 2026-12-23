import MapFolding.TunnelInsertion

/-! Insert a wall order into one slot of another wall order. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}
variable {primary secondary : Finset (Column n)}

theorem linkCrosses_comm (coord : Wall n → Nat) (e f : Wall n × Wall n) :
    linkCrosses coord e f ↔ linkCrosses coord f e := by
  simp only [linkCrosses, Alternates, or_comm]

/-- A comparison-preserving placement of the secondary walls immediately
before slot `s` in the primary order. -/
structure WallSlot (base : PartialWallOrder first word primary)
    (inserted : PartialWallOrder first word secondary) (s : Nat) where
  coord : Wall n → Nat
  distinct : Function.Injective coord
  bounded : ∀ p, coord p < 2 * (n + 1)
  base_lt : ∀ {p q}, p.2 ∈ primary → q.2 ∈ primary →
    (coord p < coord q ↔ base.coord p < base.coord q)
  inserted_lt : ∀ {p q}, p.2 ∈ secondary → q.2 ∈ secondary →
    (coord p < coord q ↔ inserted.coord p < inserted.coord q)
  base_inserted : ∀ {p q}, p.2 ∈ primary → q.2 ∈ secondary →
    (coord p < coord q ↔ base.coord p < s)
  inserted_base : ∀ {p q}, p.2 ∈ secondary → q.2 ∈ primary →
    (coord p < coord q ↔ s ≤ base.coord q)

theorem WallSlot.nonempty (base : PartialWallOrder first word primary)
    (inserted : PartialWallOrder first word secondary) (apart : Disjoint primary secondary)
    (s : Nat) : Nonempty (WallSlot base inserted s) := by
  classical
  let key (p : Wall n) := toLex
    (if p.2 ∈ primary then (3 * base.coord p + 1, 0)
      else if p.2 ∈ secondary then (3 * s, inserted.coord p)
      else (2, 2 * p.2.val + p.1.toNat))
  have baseKey {p : Wall n} (hp : p.2 ∈ primary) :
      key p = toLex (3 * base.coord p + 1, 0) := by simp [key, hp]
  have insertionKey {p : Wall n} (hp : p.2 ∈ secondary) :
      key p = toLex (3 * s, inserted.coord p) := by
    have notBase : p.2 ∉ primary := fun h => Finset.disjoint_left.mp apart h hp
    simp [key, hp, notBase]
  have absentKey {p : Wall n} (hp : p.2 ∉ primary) (hs : p.2 ∉ secondary) :
      key p = toLex (2, 2 * p.2.val + p.1.toNat) := by simp [key, hp, hs]
  have injective : Function.Injective key := by
    intro p q eq
    by_cases hp : p.2 ∈ primary
    · rw [baseKey hp] at eq
      by_cases hq : q.2 ∈ primary
      · rw [baseKey hq] at eq
        have cmp := congrArg Prod.fst (toLex.injective eq)
        exact base.distinct hp hq (by dsimp at cmp; omega)
      · by_cases hs : q.2 ∈ secondary
        · rw [insertionKey hs] at eq
          have cmp := congrArg Prod.fst (toLex.injective eq)
          dsimp at cmp
          omega
        · rw [absentKey hq hs] at eq
          have cmp := congrArg Prod.fst (toLex.injective eq)
          dsimp at cmp
          omega
    · by_cases hs : p.2 ∈ secondary
      · rw [insertionKey hs] at eq
        by_cases hq : q.2 ∈ primary
        · rw [baseKey hq] at eq
          have cmp := congrArg Prod.fst (toLex.injective eq)
          dsimp at cmp
          omega
        · by_cases hqs : q.2 ∈ secondary
          · rw [insertionKey hqs] at eq
            exact inserted.distinct hs hqs (congrArg Prod.snd (toLex.injective eq))
          · rw [absentKey hq hqs] at eq
            have cmp := congrArg Prod.fst (toLex.injective eq)
            dsimp at cmp
            omega
      · rw [absentKey hp hs] at eq
        by_cases hq : q.2 ∈ primary
        · rw [baseKey hq] at eq
          have cmp := congrArg Prod.fst (toLex.injective eq)
          dsimp at cmp
          omega
        · by_cases hqs : q.2 ∈ secondary
          · rw [insertionKey hqs] at eq
            have cmp := congrArg Prod.fst (toLex.injective eq)
            dsimp at cmp
            omega
          · rw [absentKey hq hqs] at eq
            obtain ⟨a, i⟩ := p
            obtain ⟨b, j⟩ := q
            have cmp := congrArg Prod.snd (toLex.injective eq)
            cases a <;> cases b <;> simp at cmp <;> first | omega | exact congrArg (_ , ·) (Fin.ext (by omega))
  obtain ⟨rank, rankInjective, cmp⟩ := exists_rank_of_coordinates (n := 2 * (n + 1))
    (by simp [Fintype.card_prod]) injective
  refine ⟨⟨fun p => (rank p).val, fun _ _ eq => rankInjective (Fin.ext eq), fun p => (rank p).isLt,
    ?_, ?_, ?_, ?_⟩⟩
  · intro p q hp hq
    rw [← Fin.lt_def, cmp, baseKey hp, baseKey hq, Prod.Lex.toLex_lt_toLex]
    omega
  · intro p q hp hq
    rw [← Fin.lt_def, cmp, insertionKey hp, insertionKey hq, Prod.Lex.toLex_lt_toLex]
    omega
  · intro p q hp hq
    rw [← Fin.lt_def, cmp, baseKey hp, insertionKey hq, Prod.Lex.toLex_lt_toLex]
    omega
  · intro p q hp hq
    rw [← Fin.lt_def, cmp, insertionKey hp, baseKey hq, Prod.Lex.toLex_lt_toLex]
    omega

namespace WallSlot

variable {base : PartialWallOrder first word primary} {inserted : PartialWallOrder first word secondary}
variable {s : Nat} (placement : WallSlot base inserted s)

theorem base_inside {p q : Column n} (hp : p ∈ primary) (hq : q ∈ primary) :
    InsideTunnel (coordinateInterval placement.coord p) (coordinateInterval placement.coord q) ↔
      InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord q) := by
  exact and_congr (placement.base_lt hq hp) (placement.base_lt hp hq)

theorem base_below {p q : Column n} (hp : p ∈ primary) (hq : q ∈ primary) :
    BelowTunnel (coordinateInterval placement.coord p) (coordinateInterval placement.coord q) ↔
      BelowTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord q) :=
  placement.base_lt hp hq

theorem inserted_inside {p q : Column n} (hp : p ∈ secondary) (hq : q ∈ secondary) :
    InsideTunnel (coordinateInterval placement.coord p) (coordinateInterval placement.coord q) ↔
      InsideTunnel (coordinateInterval inserted.coord p) (coordinateInterval inserted.coord q) := by
  exact and_congr (placement.inserted_lt hq hp) (placement.inserted_lt hp hq)

theorem inserted_below {p q : Column n} (hp : p ∈ secondary) (hq : q ∈ secondary) :
    BelowTunnel (coordinateInterval placement.coord p) (coordinateInterval placement.coord q) ↔
      BelowTunnel (coordinateInterval inserted.coord p) (coordinateInterval inserted.coord q) :=
  placement.inserted_lt hp hq

theorem mixed_inside {p q : Column n} (hp : p ∈ secondary) (hq : q ∈ primary) :
    InsideTunnel (coordinateInterval placement.coord p) (coordinateInterval placement.coord q) ↔
      base.coord (false, q) < s ∧ s ≤ base.coord (true, q) :=
  and_congr (placement.base_inserted hq hp) (placement.inserted_base hp hq)

theorem mixed_laminar {p q : Column n} (hp : p ∈ secondary) (hq : q ∈ primary) :
    LaminarTunnels (coordinateInterval placement.coord p) (coordinateInterval placement.coord q) := by
  by_cases lo : base.coord (false, q) < s
  · by_cases hi : s ≤ base.coord (true, q)
    · exact Or.inr (Or.inr (Or.inl ((placement.mixed_inside hp hq).mpr ⟨lo, hi⟩)))
    · exact Or.inr (Or.inl ((placement.base_inserted hq hp).mpr (Nat.lt_of_not_ge hi)))
  · exact Or.inl ((placement.inserted_base hp hq).mpr (Nat.le_of_not_gt lo))

/-- A primary wall is outside every link wholly inside the slot. -/
theorem base_outside_inserted {u v p : Wall n}
    (hu : u.2 ∈ secondary) (hv : v.2 ∈ secondary) (hp : p.2 ∈ primary) :
    ¬ BetweenWalls (placement.coord u) (placement.coord v) (placement.coord p) := by
  simp only [BetweenWalls, placement.inserted_base (p := u) (q := p) hu hp,
    placement.inserted_base (p := v) (q := p) hv hp, placement.base_inserted (p := p) (q := u) hp hu,
    placement.base_inserted (p := p) (q := v) hp hv]
  omega

theorem base_between_iff {u v p : Wall n}
    (hu : u.2 ∈ primary) (hv : v.2 ∈ primary) (hp : p.2 ∈ primary) :
    BetweenWalls (placement.coord u) (placement.coord v) (placement.coord p) ↔
      BetweenWalls (base.coord u) (base.coord v) (base.coord p) := by
  simp only [BetweenWalls, placement.base_lt (p := u) (q := p) hu hp,
    placement.base_lt (p := v) (q := p) hv hp, placement.base_lt (p := p) (q := u) hp hu,
    placement.base_lt (p := p) (q := v) hp hv]

theorem base_step {k : Fin n} (kept : RetainedCut primary k) :
    TunnelStep (word k) (tunnelPhase first word k.castSucc)
      (coordinateInterval placement.coord k.castSucc) (coordinateInterval placement.coord k.succ) := by
  cases kind : word k <;> cases phase : tunnelPhase first word k.castSucc <;>
    simpa only [kind, phase, TunnelStep, Bool.false_eq_true, ↓reduceIte,
      placement.base_below kept.1 kept.2, placement.base_below kept.2 kept.1,
      placement.base_inside kept.1 kept.2, placement.base_inside kept.2 kept.1] using base.step k kept

theorem inserted_step {k : Fin n} (kept : RetainedCut secondary k) :
    TunnelStep (word k) (tunnelPhase first word k.castSucc)
      (coordinateInterval placement.coord k.castSucc) (coordinateInterval placement.coord k.succ) := by
  cases kind : word k <;> cases phase : tunnelPhase first word k.castSucc <;>
    simpa only [kind, phase, TunnelStep, Bool.false_eq_true, ↓reduceIte,
      placement.inserted_below kept.1 kept.2, placement.inserted_below kept.2 kept.1,
      placement.inserted_inside kept.1 kept.2, placement.inserted_inside kept.2 kept.1] using inserted.step k kept

theorem base_links {j k : Fin n} (atJ : RetainedCut primary j) (atK : RetainedCut primary k)
    (ne : j ≠ k) (page : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses placement.coord (link word j a) (link word k b) := by
  let W := {p : Wall n // p.2 ∈ primary}
  have cmp (p q : W) := placement.base_lt p.property q.property
  exact fun crosses => base.links j k atJ atK ne page a b
    ((alternates_of_comparisons cmp ⟨_, atJ.1⟩ ⟨_, atJ.2⟩ ⟨_, atK.1⟩ ⟨_, atK.2⟩).mp crosses)

theorem inserted_links {j k : Fin n} (atJ : RetainedCut secondary j) (atK : RetainedCut secondary k)
    (ne : j ≠ k) (page : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses placement.coord (link word j a) (link word k b) := by
  let W := {p : Wall n // p.2 ∈ secondary}
  have cmp (p q : W) := placement.inserted_lt p.property q.property
  exact fun crosses => inserted.links j k atJ atK ne page a b
    ((alternates_of_comparisons cmp ⟨_, atJ.1⟩ ⟨_, atJ.2⟩ ⟨_, atK.1⟩ ⟨_, atK.2⟩).mp crosses)

private theorem not_alternates_of_outside {a b c d : Nat}
    (hc : ¬ BetweenWalls a b c) (hd : ¬ BetweenWalls a b d) : ¬ Alternates a b c d := by
  unfold BetweenWalls at hc hd
  unfold Alternates
  omega

theorem mixed_links {j k : Fin n} (atJ : RetainedCut primary j) (atK : RetainedCut secondary k)
    (a b : Bool) : ¬ linkCrosses placement.coord (link word j a) (link word k b) := by
  have outside {p q r : Wall n} (hp : p.2 ∈ primary) (hq : q.2 ∈ primary) (hr : r.2 ∈ secondary) :
      BetweenWalls (placement.coord p) (placement.coord q) (placement.coord r) ↔
        BetweenSlot (base.coord p) (base.coord q) s := by
    simp only [BetweenWalls, BetweenSlot, placement.base_inserted hp hr, placement.base_inserted hq hr,
      placement.inserted_base hr hp, placement.inserted_base hr hq]
  let e := link word j a
  let f := link word k b
  have same := (outside (p := e.1) (q := e.2) (r := f.1) atJ.1 atJ.2 atK.1).trans
    (outside (p := e.1) (q := e.2) (r := f.2) atJ.1 atJ.2 atK.2).symm
  change ¬ Alternates (placement.coord e.1) (placement.coord e.2) (placement.coord f.1) (placement.coord f.2)
  unfold BetweenWalls at same
  unfold Alternates
  omega

end WallSlot

/-- Place a second order immediately below the lower wall or above the upper wall
of a port. -/
def portSlot (coord : Wall n → Nat) (p : Column n) (above : Bool) : Nat :=
  coord (above, p) + above.toNat

namespace WallSlot

variable {base : PartialWallOrder first word primary} {inserted : PartialWallOrder first word secondary}
variable {s : Nat} (placement : WallSlot base inserted s)

theorem outside_port {p q : Column n} (hp : p ∈ primary) (hq : q ∈ secondary)
    {above : Bool} (slot : s = portSlot base.coord p above) :
    if above then BelowTunnel (coordinateInterval placement.coord p) (coordinateInterval placement.coord q)
      else BelowTunnel (coordinateInterval placement.coord q) (coordinateInterval placement.coord p) := by
  cases above
  · exact (placement.inserted_base hq hp).mpr (by simpa [portSlot] using slot.le)
  · exact (placement.base_inserted hp hq).mpr (by simp [slot, portSlot])

theorem inside_of_encloses_port {p q r : Column n} (hp : p ∈ primary)
    (hq : q ∈ secondary) (hr : r ∈ primary)
    {above : Bool} (slot : s = portSlot base.coord p above)
    (encloses : InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord r)) :
    InsideTunnel (coordinateInterval placement.coord q) (coordinateInterval placement.coord r) := by
  rw [placement.mixed_inside hq hr, slot]
  obtain ⟨lo, hi⟩ := encloses
  change base.coord (false, r) < base.coord (false, p) at lo
  change base.coord (true, p) < base.coord (true, r) at hi
  have inner := base.ordered p hp
  cases above <;> simp only [portSlot, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem joining_base_of_same_cover {p : Column n} {v : Wall n} (hp : p ∈ primary) (hv : v.2 ∈ secondary)
    {above a b : Bool} (slot : s = portSlot base.coord p above)
    {k : Fin n} (kept : RetainedCut primary k)
    (different : p ≠ k.castSucc ∧ p ≠ k.succ)
    (sameCover : BetweenWalls (base.coord (link word k b).1) (base.coord (link word k b).2) (base.coord (a, p)) ↔
      BetweenWalls (base.coord (link word k b).1) (base.coord (link word k b).2) (base.coord (above, p))) :
    ¬ linkCrosses placement.coord ((a, p), v) (link word k b) := by
  let e := link word k b
  have atL : e.1.2 ∈ primary := kept.1
  have atR : e.2.2 ∈ primary := kept.2
  have portOrder (u : Wall n) (hm : u.2 ∈ primary) :
      placement.coord u < placement.coord (a, p) ↔ base.coord u < base.coord (a, p) :=
    placement.base_lt hm hp
  have reverseOrder (u : Wall n) (hm : u.2 ∈ primary) :
      placement.coord (a, p) < placement.coord u ↔ base.coord (a, p) < base.coord u :=
    placement.base_lt hp hm
  have findSlot (u : Wall n) (hm : u.2 ∈ primary) (ne : p ≠ u.2) :
      (placement.coord u < placement.coord v ↔ base.coord u < base.coord (above, p)) ∧
      (placement.coord v < placement.coord u ↔ base.coord (above, p) < base.coord u) := by
    have distinct : base.coord u ≠ base.coord (above, p) :=
      fun eq => ne (congrArg Prod.snd (base.distinct hm hp eq)).symm
    rw [placement.base_inserted hm hv, placement.inserted_base hv hm, slot]
    cases above <;> simp only [portSlot, Bool.toNat_false, Bool.toNat_true] <;> omega
  have ⟨vl, lv⟩ := findSlot e.1 atL different.1
  have ⟨vr, rv⟩ := findSlot e.2 atR different.2
  have together : BetweenWalls (placement.coord e.1) (placement.coord e.2) (placement.coord (a, p)) ↔
      BetweenWalls (placement.coord e.1) (placement.coord e.2) (placement.coord v) := by
    simp only [BetweenWalls, portOrder e.1 atL, portOrder e.2 atR, reverseOrder e.1 atL,
      reverseOrder e.2 atR, vl, lv, vr, rv]
    exact sameCover
  change ¬ Alternates (placement.coord (a, p)) (placement.coord v) (placement.coord e.1) (placement.coord e.2)
  unfold Alternates BetweenWalls at *
  omega

theorem joining_base {p : Column n} {v : Wall n} (hp : p ∈ primary) (hv : v.2 ∈ secondary)
    {above a b : Bool} (slot : s = portSlot base.coord p above)
    {k : Fin n} (kept : RetainedCut primary k)
    (different : p ≠ k.castSucc ∧ p ≠ k.succ)
    (portFree : ∀ wall, ¬ BetweenWalls (base.coord (link word k b).1)
      (base.coord (link word k b).2) (base.coord (wall, p))) :
    ¬ linkCrosses placement.coord ((a, p), v) (link word k b) :=
  placement.joining_base_of_same_cover hp hv slot kept different
    ⟨fun inside => (portFree a inside).elim, fun inside => (portFree above inside).elim⟩

theorem joining_inserted {u v : Wall n} (hu : u.2 ∈ primary) (hv : v.2 ∈ secondary)
    {k : Fin n} (kept : RetainedCut secondary k) {b : Bool}
    (portFree : ¬ BetweenWalls (inserted.coord (link word k b).1)
      (inserted.coord (link word k b).2) (inserted.coord v)) :
    ¬ linkCrosses placement.coord (u, v) (link word k b) := by
  let e := link word k b
  have atL : e.1.2 ∈ secondary := kept.1
  have atR : e.2.2 ∈ secondary := kept.2
  have outsideU : ¬ BetweenWalls (placement.coord e.1) (placement.coord e.2) (placement.coord u) :=
    placement.base_outside_inserted atL atR hu
  have outsideV : ¬ BetweenWalls (placement.coord e.1) (placement.coord e.2) (placement.coord v) := by
    simpa only [BetweenWalls, placement.inserted_lt (p := e.1) (q := v) atL hv,
      placement.inserted_lt (p := e.2) (q := v) atR hv, placement.inserted_lt (p := v) (q := e.1) hv atL,
      placement.inserted_lt (p := v) (q := e.2) hv atR] using portFree
  exact fun crosses => not_alternates_of_outside outsideU outsideV
    ((linkCrosses_comm ..).mp crosses)

end WallSlot

end MapFolding.TunnelInsertion
