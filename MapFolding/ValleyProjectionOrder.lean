import MapFolding.ValleyProjection

/-! Move the host tunnels of a projection into index order. On each
folded side the links only meet a pair of adjacent hosts, and exchanging
two entire host blocks preserves their cyclic wall order. -/

namespace MapFolding.JunctionInterval.RayProjection

open StackAssembly TunnelInsertion TunnelWallOrder

private def CyclicRanks (a b c : Nat) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

private theorem alternates_iff_cyclic_mismatch {a b c d : Nat}
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    Alternates a b c d ↔ ¬ (CyclicRanks a b c ↔ CyclicRanks a b d) := by
  have same : (BetweenWalls a b c ↔ BetweenWalls a b d) ↔
      (CyclicRanks a b c ↔ CyclicRanks a b d) := by
    unfold BetweenWalls CyclicRanks
    omega
  exact not_not.symm.trans (not_congr ((not_alternates_iff_between_walls ac ad bc bd).trans same))

private theorem cyclic_ranks_of_two_blocks {α : Type*}
    (old fresh : α → Nat) (high : α → Bool)
    (same : ∀ {a b}, high a = high b → (old a < old b ↔ fresh a < fresh b))
    (freshOrder : ∀ {a b}, high a = false → high b = true → fresh a < fresh b)
    (oldOrder : (∀ {a b}, high a = false → high b = true → old a < old b) ∨
      (∀ {a b}, high a = false → high b = true → old b < old a))
    (a b c : α) : CyclicRanks (old a) (old b) (old c) ↔ CyclicRanks (fresh a) (fresh b) (fresh c) := by
  have compare (x y : α) :
      if high x = high y then (old x < old y ↔ fresh x < fresh y)
      else if high x = false then fresh x < fresh y else fresh y < fresh x := by
    cases hx : high x <;> cases hy : high y
    · simpa [hx, hy] using same (hx.trans hy.symm)
    · simpa [hx, hy] using freshOrder hx hy
    · simpa [hx, hy] using freshOrder hy hx
    · simpa [hx, hy] using same (hx.trans hy.symm)
  rcases oldOrder with forward | backward
  · have read (x y : α) :
        old x < old y ↔ fresh x < fresh y := by
      cases hx : high x <;> cases hy : high y
      · exact same (hx.trans hy.symm)
      · exact iff_of_true (forward hx hy) (freshOrder hx hy)
      · exact iff_of_false (Nat.not_lt_of_ge (forward hy hx).le) (Nat.not_lt_of_ge (freshOrder hy hx).le)
      · exact same (hx.trans hy.symm)
    simp only [CyclicRanks, read]
  · have read (x y : α) :
        if high x = high y then (old x < old y ↔ fresh x < fresh y)
        else if high x = false then old y < old x else old x < old y := by
      cases hx : high x <;> cases hy : high y
      · simpa [hx, hy] using same (hx.trans hy.symm)
      · simpa [hx, hy] using backward hx hy
      · simpa [hx, hy] using backward hy hx
      · simpa [hx, hy] using same (hx.trans hy.symm)
    have ab := compare a b
    have bc := compare b c
    have ca := compare c a
    have ab' := read a b
    have bc' := read b c
    have ca' := read c a
    cases ha : high a <;> cases hb : high b <;> cases hc : high c <;>
      simp only [CyclicRanks, ha, hb, hc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at * <;> omega

variable {n length middleLength : Nat} {outer : JunctionInterval n length}
  {middle : JunctionInterval n middleLength} {first : Bool} {word : Fin n → Junction}
  {layout : TunnelWallOrder first word} (proj : outer.RayProjection middle layout)

/-- Place all walls of a projected middle tunnel within its host's block,
while preserving their relative order within that block. -/
def flattenedCoord (p : Wall middleLength) : Nat :=
  (proj.host p.2).val * (2*(n+1)) + (layout.wallRank (middle.wall p)).val

theorem flattenedCoord_lt_of_host_lt {a b : Wall middleLength} (less : proj.host a.2 < proj.host b.2) :
    proj.flattenedCoord a < proj.flattenedCoord b := by
  have step : (proj.host a.2).val + 1 ≤ (proj.host b.2).val := less
  calc
    proj.flattenedCoord a < ((proj.host a.2).val+1) * (2*(n+1)) := by
      rw [Nat.add_mul, Nat.one_mul]
      have bound := (layout.wallRank (middle.wall a)).isLt
      unfold flattenedCoord
      omega
    _ ≤ (proj.host b.2).val * (2*(n+1)) := Nat.mul_le_mul_right _ step
    _ ≤ proj.flattenedCoord b := Nat.le_add_right _ _

theorem flattenedCoord_lt_iff_of_same_host {a b : Wall middleLength}
    (same : proj.host a.2 = proj.host b.2) :
    proj.flattenedCoord a < proj.flattenedCoord b ↔
      (layout.wallRank (middle.wall a)).val < (layout.wallRank (middle.wall b)).val := by
  simp only [flattenedCoord, same, Nat.add_lt_add_iff_left]

theorem flattenedCoord_injective : Function.Injective proj.flattenedCoord := by
  intro a b same
  rcases lt_trichotomy (proj.host a.2) (proj.host b.2) with low | level | high
  · exact False.elim ((proj.flattenedCoord_lt_of_host_lt low).ne same)
  · have equal := layout.distinct (Fin.ext (by simpa only [flattenedCoord, level, Nat.add_right_inj] using same))
    have walls := congrArg (fun p : Wall n => p.1) equal
    have columns := congrArg (fun p : Wall n => p.2) equal
    exact Prod.ext walls (middle.gapEmbedding.injective columns)
  · exact False.elim ((proj.flattenedCoord_lt_of_host_lt high).ne same.symm)

private def bandIndex (side : Nat) (p : Fin (length+1)) : Nat :=
  (p.val + (outer.start + side)%2)/2

private theorem eq_band_of_follows {side : Nat} {p q : Fin (length+1)}
    (follows : q = p ∨ outer.AdjacentOnSide side p q) :
    bandIndex (outer := outer) side p = bandIndex (outer := outer) side q := by
  rcases follows with rfl | ⟨k, page, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  all_goals
    change (outer.start+k.val)%2 = side at page
    simp only [bandIndex, Fin.val_castSucc, Fin.val_succ]
    omega

private theorem adjacent_of_same_band {side : Nat} (bit : side < 2) {p q : Fin (length+1)}
    (band : bandIndex (outer := outer) side p = bandIndex (outer := outer) side q)
    (less : p < q) : outer.AdjacentOnSide side p q := by
  unfold bandIndex at band
  have order : p.val < q.val := less
  let j : Fin length := ⟨p.val, by have := q.isLt; omega⟩
  have page : (outer.junction j).val%2 = side := by
    change (outer.start+p.val)%2 = side
    omega
  exact ⟨j, page, Or.inl ⟨Fin.ext rfl, Fin.ext (by change q.val = p.val+1; omega)⟩⟩

theorem wall_in_host (p : Wall middleLength) :
    let host := outer.gap (proj.host p.2)
    (layout.wallRank (false,host)).val < (layout.wallRank (middle.wall p)).val ∧
      (layout.wallRank (middle.wall p)).val < (layout.wallRank (true,host)).val := by
  obtain ⟨wall, col⟩ := p
  have held := proj.contains col
  have well := layout.ordered (middle.gap col)
  change (layout.wallRank (false,middle.gap col)).val < (layout.wallRank (true,middle.gap col)).val at well
  change InsideTunnel (wallInterval layout.wallRank (middle.gap col))
    (wallInterval layout.wallRank (outer.gap (proj.host col))) at held
  cases wall <;> simp only [JunctionInterval.wall, InsideTunnel, wallInterval] at held ⊢ <;> omega

private theorem cyclic_in_band
    (rays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    {side : Nat} (bit : side<2) (band : Nat)
    (a b c : Wall middleLength)
    (ha : bandIndex (outer := outer) side (proj.host a.2) = band)
    (hb : bandIndex (outer := outer) side (proj.host b.2) = band)
    (hc : bandIndex (outer := outer) side (proj.host c.2) = band) :
    CyclicRanks (layout.wallRank (middle.wall a)).val (layout.wallRank (middle.wall b)).val
      (layout.wallRank (middle.wall c)).val ↔
    CyclicRanks (proj.flattenedCoord a) (proj.flattenedCoord b) (proj.flattenedCoord c) := by
  let Walls := {p : Wall middleLength // bandIndex (outer := outer) side (proj.host p.2) = band}
  let old (p : Walls) := (layout.wallRank (middle.wall p.val)).val
  let fresh (p : Walls) := proj.flattenedCoord p.val
  let high (p : Walls) := decide (((proj.host p.val.2).val + (outer.start+side)%2)%2 = 1)
  have same {p q : Walls} (eq : high p = high q) : proj.host p.val.2 = proj.host q.val.2 := by
    have depth := p.property.trans q.property.symm
    unfold bandIndex at depth
    have parity' :
        (((proj.host p.val.2).val + (outer.start+side)%2)%2 = 1) ↔
        (((proj.host q.val.2).val + (outer.start+side)%2)%2 = 1) := by
      simpa only [high, decide_eq_true_eq] using (iff_of_eq (congrArg (fun x : Bool => x = true) eq))
    exact Fin.ext (by omega)
  have before {p q : Walls} (lo : high p = false) (hi : high q = true) :
      proj.host p.val.2 < proj.host q.val.2 := by
    have depth := p.property.trans q.property.symm
    unfold bandIndex at depth
    simp only [high, decide_eq_false_iff_not] at lo
    simp only [high, decide_eq_true_eq] at hi
    change (proj.host p.val.2).val < (proj.host q.val.2).val
    omega
  have newOrder {p q : Walls} (lo : high p = false) (hi : high q = true) :
      fresh p < fresh q := proj.flattenedCoord_lt_of_host_lt (before lo hi)
  have oldOrder : (∀ {p q : Walls}, high p = false → high q = true → old p < old q) ∨
      (∀ {p q : Walls}, high p = false → high q = true → old q < old p) := by
    classical
    by_cases both : ∃ p q : Walls, high p = false ∧ high q = true
    · obtain ⟨p, q, lo, hi⟩ := both
      have adjacent := adjacent_of_same_band bit (p.property.trans q.property.symm) (before lo hi)
      have apart := AdjacentOnSide.disjoint outer layout rays adjacent
      have bounds {x y : Walls} (low : high x = false) (highY : high y = true) :
          let begin := wallInterval layout.wallRank (outer.gap (proj.host p.val.2))
          let finish := wallInterval layout.wallRank (outer.gap (proj.host q.val.2))
          begin.1 < old x ∧ old x < begin.2 ∧ finish.1 < old y ∧ old y < finish.2 := by
        have xIn := proj.wall_in_host x.val
        have yIn := proj.wall_in_host y.val
        rw [same (low.trans lo.symm)] at xIn
        rw [same (highY.trans hi.symm)] at yIn
        exact ⟨xIn.1, xIn.2, yIn.1, yIn.2⟩
      rcases apart with normal | reversed
      · refine Or.inl fun {x y} low highY => ?_
        have located := bounds (x := x) (y := y) low highY
        dsimp only [BelowTunnel] at normal
        exact located.2.1.trans (normal.trans located.2.2.1)
      · refine Or.inr fun {x y} low highY => ?_
        have located := bounds (x := x) (y := y) low highY
        dsimp only [BelowTunnel] at reversed
        exact located.2.2.2.trans (reversed.trans located.1)
    · exact Or.inl fun {x y} low highY => (both ⟨x, y, low, highY⟩).elim
  exact cyclic_ranks_of_two_blocks old fresh high
    (fun eq => (proj.flattenedCoord_lt_iff_of_same_host (same eq)).symm) newOrder oldOrder
    ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩

/-- Repacking preserves noncrossing. On one folded side, each link lies
within one band of incident host columns. Distinct bands become
separated and two walls in the same band keep their cyclic order. -/
theorem flattenedCoord_links
    (rays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (j k : Fin middleLength) (different : j ≠ k) (sameSide : j.val%2=k.val%2) (u v : Bool) :
    ¬ linkCrosses proj.flattenedCoord (link (middle.letters word) j u) (link (middle.letters word) k v) := by
  let side := (middle.junction j).val%2
  let jLink := link (middle.letters word) j u
  let kLink := link (middle.letters word) k v
  let band (p : Wall middleLength) := bandIndex (outer := outer) side (proj.host p.2)
  have page : side = (middle.junction k).val%2 := by
    change (middle.start+j.val)%2 = (middle.start+k.val)%2
    omega
  have jIn : band jLink.1 = band jLink.2 := eq_band_of_follows (proj.follows j)
  have kIn : band kLink.1 = band kLink.2 := eq_band_of_follows (page.symm ▸ proj.follows k)
  have separated {p q : Wall middleLength} (lower : band p < band q) :
      proj.flattenedCoord p < proj.flattenedCoord q := by
    apply proj.flattenedCoord_lt_of_host_lt
    unfold band bandIndex at lower
    change (proj.host p.2).val < (proj.host q.2).val
    omega
  change ¬ Alternates (proj.flattenedCoord jLink.1) (proj.flattenedCoord jLink.2)
    (proj.flattenedCoord kLink.1) (proj.flattenedCoord kLink.2)
  rcases lt_trichotomy (band jLink.1) (band kLink.1) with low | same | high
  · have split₁ := separated low
    have split₂ := separated (kIn ▸ low)
    have split₃ := separated (jIn ▸ low)
    have split₄ := separated (jIn ▸ kIn ▸ low)
    unfold Alternates
    omega
  · let rank (p : Wall middleLength) := (layout.wallRank (middle.wall p)).val
    have separatedCuts : middle.junction j ≠ middle.junction k := by
      intro eq
      have values := congrArg Fin.val eq
      exact different (Fin.ext (Nat.add_left_cancel values))
    have oldClear : ¬ Alternates (rank jLink.1) (rank jLink.2) (rank kLink.1) (rank kLink.2) := by
      simpa only [rank, jLink, kLink, link, JunctionInterval.wall, JunctionInterval.letters,
        middle.gap_castSucc, middle.gap_succ, Function.comp_apply] using layout.links _ _ separatedCuts page u v
    have separatedWalls (p q : Bool) :
        (if p then j.succ.val else j.castSucc.val) ≠ (if q then k.succ.val else k.castSucc.val) := by
      have ne := Fin.val_injective.ne different
      cases p <;> cases q <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc] <;> omega
    have oldNe {a b : Wall middleLength} (ne : a.2.val ≠ b.2.val) : rank a ≠ rank b := by
      intro eq
      have sameWall := layout.distinct (Fin.ext eq)
      have sameCol := middle.gapEmbedding.injective (congrArg (fun p : Wall n => p.2) sameWall)
      exact ne (congrArg Fin.val sameCol)
    have freshNe {a b : Wall middleLength} (ne : a.2.val ≠ b.2.val) :
        proj.flattenedCoord a ≠ proj.flattenedCoord b :=
      fun eq => ne (congrArg (fun p : Wall middleLength => p.2.val) (proj.flattenedCoord_injective eq))
    have cyclic₁ := proj.cyclic_in_band rays (Nat.mod_lt _ (by decide : 0<2)) (band jLink.1)
      jLink.1 jLink.2 kLink.1 rfl jIn.symm same.symm
    have cyclic₂ := proj.cyclic_in_band rays (Nat.mod_lt _ (by decide : 0<2)) (band jLink.1)
      jLink.1 jLink.2 kLink.2 rfl jIn.symm (kIn.symm.trans same.symm)
    rw [alternates_iff_cyclic_mismatch (freshNe (separatedWalls false false)) (freshNe (separatedWalls false true))
      (freshNe (separatedWalls true false)) (freshNe (separatedWalls true true)), ← cyclic₁, ← cyclic₂]
    exact (alternates_iff_cyclic_mismatch (oldNe (separatedWalls false false)) (oldNe (separatedWalls false true))
      (oldNe (separatedWalls true false)) (oldNe (separatedWalls true true))).not.mp oldClear
  · have split₁ := separated high
    have split₂ := separated (jIn ▸ high)
    have split₃ := separated (kIn ▸ high)
    have split₄ := separated (kIn ▸ jIn ▸ high)
    unfold Alternates
    omega


private theorem flattened_ordered (p : Fin (middleLength+1)) :
    proj.flattenedCoord (false,p) < proj.flattenedCoord (true,p) :=
  (proj.flattenedCoord_lt_iff_of_same_host (a := (false,p)) (b := (true,p)) rfl).mpr
    (layout.ordered (middle.gap p))

private theorem flattened_below_of_host_lt {p q : Fin (middleLength+1)}
    (lt : proj.host p < proj.host q) :
    BelowTunnel (coordinateInterval proj.flattenedCoord p) (coordinateInterval proj.flattenedCoord q) :=
  proj.flattenedCoord_lt_of_host_lt lt

private theorem flattened_laminar {p q : Fin (middleLength+1)} (ne : p ≠ q) :
    LaminarTunnels (coordinateInterval proj.flattenedCoord p) (coordinateInterval proj.flattenedCoord q) := by
  rcases lt_trichotomy (proj.host p) (proj.host q) with before | same | after
  · exact Or.inl (proj.flattened_below_of_host_lt before)
  · have compare (a b : Bool) :
        proj.flattenedCoord (a,p) < proj.flattenedCoord (b,q) ↔
          (layout.wallRank (a,middle.gap p)).val < (layout.wallRank (b,middle.gap q)).val :=
      proj.flattenedCoord_lt_iff_of_same_host same
    have compareBack (a b : Bool) :
        proj.flattenedCoord (a,q) < proj.flattenedCoord (b,p) ↔
          (layout.wallRank (a,middle.gap q)).val < (layout.wallRank (b,middle.gap p)).val :=
      proj.flattenedCoord_lt_iff_of_same_host same.symm
    have columns : middle.gap p ≠ middle.gap q := middle.gapEmbedding.injective.ne ne
    simpa only [LaminarTunnels, BelowTunnel, InsideTunnel, coordinateInterval, wallInterval, compare, compareBack]
      using layout.laminar columns
  · exact Or.inr (Or.inl (proj.flattened_below_of_host_lt after))

private theorem flattened_ray_disjoint
    {j : Fin middleLength} (ray : (word (middle.junction j)).switchWalls = true) :
    BelowTunnel (coordinateInterval proj.flattenedCoord j.castSucc) (coordinateInterval proj.flattenedCoord j.succ) ∨
      BelowTunnel (coordinateInterval proj.flattenedCoord j.succ) (coordinateInterval proj.flattenedCoord j.castSucc) := by
  rcases lt_trichotomy (proj.host j.castSucc) (proj.host j.succ) with before | same | after
  · exact Or.inl (proj.flattened_below_of_host_lt before)
  · have apart :
        BelowTunnel (wallInterval layout.wallRank (middle.gap j.castSucc))
          (wallInterval layout.wallRank (middle.gap j.succ)) ∨
        BelowTunnel (wallInterval layout.wallRank (middle.gap j.succ))
          (wallInterval layout.wallRank (middle.gap j.castSucc)) := by
      rw [middle.gap_castSucc, middle.gap_succ]
      have step := layout.step (middle.junction j)
      generalize word (middle.junction j) = label at ray step
      cases label <;> cases phase : tunnelPhase first word (middle.junction j).castSucc <;>
        simp only [Junction.switchWalls, Bool.false_eq_true] at ray <;>
        simp only [phase, TunnelStep, ↓reduceIte] at step <;>
        first | exact Or.inl step | exact Or.inr step
    have compare :
        proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ) ↔
          (layout.wallRank (true,middle.gap j.castSucc)).val < (layout.wallRank (false,middle.gap j.succ)).val :=
      proj.flattenedCoord_lt_iff_of_same_host same
    have compareBack :
        proj.flattenedCoord (true,j.succ) < proj.flattenedCoord (false,j.castSucc) ↔
          (layout.wallRank (true,middle.gap j.succ)).val < (layout.wallRank (false,middle.gap j.castSucc)).val :=
      proj.flattenedCoord_lt_iff_of_same_host same.symm
    simpa only [BelowTunnel, coordinateInterval, wallInterval, compare, compareBack] using apart
  · exact Or.inr (proj.flattened_below_of_host_lt after)

/-- Read the compass labels after the hosts have been placed in order.
The new and old phases agree when they start with the same phase. -/
def flattenedWord (face : Bool) (j : Fin middleLength) : Junction :=
  if (face ^^ decide (j.val%2=1)) ^^ decide
      (proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ))
  then .north else .south

@[simp] theorem flattenedWord_switch (face : Bool) (j : Fin middleLength) :
    (proj.flattenedWord face j).switchWalls = true := by
  unfold flattenedWord
  split <;> rfl

theorem flattenedWord_phase (face : Bool) (p : Fin (middleLength+1)) :
    tunnelPhase face (proj.flattenedWord face) p = (face ^^ decide (p.val%2=1)) := by
  induction p using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [tunnelPhase_succ, flattenedWord_switch, ih, Bool.xor_true]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have odd : (j.val+1)%2=1 ↔ j.val%2≠1 := by omega
    by_cases page : j.val%2=1 <;> cases face <;> simp [odd, page]

/-- The re-ordered wall coordinates realize a ray run. A ray's label
changes only when the move to the new host blocks reverses its direction. -/
def flattenedOrder (face : Bool)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true) :
    PartialWallOrder face (proj.flattenedWord face) Finset.univ where
  coord := proj.flattenedCoord
  distinct := proj.flattenedCoord_injective.injOn
  ordered p _ := proj.flattened_ordered p
  laminar _ _ diff := proj.flattened_laminar diff
  step j _ := by
    have apart := proj.flattened_ray_disjoint (middleRays j)
    rw [flattenedWord_phase]
    unfold flattenedWord
    simp only [Fin.val_castSucc]
    generalize (face ^^ decide (j.val%2=1)) = phase
    by_cases ascending : BelowTunnel (coordinateInterval proj.flattenedCoord j.castSucc)
        (coordinateInterval proj.flattenedCoord j.succ)
    · have direction : proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ) := ascending
      cases phase <;> simpa [direction, TunnelStep] using ascending
    · have direction : ¬ proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ) := ascending
      have descending := apart.resolve_left ascending
      cases phase <;> simpa [direction, TunnelStep] using descending
  links j k _ _ diff side a b := by
    simpa only [link, flattenedWord_switch, JunctionInterval.letters, Function.comp_apply, middleRays] using
      proj.flattenedCoord_links outerRays j k diff side a b


/-- A turn in a projection stays in its current host. Its nested
tunnels cannot lie in disjoint hosts on opposite sides of a ray. -/
theorem host_eq_of_turn
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    {j : Fin middleLength} (turn : (word (middle.junction j)).switchWalls = false) :
    proj.host j.succ = proj.host j.castSucc := by
  rcases proj.follows j with same | crosses
  · exact same
  have apart := AdjacentOnSide.disjoint outer layout outerRays crosses
  have left := proj.contains j.castSucc
  have right := proj.contains j.succ
  have nesting := layout.turn_inner_inside (middle.junction j) turn
  rw [middle.gap_castSucc] at left
  rw [middle.gap_succ] at right
  generalize kind : word (middle.junction j) = letter at nesting turn
  have leftOrdered := layout.ordered (middle.junction j).castSucc
  have rightOrdered := layout.ordered (middle.junction j).succ
  cases letter <;> simp only [Junction.switchWalls, Bool.true_eq_false] at turn
  all_goals
    simp [turnInner, turnOuter, kind, InsideTunnel, wallInterval] at nesting
    simp only [ContainsGap, InsideTunnel, BelowTunnel, wallInterval] at left right apart
    exact (by rcases apart with low | high <;> omega : False).elim

/-- Reorder hosts and read each ray in the new order. Turns keep their
labels because both their tunnels stay in one host. -/
def repackedWord (face : Bool) (j : Fin middleLength) : Junction :=
  if (word (middle.junction j)).switchWalls then
    if (tunnelPhase face (middle.letters word) j.castSucc) ^^ decide
        (proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ))
    then .north else .south
  else word (middle.junction j)

@[simp] theorem repackedWord_switch (face : Bool) (j : Fin middleLength) :
    (proj.repackedWord face j).switchWalls = (word (middle.junction j)).switchWalls := by
  unfold repackedWord
  split
  · rename_i ray
    split <;> exact ray.symm
  · rfl

private theorem repackedWord_phase (face : Bool) (p : Fin (middleLength+1)) :
    tunnelPhase face (proj.repackedWord face) p = tunnelPhase face (middle.letters word) p := by
  induction p using Fin.induction with
  | zero => rfl
  | succ j ih => rw [tunnelPhase_succ, tunnelPhase_succ, repackedWord_switch, ih]; rfl

/-- The repacked wall order realizes a path containing both rays and
turns, with all its original side links. -/
def repackedOrder (face : Bool)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true) :
    PartialWallOrder face (proj.repackedWord face) Finset.univ where
  coord := proj.flattenedCoord
  distinct := proj.flattenedCoord_injective.injOn
  ordered p _ := proj.flattened_ordered p
  laminar _ _ diff := proj.flattened_laminar diff
  step j _ := by
    rw [repackedWord_phase]
    cases kind : (word (middle.junction j)).switchWalls
    · have same := (proj.host_eq_of_turn outerRays kind).symm
      have cmp (a b : Bool) :
          proj.flattenedCoord (a,j.castSucc) < proj.flattenedCoord (b,j.succ) ↔
            (layout.wallRank (a,middle.gap j.castSucc)).val < (layout.wallRank (b,middle.gap j.succ)).val :=
        proj.flattenedCoord_lt_iff_of_same_host same
      have back (a b : Bool) :
          proj.flattenedCoord (a,j.succ) < proj.flattenedCoord (b,j.castSucc) ↔
            (layout.wallRank (a,middle.gap j.succ)).val < (layout.wallRank (b,middle.gap j.castSucc)).val :=
        proj.flattenedCoord_lt_iff_of_same_host same.symm
      have step := layout.step (middle.junction j)
      rw [← middle.gap_castSucc, ← middle.gap_succ] at step
      generalize letter : word (middle.junction j) = w at kind step ⊢
      cases w <;> simp only [Junction.switchWalls, Bool.true_eq_false] at kind
      all_goals
        simpa only [repackedWord, letter, Junction.switchWalls, Bool.false_eq_true, ↓reduceIte,
          TunnelStep, InsideTunnel, coordinateInterval, wallInterval, cmp, back] using step
    · have apart := proj.flattened_ray_disjoint kind
      unfold repackedWord
      rw [ite_eq_left kind]
      generalize tunnelPhase face (middle.letters word) j.castSucc = phase
      by_cases ascending : BelowTunnel (coordinateInterval proj.flattenedCoord j.castSucc)
          (coordinateInterval proj.flattenedCoord j.succ)
      · have direction : proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ) := ascending
        cases phase <;> simpa [direction, TunnelStep] using ascending
      · have direction : ¬ proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ) := ascending
        have descending := apart.resolve_left ascending
        cases phase <;> simpa [direction, TunnelStep] using descending
  links j k _ _ diff side a b := by
    simpa only [link, repackedWord_switch, JunctionInterval.letters, Function.comp_apply] using
      proj.flattenedCoord_links outerRays j k diff side a b

private theorem no_last_neighbor {side : Nat} (page : (outer.start+length)%2=side)
    {p : Fin (length+1)} (near : outer.AdjacentOnSide side (Fin.last length) p) : False := by
  obtain ⟨k, same, ends⟩ := near
  have bound := k.isLt
  change (outer.start+k.val)%2=side at same
  rcases ends with ⟨eq, _⟩ | ⟨eq, _⟩
  · have atEnd : length = k.val := congrArg Fin.val eq
    omega
  · have atEnd : length = k.val+1 := congrArg Fin.val eq
    omega

theorem last_host_iff {j : Fin middleLength}
    (page : (outer.start+length)%2 = (middle.junction j).val%2) :
    proj.host j.castSucc = Fin.last length ↔ proj.host j.succ = Fin.last length := by
  rcases proj.follows j with eq | moves
  · rw [eq]
  · constructor
    · intro start
      exact (no_last_neighbor page (start ▸ moves)).elim
    · intro finish
      exact (no_last_neighbor page (finish ▸ moves.symm)).elim

/-- Repacking can only leave a turn-side closing link exposed to a
middle link if both walls of that middle link lie in the outermost host. -/
private theorem flattened_end_links_clear
    (page : middle.start%2 ≠ (outer.start+length)%2)
    (startAt : proj.host 0 = Fin.last length) (endAt : proj.host (Fin.last middleLength) = Fin.last length)
    (localClear : ∀ j : Fin middleLength, j.val%2=1 →
      proj.host j.castSucc = Fin.last length → proj.host j.succ = Fin.last length →
      ∀ a b,
        ¬ Alternates (layout.wallRank (a,middle.gap 0)).val
          (layout.wallRank (a,middle.gap (Fin.last middleLength))).val
          (layout.wallRank (b,middle.gap j.castSucc)).val
          (layout.wallRank (b ^^ (word (middle.junction j)).switchWalls,middle.gap j.succ)).val)
    (j : Fin middleLength) (side : j.val%2 = 1) (a b : Bool) :
    ¬ Alternates (proj.flattenedCoord (a,0)) (proj.flattenedCoord (a,Fin.last middleLength))
      (proj.flattenedCoord (b,j.castSucc)) (proj.flattenedCoord (b ^^ (word (middle.junction j)).switchWalls,j.succ)) := by
  have sameSide : (outer.start+length)%2 = (middle.junction j).val%2 := by
    change _ = (middle.start+j.val)%2
    omega
  by_cases atLast : proj.host j.castSucc = Fin.last length
  · have nextLast := (proj.last_host_iff sameSide).mp atLast
    simpa only [Alternates, flattenedCoord, JunctionInterval.wall, startAt, endAt, atLast, nextLast,
      min_add_add_left, max_add_add_left, Nat.add_lt_add_iff_left] using localClear j side atLast nextLast a b
  · have nextEarlier : proj.host j.succ ≠ Fin.last length :=
      fun eq => atLast ((proj.last_host_iff sameSide).mpr eq)
    have left : proj.host j.castSucc < Fin.last length :=
      lt_of_le_of_ne (Fin.le_last _) atLast
    have right : proj.host j.succ < Fin.last length :=
      lt_of_le_of_ne (Fin.le_last _) nextEarlier
    have low₁ := proj.flattenedCoord_lt_of_host_lt (a := (b,j.castSucc)) (b := (a,0)) (startAt ▸ left)
    have low₂ := proj.flattenedCoord_lt_of_host_lt (a := (b,j.castSucc)) (b := (a,Fin.last middleLength)) (endAt ▸ left)
    have low₃ := proj.flattenedCoord_lt_of_host_lt (a := (b ^^ (word (middle.junction j)).switchWalls,j.succ)) (b := (a,0)) (startAt ▸ right)
    have low₄ := proj.flattenedCoord_lt_of_host_lt (a := (b ^^ (word (middle.junction j)).switchWalls,j.succ)) (b := (a,Fin.last middleLength)) (endAt ▸ right)
    unfold Alternates
    omega

/-- If a projected path can close at its last host on the side
without an incident outer ray, it has an odd number of turns. -/
private theorem odd_turn_count_of_either_nested_closure_at_last_host
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (odd : middleLength%2=1) (page : middle.start%2 ≠ (outer.start+length)%2)
    (startAt : proj.host 0 = Fin.last length) (endAt : proj.host (Fin.last middleLength) = Fin.last length)
    (nested :
      InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))
        (wallInterval layout.wallRank (middle.gap 0)) ∨
      InsideTunnel (wallInterval layout.wallRank (middle.gap 0))
        (wallInterval layout.wallRank (middle.gap (Fin.last middleLength))))
    (localClear : ∀ j : Fin middleLength, j.val%2=1 →
      proj.host j.castSucc = Fin.last length → proj.host j.succ = Fin.last length →
      ∀ a b,
        ¬ Alternates (layout.wallRank (a,middle.gap 0)).val
          (layout.wallRank (a,middle.gap (Fin.last middleLength))).val
          (layout.wallRank (b,middle.gap j.castSucc)).val
          (layout.wallRank (b ^^ (word (middle.junction j)).switchWalls,middle.gap j.succ)).val) :
    Odd (Finset.univ.filter fun j : Fin middleLength => !(word (middle.junction j)).switchWalls).card := by
  let packed := proj.repackedOrder false outerRays
  have parity := packed.odd_turn_count_of_odd_closed_word odd ?_ ?_
  · simpa only [repackedWord_switch] using parity
  · intro j side a b
    change ¬ Alternates (proj.flattenedCoord (a,0)) (proj.flattenedCoord (a,Fin.last middleLength))
      (proj.flattenedCoord (b,j.castSucc))
      (proj.flattenedCoord (b ^^ (proj.repackedWord false j).switchWalls,j.succ))
    simpa only [repackedWord_switch] using proj.flattened_end_links_clear page startAt endAt localClear j side a b
  · change InsideTunnel (coordinateInterval proj.flattenedCoord (Fin.last middleLength))
        (coordinateInterval proj.flattenedCoord 0) ∨
      InsideTunnel (coordinateInterval proj.flattenedCoord 0)
        (coordinateInterval proj.flattenedCoord (Fin.last middleLength))
    simpa only [InsideTunnel, coordinateInterval, wallInterval, flattenedCoord, JunctionInterval.wall,
      startAt, endAt, Nat.add_lt_add_iff_left] using nested

theorem odd_turn_count_of_nested_end_closure_at_last_host
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (odd : middleLength%2=1) (page : middle.start%2 ≠ (outer.start+length)%2)
    (startAt : proj.host 0 = Fin.last length) (endAt : proj.host (Fin.last middleLength) = Fin.last length)
    (nested : InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))
      (wallInterval layout.wallRank (middle.gap 0)))
    (localClear : ∀ j : Fin middleLength, j.val%2=1 →
      proj.host j.castSucc = Fin.last length → proj.host j.succ = Fin.last length →
      ∀ a b,
        ¬ Alternates (layout.wallRank (a,middle.gap 0)).val
          (layout.wallRank (a,middle.gap (Fin.last middleLength))).val
          (layout.wallRank (b,middle.gap j.castSucc)).val
          (layout.wallRank (b ^^ (word (middle.junction j)).switchWalls,middle.gap j.succ)).val) :
    Odd (Finset.univ.filter fun j : Fin middleLength => !(word (middle.junction j)).switchWalls).card :=
  proj.odd_turn_count_of_either_nested_closure_at_last_host outerRays odd page startAt endAt (Or.inl nested) localClear

/-- A projection cannot start and finish at the outermost host if its
odd ray run has nested ends that can be joined inside that host on
the folded side without an incident outer ray. -/
theorem no_nested_end_closure_at_last_host
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    (odd : middleLength%2=1) (page : middle.start%2 ≠ (outer.start+length)%2)
    (startAt : proj.host 0 = Fin.last length) (endAt : proj.host (Fin.last middleLength) = Fin.last length)
    (nested : InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))
      (wallInterval layout.wallRank (middle.gap 0)))
    (localClear : ∀ j : Fin middleLength, j.val%2=1 →
      proj.host j.castSucc = Fin.last length → proj.host j.succ = Fin.last length →
      ∀ a b,
        ¬ Alternates (layout.wallRank (a,middle.gap 0)).val
          (layout.wallRank (a,middle.gap (Fin.last middleLength))).val
          (layout.wallRank (b,middle.gap j.castSucc)).val
          (layout.wallRank (!b,middle.gap j.succ)).val) :
    False := by
  have parity := proj.odd_turn_count_of_nested_end_closure_at_last_host outerRays odd page startAt endAt nested
    (fun j side atLeft atRight a b => by
      simpa only [middleRays, Bool.xor_true] using localClear j side atLeft atRight a b)
  simp [middleRays] at parity

/-- An odd ray path with a clear closing link at the last host has
disjoint end tunnels. -/
theorem disjoint_end_tunnels_of_odd_closure_at_last_host
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    (odd : middleLength%2=1) (page : middle.start%2 ≠ (outer.start+length)%2)
    (startAt : proj.host 0 = Fin.last length) (endAt : proj.host (Fin.last middleLength) = Fin.last length)
    (localClear : ∀ j : Fin middleLength, j.val%2=1 →
      proj.host j.castSucc = Fin.last length → proj.host j.succ = Fin.last length →
      ∀ a b,
        ¬ Alternates (layout.wallRank (a,middle.gap 0)).val
          (layout.wallRank (a,middle.gap (Fin.last middleLength))).val
          (layout.wallRank (b,middle.gap j.castSucc)).val
          (layout.wallRank (!b,middle.gap j.succ)).val) :
    BelowTunnel (wallInterval layout.wallRank (middle.gap 0))
        (wallInterval layout.wallRank (middle.gap (Fin.last middleLength))) ∨
      BelowTunnel (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))
        (wallInterval layout.wallRank (middle.gap 0)) := by
  have distinct : middle.gap 0 ≠ middle.gap (Fin.last middleLength) := by
    intro eq
    have vals := congrArg Fin.val eq
    change middle.start+0 = middle.start+middleLength at vals
    omega
  have noNested :
      ¬ (InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))
          (wallInterval layout.wallRank (middle.gap 0)) ∨
        InsideTunnel (wallInterval layout.wallRank (middle.gap 0))
          (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))) := by
    intro nested
    have turns := proj.odd_turn_count_of_either_nested_closure_at_last_host outerRays odd page startAt endAt nested
      (fun j side left right a b => by
        simpa only [middleRays,Bool.xor_true] using localClear j side left right a b)
    simp [middleRays] at turns
  rcases layout.laminar distinct with left | right | inside | around
  · exact Or.inl left
  · exact Or.inr right
  · exact (noNested (Or.inr inside)).elim
  · exact (noNested (Or.inl around)).elim

/-- An odd path with odd turn parity and clear equal-wall closing links
at the last host has nested endpoint tunnels. Disjoint endpoints would
allow a noncrossing ray closure, which has even turn parity. -/
theorem nested_end_tunnels_of_odd_turn_closure_at_last_host
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (odd : middleLength%2=1) (page : middle.start%2 ≠ (outer.start+length)%2)
    (startAt : proj.host 0 = Fin.last length) (endAt : proj.host (Fin.last middleLength) = Fin.last length)
    (oddTurns : Odd (Finset.univ.filter fun j : Fin middleLength => !(word (middle.junction j)).switchWalls).card)
    (localClear : ∀ j : Fin middleLength, j.val%2=1 →
      proj.host j.castSucc = Fin.last length → proj.host j.succ = Fin.last length →
      ∀ a b,
        ¬ Alternates (layout.wallRank (a,middle.gap 0)).val
          (layout.wallRank (a,middle.gap (Fin.last middleLength))).val
          (layout.wallRank (b,middle.gap j.castSucc)).val
          (layout.wallRank (b ^^ (word (middle.junction j)).switchWalls,middle.gap j.succ)).val) :
    InsideTunnel (wallInterval layout.wallRank (middle.gap 0))
        (wallInterval layout.wallRank (middle.gap (Fin.last middleLength))) ∨
      InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))
        (wallInterval layout.wallRank (middle.gap 0)) := by
  have distinct : middle.gap 0 ≠ middle.gap (Fin.last middleLength) := by
    intro eq
    have vals := congrArg Fin.val eq
    change middle.start+0 = middle.start+middleLength at vals
    omega
  have notDisjoint :
      ¬ (BelowTunnel (wallInterval layout.wallRank (middle.gap 0))
          (wallInterval layout.wallRank (middle.gap (Fin.last middleLength))) ∨
        BelowTunnel (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))
          (wallInterval layout.wallRank (middle.gap 0))) := by
    intro disjoint
    let packed := proj.repackedOrder false outerRays
    have even := packed.even_turn_count_of_odd_disjoint_closure odd ?_ ?_
    · rw [Nat.odd_iff] at oddTurns
      simp only [repackedWord_switch,Nat.even_iff] at even
      omega
    · intro j side a b
      change ¬ Alternates (proj.flattenedCoord (a,0)) (proj.flattenedCoord (a,Fin.last middleLength))
        (proj.flattenedCoord (b,j.castSucc))
        (proj.flattenedCoord (b ^^ (proj.repackedWord false j).switchWalls,j.succ))
      simpa only [repackedWord_switch] using proj.flattened_end_links_clear page startAt endAt localClear j side a b
    · change BelowTunnel (coordinateInterval proj.flattenedCoord 0)
          (coordinateInterval proj.flattenedCoord (Fin.last middleLength)) ∨
        BelowTunnel (coordinateInterval proj.flattenedCoord (Fin.last middleLength))
          (coordinateInterval proj.flattenedCoord 0)
      simpa only [BelowTunnel,coordinateInterval,wallInterval,flattenedCoord,JunctionInterval.wall,
        startAt,endAt,Nat.add_lt_add_iff_left] using disjoint
  rcases layout.laminar distinct with left | right | inside | around
  · exact (notDisjoint (Or.inl left)).elim
  · exact (notDisjoint (Or.inr right)).elim
  · exact Or.inl inside
  · exact Or.inr around

end MapFolding.JunctionInterval.RayProjection
