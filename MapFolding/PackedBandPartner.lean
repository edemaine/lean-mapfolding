import MapFolding.PackedBand

/-! Half-line visit-shade identities and existence of a `BandPair` partner.

For a ray `j` (`Ends j x y`) and a region `B ⊆ OnFlank s x y` containing `y`,
walking through `B` away from `j` either exits `B` at another gate `m` (giving
`BandPair B j m y v`) or stays in `B` through the entire half-line (the prefix
`[0, j.castSucc]` or the suffix `[j.succ, Fin.last w.length]`).

Counting the walls of that half-line modulo 2 yields an exact jump formula across
every exterior step `Ends k a b`, with two boundary terms: `splitBit s k j` at
the ray `j`, plus an unmatched-endpoint term at `0` (on page `1`) or
`Fin.last w.length` (on page `w.length % 2`).  When that free endpoint is quiet
(in particular, when it is a `Leaf`), the extra term vanishes, so the shade-1
exterior columns form a `StrictFanCut` across `j`, contradicting `FewestSplits`
for any nonterminal ray `j`.  Hence `∃ m v, BandPair B j m y v`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m : Fin w.length} {d f g f1 f2 : Bool}
    {B : Column w → Prop}

private instance decidableBetweenWallsBP (u v t : Nat) : Decidable (BetweenWalls u v t) := by
  unfold BetweenWalls
  infer_instance

private instance decidableInnerBP (s : TunnelWallOrder first w.get) (a b : Column w) :
    Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

private theorem zmod2_add_eq_one_of_ne_bp {p q : ZMod 2} (hp : p = 1) (hq : q ≠ 1) :
    p + q = 1 := by
  revert p q hp hq; decide

private theorem zmod2_eq_one_of_ne_zero_bp {p : ZMod 2} (hp : p ≠ 0) : p = 1 := by
  revert p hp; decide

private theorem zmod2_one_of_add_eq_one_bp {p q : ZMod 2} (h : p + q = 1) :
    p = 1 ↔ q ≠ 1 := by
  revert p q h; decide

/-- Columns in the prefix `[0, j.castSucc]`. -/
def InPrefix (j : Fin w.length) (c : Column w) : Prop :=
  c.val ≤ j.castSucc.val

instance decidableInPrefix (j : Fin w.length) (c : Column w) :
    Decidable (InPrefix j c) := by
  unfold InPrefix
  infer_instance

/-- Columns in the suffix `[j.succ, Fin.last w.length]`. -/
def InSuffix (j : Fin w.length) (c : Column w) : Prop :=
  j.succ.val ≤ c.val

instance decidableInSuffix (j : Fin w.length) (c : Column w) :
    Decidable (InSuffix j c) := by
  unfold InSuffix
  infer_instance

/-- The finite set of columns in the prefix `[0, j.castSucc]`. -/
def prefixCols (j : Fin w.length) : Finset (Column w) :=
  Finset.univ.filter (InPrefix j)

/-- The finite set of columns in the suffix `[j.succ, Fin.last w.length]`. -/
def suffixCols (j : Fin w.length) : Finset (Column w) :=
  Finset.univ.filter (InSuffix j)

/-- Parity of the number of walls of `prefixCols j` strictly below rank `t`. -/
def prefixShade (s : TunnelWallOrder first w.get) (j : Fin w.length) (t : Nat) : ZMod 2 :=
  ∑ c ∈ prefixCols j,
    ((if wallAt s false c < t then (1 : ZMod 2) else 0) +
     (if wallAt s true c < t then (1 : ZMod 2) else 0))

/-- Parity of the number of walls of `suffixCols j` strictly below rank `t`. -/
def suffixShade (s : TunnelWallOrder first w.get) (j : Fin w.length) (t : Nat) : ZMod 2 :=
  ∑ c ∈ suffixCols j,
    ((if wallAt s false c < t then (1 : ZMod 2) else 0) +
     (if wallAt s true c < t then (1 : ZMod 2) else 0))

/-- Every exterior step on page `p % 2` outside `H` preserves `Inner s · e`. -/
def QuietEnd (s : TunnelWallOrder first w.get) (H : Column w → Prop)
    (p : Nat) (e : Column w) : Prop :=
  ∀ ⦃k : Fin w.length⦄ ⦃a b : Column w⦄, Ends k a b → ¬ H a → ¬ H b →
    k.val % 2 = p % 2 → (Inner s a e ↔ Inner s b e)

theorem Leaf.quietEnd (h : Leaf s c) {H : Column w → Prop} {p : Nat} :
    QuietEnd s H p c :=
  fun _ _ _ _ _ _ _ => iff_of_false (h _) (h _)

/-! ### Prefix half-line identities -/

theorem prefixShade_eq_shade_add (s : TunnelWallOrder first w.get) (j : Fin w.length) (t : Nat) :
    prefixShade s j t = shade s (prefixCols j) false t + shade s (prefixCols j) true t := by
  unfold prefixShade shade
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact two_walls_eq_strands s c (fun z => if z < t then (1 : ZMod 2) else 0)

theorem prefixShade_eq_inner_sum (ha : ¬ InPrefix j a) (f : Bool) :
    prefixShade s j (wallAt s f a) =
      ∑ c ∈ prefixCols j, if Inner s a c then (1 : ZMod 2) else 0 := by
  unfold prefixShade
  refine Finset.sum_congr rfl fun c hc => ?_
  have hin : InPrefix j c := (Finset.mem_filter.mp hc).2
  have hne : a ≠ c := fun eq => ha (eq ▸ hin)
  have h0 : wallAt s false c ≠ wallAt s f a := wall_diff s hne.symm false f
  have h1 : wallAt s true c ≠ wallAt s f a := wall_diff s hne.symm true f
  have hc_ord : wallAt s false c < wallAt s true c := s.ordered c
  have hiff : BetweenWalls (wallAt s false c) (wallAt s true c) (wallAt s f a) ↔ Inner s a c :=
    wall_inside_iff s a c f
  simp only [← hiff]
  unfold BetweenWalls
  split_ifs <;> first | decide | omega

theorem prefixShade_wall_indep (ha : ¬ InPrefix j a) :
    prefixShade s j (wallAt s false a) = prefixShade s j (wallAt s true a) := by
  rw [prefixShade_eq_inner_sum ha false, prefixShade_eq_inner_sum ha true]

private theorem sum_prefixCols_eq_range (F : Column w → ZMod 2) :
    ∑ c ∈ prefixCols j, F c =
      ∑ m ∈ Finset.range (j.val + 1),
        if h : m < w.length + 1 then F ⟨m, h⟩ else 0 := by
  refine Finset.sum_nbij (fun c => c.val) ?_ ?_ ?_ ?_
  · intro c hc
    have hin := (Finset.mem_filter.mp hc).2
    simp only [InPrefix, Fin.val_castSucc] at hin
    simp only [Finset.mem_range]
    omega
  · intro c1 _ c2 _ eq
    exact Fin.ext eq
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    have hlt : m < w.length + 1 := by have := j.isLt; omega
    refine ⟨⟨m, hlt⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, prefixCols, Finset.mem_filter, Finset.mem_univ, true_and,
      InPrefix, Fin.val_castSucc]
    omega
  · intro c _
    rw [dite_eq_left c.isLt]

theorem prefixShade_add_eq_between_sum (ha : ¬ InPrefix j a) (hb : ¬ InPrefix j b)
    (t1 t2 : Nat) (ht1 : t1 = wallAt s f1 a) (ht2 : t2 = wallAt s f2 b) :
    prefixShade s j t1 + prefixShade s j t2 =
      (∑ c ∈ prefixCols j,
        if BetweenWalls t1 t2 (strandWall s false c) then (1 : ZMod 2) else 0) +
      (∑ c ∈ prefixCols j,
        if BetweenWalls t1 t2 (strandWall s true c) then (1 : ZMod 2) else 0) := by
  have hstr : ∀ d : Bool,
      shade s (prefixCols j) d t1 + shade s (prefixCols j) d t2 =
        ∑ c ∈ prefixCols j,
          if BetweenWalls t1 t2 (strandWall s d c) then (1 : ZMod 2) else 0 := by
    intro d
    unfold shade
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hin : InPrefix j c := (Finset.mem_filter.mp hc).2
    have hca : c ≠ a := fun eq => ha (eq ▸ hin)
    have hcb : c ≠ b := fun eq => hb (eq ▸ hin)
    exact lt_add_lt_eq_between_left (ht1 ▸ wall_diff s hca _ f1) (ht2 ▸ wall_diff s hcb _ f2)
  rw [prefixShade_eq_shade_add s j t1, prefixShade_eq_shade_add s j t2,
      ← hstr false, ← hstr true]
  ring

/-- Strand between-walls parity sum over `prefixCols j`, retaining the unmatched
free endpoint `0` on page `1` and the gate endpoint `j.castSucc` on page `j.val % 2`. -/
theorem prefix_strand_between_sum (e : Ends k a b)
    (ha : ¬ InPrefix j a) (hb : ¬ InPrefix j b) (d f : Bool) :
    ∑ c ∈ prefixCols j,
      (if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d c) then (1 : ZMod 2) else 0) =
      (if k.val % 2 = 1 then
        if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d 0) then (1 : ZMod 2) else 0
       else 0) +
      (if k.val % 2 = j.val % 2 then
        if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d j.castSucc) then (1 : ZMod 2) else 0
       else 0) := by
  let t1 := wallAt s f a
  let t2 := wallAt s (f ^^ (w.get k).switchWalls) b
  rw [sum_prefixCols_eq_range]
  let p' := (k.val + 1) % 2
  have hsum := alternating_pair_sum
    (fun m => if h : m < w.length + 1 then
      if BetweenWalls t1 t2 (strandWall s d ⟨m, h⟩) then (1 : ZMod 2) else 0
      else 0) j.val p' ?_
  · have hlt0 : 0 < w.length + 1 := Nat.succ_pos _
    have hltJ : j.val < w.length + 1 := by have := j.isLt; omega
    have hc0 : (⟨0, hlt0⟩ : Column w) = 0 := Fin.ext rfl
    have hcJ : (⟨j.val, hltJ⟩ : Column w) = j.castSucc := Fin.ext rfl
    have hp0 : p' % 2 = 0 ↔ k.val % 2 = 1 := by dsimp only [p']; omega
    have hpJ : j.val % 2 ≠ p' % 2 ↔ k.val % 2 = j.val % 2 := by dsimp only [p']; omega
    rw [dite_eq_left hlt0, dite_eq_left hltJ, hc0, hcJ] at hsum
    rw [hsum]
    dsimp only [t1, t2]
    congr 1
    · by_cases h1 : k.val % 2 = 1
      · rw [ite_eq_left (hp0.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (mt hp0.mp h1), ite_eq_right h1]
    · by_cases h2 : k.val % 2 = j.val % 2
      · rw [ite_eq_left (hpJ.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (mt hpJ.mp h2), ite_eq_right h2]
  · intro m hm hpar
    have hlt0 : m < w.length + 1 := by have := j.isLt; omega
    have hlt1 : m + 1 < w.length + 1 := by have := j.isLt; omega
    rw [dite_eq_left hlt0, dite_eq_left hlt1]
    let u : Fin w.length := ⟨m, by have := j.isLt; omega⟩
    have hc0 : u.castSucc = ⟨m, hlt0⟩ := Fin.ext rfl
    have hc1 : u.succ = ⟨m + 1, hlt1⟩ := Fin.ext rfl
    have hne : k ≠ u := by
      intro hku
      have hin : InPrefix j k.castSucc := by
        have hv : k.val = u.val := congrArg Fin.val hku
        simp only [InPrefix, Fin.val_castSucc, u] at *
        omega
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha hin
      · exact hb hin
    have hupage : k.val % 2 = u.val % 2 := by simp only [u, p'] at hpar ⊢; omega
    have hbt := e.between (s := s) (.inl ⟨rfl, rfl⟩ : Ends u u.castSucc u.succ) hne hupage
      f (tunnelPhase d w.get u.castSucc)
    have hs0 : strandWall s d ⟨m, hlt0⟩ = wallAt s (tunnelPhase d w.get u.castSucc) u.castSucc := by
      rw [← hc0]; rfl
    have hs1 : strandWall s d ⟨m + 1, hlt1⟩ =
        wallAt s (tunnelPhase d w.get u.castSucc ^^ (w.get u).switchWalls) u.succ := by
      rw [← hc1, strandWall, tunnelPhase_succ]
    rw [hs0, hs1]
    simp only [t1, t2, hbt]

/-- Exact raw jump formula for `prefixShade s j` across an exterior step `Ends k a b`:
boundary contributions at `0` (page `1`) and `j.castSucc` (page `j.val % 2`). -/
theorem prefixShade_jump_raw (e : Ends k a b)
    (ha : ¬ InPrefix j a) (hb : ¬ InPrefix j b) (f g : Bool) :
    prefixShade s j (wallAt s f a) + prefixShade s j (wallAt s g b) =
      (if k.val % 2 = 1 then
        (if Inner s a 0 then (1 : ZMod 2) else 0) +
        (if Inner s b 0 then (1 : ZMod 2) else 0)
       else 0) +
      (if k.val % 2 = j.val % 2 then
        (if Inner s a j.castSucc then (1 : ZMod 2) else 0) +
        (if Inner s b j.castSucc then (1 : ZMod 2) else 0)
       else 0) := by
  have hwf : prefixShade s j (wallAt s f a) = prefixShade s j (wallAt s false a) := by
    cases f
    · rfl
    · exact (prefixShade_wall_indep ha).symm
  have hwg : prefixShade s j (wallAt s g b) =
      prefixShade s j (wallAt s (false ^^ (w.get k).switchWalls) b) := by
    cases g <;> cases (w.get k).switchWalls
    · rfl
    · exact prefixShade_wall_indep hb
    · exact (prefixShade_wall_indep hb).symm
    · rfl
  rw [hwf, hwg]
  have h0mem : InPrefix j 0 := Nat.zero_le _
  have hJmem : InPrefix j j.castSucc := le_rfl
  have ha0 : a ≠ 0 := fun eq => ha (eq ▸ h0mem)
  have hb0 : b ≠ 0 := fun eq => hb (eq ▸ h0mem)
  have haJ : a ≠ j.castSucc := fun eq => ha (eq ▸ hJmem)
  have hbJ : b ≠ j.castSucc := fun eq => hb (eq ▸ hJmem)
  let P : Nat → ZMod 2 := fun z =>
    if BetweenWalls (wallAt s false a) (wallAt s (false ^^ (w.get k).switchWalls) b) z
    then 1 else 0
  have hadd := prefixShade_add_eq_between_sum ha hb
    (wallAt s false a) (wallAt s (false ^^ (w.get k).switchWalls) b) rfl rfl
  rw [prefix_strand_between_sum e ha hb false false,
      prefix_strand_between_sum e ha hb true false] at hadd
  have hside0 :
      (if k.val % 2 = 1 then P (strandWall s false 0) else 0) +
      (if k.val % 2 = 1 then P (strandWall s true 0) else 0) =
      if k.val % 2 = 1 then
        (if Inner s a 0 then (1 : ZMod 2) else 0) +
        (if Inner s b 0 then (1 : ZMod 2) else 0)
      else 0 := by
    by_cases h1 : k.val % 2 = 1
    · simp only [h1, ↓reduceIte]
      rw [← two_walls_eq_strands s 0 P]
      exact two_walls_between_eq_inner_add ha0 hb0 _ _ rfl rfl
    · simp [h1]
  have hsideJ :
      (if k.val % 2 = j.val % 2 then P (strandWall s false j.castSucc) else 0) +
      (if k.val % 2 = j.val % 2 then P (strandWall s true j.castSucc) else 0) =
      if k.val % 2 = j.val % 2 then
        (if Inner s a j.castSucc then (1 : ZMod 2) else 0) +
        (if Inner s b j.castSucc then (1 : ZMod 2) else 0)
      else 0 := by
    by_cases h2 : k.val % 2 = j.val % 2
    · simp only [h2, ↓reduceIte]
      rw [← two_walls_eq_strands s j.castSucc P]
      exact two_walls_between_eq_inner_add haJ hbJ _ _ rfl rfl
    · simp [h2]
  rw [hadd]
  change ((if k.val % 2 = 1 then P (strandWall s false 0) else 0) +
      (if k.val % 2 = j.val % 2 then P (strandWall s false j.castSucc) else 0)) +
    ((if k.val % 2 = 1 then P (strandWall s true 0) else 0) +
      (if k.val % 2 = j.val % 2 then P (strandWall s true j.castSucc) else 0)) = _
  calc
    ((if k.val % 2 = 1 then P (strandWall s false 0) else 0) +
        (if k.val % 2 = j.val % 2 then P (strandWall s false j.castSucc) else 0)) +
      ((if k.val % 2 = 1 then P (strandWall s true 0) else 0) +
        (if k.val % 2 = j.val % 2 then P (strandWall s true j.castSucc) else 0))
      = ((if k.val % 2 = 1 then P (strandWall s false 0) else 0) +
          (if k.val % 2 = 1 then P (strandWall s true 0) else 0)) +
        ((if k.val % 2 = j.val % 2 then P (strandWall s false j.castSucc) else 0) +
          (if k.val % 2 = j.val % 2 then P (strandWall s true j.castSucc) else 0)) := by ring
    _ = _ := congrArg₂ (· + ·) hside0 hsideJ

/-- Exact jump formula for `prefixShade s j` when `j` is a ray:
`splitBit s k j` plus the unmatched page-1 boundary term at column `0`. -/
theorem prefixShade_jump (rj : (w.get j).switchWalls = true)
    (e : Ends k a b) (ha : ¬ InPrefix j a) (hb : ¬ InPrefix j b) (f g : Bool) :
    prefixShade s j (wallAt s f a) + prefixShade s j (wallAt s g b) =
      splitBit s k j +
      (if k.val % 2 = 1 then
        (if Inner s a 0 then (1 : ZMod 2) else 0) +
        (if Inner s b 0 then (1 : ZMod 2) else 0)
       else 0) := by
  rw [prefixShade_jump_raw e ha hb f g,
      boundary_inner_add_eq_splitBit rj (.inl ⟨rfl, rfl⟩ : Ends j j.castSucc j.succ) e,
      add_comm]

/-- When column `0` is quiet on page `1` outside `InPrefix j`, the jump of
`prefixShade s j` across any exterior step equals `splitBit s k j`. -/
theorem prefixShade_jump_quiet (rj : (w.get j).switchWalls = true)
    (quiet : QuietEnd s (InPrefix j) 1 0)
    (e : Ends k a b) (ha : ¬ InPrefix j a) (hb : ¬ InPrefix j b) (f g : Bool) :
    prefixShade s j (wallAt s f a) + prefixShade s j (wallAt s g b) = splitBit s k j := by
  rw [prefixShade_jump rj e ha hb f g]
  have hzero : (if k.val % 2 = 1 then
      (if Inner s a 0 then (1 : ZMod 2) else 0) +
      (if Inner s b 0 then (1 : ZMod 2) else 0)
     else 0) = 0 := by
    by_cases hp : k.val % 2 = 1
    · simp only [hp, ↓reduceIte]
      have hiff := quiet e ha hb hp
      by_cases ha0 : Inner s a 0
      · have hb0 : Inner s b 0 := hiff.mp ha0
        simp only [ha0, hb0, ↓reduceIte]
        decide
      · have hb0 : ¬ Inner s b 0 := mt hiff.mpr ha0
        simp only [ha0, hb0, ↓reduceIte, add_zero]
    · simp [hp]
  rw [hzero, add_zero]

/-! ### Suffix half-line identities -/

theorem suffixShade_eq_shade_add (s : TunnelWallOrder first w.get) (j : Fin w.length) (t : Nat) :
    suffixShade s j t = shade s (suffixCols j) false t + shade s (suffixCols j) true t := by
  unfold suffixShade shade
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact two_walls_eq_strands s c (fun z => if z < t then (1 : ZMod 2) else 0)

theorem suffixShade_eq_inner_sum (ha : ¬ InSuffix j a) (f : Bool) :
    suffixShade s j (wallAt s f a) =
      ∑ c ∈ suffixCols j, if Inner s a c then (1 : ZMod 2) else 0 := by
  unfold suffixShade
  refine Finset.sum_congr rfl fun c hc => ?_
  have hin : InSuffix j c := (Finset.mem_filter.mp hc).2
  have hne : a ≠ c := fun eq => ha (eq ▸ hin)
  have h0 : wallAt s false c ≠ wallAt s f a := wall_diff s hne.symm false f
  have h1 : wallAt s true c ≠ wallAt s f a := wall_diff s hne.symm true f
  have hc_ord : wallAt s false c < wallAt s true c := s.ordered c
  have hiff : BetweenWalls (wallAt s false c) (wallAt s true c) (wallAt s f a) ↔ Inner s a c :=
    wall_inside_iff s a c f
  simp only [← hiff]
  unfold BetweenWalls
  split_ifs <;> first | decide | omega

theorem suffixShade_wall_indep (ha : ¬ InSuffix j a) :
    suffixShade s j (wallAt s false a) = suffixShade s j (wallAt s true a) := by
  rw [suffixShade_eq_inner_sum ha false, suffixShade_eq_inner_sum ha true]

private theorem sum_suffixCols_eq_range (F : Column w → ZMod 2) :
    ∑ c ∈ suffixCols j, F c =
      ∑ m ∈ Finset.range (w.length - j.val),
        if h : j.val + 1 + m < w.length + 1 then F ⟨j.val + 1 + m, h⟩ else 0 := by
  refine Finset.sum_nbij (fun c => c.val - j.succ.val) ?_ ?_ ?_ ?_
  · intro c hc
    have hin := (Finset.mem_filter.mp hc).2
    simp only [InSuffix, Fin.val_succ] at hin
    simp only [Finset.mem_range, Fin.val_succ]
    have := c.isLt
    omega
  · intro c1 hc1 c2 hc2 eq
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    simp only [InSuffix, Fin.val_succ] at h1 h2
    apply Fin.ext
    simp only [Fin.val_succ] at eq
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    have hlt : j.val + 1 + m < w.length + 1 := by have := j.isLt; omega
    refine ⟨⟨j.val + 1 + m, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, suffixCols, Finset.mem_filter, Finset.mem_univ, true_and,
        InSuffix, Fin.val_succ]
      omega
    · simp only [Fin.val_succ]; omega
  · intro c hc
    have hin := (Finset.mem_filter.mp hc).2
    simp only [InSuffix, Fin.val_succ] at hin
    have hlt : j.val + 1 + (c.val - j.succ.val) < w.length + 1 := by
      have := c.isLt; simp only [Fin.val_succ]; omega
    rw [dite_eq_left hlt]
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

theorem suffixShade_add_eq_between_sum (ha : ¬ InSuffix j a) (hb : ¬ InSuffix j b)
    (t1 t2 : Nat) (ht1 : t1 = wallAt s f1 a) (ht2 : t2 = wallAt s f2 b) :
    suffixShade s j t1 + suffixShade s j t2 =
      (∑ c ∈ suffixCols j,
        if BetweenWalls t1 t2 (strandWall s false c) then (1 : ZMod 2) else 0) +
      (∑ c ∈ suffixCols j,
        if BetweenWalls t1 t2 (strandWall s true c) then (1 : ZMod 2) else 0) := by
  have hstr : ∀ d : Bool,
      shade s (suffixCols j) d t1 + shade s (suffixCols j) d t2 =
        ∑ c ∈ suffixCols j,
          if BetweenWalls t1 t2 (strandWall s d c) then (1 : ZMod 2) else 0 := by
    intro d
    unfold shade
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hin : InSuffix j c := (Finset.mem_filter.mp hc).2
    have hca : c ≠ a := fun eq => ha (eq ▸ hin)
    have hcb : c ≠ b := fun eq => hb (eq ▸ hin)
    exact lt_add_lt_eq_between_left (ht1 ▸ wall_diff s hca _ f1) (ht2 ▸ wall_diff s hcb _ f2)
  rw [suffixShade_eq_shade_add s j t1, suffixShade_eq_shade_add s j t2,
      ← hstr false, ← hstr true]
  ring

/-- Strand between-walls parity sum over `suffixCols j`, retaining the gate endpoint
`j.succ` on page `j.val % 2` and the unmatched free endpoint `Fin.last w.length`
on page `w.length % 2`. -/
theorem suffix_strand_between_sum (e : Ends k a b)
    (ha : ¬ InSuffix j a) (hb : ¬ InSuffix j b) (d f : Bool) :
    ∑ c ∈ suffixCols j,
      (if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d c) then (1 : ZMod 2) else 0) =
      (if k.val % 2 = j.val % 2 then
        if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d j.succ) then (1 : ZMod 2) else 0
       else 0) +
      (if k.val % 2 = w.length % 2 then
        if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d (Fin.last w.length)) then (1 : ZMod 2) else 0
       else 0) := by
  let t1 := wallAt s f a
  let t2 := wallAt s (f ^^ (w.get k).switchWalls) b
  rw [sum_suffixCols_eq_range]
  let L := w.length - j.val - 1
  have hlen : w.length - j.val = L + 1 := by have := j.isLt; omega
  rw [hlen]
  let p' := (j.val + k.val) % 2
  have hsum := alternating_pair_sum
    (fun m => if h : j.val + 1 + m < w.length + 1 then
      if BetweenWalls t1 t2 (strandWall s d ⟨j.val + 1 + m, h⟩) then (1 : ZMod 2) else 0
      else 0) L p' ?_
  · have hlt0 : j.val + 1 + 0 < w.length + 1 := by have := j.isLt; omega
    have hltL : j.val + 1 + L < w.length + 1 := by have := j.isLt; omega
    have hc0 : (⟨j.val + 1 + 0, hlt0⟩ : Column w) = j.succ := Fin.ext (by simp)
    have hcL : (⟨j.val + 1 + L, hltL⟩ : Column w) = Fin.last w.length :=
      Fin.ext (by simp [L, Fin.val_last]; have := j.isLt; omega)
    have hp0 : p' % 2 = 0 ↔ k.val % 2 = j.val % 2 := by dsimp only [p']; omega
    have hpL : L % 2 ≠ p' % 2 ↔ k.val % 2 = w.length % 2 := by
      dsimp only [p', L]; have := j.isLt; omega
    rw [dite_eq_left hlt0, dite_eq_left hltL, hc0, hcL] at hsum
    rw [hsum]
    dsimp only [t1, t2]
    congr 1
    · by_cases h1 : k.val % 2 = j.val % 2
      · rw [ite_eq_left (hp0.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (mt hp0.mp h1), ite_eq_right h1]
    · by_cases h2 : k.val % 2 = w.length % 2
      · rw [ite_eq_left (hpL.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (mt hpL.mp h2), ite_eq_right h2]
  · intro m hm hpar
    have hlt0 : j.val + 1 + m < w.length + 1 := by have := j.isLt; omega
    have hlt1 : j.val + 1 + (m + 1) < w.length + 1 := by have := j.isLt; omega
    rw [dite_eq_left hlt0, dite_eq_left hlt1]
    let u : Fin w.length := ⟨j.val + 1 + m, by have := j.isLt; omega⟩
    have hc0 : u.castSucc = ⟨j.val + 1 + m, hlt0⟩ := Fin.ext rfl
    have hc1 : u.succ = ⟨j.val + 1 + (m + 1), hlt1⟩ := Fin.ext (by simp [u]; omega)
    have hne : k ≠ u := by
      intro hku
      have hin : InSuffix j k.castSucc := by
        have hv : k.val = u.val := congrArg Fin.val hku
        simp only [InSuffix, Fin.val_succ, Fin.val_castSucc, u] at *
        omega
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha hin
      · exact hb hin
    have hupage : k.val % 2 = u.val % 2 := by simp only [u, p'] at hpar ⊢; omega
    have hbt := e.between (s := s) (.inl ⟨rfl, rfl⟩ : Ends u u.castSucc u.succ) hne hupage
      f (tunnelPhase d w.get u.castSucc)
    have hs0 : strandWall s d ⟨j.val + 1 + m, hlt0⟩ = wallAt s (tunnelPhase d w.get u.castSucc) u.castSucc := by
      rw [← hc0]; rfl
    have hs1 : strandWall s d ⟨j.val + 1 + (m + 1), hlt1⟩ =
        wallAt s (tunnelPhase d w.get u.castSucc ^^ (w.get u).switchWalls) u.succ := by
      rw [← hc1, strandWall, tunnelPhase_succ]
    rw [hs0, hs1]
    simp only [t1, t2, hbt]

/-- Exact raw jump formula for `suffixShade s j` across an exterior step `Ends k a b`:
boundary contributions at `j.succ` (page `j.val % 2`) and `Fin.last w.length`
(page `w.length % 2`). -/
theorem suffixShade_jump_raw (e : Ends k a b)
    (ha : ¬ InSuffix j a) (hb : ¬ InSuffix j b) (f g : Bool) :
    suffixShade s j (wallAt s f a) + suffixShade s j (wallAt s g b) =
      (if k.val % 2 = j.val % 2 then
        (if Inner s a j.succ then (1 : ZMod 2) else 0) +
        (if Inner s b j.succ then (1 : ZMod 2) else 0)
       else 0) +
      (if k.val % 2 = w.length % 2 then
        (if Inner s a (Fin.last w.length) then (1 : ZMod 2) else 0) +
        (if Inner s b (Fin.last w.length) then (1 : ZMod 2) else 0)
       else 0) := by
  have hwf : suffixShade s j (wallAt s f a) = suffixShade s j (wallAt s false a) := by
    cases f
    · rfl
    · exact (suffixShade_wall_indep ha).symm
  have hwg : suffixShade s j (wallAt s g b) =
      suffixShade s j (wallAt s (false ^^ (w.get k).switchWalls) b) := by
    cases g <;> cases (w.get k).switchWalls
    · rfl
    · exact suffixShade_wall_indep hb
    · exact (suffixShade_wall_indep hb).symm
    · rfl
  rw [hwf, hwg]
  have hJmem : InSuffix j j.succ := le_rfl
  have hLmem : InSuffix j (Fin.last w.length) := by
    simp only [InSuffix, Fin.val_succ, Fin.val_last]
    exact j.isLt
  have haJ : a ≠ j.succ := fun eq => ha (eq ▸ hJmem)
  have hbJ : b ≠ j.succ := fun eq => hb (eq ▸ hJmem)
  have haL : a ≠ Fin.last w.length := fun eq => ha (eq ▸ hLmem)
  have hbL : b ≠ Fin.last w.length := fun eq => hb (eq ▸ hLmem)
  let P : Nat → ZMod 2 := fun z =>
    if BetweenWalls (wallAt s false a) (wallAt s (false ^^ (w.get k).switchWalls) b) z
    then 1 else 0
  have hadd := suffixShade_add_eq_between_sum ha hb
    (wallAt s false a) (wallAt s (false ^^ (w.get k).switchWalls) b) rfl rfl
  rw [suffix_strand_between_sum e ha hb false false,
      suffix_strand_between_sum e ha hb true false] at hadd
  have hsideJ :
      (if k.val % 2 = j.val % 2 then P (strandWall s false j.succ) else 0) +
      (if k.val % 2 = j.val % 2 then P (strandWall s true j.succ) else 0) =
      if k.val % 2 = j.val % 2 then
        (if Inner s a j.succ then (1 : ZMod 2) else 0) +
        (if Inner s b j.succ then (1 : ZMod 2) else 0)
      else 0 := by
    by_cases h1 : k.val % 2 = j.val % 2
    · simp only [h1, ↓reduceIte]
      rw [← two_walls_eq_strands s j.succ P]
      exact two_walls_between_eq_inner_add haJ hbJ _ _ rfl rfl
    · simp [h1]
  have hsideL :
      (if k.val % 2 = w.length % 2 then P (strandWall s false (Fin.last w.length)) else 0) +
      (if k.val % 2 = w.length % 2 then P (strandWall s true (Fin.last w.length)) else 0) =
      if k.val % 2 = w.length % 2 then
        (if Inner s a (Fin.last w.length) then (1 : ZMod 2) else 0) +
        (if Inner s b (Fin.last w.length) then (1 : ZMod 2) else 0)
      else 0 := by
    by_cases h2 : k.val % 2 = w.length % 2
    · simp only [h2, ↓reduceIte]
      rw [← two_walls_eq_strands s (Fin.last w.length) P]
      exact two_walls_between_eq_inner_add haL hbL _ _ rfl rfl
    · simp [h2]
  rw [hadd]
  change ((if k.val % 2 = j.val % 2 then P (strandWall s false j.succ) else 0) +
      (if k.val % 2 = w.length % 2 then P (strandWall s false (Fin.last w.length)) else 0)) +
    ((if k.val % 2 = j.val % 2 then P (strandWall s true j.succ) else 0) +
      (if k.val % 2 = w.length % 2 then P (strandWall s true (Fin.last w.length)) else 0)) = _
  calc
    ((if k.val % 2 = j.val % 2 then P (strandWall s false j.succ) else 0) +
        (if k.val % 2 = w.length % 2 then P (strandWall s false (Fin.last w.length)) else 0)) +
      ((if k.val % 2 = j.val % 2 then P (strandWall s true j.succ) else 0) +
        (if k.val % 2 = w.length % 2 then P (strandWall s true (Fin.last w.length)) else 0))
      = ((if k.val % 2 = j.val % 2 then P (strandWall s false j.succ) else 0) +
          (if k.val % 2 = j.val % 2 then P (strandWall s true j.succ) else 0)) +
        ((if k.val % 2 = w.length % 2 then P (strandWall s false (Fin.last w.length)) else 0) +
          (if k.val % 2 = w.length % 2 then P (strandWall s true (Fin.last w.length)) else 0)) := by ring
    _ = _ := congrArg₂ (· + ·) hsideJ hsideL

/-- Exact jump formula for `suffixShade s j` when `j` is a ray:
`splitBit s k j` plus the unmatched page-`w.length % 2` boundary term at `Fin.last w.length`. -/
theorem suffixShade_jump (rj : (w.get j).switchWalls = true)
    (e : Ends k a b) (ha : ¬ InSuffix j a) (hb : ¬ InSuffix j b) (f g : Bool) :
    suffixShade s j (wallAt s f a) + suffixShade s j (wallAt s g b) =
      splitBit s k j +
      (if k.val % 2 = w.length % 2 then
        (if Inner s a (Fin.last w.length) then (1 : ZMod 2) else 0) +
        (if Inner s b (Fin.last w.length) then (1 : ZMod 2) else 0)
       else 0) := by
  rw [suffixShade_jump_raw e ha hb f g,
      boundary_inner_add_eq_splitBit rj (.inr ⟨rfl, rfl⟩ : Ends j j.succ j.castSucc) e]

/-- When `Fin.last w.length` is quiet on page `w.length % 2` outside `InSuffix j`,
the jump of `suffixShade s j` across any exterior step equals `splitBit s k j`. -/
theorem suffixShade_jump_quiet (rj : (w.get j).switchWalls = true)
    (quiet : QuietEnd s (InSuffix j) w.length (Fin.last w.length))
    (e : Ends k a b) (ha : ¬ InSuffix j a) (hb : ¬ InSuffix j b) (f g : Bool) :
    suffixShade s j (wallAt s f a) + suffixShade s j (wallAt s g b) = splitBit s k j := by
  rw [suffixShade_jump rj e ha hb f g]
  have hzero : (if k.val % 2 = w.length % 2 then
      (if Inner s a (Fin.last w.length) then (1 : ZMod 2) else 0) +
      (if Inner s b (Fin.last w.length) then (1 : ZMod 2) else 0)
     else 0) = 0 := by
    by_cases hp : k.val % 2 = w.length % 2
    · simp only [hp, ↓reduceIte]
      have hiff := quiet e ha hb hp
      by_cases haL : Inner s a (Fin.last w.length)
      · have hbL : Inner s b (Fin.last w.length) := hiff.mp haL
        simp only [haL, hbL, ↓reduceIte]
        decide
      · have hbL : ¬ Inner s b (Fin.last w.length) := mt hiff.mpr haL
        simp only [haL, hbL, ↓reduceIte, add_zero]
    · simp [hp]
  rw [hzero, add_zero]

/-! ### `StrictFanCut` impossibility when a half-line stays on the flank -/

private theorem not_onFlank_of_under_bp (ej : Ends j x y) (ax : Under s a x) :
    ¬ OnFlank s x y a := by
  intro hf
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s ej.different false false
  have oa : wallAt s false a < wallAt s true a := s.ordered a
  rcases lt_or_gt_of_ne wne with lt | lt
  · exact Nat.lt_asymm oa (Nat.lt_of_le_of_lt (ax.bounds true).2 (hf.1 lt))
  · exact Nat.lt_asymm oa (Nat.lt_of_lt_of_le (hf.2 lt) (ax.bounds false).1)

private theorem onFlank_of_inner_bp (ac : Inner s a c) (hc : OnFlank s x y c) :
    OnFlank s x y a :=
  ⟨fun lt => Nat.lt_trans (hc.1 lt) ac.1, fun lt => Nat.lt_trans ac.2 (hc.2 lt)⟩

private theorem split_orient_bp (ej : Ends j x y) (e : Ends k a b)
    (sp : Split s k j) (fa : OnFlank s x y a) :
    Inner s a y ∧ Inner s b x := by
  have pair : (Inner s a x ∧ Inner s b y) ∨ (Inner s a y ∧ Inner s b x) := by
    rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sp.2.2.2
      · exact sp.2.2.2.symm.imp And.symm And.symm
    · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sp.2.2.2.symm
      · exact sp.2.2.2.imp And.symm And.symm
  rcases pair with ⟨ax, _⟩ | ⟨ay, bx⟩
  · exact (not_onFlank_of_under_bp ej (.inr ax) fa).elim
  · exact ⟨ay, bx⟩

private theorem inPrefix_exit_eq_j (e : Ends k a b) (ha : InPrefix j a) (hb : ¬ InPrefix j b) :
    k = j ∧ a = j.castSucc ∧ b = j.succ := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [InPrefix, Fin.val_castSucc, Fin.val_succ] at ha hb
    have hk : k = j := Fin.ext (by omega)
    subst hk
    exact ⟨rfl, rfl, rfl⟩
  · simp only [InPrefix, Fin.val_castSucc, Fin.val_succ] at ha hb
    omega

private theorem inSuffix_exit_eq_j (e : Ends k a b) (ha : InSuffix j a) (hb : ¬ InSuffix j b) :
    k = j ∧ a = j.succ ∧ b = j.castSucc := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [InSuffix, Fin.val_castSucc, Fin.val_succ] at ha hb
    omega
  · simp only [InSuffix, Fin.val_castSucc, Fin.val_succ] at ha hb
    have hk : k = j := Fin.ext (by omega)
    subst hk
    exact ⟨rfl, rfl, rfl⟩

/-- In a `FewestSplits` stack, if `j` is nonterminal (`Split s i j`), `Ends j x y`
with `y = j.castSucc`, and column `0` is quiet on page `1` outside `InPrefix j`,
then the prefix `[0, j.castSucc]` cannot lie wholly on `y`'s flank of `x`. -/
theorem FewestSplits.not_prefix_onFlank (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) (hy : y = j.castSucc)
    (flank : ∀ ⦃c⦄, InPrefix j c → OnFlank s x y c)
    (quiet : QuietEnd s (InPrefix j) 1 0) : False := by
  have hx : x = j.succ := by
    rcases ej with ⟨rfl, h⟩ | ⟨rfl, _⟩
    · have : j.val = j.val + 1 := congrArg Fin.val (hy.symm.trans h)
      omega
    · rfl
  let A : Column w → Prop := fun a => ¬ InPrefix j a ∧ prefixShade s j (wallAt s false a) = 1
  have hflankA : ∀ ⦃a⦄, A a → OnFlank s x y a := by
    intro a ⟨ha, hsh⟩
    rw [prefixShade_eq_inner_sum ha false] at hsh
    have hne : (∑ c ∈ prefixCols j, if Inner s a c then (1 : ZMod 2) else 0) ≠ 0 := by
      rw [hsh]; decide
    obtain ⟨c, hc, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hac : Inner s a c := by
      by_contra hno
      exact hterm (by simp [hno])
    exact onFlank_of_inner_bp hac (flank (Finset.mem_filter.mp hc).2)
  have hfixed : ¬ A x := fun mx => not_onFlank_of_under_bp ej (.inl rfl) (hflankA mx)
  have hfixed_y : ¬ A y := fun my => my.1 (hy ▸ le_rfl)
  have hbridge : ∀ ⦃k : Fin w.length⦄ ⦃u v : Column w⦄, Ends k u v → ¬ A u → A v →
      k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧ Inner s u x ∧ Inner s v y := by
    intro k u v ek nu mv
    have nuP : ¬ InPrefix j u := by
      intro hu
      have ⟨_, _, hvx⟩ := inPrefix_exit_eq_j ek hu mv.1
      exact hfixed (hx ▸ hvx ▸ mv)
    have nshU : prefixShade s j (wallAt s false u) ≠ 1 := fun hs => nu ⟨nuP, hs⟩
    have hsp1 : splitBit s k j = 1 := by
      rw [← prefixShade_jump_quiet sp.2.1 quiet ek.reverse mv.1 nuP false false]
      exact zmod2_add_eq_one_of_ne_bp mv.2 nshU
    have hsp : Split s k j := by
      unfold splitBit at hsp1
      by_contra hno
      simp [hno] at hsp1
    have ⟨hvy, hux⟩ := split_orient_bp ej ek.reverse hsp (hflankA mv)
    exact ⟨hsp.2.2.1, hsp.1, hux, hvy⟩
  have hsplit : ∀ ⦃k : Fin w.length⦄, Split s k j → (A k.castSucc ↔ ¬ A k.succ) := by
    intro k spk
    have hne : k ≠ j := fun eq => Split.irrefl (eq ▸ spk)
    have hone := spk.one_in ej
    have hboth : ¬ InPrefix j k.castSucc ∧ ¬ InPrefix j k.succ := by
      rcases hone with h1 | h2
      · have n1 : ¬ InPrefix j k.castSucc := fun hin =>
          not_onFlank_of_under_bp ej (.inr h1) (flank hin)
        have n2 : ¬ InPrefix j k.succ := fun hin =>
          n1 (le_trans (Nat.le_succ k.val) hin)
        exact ⟨n1, n2⟩
      · have n2 : ¬ InPrefix j k.succ := fun hin =>
          not_onFlank_of_under_bp ej (.inr h2) (flank hin)
        have n1 : ¬ InPrefix j k.castSucc := fun hin =>
          hne (inPrefix_exit_eq_j (.inl ⟨rfl, rfl⟩) hin n2).1
        exact ⟨n1, n2⟩
    have hj := prefixShade_jump_quiet sp.2.1 quiet (.inl ⟨rfl, rfl⟩ : Ends k k.castSucc k.succ)
      hboth.1 hboth.2 false false
    have h1 : splitBit s k j = 1 := by unfold splitBit; simp [spk]
    rw [h1] at hj
    have hiff := zmod2_one_of_add_eq_one_bp hj
    simp only [A, hboth.1, hboth.2, not_false_eq_true, true_and]
    exact hiff
  have sfan : StrictFanCut s j x y A :=
    ⟨ej, sp.2.1, hfixed, hfixed_y, hflankA, hbridge, hsplit⟩
  exact sfan.impossible minim sp

/-- In a `FewestSplits` stack, if `j` is nonterminal (`Split s i j`), `Ends j x y`
with `y = j.succ`, and `Fin.last w.length` is quiet on page `w.length % 2` outside
`InSuffix j`, then the suffix `[j.succ, Fin.last w.length]` cannot lie wholly on
`y`'s flank of `x`. -/
theorem FewestSplits.not_suffix_onFlank (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) (hy : y = j.succ)
    (flank : ∀ ⦃c⦄, InSuffix j c → OnFlank s x y c)
    (quiet : QuietEnd s (InSuffix j) w.length (Fin.last w.length)) : False := by
  have hx : x = j.castSucc := by
    rcases ej with ⟨rfl, _⟩ | ⟨rfl, h⟩
    · rfl
    · have : j.val + 1 = j.val := congrArg Fin.val (hy.symm.trans h)
      omega
  let A : Column w → Prop := fun a => ¬ InSuffix j a ∧ suffixShade s j (wallAt s false a) = 1
  have hflankA : ∀ ⦃a⦄, A a → OnFlank s x y a := by
    intro a ⟨ha, hsh⟩
    rw [suffixShade_eq_inner_sum ha false] at hsh
    have hne : (∑ c ∈ suffixCols j, if Inner s a c then (1 : ZMod 2) else 0) ≠ 0 := by
      rw [hsh]; decide
    obtain ⟨c, hc, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hac : Inner s a c := by
      by_contra hno
      exact hterm (by simp [hno])
    exact onFlank_of_inner_bp hac (flank (Finset.mem_filter.mp hc).2)
  have hfixed : ¬ A x := fun mx => not_onFlank_of_under_bp ej (.inl rfl) (hflankA mx)
  have hfixed_y : ¬ A y := fun my => my.1 (hy ▸ le_rfl)
  have hbridge : ∀ ⦃k : Fin w.length⦄ ⦃u v : Column w⦄, Ends k u v → ¬ A u → A v →
      k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧ Inner s u x ∧ Inner s v y := by
    intro k u v ek nu mv
    have nuS : ¬ InSuffix j u := by
      intro hu
      have ⟨_, _, hvx⟩ := inSuffix_exit_eq_j ek hu mv.1
      exact hfixed (hx ▸ hvx ▸ mv)
    have nshU : suffixShade s j (wallAt s false u) ≠ 1 := fun hs => nu ⟨nuS, hs⟩
    have hsp1 : splitBit s k j = 1 := by
      rw [← suffixShade_jump_quiet sp.2.1 quiet ek.reverse mv.1 nuS false false]
      exact zmod2_add_eq_one_of_ne_bp mv.2 nshU
    have hsp : Split s k j := by
      unfold splitBit at hsp1
      by_contra hno
      simp [hno] at hsp1
    have ⟨hvy, hux⟩ := split_orient_bp ej ek.reverse hsp (hflankA mv)
    exact ⟨hsp.2.2.1, hsp.1, hux, hvy⟩
  have hsplit : ∀ ⦃k : Fin w.length⦄, Split s k j → (A k.castSucc ↔ ¬ A k.succ) := by
    intro k spk
    have hne : k ≠ j := fun eq => Split.irrefl (eq ▸ spk)
    have hone := spk.one_in ej
    have hboth : ¬ InSuffix j k.castSucc ∧ ¬ InSuffix j k.succ := by
      rcases hone with h1 | h2
      · have n1 : ¬ InSuffix j k.castSucc := fun hin =>
          not_onFlank_of_under_bp ej (.inr h1) (flank hin)
        have n2 : ¬ InSuffix j k.succ := fun hin =>
          hne (inSuffix_exit_eq_j (.inr ⟨rfl, rfl⟩) hin n1).1
        exact ⟨n1, n2⟩
      · have n2 : ¬ InSuffix j k.succ := fun hin =>
          not_onFlank_of_under_bp ej (.inr h2) (flank hin)
        have n1 : ¬ InSuffix j k.castSucc := fun hin =>
          n2 (le_trans hin (Nat.le_succ k.val))
        exact ⟨n1, n2⟩
    have hj := suffixShade_jump_quiet sp.2.1 quiet (.inl ⟨rfl, rfl⟩ : Ends k k.castSucc k.succ)
      hboth.1 hboth.2 false false
    have h1 : splitBit s k j = 1 := by unfold splitBit; simp [spk]
    rw [h1] at hj
    have hiff := zmod2_one_of_add_eq_one_bp hj
    simp only [A, hboth.1, hboth.2, not_false_eq_true, true_and]
    exact hiff
  have sfan : StrictFanCut s j x y A :=
    ⟨ej, sp.2.1, hfixed, hfixed_y, hflankA, hbridge, hsplit⟩
  exact sfan.impossible minim sp

/-! ### Existence of `BandPair B j m y v` -/

/-- Prefix partner: if `y = j.castSucc`, `B ⊆ OnFlank s x y`, `B y`, and column `0`
is quiet on page `1` outside `InPrefix j`, then `j` pairs with an earlier gate `m < j`. -/
theorem FewestSplits.bandPair_prefix_of_quiet (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) (hy : y = j.castSucc)
    (flankB : ∀ ⦃a⦄, B a → OnFlank s x y a) (hyB : B y)
    (quiet : QuietEnd s (InPrefix j) 1 0) :
    ∃ m v, BandPair B j m y v := by
  classical
  have hex : ∃ c : Column w, InPrefix j c ∧ ¬ B c := by
    by_contra hall
    push Not at hall
    exact minim.not_prefix_onFlank sp ej hy (fun _ hc => flankB (hall _ hc)) quiet
  let S := Finset.univ.filter fun c : Column w => InPrefix j c ∧ ¬ B c
  have hne : S.Nonempty := by
    obtain ⟨c, hc⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  obtain ⟨c, hcS, hcmax⟩ := Finset.exists_max_image S (fun c : Column w => c.val) hne
  obtain ⟨hcP, hcnotB⟩ := (Finset.mem_filter.mp hcS).2
  have hclt : c.val < j.val := by
    have hle : c.val ≤ j.val := hcP
    have hne_val : c.val ≠ j.val := fun eq => hcnotB ((Fin.ext (eq.trans (congrArg Fin.val hy.symm)) : c = y) ▸ hyB)
    omega
  let m : Fin w.length := ⟨c.val, by omega⟩
  let v : Column w := m.succ
  have hmem_above : ∀ d : Column w, c.val < d.val → d.val ≤ j.val → B d := by
    intro d hcd hdj
    by_contra hnd
    have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj, hnd⟩
    exact Nat.not_le_of_gt hcd (hcmax d hdS)
  have hnotBx : ¬ B x := fun bx => not_onFlank_of_under_bp ej (.inl rfl) (flankB bx)
  have hgateJ : BandGate B j y := ⟨hyB, x, ej.reverse, hnotBx⟩
  have hBv : B v := hmem_above v (by simp [v, m]) (by simp [v, m]; omega)
  have hgateM : BandGate B m v := ⟨hBv, c, .inr ⟨rfl, Fin.ext rfl⟩, hcnotB⟩
  have hjm : j ≠ m := fun eq => by have := congrArg Fin.val eq; simp [m] at this; omega
  have hseg : InRegionSegment B y v := by
    intro d hlo hhi
    have hvy : v.val ≤ y.val := by rw [hy]; simp [v, m]; omega
    rw [min_eq_right hvy] at hlo
    rw [max_eq_left hvy] at hhi
    have hdy : d.val ≤ j.val := by rw [hy] at hhi; exact hhi
    have hcd : c.val < d.val := by simp [v, m] at hlo; omega
    exact hmem_above d hcd hdy
  exact ⟨m, v, ⟨hgateJ, hgateM, hjm, hseg⟩⟩

/-- Suffix partner: if `y = j.succ`, `B ⊆ OnFlank s x y`, `B y`, and `Fin.last w.length`
is quiet on page `w.length % 2` outside `InSuffix j`, then `j` pairs with a later gate `m > j`. -/
theorem FewestSplits.bandPair_suffix_of_quiet (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) (hy : y = j.succ)
    (flankB : ∀ ⦃a⦄, B a → OnFlank s x y a) (hyB : B y)
    (quiet : QuietEnd s (InSuffix j) w.length (Fin.last w.length)) :
    ∃ m v, BandPair B j m y v := by
  classical
  have hex : ∃ c : Column w, InSuffix j c ∧ ¬ B c := by
    by_contra hall
    push Not at hall
    exact minim.not_suffix_onFlank sp ej hy (fun _ hc => flankB (hall _ hc)) quiet
  let S := Finset.univ.filter fun c : Column w => InSuffix j c ∧ ¬ B c
  have hne : S.Nonempty := by
    obtain ⟨c, hc⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  obtain ⟨c, hcS, hcmin⟩ := Finset.exists_min_image S (fun c : Column w => c.val) hne
  obtain ⟨hcSuf, hcnotB⟩ := (Finset.mem_filter.mp hcS).2
  have hclt : j.val + 1 < c.val := by
    have hle : j.val + 1 ≤ c.val := hcSuf
    have hne_val : j.val + 1 ≠ c.val := fun eq =>
      hcnotB ((Fin.ext (eq.symm.trans (congrArg Fin.val hy.symm)) : c = y) ▸ hyB)
    omega
  let m : Fin w.length := ⟨c.val - 1, by have := c.isLt; omega⟩
  let v : Column w := m.castSucc
  have hmem_below : ∀ d : Column w, j.val + 1 ≤ d.val → d.val < c.val → B d := by
    intro d hjd hdc
    by_contra hnd
    have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjd, hnd⟩
    exact Nat.not_le_of_gt hdc (hcmin d hdS)
  have hnotBx : ¬ B x := fun bx => not_onFlank_of_under_bp ej (.inl rfl) (flankB bx)
  have hgateJ : BandGate B j y := ⟨hyB, x, ej.reverse, hnotBx⟩
  have hBv : B v := hmem_below v (by simp only [v, m, Fin.val_castSucc]; omega)
    (by simp only [v, m, Fin.val_castSucc]; omega)
  have hgateM : BandGate B m v :=
    ⟨hBv, c, .inl ⟨rfl, Fin.ext (by simp only [Fin.val_succ, m]; omega)⟩, hcnotB⟩
  have hjm : j ≠ m := fun eq => by have := congrArg Fin.val eq; simp [m] at this; omega
  have hseg : InRegionSegment B y v := by
    intro d hlo hhi
    have hyv : y.val ≤ v.val := by rw [hy]; simp [v, m]; omega
    rw [min_eq_left hyv] at hlo
    rw [max_eq_right hyv] at hhi
    have hjd : j.val + 1 ≤ d.val := by rw [hy] at hlo; exact hlo
    have hdc : d.val < c.val := by simp [v, m] at hhi; omega
    exact hmem_below d hjd hdc
  exact ⟨m, v, ⟨hgateJ, hgateM, hjm, hseg⟩⟩

/-- Orientation-independent partner theorem: for any nonterminal ray `j` (`Split s i j`,
`Ends j x y`) in a `FewestSplits` stack and any `B ⊆ OnFlank s x y` containing `y`,
if the free global endpoint on `y`'s side of `j` is quiet on its missing page, then
there exists `m, v` with `BandPair B j m y v`. -/
theorem FewestSplits.bandPair_of_quiet_end (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) (flankB : ∀ ⦃a⦄, B a → OnFlank s x y a) (hyB : B y)
    (quietL : y = j.castSucc → QuietEnd s (InPrefix j) 1 0)
    (quietR : y = j.succ → QuietEnd s (InSuffix j) w.length (Fin.last w.length)) :
    ∃ m v, BandPair B j m y v := by
  rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact minim.bandPair_suffix_of_quiet sp (.inl ⟨rfl, rfl⟩) rfl flankB hyB (quietR rfl)
  · exact minim.bandPair_prefix_of_quiet sp (.inr ⟨rfl, rfl⟩) rfl flankB hyB (quietL rfl)

/-- Leaf-endpoint specialization: if both global endpoints (or the one on `y`'s side)
are leaves, every nonterminal ray `j` with `B ⊆ OnFlank s x y` and `B y` pairs with
another gate `m, v` via `BandPair B j m y v`. -/
theorem FewestSplits.bandPair_of_leaf_end (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) (flankB : ∀ ⦃a⦄, B a → OnFlank s x y a) (hyB : B y)
    (leafL : y = j.castSucc → Leaf s 0)
    (leafR : y = j.succ → Leaf s (Fin.last w.length)) :
    ∃ m v, BandPair B j m y v :=
  minim.bandPair_of_quiet_end sp ej flankB hyB
    (fun h => (leafL h).quietEnd) (fun h => (leafR h).quietEnd)

end MapFolding.RayDiagram.Sweep.Packed
