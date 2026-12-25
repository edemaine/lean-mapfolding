import MapFolding.PackedPeakCut

/-! Opposite-parity exposed endpoints around a peak under a common tunnel
must be nested. In a forest decomposition, any same-page visit to a root
that avoids both global endpoints connects the same target root on both
sides and its two boundary rays form a split pair. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g x y z : Column w} {i j k : Fin w.length} {d f : Bool}

/-- Alternating pairs cancel in a `ZMod 2` sum over `0..L`, leaving at most
the endpoints `0` (when `p` is even) and `L` (when `L` and `p` have opposite parity). -/
theorem alternating_pair_sum (f : Nat → ZMod 2) (L p : Nat)
    (pair : ∀ i < L, i % 2 ≠ p % 2 → f i = f (i + 1)) :
    ∑ i ∈ Finset.range (L + 1), f i =
      (if p % 2 = 0 then f 0 else 0) + (if L % 2 ≠ p % 2 then f L else 0) := by
  induction L with
  | zero =>
    simp only [Nat.zero_mod]
    by_cases hp : p % 2 = 0 <;> simp [hp, Ne.symm]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => pair i (Nat.lt_succ_of_lt hi))]
    by_cases h : L % 2 = p % 2
    · have h' : (L + 1) % 2 ≠ p % 2 := by omega
      simp [h, h']
    · have h' : (L + 1) % 2 = p % 2 := by omega
      have eq : f L = f (L + 1) := pair L (Nat.lt_succ_self L) h
      simp only [h, h', ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceIte, add_zero]
      rw [add_assoc, eq]
      have dbl : ∀ t : ZMod 2, t + t = 0 := by decide
      rw [dbl, add_zero]

private instance decidableBetweenWalls (u v t : Nat) : Decidable (BetweenWalls u v t) := by
  unfold BetweenWalls
  infer_instance

private theorem lt_add_lt_eq_between {u v t : Nat} (tu : t ≠ u) (tv : t ≠ v) :
    (if t < u then (1 : ZMod 2) else 0) + (if t < v then 1 else 0) =
      if BetweenWalls u v t then 1 else 0 := by
  unfold BetweenWalls
  split_ifs <;> first | decide | omega

private theorem zmod2_eq_of_add_eq_zero {u v : ZMod 2} (h : u + v = 0) : u = v := by
  revert u v h
  decide

private theorem natCast_zmod2 (n : Nat) :
    (n : ZMod 2) = if n % 2 = 0 then 0 else 1 := by
  rw [← ZMod.natCast_mod n 2]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

/-- Pure alternating-sequence parity lemma: if `x 0..L` and `y 0..K` are disjoint
with `x 0` below all `y j`, `y 0` above all `x i`, noncrossing opposite-parity steps,
exposed endpoints `x L` and `y K`, and `L % 2 ≠ K % 2`, then `x L < y K`. -/
theorem alternating_pair_lt {L K : Nat} (x y : Nat → Nat)
    (disj : ∀ i ≤ L, ∀ j ≤ K, x i ≠ y j)
    (x0_min : ∀ j ≤ K, x 0 < y j)
    (y0_max : ∀ i ≤ L, x i < y 0)
    (noncross : ∀ i < L, ∀ j < K, i % 2 ≠ j % 2 →
      (BetweenWalls (y j) (y (j + 1)) (x i) ↔ BetweenWalls (y j) (y (j + 1)) (x (i + 1))))
    (expX : ∀ j < K, j % 2 ≠ L % 2 → ¬ BetweenWalls (y j) (y (j + 1)) (x L))
    (expY : ∀ i < L, i % 2 ≠ K % 2 → ¬ BetweenWalls (x i) (x (i + 1)) (y K))
    (opp : L % 2 ≠ K % 2) :
    x L < y K := by
  let S : Nat → ZMod 2 := fun j => ∑ i ∈ Finset.range (L + 1), if x i < y j then 1 else 0
  have hstep : ∀ j < K, S j = S (j + 1) := by
    intro j hj
    apply zmod2_eq_of_add_eq_zero
    dsimp only [S]
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ i ∈ Finset.range (L + 1),
          ((if x i < y j then (1 : ZMod 2) else 0) + (if x i < y (j + 1) then 1 else 0)) =
        ∑ i ∈ Finset.range (L + 1), if BetweenWalls (y j) (y (j + 1)) (x i) then 1 else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact lt_add_lt_eq_between (disj i hiL j (by omega)) (disj i hiL (j + 1) (by omega))
    rw [hcongr, alternating_pair_sum _ L j]
    · have h0 : ¬ BetweenWalls (y j) (y (j + 1)) (x 0) := by
        have l1 := x0_min j (by omega)
        have l2 := x0_min (j + 1) (by omega)
        unfold BetweenWalls
        omega
      by_cases hL : L % 2 = j % 2
      · simp [h0, hL]
      · have hXL : ¬ BetweenWalls (y j) (y (j + 1)) (x L) := expX j hj (Ne.symm hL)
        simp [h0, hL, hXL]
    · intro i hi hne
      simp [noncross i hi j hj hne]
  have hconst : ∀ j ≤ K, S j = S 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [← hstep j (by omega), ih (by omega)]
  have hS0 : S 0 = ((L + 1 : Nat) : ZMod 2) := by
    dsimp only [S]
    have hcongr : ∑ i ∈ Finset.range (L + 1), (if x i < y 0 then (1 : ZMod 2) else 0) =
        ∑ _i ∈ Finset.range (L + 1), (1 : ZMod 2) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [y0_max i hiL]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_one]
  have hSK : S K =
      (if K % 2 = 0 then (1 : ZMod 2) else 0) + (if x L < y K then 1 else 0) := by
    dsimp only [S]
    rw [alternating_pair_sum _ L K]
    · simp [x0_min K le_rfl, opp]
    · intro i hi hne
      have nb := expY i hi hne
      have d1 := disj i (by omega) K le_rfl
      have d2 := disj (i + 1) (by omega) K le_rfl
      have iff : x i < y K ↔ x (i + 1) < y K := by
        unfold BetweenWalls at nb
        omega
      simp [iff]
  have heq : ((L + 1 : Nat) : ZMod 2) =
      (if K % 2 = 0 then (1 : ZMod 2) else 0) + (if x L < y K then 1 else 0) := by
    rw [← hS0, ← hconst K le_rfl, hSK]
  rw [natCast_zmod2] at heq
  by_contra hnot
  simp only [hnot, ↓reduceIte, add_zero] at heq
  have hL : L % 2 = 0 ∨ L % 2 = 1 := by omega
  have hK : K % 2 = 0 ∨ K % 2 = 1 := by omega
  rcases hL with hL | hL <;> rcases hK with hK | hK
  · exact opp (hL.trans hK.symm)
  · have : (L + 1) % 2 = 1 := by omega
    simp [this, hK] at heq
  · have : (L + 1) % 2 = 0 := by omega
    simp [this, hK] at heq
  · exact opp (hL.trans hK.symm)

/-- No link of any junction in `[a, z)` on page `p % 2` covers any wall of `x`. -/
def ExposedIn (s : TunnelWallOrder first w.get) (a z : Column w) (p : Nat) (x : Column w) : Prop :=
  ∀ j : Fin w.length, a.val ≤ j.val → j.val < z.val → j.val % 2 = p % 2 →
    ∀ d f : Bool, ¬ BetweenWalls (wallAt s d j.castSucc)
      (wallAt s (d ^^ (w.get j).switchWalls) j.succ) (wallAt s f x)

private theorem wallAt_lt_bound (s : TunnelWallOrder first w.get) (d : Bool) (c : Column w) :
    wallAt s d c < 2 * (w.length + 1) := (s.wallRank (d, c)).isLt

private theorem strandWall_lt_bound (s : TunnelWallOrder first w.get) (d : Bool) (c : Column w) :
    strandWall s d c < 2 * (w.length + 1) := wallAt_lt_bound s _ c

private theorem wallAt_under_bounds (h : Under s c g) (ne : c ≠ g) (d : Bool) :
    wallAt s false g < wallAt s d c ∧ wallAt s d c < wallAt s true g := by
  have cg : Inner s c g := h.resolve_left ne
  have oc := s.ordered c
  cases d <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at cg oc ⊢ <;> omega

private theorem between_sub {M u v t : Nat} (hu : u < M) (hv : v < M) (ht : t < M) :
    BetweenWalls (M - u) (M - v) (M - t) ↔ BetweenWalls u v t := by
  unfold BetweenWalls
  omega

private theorem exposed_peak_strand_ineq (flip : Bool)
    (ag : a.val < g.val) (gz : g.val < z.val)
    (under : ∀ c : Column w, a.val ≤ c.val → c.val ≤ z.val → Under s c g)
    (expA : ExposedIn s a z (a.val + 1) a)
    (expZ : ExposedIn s a z z.val z)
    (opp : a.val % 2 ≠ z.val % 2) :
    ∃ fA fZ : Bool, if flip then wallAt s fZ z < wallAt s fA a else wallAt s fA a < wallAt s fZ z := by
  obtain ⟨dP, hdP⟩ := strand_both s g flip
  obtain ⟨dQ, hdQ⟩ := strand_both s g (!flip)
  let M := 2 * (w.length + 1)
  let L := g.val - a.val
  let K := z.val - g.val
  let val : Nat → Nat := fun t => if flip then M - t else t
  let colP : (i : Nat) → i ≤ L → Column w := fun i _ => ⟨g.val - i, by have := g.isLt; omega⟩
  let colQ : (j : Nat) → j ≤ K → Column w := fun j _ => ⟨g.val + j, by have := z.isLt; omega⟩
  let x : Nat → Nat := fun i => if h : i ≤ L then val (strandWall s dP (colP i h)) else 0
  let y : Nat → Nat := fun j => if h : j ≤ K then val (strandWall s dQ (colQ j h)) else 0
  have val_between {u v t : Nat} (hu : u < M) (hv : v < M) (ht : t < M) :
      BetweenWalls (val u) (val v) (val t) ↔ BetweenWalls u v t := by
    cases flip
    · rfl
    · exact between_sub hu hv ht
  have val_lt {u v : Nat} (hu : u < M) (hv : v < M) :
      val u < val v ↔ if flip then v < u else u < v := by
    cases flip
    · simp [val]
    · simp only [val, ↓reduceIte]; omega
  have hordG : wallAt s false g < wallAt s true g := s.ordered g
  have hdisj : ∀ i ≤ L, ∀ j ≤ K, x i ≠ y j := by
    intro i hi j hj
    simp only [x, y, hi, hj, ↓reduceDIte]
    have hlt1 := strandWall_lt_bound s dP (colP i hi)
    have hlt2 := strandWall_lt_bound s dQ (colQ j hj)
    have hne : strandWall s dP (colP i hi) ≠ strandWall s dQ (colQ j hj) := by
      by_cases hij : i = 0 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩
        have cP0 : colP 0 hi = g := Fin.ext (by simp [colP])
        have cQ0 : colQ 0 hj = g := Fin.ext (by simp [colQ])
        rw [cP0, cQ0, hdP, hdQ]
        cases flip <;> simp only [Bool.not_false, Bool.not_true]
        all_goals omega
      · intro eq
        have eqCol : colP i hi = colQ j hj := congrArg Prod.snd (s.distinct (Fin.ext eq))
        have eqVal : g.val - i = g.val + j := congrArg Fin.val eqCol
        omega
    cases flip <;> simp only [val, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  have hx0_min : ∀ j ≤ K, x 0 < y j := by
    intro j hj
    simp only [x, y, Nat.zero_le, hj, ↓reduceDIte]
    have cP0 : colP 0 (Nat.zero_le L) = g := Fin.ext (by simp [colP])
    rw [cP0, hdP]
    rw [val_lt (wallAt_lt_bound s flip g) (strandWall_lt_bound s dQ (colQ j hj))]
    by_cases hj0 : j = 0
    · subst j
      have cQ0 : colQ 0 hj = g := Fin.ext (by simp [colQ])
      rw [cQ0, hdQ]
      cases flip <;> simp [hordG]
    · have hne : colQ j hj ≠ g := fun eq => hj0 (by have := congrArg Fin.val eq; simp [colQ] at this; omega)
      have hu : Under s (colQ j hj) g := under (colQ j hj) (by simp [colQ]; omega) (by simp [colQ]; omega)
      have hb := wallAt_under_bounds hu hne (tunnelPhase dQ w.get (colQ j hj))
      cases flip <;> simp [strandWall, hb.1, hb.2]
  have hy0_max : ∀ i ≤ L, x i < y 0 := by
    intro i hi
    simp only [x, y, hi, Nat.zero_le, ↓reduceDIte]
    have cQ0 : colQ 0 (Nat.zero_le K) = g := Fin.ext (by simp [colQ])
    rw [cQ0, hdQ]
    rw [val_lt (strandWall_lt_bound s dP (colP i hi)) (wallAt_lt_bound s (!flip) g)]
    by_cases hi0 : i = 0
    · subst i
      have cP0 : colP 0 hi = g := Fin.ext (by simp [colP])
      rw [cP0, hdP]
      cases flip <;> simp [hordG]
    · have hne : colP i hi ≠ g := fun eq => hi0 (by have := congrArg Fin.val eq; simp [colP] at this; omega)
      have hu : Under s (colP i hi) g := under (colP i hi) (by simp [colP]; omega) (by simp [colP]; omega)
      have hb := wallAt_under_bounds hu hne (tunnelPhase dP w.get (colP i hi))
      cases flip <;> simp [strandWall, hb.1, hb.2]
  have hnoncross : ∀ i < L, ∀ j < K, i % 2 ≠ j % 2 →
      (BetweenWalls (y j) (y (j + 1)) (x i) ↔ BetweenWalls (y j) (y (j + 1)) (x (i + 1))) := by
    intro i hi j hj hpar
    have hiL : i ≤ L := by omega
    have hi1L : i + 1 ≤ L := by omega
    have hjK : j ≤ K := by omega
    have hj1K : j + 1 ≤ K := by omega
    simp only [x, y, hiL, hi1L, hjK, hj1K, ↓reduceDIte]
    rw [val_between (strandWall_lt_bound s _ _) (strandWall_lt_bound s _ _) (strandWall_lt_bound s _ _),
        val_between (strandWall_lt_bound s _ _) (strandWall_lt_bound s _ _) (strandWall_lt_bound s _ _)]
    let jP : Fin w.length := ⟨g.val - 1 - i, by have := z.isLt; omega⟩
    let jQ : Fin w.length := ⟨g.val + j, by have := z.isLt; omega⟩
    have hcQ0 : jQ.castSucc = colQ j hjK := Fin.ext (by simp [jQ, colQ])
    have hcQ1 : jQ.succ = colQ (j + 1) hj1K := Fin.ext (by simp [jQ, colQ]; omega)
    have hcP1 : jP.castSucc = colP (i + 1) hi1L := Fin.ext (by simp [jP, colP]; omega)
    have hcP0 : jP.succ = colP i hiL := Fin.ext (by simp [jP, colP]; omega)
    have hne : jQ ≠ jP := fun eq => by have := congrArg Fin.val eq; simp [jQ, jP] at this; omega
    have hpage : jQ.val % 2 = jP.val % 2 := by simp [jQ, jP]; omega
    have hlink := s.link_between_iff hne hpage (tunnelPhase dQ w.get jQ.castSucc)
      (tunnelPhase dP w.get jP.castSucc)
    dsimp only at hlink
    have hQ0 : strandWall s dQ (colQ j hjK) = wallAt s (tunnelPhase dQ w.get jQ.castSucc) jQ.castSucc := by
      rw [hcQ0]; rfl
    have hQ1 : strandWall s dQ (colQ (j + 1) hj1K) =
        wallAt s (tunnelPhase dQ w.get jQ.castSucc ^^ (w.get jQ).switchWalls) jQ.succ := by
      rw [← hcQ1, strandWall, tunnelPhase_succ]
    have hP1 : strandWall s dP (colP (i + 1) hi1L) = wallAt s (tunnelPhase dP w.get jP.castSucc) jP.castSucc := by
      rw [hcP1]; rfl
    have hP0 : strandWall s dP (colP i hiL) =
        wallAt s (tunnelPhase dP w.get jP.castSucc ^^ (w.get jP).switchWalls) jP.succ := by
      rw [← hcP0, strandWall, tunnelPhase_succ]
    rw [hQ0, hQ1, hP0, hP1]
    exact hlink.symm
  have hexpX : ∀ j < K, j % 2 ≠ L % 2 → ¬ BetweenWalls (y j) (y (j + 1)) (x L) := by
    intro j hj hpar
    have hjK : j ≤ K := by omega
    have hj1K : j + 1 ≤ K := by omega
    simp only [x, y, le_rfl, hjK, hj1K, ↓reduceDIte]
    rw [val_between (strandWall_lt_bound s _ _) (strandWall_lt_bound s _ _) (strandWall_lt_bound s _ _)]
    let jQ : Fin w.length := ⟨g.val + j, by have := z.isLt; omega⟩
    have hcQ0 : jQ.castSucc = colQ j hjK := Fin.ext (by simp [jQ, colQ])
    have hcQ1 : jQ.succ = colQ (j + 1) hj1K := Fin.ext (by simp [jQ, colQ]; omega)
    have hcPL : colP L le_rfl = a := Fin.ext (by simp [colP, L]; omega)
    have hQ0 : strandWall s dQ (colQ j hjK) = wallAt s (tunnelPhase dQ w.get jQ.castSucc) jQ.castSucc := by
      rw [hcQ0]; rfl
    have hQ1 : strandWall s dQ (colQ (j + 1) hj1K) =
        wallAt s (tunnelPhase dQ w.get jQ.castSucc ^^ (w.get jQ).switchWalls) jQ.succ := by
      rw [← hcQ1, strandWall, tunnelPhase_succ]
    rw [hQ0, hQ1, hcPL]
    exact expA jQ (by simp [jQ]; omega) (by simp [jQ, K] at *; omega)
      (by simp [jQ, L] at *; omega) (tunnelPhase dQ w.get jQ.castSucc) (tunnelPhase dP w.get a)
  have hexpY : ∀ i < L, i % 2 ≠ K % 2 → ¬ BetweenWalls (x i) (x (i + 1)) (y K) := by
    intro i hi hpar
    have hiL : i ≤ L := by omega
    have hi1L : i + 1 ≤ L := by omega
    simp only [x, y, hiL, hi1L, le_rfl, ↓reduceDIte]
    rw [val_between (strandWall_lt_bound s _ _) (strandWall_lt_bound s _ _) (strandWall_lt_bound s _ _)]
    let jP : Fin w.length := ⟨g.val - 1 - i, by have := z.isLt; omega⟩
    have hcP1 : jP.castSucc = colP (i + 1) hi1L := Fin.ext (by simp [jP, colP]; omega)
    have hcP0 : jP.succ = colP i hiL := Fin.ext (by simp [jP, colP]; omega)
    have hcQK : colQ K le_rfl = z := Fin.ext (by simp [colQ, K]; omega)
    have hP1 : strandWall s dP (colP (i + 1) hi1L) = wallAt s (tunnelPhase dP w.get jP.castSucc) jP.castSucc := by
      rw [hcP1]; rfl
    have hP0 : strandWall s dP (colP i hiL) =
        wallAt s (tunnelPhase dP w.get jP.castSucc ^^ (w.get jP).switchWalls) jP.succ := by
      rw [← hcP0, strandWall, tunnelPhase_succ]
    rw [hP0, hP1, hcQK]
    have hcomm : BetweenWalls (wallAt s (tunnelPhase dP w.get jP.castSucc ^^ (w.get jP).switchWalls) jP.succ)
          (wallAt s (tunnelPhase dP w.get jP.castSucc) jP.castSucc) (strandWall s dQ z) ↔
        BetweenWalls (wallAt s (tunnelPhase dP w.get jP.castSucc) jP.castSucc)
          (wallAt s (tunnelPhase dP w.get jP.castSucc ^^ (w.get jP).switchWalls) jP.succ) (strandWall s dQ z) := by
      unfold BetweenWalls
      exact or_comm
    rw [hcomm]
    exact expZ jP (by simp [jP, L] at *; omega) (by simp [jP]; omega)
      (by simp [jP, K] at *; omega) (tunnelPhase dP w.get jP.castSucc) (tunnelPhase dQ w.get z)
  have hopp : L % 2 ≠ K % 2 := by omega
  have hlt := alternating_pair_lt x y hdisj hx0_min hy0_max hnoncross hexpX hexpY hopp
  simp only [x, y, le_rfl, ↓reduceDIte] at hlt
  have hcPL : colP L le_rfl = a := Fin.ext (by simp [colP, L]; omega)
  have hcQK : colQ K le_rfl = z := Fin.ext (by simp [colQ, K]; omega)
  rw [hcPL, hcQK, val_lt (strandWall_lt_bound s dP a) (strandWall_lt_bound s dQ z)] at hlt
  exact ⟨tunnelPhase dP w.get a, tunnelPhase dQ w.get z, hlt⟩

/-- Main theorem: if `a < g < z`, all columns in `[a, z]` lie under `g`,
both `a` and `z` are exposed on their missing pages relative to internal links
in `[a, z)`, and `a` and `z` have opposite parity, then `a` and `z` are nested. -/
theorem exposed_peak_nested
    (ag : a.val < g.val) (gz : g.val < z.val)
    (under : ∀ c : Column w, a.val ≤ c.val → c.val ≤ z.val → Under s c g)
    (expA : ExposedIn s a z (a.val + 1) a)
    (expZ : ExposedIn s a z z.val z)
    (opp : a.val % 2 ≠ z.val % 2) :
    Inner s a z ∨ Inner s z a := by
  obtain ⟨fA1, fZ1, h1⟩ := exposed_peak_strand_ineq false ag gz under expA expZ opp
  obtain ⟨fA2, fZ2, h2⟩ := exposed_peak_strand_ineq true ag gz under expA expZ opp
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hne : a ≠ z := fun eq => by subst eq; omega
  have hlam := s.laminar hne
  have hoa := s.ordered a
  have hoz := s.ordered z
  rcases hlam with h | h | h | h
  · exfalso
    cases fA2 <;> cases fZ2 <;>
      simp only [wallAt, BelowTunnel, wallInterval, Fin.lt_def] at h h2 hoa hoz <;> omega
  · exfalso
    cases fA1 <;> cases fZ1 <;>
      simp only [wallAt, BelowTunnel, wallInterval, Fin.lt_def] at h h1 hoa hoz <;> omega
  · exact .inl h
  · exact .inr h

/-- Any column `x` connected via a junction outside `[a, z)` to a column outside `g`
is exposed on that junction's page relative to all internal links in `[a, z)`. -/
theorem exposedIn_of_external
    (under : ∀ c : Column w, a.val ≤ c.val → c.val ≤ z.val → Under s c g)
    (e : Ends i x y) (outIdx : i.val < a.val ∨ z.val ≤ i.val) (out : ¬ Under s y g) :
    ExposedIn s a z i.val x := by
  intro j haj hjz hpage d f hbt
  have hne : j ≠ i := fun eq => by subst eq; omega
  have hjc : Under s j.castSucc g := under j.castSucc haj (by simp only [Fin.val_castSucc]; omega)
  have hjs : Under s j.succ g := under j.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
  have hlink := (Ends.between (.inl ⟨rfl, rfl⟩ : Ends j j.castSucc j.succ) e hne hpage d f).mp hbt
  have hbound (c : Column w) (hc : Under s c g) (b : Bool) :
      wallAt s false g ≤ wallAt s b c ∧ wallAt s b c ≤ wallAt s true g := by
    by_cases hcg : c = g
    · subst c
      have og := s.ordered g
      cases b <;> simp only [wallAt, Fin.lt_def] at og ⊢ <;> omega
    · have hb := wallAt_under_bounds hc hcg b
      omega
  have hu := hbound j.castSucc hjc d
  have hv := hbound j.succ hjs (d ^^ (w.get j).switchWalls)
  have hyOut : wallAt s (f ^^ (w.get i).switchWalls) y < wallAt s false g ∨
      wallAt s true g < wallAt s (f ^^ (w.get i).switchWalls) y := by
    have hney : y ≠ g := fun eq => out (.inl eq)
    have hniy : ¬ Inner s y g := fun hi => out (.inr hi)
    have hlam := s.laminar hney
    have oy := s.ordered y
    have og := s.ordered g
    cases f ^^ (w.get i).switchWalls <;>
      simp only [wallAt, Inner, InsideTunnel, BelowTunnel, wallInterval, Fin.lt_def]
        at hlam hniy oy og ⊢ <;> omega
  unfold BetweenWalls at hlink
  omega

/-- Endpoints of a same-page visit `[a, z]` under `g` (including `g = a` or `g = z`)
whose neighboring columns lie outside `g` are strictly nested. -/
theorem visit_ends_nested
    (ag : a.val ≤ g.val) (gz : g.val ≤ z.val)
    (under : ∀ c : Column w, a.val ≤ c.val → c.val ≤ z.val → Under s c g)
    {iL iR : Fin w.length} (ha : iL.succ = a) (hz : iR.castSucc = z)
    (outL : ¬ Under s iL.castSucc g) (outR : ¬ Under s iR.succ g)
    (page : iL.val % 2 = iR.val % 2) :
    Inner s a z ∨ Inner s z a := by
  have hopp : a.val % 2 ≠ z.val % 2 := by
    have h1 : a.val = iL.val + 1 := by rw [← ha]; rfl
    have h2 : z.val = iR.val := by rw [← hz]; rfl
    omega
  have hne : a ≠ z := fun eq => hopp (congrArg (fun c : Column w => c.val % 2) eq)
  rcases lt_or_eq_of_le ag with ag' | agEq
  · rcases lt_or_eq_of_le gz with gz' | gzEq
    · have expA : ExposedIn s a z (a.val + 1) a := by
        have h := exposedIn_of_external under (.inr ⟨ha.symm, rfl⟩ : Ends iL a iL.castSucc)
          (.inl (by rw [← ha]; simp)) outL
        have h1 : a.val = iL.val + 1 := by rw [← ha]; rfl
        intro j haj hjz hp d f
        exact h j haj hjz (by omega) d f
      have expZ : ExposedIn s a z z.val z := by
        have h := exposedIn_of_external under (.inl ⟨hz.symm, rfl⟩ : Ends iR z iR.succ)
          (.inr (by rw [← hz]; simp)) outR
        intro j haj hjz hp d f
        exact h j haj hjz (by rw [hp, ← hz]; rfl) d f
      exact exposed_peak_nested ag' gz' under expA expZ hopp
    · have hgz : g = z := Fin.ext gzEq
      subst hgz
      exact .inl ((under a le_rfl (ag.trans gz)).resolve_left hne)
  · have hag : a = g := Fin.ext agEq
    subst hag
    exact .inr ((under z (ag.trans gz) le_rfl).resolve_left hne.symm)

/-- Corollary for a `Forest`: a same-page visit `[a, z]` to a root `g` (including `g = a` or `g = z`)
whose neighboring columns lie in other roots has the same target root at both ends, and its two
boundary rays form a split pair. -/
theorem Forest.same_page_visit {r : Column w → Column w} (F : Forest s r)
    (ag : a.val ≤ g.val) (gz : g.val ≤ z.val)
    (visit : ∀ c : Column w, a.val ≤ c.val → c.val ≤ z.val → r c = g)
    {iL iR : Fin w.length} (ha : iL.succ = a) (hz : iR.castSucc = z)
    (extL : r iL.castSucc ≠ g) (extR : r iR.succ ≠ g)
    (page : iL.val % 2 = iR.val % 2) :
    r iL.castSucc = r iR.succ ∧ (Split s iL iR ∨ Split s iR iL) := by
  have rg : r g = g := visit g ag gz
  have hunder : ∀ c : Column w, a.val ≤ c.val → c.val ≤ z.val → Under s c g :=
    fun c hac hcz => visit c hac hcz ▸ F.under c
  have outL : ¬ Under s iL.castSucc g := fun h => extL ((F.same h).trans rg)
  have outR : ¬ Under s iR.succ g := fun h => extR ((F.same h).trans rg)
  have hL : Departure s g iL a iL.castSucc :=
    ⟨.inr ⟨ha.symm, rfl⟩, hunder a le_rfl (ag.trans gz), outL⟩
  have hR : Departure s g iR z iR.succ :=
    ⟨.inl ⟨hz.symm, rfl⟩, hunder z (ag.trans gz) le_rfl, outR⟩
  have riL : (w.get iL).switchWalls = true := by
    have hne : r a ≠ r iL.castSucc := by
      rw [visit a le_rfl (ag.trans gz)]
      exact Ne.symm extL
    exact hL.ends.is_ray ((F.apart hne).sub (F.under a) (F.under iL.castSucc))
  have riR : (w.get iR).switchWalls = true := by
    have hne : r z ≠ r iR.succ := by
      rw [visit z (ag.trans gz) le_rfl]
      exact Ne.symm extR
    exact hR.ends.is_ray ((F.apart hne).sub (F.under z) (F.under iR.succ))
  rcases visit_ends_nested ag gz hunder ha hz outL outR page with az | za
  · have hfollow : Under s iL.castSucc iR.succ := hR.follows hL riR page.symm (.inr az)
    have hsp : Split s iL iR :=
      (split_or_same hR.ends riL riR page (.inr (ha.symm ▸ az))).resolve_right
        (fun ⟨h, _⟩ => outL (.inr (hR.inside.outer h)))
    exact ⟨F.same hfollow, .inl hsp⟩
  · have hfollow : Under s iR.succ iL.castSucc := hL.follows hR riL page (.inr za)
    have hsp : Split s iR iL :=
      (split_or_same hL.ends riR riL page.symm (.inl (hz.symm ▸ za))).resolve_right
        (fun ⟨_, h⟩ => outR (.inr (hL.inside.outer h)))
    exact ⟨(F.same hfollow).symm, .inr hsp⟩

end MapFolding.RayDiagram.Sweep.Packed
