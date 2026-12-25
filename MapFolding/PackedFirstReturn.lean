import MapFolding.PackedNestedVisit
import MapFolding.PackedQuietVisit

/-! First off-flank return from a deepest fork toward a split descendant.

Given a deepest fork `j` in a `FewestSplits` stack and any split descendant
`i` (`Split s i j`):
- When `j < i`, `DeepFork.right_split_obstruction` yields a first column
  `m.succ` in `InVisit j i` off `j.succ`'s flank of `j.castSucc`, so `j < m < i`
  and all of `InVisit j m` lies on that flank.
- By `DeepFork.quiet_right_obstruction` and `visitShade_eq_zero_of_not_onFlank`,
  the exit step `m` is active: some step `Ends k a b` with both endpoints
  outside `InVisit j m` on page `m.val % 2` has `Inner s a m.castSucc` and
  `¬ Inner s b m.castSucc`.
- If `m` is a ray then `Split s k m` and `¬ Split s m j`; if `m` is a turn then
  `Inner s m.castSucc m.succ`.
- Exact mirror results hold when `i < j`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m jL jR : Fin w.length}

private theorem onFlank_of_inner_fr (ac : Inner s a c) (hc : OnFlank s x y c) :
    OnFlank s x y a :=
  ⟨fun lt => Nat.lt_trans (hc.1 lt) ac.1, fun lt => Nat.lt_trans ac.2 (hc.2 lt)⟩

private theorem onFlank_self_of_ray (ej : Ends j x y) (hray : (w.get j).switchWalls = true) :
    OnFlank s x y y := by
  have sep := ej.ray_apart hray s
  have ne : depth s x ≠ depth s y := wall_diff s sep.ne false false
  rcases lt_or_gt_of_ne ne with lt | lt
  · have xy : wallAt s false x < wallAt s false y := sep.order (.inl rfl) (.inl rfl) false false lt
    exact ⟨fun _ => sep.order (.inl rfl) (.inl rfl) true false lt, fun h => (Nat.lt_asymm xy h).elim⟩
  · have yx : wallAt s false y < wallAt s false x :=
      sep.symm.order (.inl rfl) (.inl rfl) false false lt
    exact ⟨fun h => (Nat.lt_asymm yx h).elim,
      fun _ => sep.symm.order (.inl rfl) (.inl rfl) true false lt⟩

private theorem turn_encloses_of_off_flank (em : Ends m u v)
    (hturn : (w.get m).switchWalls = false)
    (fv : OnFlank s x y v) (nu : ¬ OnFlank s x y u) : Inner s v u := by
  have nsep : ¬ Separate s v u := fun sep =>
    Bool.false_ne_true (hturn.symm.trans (em.reverse.is_ray sep))
  have nuv : ¬ Under s u v := fun uv => by
    rcases uv with rfl | inn
    · exact nu fv
    · exact nu (onFlank_of_inner_fr inn fv)
  have hvu : Under s v u := by
    by_contra hnv
    exact nsep ⟨hnv, nuv⟩
  exact hvu.resolve_left em.different.symm

/-- First off-flank return data from a deepest fork `j` (`Ends j x y`) to its
first off-flank exit `m` (`Ends m u v`, where `v ∈ InVisit jL jR` lies on `y`'s
flank of `x` and `u` lies off that flank). Order-independent: covers both
`j = jL < jR = m` and `m = jL < jR = j`. -/
structure FirstReturn (s : TunnelWallOrder first w.get)
    (jL jR j m : Fin w.length) (x y u v : Column w) : Prop where
  lt : jL.val < jR.val
  endsJ : Ends j x y
  endsM : Ends m u v
  orient : (j = jL ∧ m = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
           (j = jR ∧ m = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc)
  flank : ∀ ⦃a : Column w⦄, InVisit jL jR a → OnFlank s x y a
  out : ¬ OnFlank s x y u
  active : ∃ (k : Fin w.length) (a b : Column w),
    Ends k a b ∧ ¬ InVisit jL jR a ∧ ¬ InVisit jL jR b ∧
    k.val % 2 = m.val % 2 ∧ Inner s a v ∧ ¬ Inner s b v

namespace FirstReturn

theorem v_in (h : FirstReturn s jL jR j m x y u v) : InVisit jL jR v := by
  have lt := h.lt
  rcases h.orient with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
  · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩

theorem v_flank (h : FirstReturn s jL jR j m x y u v) : OnFlank s x y v :=
  h.flank h.v_in

theorem out_shade (h : FirstReturn s jL jR j m x y u v) :
    visitShade s jL jR (wallAt s false u) = 0 :=
  visitShade_eq_zero_of_not_onFlank h.flank h.out

/-- Any active exterior step `Ends k a b` at a ray exit `m` splits across `m`. -/
theorem split_of_active_ray (h : FirstReturn s jL jR j m x y u v)
    (hray : (w.get m).switchWalls = true)
    (ek : Ends k a b) (kpage : k.val % 2 = m.val % 2)
    (hav : Inner s a v) (hnbv : ¬ Inner s b v) : Split s k m :=
  split_of_exit ek hav hnbv h.endsM.reverse kpage hray

/-- When `m` is a ray, the active witness `k` satisfies `Split s k m`. -/
theorem ray_active (h : FirstReturn s jL jR j m x y u v)
    (hray : (w.get m).switchWalls = true) :
    ∃ (k : Fin w.length) (a b : Column w),
      Ends k a b ∧ ¬ InVisit jL jR a ∧ ¬ InVisit jL jR b ∧
      k.val % 2 = m.val % 2 ∧ Inner s a v ∧ ¬ Inner s b v ∧ Split s k m := by
  obtain ⟨k, a, b, ek, ha, hb, kpage, hav, hnbv⟩ := h.active
  exact ⟨k, a, b, ek, ha, hb, kpage, hav, hnbv, h.split_of_active_ray hray ek kpage hav hnbv⟩

/-- At a deepest fork in a `FewestSplits` stack, the first off-flank exit `m`
cannot split across `j`. -/
theorem not_split (h : FirstReturn s jL jR j m x y u v)
    (fork : DeepFork s j) (minim : FewestSplits s) : ¬ Split s m j := by
  intro smj
  rcases h.orient with ⟨rfl, rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, rfl, _, _⟩
  · obtain ⟨a, ha, hna⟩ := fork.right_split_obstruction minim h.lt smj
    exact hna (h.flank ha)
  · obtain ⟨a, ha, hna⟩ := fork.left_split_obstruction minim h.lt smj
    exact hna (h.flank ha)

/-- When the first off-flank exit `m` is a turn, its interior contact `v` lies
strictly inside its exterior endpoint `u`. -/
theorem turn_inner (h : FirstReturn s jL jR j m x y u v)
    (hturn : (w.get m).switchWalls = false) : Inner s v u :=
  turn_encloses_of_off_flank h.endsM hturn h.v_flank h.out

end FirstReturn

/-- For a deepest fork `j` in a `FewestSplits` stack and any split descendant
`i > j`, choosing the first off-flank column `m.succ` in `InVisit j i` gives
`j < m < i` and a `FirstReturn` at `m`. -/
theorem DeepFork.first_return_right (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : j.val < i.val) (ij : Split s i j) :
    ∃ m : Fin w.length, j.val < m.val ∧ m.val < i.val ∧
      FirstReturn s j m j m j.castSucc j.succ m.succ m.castSucc := by
  classical
  obtain ⟨a0, ha0, hna0⟩ := fork.right_split_obstruction minim lt ij
  let S : Finset (Column w) :=
    Finset.univ.filter fun a => InVisit j i a ∧ ¬ OnFlank s j.castSucc j.succ a
  have hne : S.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, hna0⟩⟩
  let c : Column w := S.min' hne
  have hcMem : c ∈ S := Finset.min'_mem S hne
  have hcIn : InVisit j i c := (Finset.mem_filter.mp hcMem).2.1
  have hcOut : ¬ OnFlank s j.castSucc j.succ c := (Finset.mem_filter.mp hcMem).2.2
  have hyFlank : OnFlank s j.castSucc j.succ j.succ :=
    onFlank_self_of_ray (.inl ⟨rfl, rfl⟩) fork.ray
  have hcGt : j.succ.val < c.val := by
    refine lt_of_le_of_ne hcIn.1 ?_
    intro eq
    exact hcOut (Fin.ext eq ▸ hyFlank)
  let m : Fin w.length := ⟨c.val - 1, by have := c.isLt; omega⟩
  have hcm : m.succ = c := Fin.ext (by simp only [m, Fin.val_succ]; omega)
  have hjm : j.val < m.val := by
    simp only [m, Fin.val_succ] at hcGt ⊢; omega
  have hmi : m.val < i.val := by
    have := hcIn.2; simp only [m, Fin.val_castSucc] at this ⊢; omega
  have hflank : ∀ ⦃a : Column w⦄, InVisit j m a → OnFlank s j.castSucc j.succ a := by
    intro a ha
    by_contra hna
    have haIn : InVisit j i a :=
      ⟨ha.1, by have := ha.2; simp only [Fin.val_castSucc] at this ⊢; omega⟩
    have haMem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haIn, hna⟩
    have hle : c ≤ a := Finset.min'_le S a haMem
    have := ha.2
    simp only [m, Fin.val_castSucc] at this
    exact Nat.not_lt_of_ge hle (by omega)
  have hout : ¬ OnFlank s j.castSucc j.succ m.succ := hcm ▸ hcOut
  have hshade : visitShade s j m (wallAt s false m.succ) = 0 :=
    visitShade_eq_zero_of_not_onFlank hflank hout
  have hactive : ∃ (k : Fin w.length) (a b : Column w),
      Ends k a b ∧ ¬ InVisit j m a ∧ ¬ InVisit j m b ∧
      k.val % 2 = m.val % 2 ∧ Inner s a m.castSucc ∧ ¬ Inner s b m.castSucc := by
    by_contra hquiet
    have hq : ∀ ⦃k : Fin w.length⦄ ⦃a b : Column w⦄, Ends k a b →
        ¬ InVisit j m a → ¬ InVisit j m b → k.val % 2 = m.val % 2 →
        Inner s a m.castSucc → Inner s b m.castSucc := by
      intro k a b ek ha hb kpage hav
      by_contra hnbv
      exact hquiet ⟨k, a, b, ek, ha, hb, kpage, hav, hnbv⟩
    obtain ⟨a, ha, hna⟩ := fork.quiet_right_obstruction minim hjm hshade hq
    exact hna (hflank ha)
  exact ⟨m, hjm, hmi,
    ⟨hjm, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
     hflank, hout, hactive⟩⟩

/-- Mirror of `DeepFork.first_return_right`: for a deepest fork `j` in a
`FewestSplits` stack and any split descendant `i < j`, choosing the last
off-flank column `m.castSucc` in `InVisit i j` gives `i < m < j` and a
`FirstReturn` at `m`. -/
theorem DeepFork.first_return_left (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : i.val < j.val) (ij : Split s i j) :
    ∃ m : Fin w.length, i.val < m.val ∧ m.val < j.val ∧
      FirstReturn s m j j m j.succ j.castSucc m.castSucc m.succ := by
  classical
  obtain ⟨a0, ha0, hna0⟩ := fork.left_split_obstruction minim lt ij
  let S : Finset (Column w) :=
    Finset.univ.filter fun a => InVisit i j a ∧ ¬ OnFlank s j.succ j.castSucc a
  have hne : S.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, hna0⟩⟩
  let c : Column w := S.max' hne
  have hcMem : c ∈ S := Finset.max'_mem S hne
  have hcIn : InVisit i j c := (Finset.mem_filter.mp hcMem).2.1
  have hcOut : ¬ OnFlank s j.succ j.castSucc c := (Finset.mem_filter.mp hcMem).2.2
  have hyFlank : OnFlank s j.succ j.castSucc j.castSucc :=
    onFlank_self_of_ray (.inr ⟨rfl, rfl⟩) fork.ray
  have hcLt : c.val < j.castSucc.val := by
    refine lt_of_le_of_ne hcIn.2 ?_
    intro eq
    exact hcOut (Fin.ext eq ▸ hyFlank)
  let m : Fin w.length := ⟨c.val, by have := j.isLt; simp only [Fin.val_castSucc] at hcLt; omega⟩
  have hcm : m.castSucc = c := Fin.ext rfl
  have him : i.val < m.val := by
    have := hcIn.1; simp only [m, Fin.val_succ] at this ⊢; omega
  have hmj : m.val < j.val := by
    simp only [m, Fin.val_castSucc] at hcLt ⊢; exact hcLt
  have hflank : ∀ ⦃a : Column w⦄, InVisit m j a → OnFlank s j.succ j.castSucc a := by
    intro a ha
    by_contra hna
    have haIn : InVisit i j a :=
      ⟨by have := ha.1; simp only [Fin.val_succ] at this ⊢; omega, ha.2⟩
    have haMem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haIn, hna⟩
    have hle : a ≤ c := Finset.le_max' S a haMem
    have := ha.1
    simp only [m, Fin.val_succ] at this
    exact Nat.not_lt_of_ge hle (by omega)
  have hout : ¬ OnFlank s j.succ j.castSucc m.castSucc := hcm ▸ hcOut
  have hshade : visitShade s m j (wallAt s false m.castSucc) = 0 :=
    visitShade_eq_zero_of_not_onFlank hflank hout
  have hactive : ∃ (k : Fin w.length) (a b : Column w),
      Ends k a b ∧ ¬ InVisit m j a ∧ ¬ InVisit m j b ∧
      k.val % 2 = m.val % 2 ∧ Inner s a m.succ ∧ ¬ Inner s b m.succ := by
    by_contra hquiet
    have hq : ∀ ⦃k : Fin w.length⦄ ⦃a b : Column w⦄, Ends k a b →
        ¬ InVisit m j a → ¬ InVisit m j b → k.val % 2 = m.val % 2 →
        Inner s a m.succ → Inner s b m.succ := by
      intro k a b ek ha hb kpage hav
      by_contra hnbv
      exact hquiet ⟨k, a, b, ek, ha, hb, kpage, hav, hnbv⟩
    obtain ⟨a, ha, hna⟩ := fork.quiet_left_obstruction minim hmj hshade hq
    exact hna (hflank ha)
  exact ⟨m, him, hmj,
    ⟨hmj, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
     hflank, hout, hactive⟩⟩

/-- Unpacked rightward first-return theorem for direct use without `FirstReturn`. -/
theorem DeepFork.first_return_right_full (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : j.val < i.val) (ij : Split s i j) :
    ∃ (m k : Fin w.length) (a b : Column w),
      j.val < m.val ∧ m.val < i.val ∧
      (∀ ⦃c : Column w⦄, InVisit j m c → OnFlank s j.castSucc j.succ c) ∧
      ¬ OnFlank s j.castSucc j.succ m.succ ∧
      Ends k a b ∧ ¬ InVisit j m a ∧ ¬ InVisit j m b ∧
      k.val % 2 = m.val % 2 ∧ Inner s a m.castSucc ∧ ¬ Inner s b m.castSucc ∧
      ((w.get m).switchWalls = true → Split s k m ∧ ¬ Split s m j) ∧
      ((w.get m).switchWalls = false → Inner s m.castSucc m.succ) := by
  obtain ⟨m, hjm, hmi, h⟩ := fork.first_return_right minim lt ij
  obtain ⟨k, a, b, ek, ha, hb, kpage, hav, hnbv⟩ := h.active
  exact ⟨m, k, a, b, hjm, hmi, h.flank, h.out, ek, ha, hb, kpage, hav, hnbv,
    fun hray => ⟨h.split_of_active_ray hray ek kpage hav hnbv, h.not_split fork minim⟩,
    fun hturn => h.turn_inner hturn⟩

/-- Unpacked leftward first-return theorem (mirror for `i < j`). -/
theorem DeepFork.first_return_left_full (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : i.val < j.val) (ij : Split s i j) :
    ∃ (m k : Fin w.length) (a b : Column w),
      i.val < m.val ∧ m.val < j.val ∧
      (∀ ⦃c : Column w⦄, InVisit m j c → OnFlank s j.succ j.castSucc c) ∧
      ¬ OnFlank s j.succ j.castSucc m.castSucc ∧
      Ends k a b ∧ ¬ InVisit m j a ∧ ¬ InVisit m j b ∧
      k.val % 2 = m.val % 2 ∧ Inner s a m.succ ∧ ¬ Inner s b m.succ ∧
      ((w.get m).switchWalls = true → Split s k m ∧ ¬ Split s m j) ∧
      ((w.get m).switchWalls = false → Inner s m.succ m.castSucc) := by
  obtain ⟨m, him, hmj, h⟩ := fork.first_return_left minim lt ij
  obtain ⟨k, a, b, ek, ha, hb, kpage, hav, hnbv⟩ := h.active
  exact ⟨m, k, a, b, him, hmj, h.flank, h.out, ek, ha, hb, kpage, hav, hnbv,
    fun hray => ⟨h.split_of_active_ray hray ek kpage hav hnbv, h.not_split fork minim⟩,
    fun hturn => h.turn_inner hturn⟩

end MapFolding.RayDiagram.Sweep.Packed
