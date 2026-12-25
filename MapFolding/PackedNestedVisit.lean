import MapFolding.PackedForkVisit

/-! Generalization of `DeepFork.no_flank_visit` to nested (possibly nonterminal)
split returns.

Given a visit `InVisit jL jR` between a deepest-fork ray `j` and any split
descendant `i` (`Split s i j`) such that every column of the visit lies on
`y`'s flank of `x` (where `Ends j x y`):
1. The union of `InVisit jL jR` with all outside columns of odd
   `visitShade s jL jR` forms a `PartialFan s j x y A` whose boundary bridges
   are `j` and the split descendants of `j` that do not split across `i`
   (by `visitShade_jump` and `Split.trans`).
2. Every `StrictFanContact s j x y a` on either flank of `v` cannot lie inside
   `v`, so it cannot split across `i` and is therefore covered by `A`.
3. Applying `partialFan_side_selection`, `PartialFan.slice_of_side`, and
   `FanSlice.impossible` yields `DeepFork.no_nested_visit`, and hence
   obstruction corollaries for arbitrary (terminal or nonterminal) split
   descendants on either side of `j`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m jL jR : Fin w.length} {d : Bool}

private instance decidableInnerNV (s : TunnelWallOrder first w.get) (a b : Column w) :
    Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

private theorem zmod2_add_eq_one_of_ne_nv {p q : ZMod 2} (hp : p = 1) (hq : q ≠ 1) :
    p + q = 1 := by
  revert p q hp hq
  decide

private theorem zmod2_eq_one_of_ne_zero_nv {p : ZMod 2} (hp : p ≠ 0) : p = 1 := by
  revert p hp
  decide

private theorem splitBit_add_eq_one_iff (ij : Split s i j) :
    splitBit s k j + splitBit s k i = 1 ↔ Split s k j ∧ ¬ Split s k i := by
  unfold splitBit
  by_cases hki : Split s k i
  · have hkj : Split s k j := hki.trans ij
    simp only [hki, hkj, ↓reduceIte, not_true_eq_false, and_false, iff_false]
    decide
  · by_cases hkj : Split s k j
    · simp [hki, hkj]
    · simp only [hki, hkj, ↓reduceIte, add_zero, false_and, iff_false]
      decide

private theorem not_onFlank_of_under_nv (ej : Ends j x y) (ax : Under s a x) :
    ¬ OnFlank s x y a := by
  intro hf
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s ej.different false false
  have oa : wallAt s false a < wallAt s true a := s.ordered a
  rcases lt_or_gt_of_ne wne with lt | lt
  · exact Nat.lt_asymm oa (Nat.lt_of_le_of_lt (ax.bounds true).2 (hf.1 lt))
  · exact Nat.lt_asymm oa (Nat.lt_of_lt_of_le (hf.2 lt) (ax.bounds false).1)

private theorem onFlank_of_inner_nv (ac : Inner s a c) (hc : OnFlank s x y c) :
    OnFlank s x y a :=
  ⟨fun lt => Nat.lt_trans (hc.1 lt) ac.1, fun lt => Nat.lt_trans ac.2 (hc.2 lt)⟩

private theorem not_inner_of_flank_nv (hfl : Flank s d v a) : ¬ Inner s a v := by
  intro hav
  have oa := s.ordered a
  have ov := s.ordered v
  cases d <;>
    simp only [Flank, Inner, InsideTunnel, wallInterval, wallAt, Bool.false_eq_true, ↓reduceIte,
      Fin.lt_def] at hfl hav oa ov <;> omega

private theorem split_orient_nv (ej : Ends j x y) (e : Ends k a b)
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
  · exact (not_onFlank_of_under_nv ej (.inr ax) fa).elim
  · exact ⟨ay, bx⟩

/-- For a visit `InVisit jL jR` between `j` and any split descendant `i`
(`Split s i j`) lying wholly on `y`'s flank of `x`, the union of the visit with
outside columns of odd `visitShade s jL jR` forms a `PartialFan s j x y A`
containing `InVisit jL jR` and covering every `StrictFanContact s j x y a` on
either flank of `v`. -/
theorem nestedPartialFan (ej : Ends j x y) (ei : Ends i u v) (ij : Split s i j)
    (vy : Inner s v y) (ux : Inner s u x) (lt : jL.val < jR.val)
    (ori : (j = jL ∧ i = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
           (j = jR ∧ i = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc))
    (flank : ∀ ⦃a⦄, InVisit jL jR a → OnFlank s x y a) :
    ∃ A : Column w → Prop, PartialFan s j x y A ∧
      (∀ ⦃c⦄, InVisit jL jR c → A c) ∧
      (∀ (d : Bool) ⦃a⦄, StrictFanContact s j x y a → Flank s d v a → A a) := by
  have hrayJ : (w.get j).switchWalls = true := ij.2.1
  have hrayI : (w.get i).switchWalls = true := ij.1
  have hrayL : (w.get jL).switchWalls = true := by
    rcases ori with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · exact hrayJ
    · exact hrayI
  have hrayR : (w.get jR).switchWalls = true := by
    rcases ori with ⟨_, rfl, _⟩ | ⟨rfl, _⟩
    · exact hrayI
    · exact hrayJ
  have hyV : InVisit jL jR y := by
    rcases ori with ⟨_, _, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _, _⟩
    · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
    · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  have hvV : InVisit jL jR v := by
    rcases ori with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
    · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
    · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  have hexit : ∀ ⦃k a b⦄, Ends k a b → InVisit jL jR a → ¬ InVisit jL jR b →
      (k = j ∧ a = y ∧ b = x) ∨ (k = i ∧ a = v ∧ b = u) := by
    intro k a b ek ha hb
    have hcases := inVisit_exit_boundary lt ek ha hb
    rcases ori with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hcases
    · exact hcases.symm
  have hjump : ∀ ⦃k a b⦄, Ends k a b → ¬ InVisit jL jR a → ¬ InVisit jL jR b →
      visitShade s jL jR (wallAt s false a) + visitShade s jL jR (wallAt s false b) =
        splitBit s k j + splitBit s k i := by
    intro k a b ek ha hb
    rw [visitShade_jump lt hrayL hrayR ek ha hb false false]
    rcases ori with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rfl
    · exact add_comm _ _
  have honFlank_of_shade : ∀ ⦃a⦄, ¬ InVisit jL jR a →
      visitShade s jL jR (wallAt s false a) = 1 → OnFlank s x y a := by
    intro a ha hsh
    rw [visitShade_eq_inner_sum ha false] at hsh
    have hne : (∑ c ∈ visitCols jL jR, if Inner s a c then (1 : ZMod 2) else 0) ≠ 0 := by
      rw [hsh]; decide
    obtain ⟨c, hc, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hac : Inner s a c := by
      by_contra hno
      exact hterm (by simp [hno])
    exact onFlank_of_inner_nv hac (flank (Finset.mem_filter.mp hc).2)
  have hshade_zero : ∀ ⦃a⦄, ¬ OnFlank s x y a →
      visitShade s jL jR (wallAt s false a) = 0 := by
    intro a hna
    have haV : ¬ InVisit jL jR a := fun hv => hna (flank hv)
    by_contra hne
    exact hna (honFlank_of_shade haV (zmod2_eq_one_of_ne_zero_nv hne))
  let A : Column w → Prop := fun c =>
    InVisit jL jR c ∨ visitShade s jL jR (wallAt s false c) = 1
  have hflank : ∀ ⦃a : Column w⦄, A a → OnFlank s x y a := by
    intro a ma
    by_cases haV : InVisit jL jR a
    · exact flank haV
    · exact honFlank_of_shade haV (ma.resolve_left haV)
  have hfixed : ¬ A x := fun mx => not_onFlank_of_under_nv ej (.inl rfl) (hflank mx)
  have hmoving : A y := .inl hyV
  have hbridge : ∀ ⦃k : Fin w.length⦄ ⦃u' v' : Column w⦄, Ends k u' v' → ¬ A u' → A v' →
      k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧
        Under s u' x ∧ Under s v' y := by
    intro k u' v' ek nu mv
    have nuV : ¬ InVisit jL jR u' := fun hu => nu (.inl hu)
    have nshU : visitShade s jL jR (wallAt s false u') ≠ 1 := fun hs => nu (.inr hs)
    by_cases mvV : InVisit jL jR v'
    · rcases hexit ek.reverse mvV nuV with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, hrayJ, .inl rfl, .inl rfl⟩
      · exact ⟨ij.2.2.1, hrayI, .inr ux, .inr vy⟩
    · have hshV : visitShade s jL jR (wallAt s false v') = 1 := mv.resolve_left mvV
      have hbits : splitBit s k j + splitBit s k i = 1 := by
        rw [← hjump ek.reverse mvV nuV]
        exact zmod2_add_eq_one_of_ne_nv hshV nshU
      have ⟨hsp, _⟩ := (splitBit_add_eq_one_iff ij).mp hbits
      have ⟨hvy', hux'⟩ := split_orient_nv ej ek.reverse hsp (hflank mv)
      exact ⟨hsp.2.2.1, hsp.1, .inr hux', .inr hvy'⟩
  have hcovers : ∀ (d : Bool) ⦃a⦄, StrictFanContact s j x y a → Flank s d v a → A a := by
    intro d a ⟨_, k, u', spk, ek, u'x⟩ hfl
    by_cases haV : InVisit jL jR a
    · exact .inl haV
    · right
      have hnu'F : ¬ OnFlank s x y u' := not_onFlank_of_under_nv ej (.inr u'x)
      have hu'V : ¬ InVisit jL jR u' := fun hu => hnu'F (flank hu)
      have hnki : ¬ Split s k i := by
        intro spki
        have one := spki.one_in ei.reverse
        have hdisj : Inner s u' v ∨ Inner s a v := by
          rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact one
          · exact one.symm
        rcases hdisj with hu'v | hav
        · exact hnu'F (onFlank_of_inner_nv hu'v (flank hvV))
        · exact not_inner_of_flank_nv hfl hav
      have hj := hjump ek.reverse haV hu'V
      rw [hshade_zero hnu'F, add_zero, (splitBit_add_eq_one_iff ij).mpr ⟨spk, hnki⟩] at hj
      exact hj
  exact ⟨A, ⟨ej, hrayJ, hfixed, hmoving, hflank, hbridge⟩, fun _ hc => .inl hc, hcovers⟩

/-- At a deepest fork `j`, no visit between `j` and any split descendant `i`
(terminal or nonterminal) can remain wholly on `y`'s flank of `x`. -/
theorem DeepFork.no_nested_visit (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (ei : Ends i u v) (ij : Split s i j)
    (vy : Inner s v y) (ux : Inner s u x) (lt : jL.val < jR.val)
    (ori : (j = jL ∧ i = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
           (j = jR ∧ i = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc))
    (flank : ∀ ⦃a⦄, InVisit jL jR a → OnFlank s x y a) : False := by
  obtain ⟨A, pfan, sub, covers⟩ := nestedPartialFan ej ei ij vy ux lt ori flank
  have cv : StrictFanContact s j x y v := ⟨vy, i, u, ij, ei, ux⟩
  obtain ⟨d, a, ca, hfl⟩ := fork.other_contact ej cv
  obtain ⟨B, ba, ny, closed, side⟩ :=
    partialFan_side_selection pfan ej ei ij vy ux lt ori sub d (covers d)
  exact (pfan.slice_of_side fork cv ba ny closed side).impossible minim ((side ca).mpr hfl)

/-- For any split descendant `i` of a deepest fork `j` with `i < j` (terminal or
nonterminal), there is a column strictly between `i` and `j` off `j.castSucc`'s
flank of `j.succ`. -/
theorem DeepFork.left_split_obstruction (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : i.val < j.val) (ij : Split s i j) :
    ∃ a, InVisit i j a ∧ ¬ OnFlank s j.succ j.castSucc a := by
  by_contra no
  have hflank : ∀ ⦃a⦄, InVisit i j a → OnFlank s j.succ j.castSucc a :=
    fun a ha => by_contra fun na => no ⟨a, ha, na⟩
  have hvV : InVisit i j i.succ :=
    ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  have hnot : ¬ Inner s i.succ j.succ := fun inn =>
    not_onFlank_of_under_nv (.inr ⟨rfl, rfl⟩ : Ends j j.succ j.castSucc) (.inr inn) (hflank hvV)
  rcases ij.2.2.2 with ⟨_, h2⟩ | ⟨ux, vy⟩
  · exact hnot h2
  · exact fork.no_nested_visit minim (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) ij vy ux lt
      (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hflank

/-- Mirror of `DeepFork.left_split_obstruction`: for any split descendant `i` of
a deepest fork `j` with `j < i` (terminal or nonterminal), there is a column
strictly between `j` and `i` off `j.succ`'s flank of `j.castSucc`. -/
theorem DeepFork.right_split_obstruction (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : j.val < i.val) (ij : Split s i j) :
    ∃ a, InVisit j i a ∧ ¬ OnFlank s j.castSucc j.succ a := by
  by_contra no
  have hflank : ∀ ⦃a⦄, InVisit j i a → OnFlank s j.castSucc j.succ a :=
    fun a ha => by_contra fun na => no ⟨a, ha, na⟩
  have hvV : InVisit j i i.castSucc :=
    ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  have hnot : ¬ Inner s i.castSucc j.castSucc := fun inn =>
    not_onFlank_of_under_nv (.inl ⟨rfl, rfl⟩ : Ends j j.castSucc j.succ) (.inr inn) (hflank hvV)
  rcases ij.2.2.2 with ⟨h1, _⟩ | ⟨vy, ux⟩
  · exact hnot h1
  · exact fork.no_nested_visit minim (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) ij vy ux lt
      (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hflank

end MapFolding.RayDiagram.Sweep.Packed
