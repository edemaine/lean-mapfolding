import MapFolding.PackedIntervalShade
import MapFolding.PackedStrictEscape

/-! Zone-free flank visits between two rays `jL < jR`.

Suppose `jL < jR` are two rays where one boundary `i` is terminal, every column
of the visit `V = [jL.succ, jR.castSucc]` lies on `y`'s flank of `x` (where
`Ends j x y`), and the exterior endpoint `u` of `i` does not lie on that flank.
Using the zone-free jump formula `visitShade_jump`:
1. If `Split s i j`, then `V` together with all outside columns of odd
   `visitShade s jL jR` forms a `FanCut s j x y A` containing `V`.
2. If `¬ Split s i j`, then the outside columns of odd `visitShade s jL jR`
   form a `StrictFanCut s j x y A`.
3. Consequently, in a `FewestSplits` stack, if any ray `k` splits across `j`,
   then `Split s i j` must hold. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m jL jR : Fin w.length}

/-- A zone-free visit between two rays `jL < jR`, where one boundary `i` is
terminal, every column in `InVisit jL jR` lies on `y`'s flank of `x` (for
`Ends j x y`), and `i`'s outside endpoint `u` lies off that flank. -/
structure FlankVisit (s : TunnelWallOrder first w.get)
    (jL jR j i : Fin w.length) (x y u v : Column w) : Prop where
  lt : jL.val < jR.val
  ray : (w.get j).switchWalls = true
  term : TerminalRay s i
  endsJ : Ends j x y
  endsI : Ends i u v
  orient : (j = jL ∧ i = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
           (j = jR ∧ i = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc)
  flank : ∀ ⦃a : Column w⦄, InVisit jL jR a → OnFlank s x y a
  out : ¬ OnFlank s x y u

namespace FlankVisit

private instance decidableInnerFV (s : TunnelWallOrder first w.get) (a b : Column w) :
    Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

private theorem zmod2_add_eq_one_of_ne {p q : ZMod 2} (hp : p = 1) (hq : q ≠ 1) :
    p + q = 1 := by
  revert p q hp hq
  decide

private theorem zmod2_eq_one_of_ne_zero {p : ZMod 2} (hp : p ≠ 0) : p = 1 := by
  revert p hp
  decide

private theorem splitBit_eq_one_iff : splitBit s k j = 1 ↔ Split s k j := by
  unfold splitBit
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Construct a `FlankVisit` when `j < i`. -/
theorem of_left (lt : j.val < i.val) (ray : (w.get j).switchWalls = true)
    (term : TerminalRay s i)
    (flank : ∀ ⦃a : Column w⦄, InVisit j i a → OnFlank s j.castSucc j.succ a)
    (out : ¬ OnFlank s j.castSucc j.succ i.succ) :
    FlankVisit s j i j i j.castSucc j.succ i.succ i.castSucc :=
  ⟨lt, ray, term, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
   flank, out⟩

/-- Construct a `FlankVisit` when `i < j`. -/
theorem of_right (lt : i.val < j.val) (ray : (w.get j).switchWalls = true)
    (term : TerminalRay s i)
    (flank : ∀ ⦃a : Column w⦄, InVisit i j a → OnFlank s j.succ j.castSucc a)
    (out : ¬ OnFlank s j.succ j.castSucc i.castSucc) :
    FlankVisit s i j j i j.succ j.castSucc i.castSucc i.succ :=
  ⟨lt, ray, term, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
   flank, out⟩

theorem y_in (h : FlankVisit s jL jR j i x y u v) : InVisit jL jR y := by
  have lt := h.lt
  rcases h.orient with ⟨_, _, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _, _⟩
  · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩

theorem v_in (h : FlankVisit s jL jR j i x y u v) : InVisit jL jR v := by
  have lt := h.lt
  rcases h.orient with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
  · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩

theorem ray_left (h : FlankVisit s jL jR j i x y u v) : (w.get jL).switchWalls = true := by
  rcases h.orient with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
  · exact h.ray
  · exact h.term.1

theorem ray_right (h : FlankVisit s jL jR j i x y u v) : (w.get jR).switchWalls = true := by
  rcases h.orient with ⟨_, rfl, _⟩ | ⟨rfl, _⟩
  · exact h.term.1
  · exact h.ray

private theorem not_onFlank_of_under (h : FlankVisit s jL jR j i x y u v)
    (ax : Under s a x) : ¬ OnFlank s x y a := by
  intro hf
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s h.endsJ.different false false
  have oa : wallAt s false a < wallAt s true a := s.ordered a
  rcases lt_or_gt_of_ne wne with lt | lt
  · exact Nat.lt_asymm oa (Nat.lt_of_le_of_lt (ax.bounds true).2 (hf.1 lt))
  · exact Nat.lt_asymm oa (Nat.lt_of_lt_of_le (hf.2 lt) (ax.bounds false).1)

private theorem onFlank_of_inner (ac : Inner s a c) (hc : OnFlank s x y c) :
    OnFlank s x y a :=
  ⟨fun lt => Nat.lt_trans (hc.1 lt) ac.1, fun lt => Nat.lt_trans ac.2 (hc.2 lt)⟩

private theorem onFlank_of_shade_one (h : FlankVisit s jL jR j i x y u v)
    (ha : ¬ InVisit jL jR a) (hsh : visitShade s jL jR (wallAt s false a) = 1) :
    OnFlank s x y a := by
  rw [visitShade_eq_inner_sum ha false] at hsh
  have hne : (∑ c ∈ visitCols jL jR, if Inner s a c then (1 : ZMod 2) else 0) ≠ 0 := by
    rw [hsh]; decide
  obtain ⟨c, hc, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hac : Inner s a c := by
    by_contra hno
    exact hterm (by simp [hno])
  exact onFlank_of_inner hac (h.flank (Finset.mem_filter.mp hc).2)

private theorem shade_eq_zero_of_not_onFlank (h : FlankVisit s jL jR j i x y u v)
    (ha : ¬ OnFlank s x y a) : visitShade s jL jR (wallAt s false a) = 0 := by
  have haV : ¬ InVisit jL jR a := fun hv => ha (h.flank hv)
  by_contra hne
  exact ha (h.onFlank_of_shade_one haV (zmod2_eq_one_of_ne_zero hne))

private theorem shade_jump (h : FlankVisit s jL jR j i x y u v)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a) (hb : ¬ InVisit jL jR b) :
    visitShade s jL jR (wallAt s false a) + visitShade s jL jR (wallAt s false b) =
      splitBit s k j := by
  rw [visitShade_jump h.lt h.ray_left h.ray_right e ha hb false false]
  rcases h.orient with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · rw [splitBit_eq_zero_of_not_split (h.term.2 k), add_zero]
  · rw [splitBit_eq_zero_of_not_split (h.term.2 k), zero_add]

private theorem inVisit_exit_cases (h : FlankVisit s jL jR j i x y u v)
    (e : Ends k a b) (ha : InVisit jL jR a) (hb : ¬ InVisit jL jR b) :
    (k = j ∧ a = y ∧ b = x) ∨ (k = i ∧ a = v ∧ b = u) := by
  have hcases := inVisit_exit_boundary h.lt e ha hb
  rcases h.orient with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hcases
  · exact hcases.symm

private theorem inner_ends_of_split (h : FlankVisit s jL jR j i x y u v)
    (sp : Split s i j) : Inner s v y ∧ Inner s u x := by
  have not_vx : ¬ Inner s v x := fun inn =>
    h.not_onFlank_of_under (.inr inn) (h.flank h.v_in)
  rcases sp.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h.endsJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h.endsI with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact ⟨h2, h1⟩ | exact ⟨h1, h2⟩ | exact (not_vx h1).elim |
                    exact (not_vx h2).elim

private theorem split_orient (h : FlankVisit s jL jR j i x y u v)
    (e : Ends k a b) (sp : Split s k j) (fa : OnFlank s x y a) :
    Inner s a y ∧ Inner s b x := by
  have pair : (Inner s a x ∧ Inner s b y) ∨ (Inner s a y ∧ Inner s b x) := by
    rcases h.endsJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sp.2.2.2
      · exact sp.2.2.2.symm.imp And.symm And.symm
    · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sp.2.2.2.symm
      · exact sp.2.2.2.imp And.symm And.symm
  rcases pair with ⟨ax, _⟩ | ⟨ay, bx⟩
  · exact (h.not_onFlank_of_under (.inr ax) fa).elim
  · exact ⟨ay, bx⟩

/-- When `Split s i j`, the visit `V` together with all outside columns of odd
`visitShade s jL jR` forms a `FanCut s j x y A` containing `InVisit jL jR`. -/
theorem fanCut (h : FlankVisit s jL jR j i x y u v) (sp : Split s i j) :
    ∃ A, FanCut s j x y A ∧ (∀ ⦃c⦄, InVisit jL jR c → A c) := by
  let A : Column w → Prop := fun c =>
    InVisit jL jR c ∨ visitShade s jL jR (wallAt s false c) = 1
  have hflank : ∀ ⦃a : Column w⦄, A a → OnFlank s x y a := by
    intro a ma
    by_cases haV : InVisit jL jR a
    · exact h.flank haV
    · exact h.onFlank_of_shade_one haV (ma.resolve_left haV)
  have hfixed : ¬ A x := fun mx => h.not_onFlank_of_under (.inl rfl) (hflank mx)
  have hmoving : A y := .inl h.y_in
  have hbridge : ∀ ⦃k : Fin w.length⦄ ⦃u' v' : Column w⦄, Ends k u' v' → ¬ A u' → A v' →
      k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧
        Under s u' x ∧ Under s v' y := by
    intro k u' v' ek nu mv
    have nuV : ¬ InVisit jL jR u' := fun hu => nu (.inl hu)
    have nshU : visitShade s jL jR (wallAt s false u') ≠ 1 := fun hs => nu (.inr hs)
    by_cases mvV : InVisit jL jR v'
    · rcases h.inVisit_exit_cases ek.reverse mvV nuV with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, h.ray, .inl rfl, .inl rfl⟩
      · have ⟨hvy, hux⟩ := h.inner_ends_of_split sp
        exact ⟨sp.2.2.1, sp.1, .inr hux, .inr hvy⟩
    · have hshV : visitShade s jL jR (wallAt s false v') = 1 := mv.resolve_left mvV
      have hsp : Split s k j := by
        rw [← splitBit_eq_one_iff, ← h.shade_jump ek.reverse mvV nuV]
        exact zmod2_add_eq_one_of_ne hshV nshU
      have ⟨hvy, hux⟩ := h.split_orient ek.reverse hsp (hflank mv)
      exact ⟨hsp.2.2.1, hsp.1, .inr hux, .inr hvy⟩
  have hsplit : ∀ ⦃k : Fin w.length⦄, Split s k j → (A k.castSucc ↔ ¬ A k.succ) := by
    intro k spk
    have mk : ∀ {a b : Column w}, Ends k a b → Inner s a y → Inner s b x → A a ∧ ¬ A b := by
      intro a b ek _ hbx
      have hnbF : ¬ OnFlank s x y b := h.not_onFlank_of_under (.inr hbx)
      have hnb : ¬ A b := fun mb => hnbF (hflank mb)
      have hbV : ¬ InVisit jL jR b := fun hv => hnb (.inl hv)
      refine ⟨?_, hnb⟩
      by_cases haV : InVisit jL jR a
      · exact .inl haV
      · right
        have hj := h.shade_jump ek haV hbV
        rw [h.shade_eq_zero_of_not_onFlank hnbF, add_zero, splitBit_eq_one_iff.mpr spk] at hj
        exact hj
    have pair : (Inner s k.castSucc x ∧ Inner s k.succ y) ∨
        (Inner s k.castSucc y ∧ Inner s k.succ x) := by
      rcases h.endsJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact spk.2.2.2
      · exact spk.2.2.2.symm
    rcases pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨m2, n1⟩ := mk (.inr ⟨rfl, rfl⟩) h2 h1
      exact iff_of_false n1 (not_not.mpr m2)
    · obtain ⟨m1, n2⟩ := mk (.inl ⟨rfl, rfl⟩) h1 h2
      exact iff_of_true m1 n2
  exact ⟨A, ⟨h.endsJ, h.ray, hfixed, hmoving, hflank, hbridge, hsplit⟩, fun _ hc => .inl hc⟩

/-- When `¬ Split s i j`, the columns outside `InVisit jL jR` of odd
`visitShade s jL jR` form a `StrictFanCut s j x y A`. -/
theorem strictFanCut (h : FlankVisit s jL jR j i x y u v) (no : ¬ Split s i j) :
    ∃ A, StrictFanCut s j x y A := by
  let A : Column w → Prop := fun c =>
    ¬ InVisit jL jR c ∧ visitShade s jL jR (wallAt s false c) = 1
  have hflank : ∀ ⦃a : Column w⦄, A a → OnFlank s x y a :=
    fun _ ma => h.onFlank_of_shade_one ma.1 ma.2
  have hfixed : ¬ A x := fun mx => h.not_onFlank_of_under (.inl rfl) (hflank mx)
  have hfixed_y : ¬ A y := fun my => my.1 h.y_in
  have hbridge : ∀ ⦃k : Fin w.length⦄ ⦃u' v' : Column w⦄, Ends k u' v' → ¬ A u' → A v' →
      k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧
        Inner s u' x ∧ Inner s v' y := by
    intro k u' v' ek nu mv
    have nuV : ¬ InVisit jL jR u' := by
      intro huV
      rcases h.inVisit_exit_cases ek huV mv.1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact h.not_onFlank_of_under (.inl rfl) (hflank mv)
      · exact h.out (hflank mv)
    have nshU : visitShade s jL jR (wallAt s false u') ≠ 1 := fun hs => nu ⟨nuV, hs⟩
    have hsp : Split s k j := by
      rw [← splitBit_eq_one_iff, ← h.shade_jump ek.reverse mv.1 nuV]
      exact zmod2_add_eq_one_of_ne mv.2 nshU
    have ⟨hvy, hux⟩ := h.split_orient ek.reverse hsp (hflank mv)
    exact ⟨hsp.2.2.1, hsp.1, hux, hvy⟩
  have hsplit : ∀ ⦃k : Fin w.length⦄, Split s k j → (A k.castSucc ↔ ¬ A k.succ) := by
    intro k spk
    have mk : ∀ {a b : Column w}, Ends k a b → Inner s a y → Inner s b x → A a ∧ ¬ A b := by
      intro a b ek hay hbx
      have hnbF : ¬ OnFlank s x y b := h.not_onFlank_of_under (.inr hbx)
      have hnb : ¬ A b := fun mb => hnbF (hflank mb)
      have hbV : ¬ InVisit jL jR b := fun hv => hnbF (h.flank hv)
      have haV : ¬ InVisit jL jR a := by
        intro haV
        rcases h.inVisit_exit_cases ek haV hbV with ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩
        · exact Nat.lt_irrefl _ hay.1
        · exact no spk
      have hj := h.shade_jump ek haV hbV
      rw [h.shade_eq_zero_of_not_onFlank hnbF, add_zero, splitBit_eq_one_iff.mpr spk] at hj
      exact ⟨⟨haV, hj⟩, hnb⟩
    have pair : (Inner s k.castSucc x ∧ Inner s k.succ y) ∨
        (Inner s k.castSucc y ∧ Inner s k.succ x) := by
      rcases h.endsJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact spk.2.2.2
      · exact spk.2.2.2.symm
    rcases pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨m2, n1⟩ := mk (.inr ⟨rfl, rfl⟩) h2 h1
      exact iff_of_false n1 (not_not.mpr m2)
    · obtain ⟨m1, n2⟩ := mk (.inl ⟨rfl, rfl⟩) h1 h2
      exact iff_of_true m1 n2
  exact ⟨A, ⟨h.endsJ, h.ray, hfixed, hfixed_y, hflank, hbridge, hsplit⟩⟩

/-- In a `FewestSplits` stack, if any ray `k` splits across `j` in a
`FlankVisit`, then the terminal boundary `i` must itself split across `j`. -/
theorem split (h : FlankVisit s jL jR j i x y u v) (minim : FewestSplits s)
    (kj : Split s k j) : Split s i j := by
  by_contra no
  obtain ⟨A, sf⟩ := h.strictFanCut no
  exact sf.impossible minim kj

/-- In a `FewestSplits` stack, if `Split s i j` in a `FlankVisit`, then `j`
cannot split across any ray `m`. -/
theorem not_split (h : FlankVisit s jL jR j i x y u v) (minim : FewestSplits s)
    (sp : Split s i j) (m : Fin w.length) : ¬ Split s j m := by
  obtain ⟨_, fc, _⟩ := h.fanCut sp
  exact fc.not_split minim m

/-- In a `FewestSplits` stack, if `¬ Split s i j` in a `FlankVisit`, then `j`
is a `TerminalRay`. -/
theorem terminal (h : FlankVisit s jL jR j i x y u v) (minim : FewestSplits s)
    (no : ¬ Split s i j) : TerminalRay s j :=
  ⟨h.ray, fun _ kj => no (h.split minim kj)⟩

end FlankVisit

end MapFolding.RayDiagram.Sweep.Packed
