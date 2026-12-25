import MapFolding.PackedStrictEscape
import MapFolding.PackedReturnShade

/-! Selecting one flank of an inner split contact `v` inside a `FanCut` region `A`
using the strand shade of a visit `[jL.succ, jR.castSucc]` between `j` and `i`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k jL jR : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

/-- A fan cut relaxed to omit `split_cross`, allowing some split descendants
under `y` to remain outside `A`. -/
structure PartialFan (s : TunnelWallOrder first w.get) (j : Fin w.length)
    (x y : Column w) (A : Column w → Prop) : Prop where
  step : Ends j x y
  ray : (w.get j).switchWalls = true
  fixed : ¬ A x
  moving : A y
  flank : ∀ ⦃a : Column w⦄, A a → OnFlank s x y a
  bridge : ∀ ⦃k : Fin w.length⦄ ⦃u v : Column w⦄, Ends k u v → ¬ A u → A v →
    k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧ Under s u x ∧ Under s v y

theorem FanCut.partialFan (h : FanCut s j x y A) : PartialFan s j x y A :=
  ⟨h.step, h.ray, h.fixed, h.moving, h.flank, h.bridge⟩

namespace PartialFan

theorem wall_xy_ne (h : PartialFan s j x y A) : wallAt s false x ≠ wallAt s false y :=
  wall_diff s h.step.different false false

theorem not_mem_of_under (h : PartialFan s j x y A) (ux : Under s u x) : ¬ A u := by
  intro mu
  have ou := s.ordered u
  have b1 := (ux.bounds false).1
  have b2 := (ux.bounds true).2
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · have := (h.flank mu).1 lt
    simp only [wallAt, Fin.lt_def] at ou b2 this
    omega
  · have := (h.flank mu).2 lt
    simp only [wallAt, depth, Fin.lt_def] at ou b1 this
    omega

end PartialFan

private instance decidableBetweenWallsFS (u v t : Nat) : Decidable (BetweenWalls u v t) := by
  unfold BetweenWalls
  infer_instance

private theorem zmod2_eq_of_add_eq_zero_fs {u v : ZMod 2} (h : u + v = 0) : u = v := by
  revert u v h; decide

private theorem visitCols_card (lt : jL.val < jR.val) :
    (visitCols jL jR).card = jR.val - jL.val := by
  rw [← Finset.card_range (jR.val - jL.val)]
  refine Finset.card_nbij (fun c => c.val - jL.succ.val) ?_ ?_ ?_
  · intro c hc
    have hin := (Finset.mem_filter.mp hc).2
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at hin
    simp only [Finset.mem_coe, Finset.mem_range, Fin.val_succ]
    omega
  · intro c1 hc1 c2 hc2 eq
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at h1 h2
    apply Fin.ext
    simp only [Fin.val_succ] at eq
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    have hlt : jL.val + 1 + m < w.length + 1 := by have := jR.isLt; omega
    refine ⟨⟨jL.val + 1 + m, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, visitCols, Finset.mem_filter, Finset.mem_univ, true_and,
        InVisit, Fin.val_succ, Fin.val_castSucc]
      omega
    · simp only [Fin.val_succ]; omega

private theorem shade_add_eq_between (ha : ¬ InVisit jL jR a) (hb : ¬ InVisit jL jR b)
    (t f1 f2 : Bool) :
    shade s (visitCols jL jR) t (wallAt s f1 a) + shade s (visitCols jL jR) t (wallAt s f2 b) =
      ∑ c ∈ visitCols jL jR,
        if BetweenWalls (wallAt s f1 a) (wallAt s f2 b) (strandWall s t c) then (1 : ZMod 2) else 0 := by
  unfold shade
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hin : InVisit jL jR c := (Finset.mem_filter.mp hc).2
  have hca : c ≠ a := fun eq => ha (eq ▸ hin)
  have hcb : c ≠ b := fun eq => hb (eq ▸ hin)
  exact lt_add_lt_eq_between_left (wall_diff s hca _ f1) (wall_diff s hcb _ f2)

private theorem not_between_of_flank (fan : PartialFan s j x y A)
    (ma : A a) (mb : A b) (ux : Under s u x) (fa fb fu : Bool) :
    ¬ BetweenWalls (wallAt s fa a) (wallAt s fb b) (wallAt s fu u) := by
  have oa := s.ordered a
  have ob := s.ordered b
  have bu := ux.bounds fu
  rcases lt_or_gt_of_ne fan.wall_xy_ne with lt | lt
  · have ha := (fan.flank ma).1 lt
    have hb := (fan.flank mb).1 lt
    cases fa <;> cases fb <;>
      simp only [BetweenWalls, wallAt, depth, Fin.lt_def] at oa ob bu ha hb ⊢ <;> omega
  · have ha := (fan.flank ma).2 lt
    have hb := (fan.flank mb).2 lt
    cases fa <;> cases fb <;>
      simp only [BetweenWalls, wallAt, depth, Fin.lt_def] at oa ob bu ha hb ⊢ <;> omega

private theorem wall_lt_under_x_iff (fan : PartialFan s j x y A)
    (mc : A c) (ux : Under s u x) (fc fu : Bool) :
    (wallAt s fc c < wallAt s fu u) ↔ (wallAt s false y < wallAt s false x) := by
  have oc := s.ordered c
  have bu := ux.bounds fu
  rcases lt_or_gt_of_ne fan.wall_xy_ne with lt | lt
  · have hc := (fan.flank mc).1 lt
    cases fc <;> simp only [wallAt, depth, Fin.lt_def] at oc bu hc lt ⊢ <;> constructor <;> omega
  · have hc := (fan.flank mc).2 lt
    cases fc <;> simp only [wallAt, depth, Fin.lt_def] at oc bu hc lt ⊢ <;> constructor <;> omega

private theorem shade_under_x_eq_zero (fan : PartialFan s j x y A)
    (lt : jL.val < jR.val) (page : jL.val % 2 = jR.val % 2)
    (sub : ∀ ⦃c⦄, InVisit jL jR c → A c)
    (ux : Under s u x) (t fu : Bool) :
    shade s (visitCols jL jR) t (wallAt s fu u) = 0 := by
  unfold shade
  rcases lt_or_gt_of_ne fan.wall_xy_ne with hxy | hyx
  · refine Finset.sum_eq_zero fun c hc => ?_
    have mc : A c := sub (Finset.mem_filter.mp hc).2
    have hnot : ¬ strandWall s t c < wallAt s fu u := by
      rw [strandWall, wall_lt_under_x_iff fan mc ux _ fu]
      omega
    simp [hnot]
  · have hcongr : ∑ c ∈ visitCols jL jR, (if strandWall s t c < wallAt s fu u then (1 : ZMod 2) else 0) =
        ∑ _c ∈ visitCols jL jR, (1 : ZMod 2) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have mc : A c := sub (Finset.mem_filter.mp hc).2
      have hlt : strandWall s t c < wallAt s fu u :=
        (wall_lt_under_x_iff fan mc ux _ fu).mpr hyx
      simp [hlt]
    rw [hcongr, Finset.sum_const, nsmul_one, visitCols_card lt, ← ZMod.natCast_mod _ 2]
    have heven : (jR.val - jL.val) % 2 = 0 := by omega
    rw [heven]
    rfl

theorem partialFan_side_selection (fan : PartialFan s j x y A) (ej : Ends j x y)
    (ei : Ends i u v) (ij : Split s i j) (vy : Inner s v y) (ux : Inner s u x)
    (lt : jL.val < jR.val)
    (ori : (j = jL ∧ i = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
           (j = jR ∧ i = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc))
    (sub : ∀ ⦃c⦄, InVisit jL jR c → A c) (d : Bool)
    (covers : ∀ ⦃a⦄, StrictFanContact s j x y a → Flank s d v a → A a) :
    ∃ B : Column w → Prop, (∀ ⦃a⦄, B a → A a) ∧ ¬ B y ∧
      (∀ ⦃k a b⦄, Ends k a b → B a → A b → B b) ∧
      (∀ ⦃a⦄, StrictFanContact s j x y a → (B a ↔ Flank s d v a)) := by
  have hpage : jL.val % 2 = jR.val % 2 := by
    have hp := ij.2.2.1
    rcases ori with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact hp.symm
    · exact hp
  have hjpage : j.val % 2 = jL.val % 2 := by
    rcases ori with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · exact hpage.symm
  have hyV : InVisit jL jR y := by
    rcases ori with ⟨_, _, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _, _⟩
    · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
    · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  have hvV : InVisit jL jR v := by
    rcases ori with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
    · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
    · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  have hnotAx : ¬ A x := fan.fixed
  have hnotAu : ¬ A u := fan.not_mem_of_under (.inr ux)
  have hexit_cases : ∀ ⦃k a b⦄, Ends k a b → InVisit jL jR a → ¬ InVisit jL jR b →
      (k = j ∧ a = y ∧ b = x) ∨ (k = i ∧ a = v ∧ b = u) := by
    intro k a b ek ha hb
    have h := inVisit_exit_boundary lt ek ha hb
    rcases ori with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact h
    · exact h.symm
  let target : Bool → ZMod 2 := fun t =>
    (if tunnelPhase t w.get y = false then (1 : ZMod 2) else 0) + (if d then 1 else 0)
  let B : Column w → Prop := fun a =>
    A a ∧ ¬ InVisit jL jR a ∧
      ∀ t f : Bool, shade s (visitCols jL jR) t (wallAt s f a) = target t
  refine ⟨B, fun _ h => h.1, fun h => h.2.1 hyV, ?_, ?_⟩
  · -- Closure of `B` under steps internal to `A`
    intro k a b ek ⟨ma, haV, hsh⟩ mb
    have hbV : ¬ InVisit jL jR b := by
      intro hb
      rcases hexit_cases ek.reverse hb haV with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hnotAx ma
      · exact hnotAu ma
    refine ⟨mb, hbV, ?_⟩
    intro t f
    let f' := f ^^ (w.get k).switchWalls
    have hstep : shade s (visitCols jL jR) t (wallAt s f' a) =
        shade s (visitCols jL jR) t (wallAt s (f' ^^ (w.get k).switchWalls) b) := by
      apply zmod2_eq_of_add_eq_zero_fs
      rw [shade_add_eq_between haV hbV t f' (f' ^^ (w.get k).switchWalls),
          strand_between_sum lt ek haV hbV t f']
      have hkj : k ≠ j := by
        rintro rfl
        rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | exact hnotAx ma | exact hnotAx mb
      have hki : k ≠ i := by
        rintro rfl
        rcases ei with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | exact hnotAu ma | exact hnotAu mb
      have hnoY : k.val % 2 = j.val % 2 →
          ¬ BetweenWalls (wallAt s f' a) (wallAt s (f' ^^ (w.get k).switchWalls) b)
            (strandWall s t y) := by
        intro hp hbt
        have hbt' := (ek.between ej.reverse hkj hp f' (tunnelPhase t w.get y)).mp hbt
        exact not_between_of_flank fan ma mb (.inl rfl) f' _ _ hbt'
      have hnoV : k.val % 2 = i.val % 2 →
          ¬ BetweenWalls (wallAt s f' a) (wallAt s (f' ^^ (w.get k).switchWalls) b)
            (strandWall s t v) := by
        intro hp hbt
        have hbt' := (ek.between ei.reverse hki hp f' (tunnelPhase t w.get v)).mp hbt
        exact not_between_of_flank fan ma mb (.inr ux) f' _ _ hbt'
      rcases ori with ⟨rfl, rfl, _, rfl, rfl, _⟩ | ⟨rfl, rfl, _, rfl, rfl, _⟩
      · by_cases h1 : k.val % 2 = j.val % 2
        · have h2 : k.val % 2 = i.val % 2 := h1.trans hpage
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (hnoY h1), ite_eq_right (hnoV h2)]
          rfl
        · have h2 : k.val % 2 ≠ i.val % 2 := fun eq => h1 (eq.trans hpage.symm)
          rw [ite_eq_right h1, ite_eq_right h2]
          rfl
      · by_cases h1 : k.val % 2 = i.val % 2
        · have h2 : k.val % 2 = j.val % 2 := h1.trans hpage
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (hnoV h1), ite_eq_right (hnoY h2)]
          rfl
        · have h2 : k.val % 2 ≠ j.val % 2 := fun eq => h1 (eq.trans hpage.symm)
          rw [ite_eq_right h1, ite_eq_right h2]
          rfl
    have hf : (f' ^^ (w.get k).switchWalls) = f := by
      simp only [f', Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [hf] at hstep
    rw [← hstep]
    exact hsh t f'
  · -- Equivalence `B a ↔ Flank s d v a` on `StrictFanContact s j x y a`
    intro a ca
    rcases ca with ⟨ay, k, u', spk, ek, u'x⟩
    have hnotAu' : ¬ A u' := fan.not_mem_of_under (.inr u'x)
    by_cases hav : a = v
    · subst a
      constructor
      · intro hB
        exact (hB.2.1 hvV).elim
      · intro hfl
        exact (hfl.apart.ne rfl).elim
    · have haV : ¬ InVisit jL jR a := by
        intro ha
        have hu'V : ¬ InVisit jL jR u' := fun hu' => hnotAu' (sub hu')
        rcases hexit_cases ek.reverse ha hu'V with ⟨_, hay, _⟩ | ⟨_, h, _⟩
        · exact ay.asymm (hay ▸ ay)
        · exact hav h
      have hu'V : ¬ InVisit jL jR u' := fun hu' => hnotAu' (sub hu')
      -- Exact formula for `shade s (visitCols jL jR) t (wallAt s f a)`
      have hshade_eq : ∀ t f : Bool,
          shade s (visitCols jL jR) t (wallAt s f a) =
            (if tunnelPhase t w.get y = false then (1 : ZMod 2) else 0) +
            (if strandWall s t v < wallAt s f a then (1 : ZMod 2) else 0) := by
        intro t f
        have h0 : shade s (visitCols jL jR) t (wallAt s (f ^^ (w.get k).switchWalls) u') = 0 :=
          shade_under_x_eq_zero fan lt hpage sub (.inr u'x) t _
        have hsum := shade_add_eq_between (s := s) haV hu'V t f (f ^^ (w.get k).switchWalls)
        rw [h0, add_zero, strand_between_sum lt ek.reverse haV hu'V t f] at hsum
        have hkL : k.val % 2 = jL.val % 2 := spk.2.2.1.trans hjpage
        have hkR : k.val % 2 = jR.val % 2 := hkL.trans hpage
        rw [ite_eq_left hkL, ite_eq_left hkR] at hsum
        have hy_ne_a : y ≠ a := fun eq => ay.asymm (eq ▸ ay)
        have hy_ne_u' : y ≠ u' := fun eq => hnotAu' (eq ▸ fan.moving)
        have hv_ne_u' : v ≠ u' := fun eq => hnotAu' (eq ▸ sub hvV)
        have hpair :
            (if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) u')
                (strandWall s t y) then (1 : ZMod 2) else 0) +
            (if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) u')
                (strandWall s t v) then (1 : ZMod 2) else 0) =
            (if strandWall s t y < wallAt s f a then (1 : ZMod 2) else 0) +
            (if strandWall s t v < wallAt s f a then (1 : ZMod 2) else 0) := by
          unfold strandWall
          rw [← lt_add_lt_eq_between_left (wall_diff s hy_ne_a _ f) (wall_diff s hy_ne_u' _ _),
              ← lt_add_lt_eq_between_left (wall_diff s (Ne.symm hav) _ f) (wall_diff s hv_ne_u' _ _)]
          have hsame_side : (wallAt s (tunnelPhase t w.get y) y < wallAt s (f ^^ (w.get k).switchWalls) u') ↔
              (wallAt s (tunnelPhase t w.get v) v < wallAt s (f ^^ (w.get k).switchWalls) u') := by
            rw [wall_lt_under_x_iff fan fan.moving (.inr u'x) _ _,
                wall_lt_under_x_iff fan (sub hvV) (.inr u'x) _ _]
          simp only [hsame_side]
          have hcancel : ∀ p q r : ZMod 2, (p + r) + (q + r) = p + q := by decide
          exact hcancel _ _ _
        have hsum' : shade s (visitCols jL jR) t (wallAt s f a) =
            (if strandWall s t y < wallAt s f a then (1 : ZMod 2) else 0) +
            (if strandWall s t v < wallAt s f a then (1 : ZMod 2) else 0) := by
          rcases ori with ⟨_, _, _, rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _⟩
          · rw [hsum, hpair]
          · rw [hsum, add_comm, hpair]
        rw [hsum']
        congr 1
        have oa := s.ordered a
        have hy_lt : wallAt s false y < wallAt s f a ∧ wallAt s f a < wallAt s true y := by
          cases f <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at ay oa ⊢ <;> omega
        unfold strandWall
        cases hty : tunnelPhase t w.get y
        · simp [hy_lt.1]
        · have : ¬ wallAt s true y < wallAt s f a := by omega
          simp [this]
      constructor
      · intro ⟨_, _, hall⟩
        obtain ⟨t, ht⟩ := strand_both s v d
        have hstep := hall t (!d)
        rw [hshade_eq t (!d)] at hstep
        have hbit : (if strandWall s t v < wallAt s (!d) a then (1 : ZMod 2) else 0) =
            if d then 1 else 0 := by
          have hcancel : ∀ p q r : ZMod 2, p + q = p + r → q = r := by decide
          exact hcancel _ _ _ hstep
        rw [ht] at hbit
        have hne : wallAt s d v ≠ wallAt s (!d) a := wall_diff s (Ne.symm hav) d (!d)
        unfold Flank
        cases d <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hbit hne ⊢
        · split at hbit
          · exact absurd hbit (by decide)
          · omega
        · split at hbit
          · assumption
          · exact absurd hbit (by decide)
      · intro hfl
        refine ⟨covers ⟨ay, k, u', spk, ek, u'x⟩ hfl, haV, ?_⟩
        intro t f
        rw [hshade_eq t f]
        congr 1
        have hbd (c : Column w) (b : Bool) :
            wallAt s false c ≤ wallAt s b c ∧ wallAt s b c ≤ wallAt s true c := by
          have lt' : wallAt s false c < wallAt s true c := s.ordered c
          cases b <;> omega
        have hba := hbd a f
        have hbv := hbd v (tunnelPhase t w.get v)
        unfold strandWall
        cases d
        · change wallAt s true a < wallAt s false v at hfl
          rw [ite_eq_right (by omega)]; rfl
        · change wallAt s true v < wallAt s false a at hfl
          rw [ite_eq_left (by omega)]; rfl

theorem fan_side_selection (fan : FanCut s j x y A) (ej : Ends j x y)
    (ei : Ends i u v) (ij : Split s i j) (vy : Inner s v y) (ux : Inner s u x)
    (lt : jL.val < jR.val)
    (ori : (j = jL ∧ i = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
           (j = jR ∧ i = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc))
    (sub : ∀ ⦃c⦄, InVisit jL jR c → A c) (d : Bool) :
    ∃ B : Column w → Prop, (∀ ⦃a⦄, B a → A a) ∧ ¬ B y ∧
      (∀ ⦃k a b⦄, Ends k a b → B a → A b → B b) ∧
      (∀ ⦃a⦄, StrictFanContact s j x y a → (B a ↔ Flank s d v a)) :=
  partialFan_side_selection fan.partialFan ej ei ij vy ux lt ori sub d fun _ ca _ => by
    rcases ca with ⟨_, k, u', spk, ek, u'x⟩
    have nu' : ¬ A u' := fan.not_mem_of_under (.inr u'x)
    have hcross := fan.split_cross spk
    rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_not.mp (mt hcross.mpr nu')
    · exact hcross.mpr nu'

end MapFolding.RayDiagram.Sweep.Packed
