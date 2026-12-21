import MapFolding.Stack
import MapFolding.TunnelLinkOrder
import MapFolding.TurnSubdivision
import MapFolding.WordIntervalOrders
import MapFolding.TerminalTurn
import Mathlib.Tactic.SplitIfs

/-! Contract two consecutive equal turns in a static stack.

Two east turns give three nested tunnels. Exchanging the intervening
wall bands preserves the laminar order and the surviving links. At the
preceding cut the outer endpoint can then be moved to the relocated
inner wall. Reversing the word gives west-turn contraction. -/

namespace MapFolding.TurnContraction

open TunnelWallOrder

/-- Two consecutive half-open intervals of layer ranks. -/
private structure WallBandSwap where
  lo : Nat
  mid : Nat
  hi : Nat
  lo_le_mid : lo ≤ mid
  mid_le_hi : mid ≤ hi

namespace WallBandSwap

variable (s : WallBandSwap)

private def lower (x : Nat) : Prop := s.lo ≤ x ∧ x < s.mid
private def upper (x : Nat) : Prop := s.mid ≤ x ∧ x < s.hi

instance (x : Nat) : Decidable (s.lower x) := by unfold lower; infer_instance
instance (x : Nat) : Decidable (s.upper x) := by unfold upper; infer_instance

/-- Exchange the two intervals while preserving the order within each. -/
private def move (x : Nat) : Nat :=
  if s.lower x then x + (s.hi - s.mid)
  else if s.upper x then x - (s.mid - s.lo)
  else x

private theorem move_lt_iff {a b : Nat} (notLowerUpper : ¬ (s.lower a ∧ s.upper b))
    (notUpperLower : ¬ (s.lower b ∧ s.upper a)) :
    s.move a < s.move b ↔ a < b := by
  have lo := s.lo_le_mid
  have hi := s.mid_le_hi
  unfold move
  split_ifs
  all_goals try exact False.elim (notLowerUpper ⟨by assumption, by assumption⟩)
  all_goals try exact False.elim (notUpperLower ⟨by assumption, by assumption⟩)
  all_goals simp only [lower, upper] at *
  all_goals omega

private theorem move_injective : Function.Injective s.move := by
  intro a b eq
  have lo := s.lo_le_mid
  have hi := s.mid_le_hi
  unfold move at eq
  split_ifs at eq <;> simp_all only [lower, upper] <;> omega

/-- The first band moves above the second. -/
private theorem upper_before_lower {a b : Nat} (ha : s.upper a) (hb : s.lower b) :
    s.move a < s.move b := by
  have neg : ¬ s.lower a := by
    simp only [lower, upper] at *
    omega
  simp only [move, neg, ite_false, hb, ite_true, ha]
  simp only [lower, upper] at ha hb
  omega

private theorem alternates_congr {a b c d A B C D : Nat}
    (ac : A < C ↔ a < c) (ad : A < D ↔ a < d)
    (bc : B < C ↔ b < c) (bd : B < D ↔ b < d)
    (ca : C < A ↔ c < a) (da : D < A ↔ d < a)
    (cb : C < B ↔ c < b) (db : D < B ↔ d < b) :
    Alternates A B C D ↔ Alternates a b c d := by
  unfold Alternates
  omega

private theorem no_alternates_lower_mixed {a b c d : Nat}
    (ha : s.lower a) (hb : s.lower b) (hc : ¬ s.lower c) (hd : ¬ s.lower d) :
    ¬ Alternates (s.move a) (s.move b) (s.move c) (s.move d) := by
  have lo := s.lo_le_mid
  have hi := s.mid_le_hi
  simp only [move, ha, hb, hc, hd, ite_true, ite_false, Alternates]
  split_ifs <;> simp_all [lower, upper] <;> omega

private theorem no_alternates_upper_mixed {a b c d : Nat}
    (ha : s.upper a) (hb : s.upper b) (hc : ¬ s.upper c) (hd : ¬ s.upper d) :
    ¬ Alternates (s.move a) (s.move b) (s.move c) (s.move d) := by
  have lo := s.lo_le_mid
  have hi := s.mid_le_hi
  have notLowA : ¬ s.lower a := by simp only [upper, lower] at *; omega
  have notLowB : ¬ s.lower b := by simp only [upper, lower] at *; omega
  simp only [move, ha, hb, hc, hd, notLowA, notLowB, ite_true, ite_false, Alternates]
  split_ifs <;> simp_all [lower, upper] <;> omega

private theorem move_alternates_if_same_band {a b c d : Nat}
    (ac : ¬ (s.lower a ∧ s.upper c)) (ad : ¬ (s.lower a ∧ s.upper d))
    (bc : ¬ (s.lower b ∧ s.upper c)) (bd : ¬ (s.lower b ∧ s.upper d))
    (ca : ¬ (s.lower c ∧ s.upper a)) (da : ¬ (s.lower d ∧ s.upper a))
    (cb : ¬ (s.lower c ∧ s.upper b)) (db : ¬ (s.lower d ∧ s.upper b)) :
    Alternates (s.move a) (s.move b) (s.move c) (s.move d) ↔ Alternates a b c d :=
  alternates_congr (s.move_lt_iff ac ca) (s.move_lt_iff ad da) (s.move_lt_iff bc cb) (s.move_lt_iff bd db)
    (s.move_lt_iff ca ac) (s.move_lt_iff da ad) (s.move_lt_iff cb bc) (s.move_lt_iff db bd)

private theorem bands_disjoint {x : Nat} (h : s.lower x) : ¬ s.upper x := by
  simp only [lower, upper] at *
  omega

private theorem alternates_comm {a b c d : Nat} : Alternates a b c d ↔ Alternates c d a b := by
  unfold Alternates
  exact or_comm

/-- Swapping consecutive bands preserves nonalternation of links whose
endpoints agree on membership in the lower band. -/
private theorem no_alternates_of_lower_closed {a b c d : Nat}
    (ab : s.lower a ↔ s.lower b) (cd : s.lower c ↔ s.lower d)
    (original : ¬ Alternates a b c d) : ¬ Alternates (s.move a) (s.move b) (s.move c) (s.move d) := by
  by_cases ha : s.lower a <;> by_cases hc : s.lower c
  · have hb := ab.mp ha
    have hd := cd.mp hc
    apply fun alt => original (s.move_alternates_if_same_band _ _ _ _ _ _ _ _ |>.mp alt)
    all_goals simp [s.bands_disjoint ha, s.bands_disjoint hb, s.bands_disjoint hc, s.bands_disjoint hd]
  · exact s.no_alternates_lower_mixed ha (ab.mp ha) hc (mt cd.mpr hc)
  · exact fun alt => s.no_alternates_lower_mixed hc (cd.mp hc) ha (mt ab.mpr ha) (alternates_comm.mp alt)
  · apply fun alt => original (s.move_alternates_if_same_band _ _ _ _ _ _ _ _ |>.mp alt)
    all_goals simp [ha, hc, mt ab.mpr ha, mt cd.mpr hc]

/-- Swapping consecutive bands preserves nonalternation of links whose
endpoints agree on membership in the upper band. -/
private theorem no_alternates_of_upper_closed {a b c d : Nat}
    (ab : s.upper a ↔ s.upper b) (cd : s.upper c ↔ s.upper d)
    (original : ¬ Alternates a b c d) : ¬ Alternates (s.move a) (s.move b) (s.move c) (s.move d) := by
  by_cases ha : s.upper a <;> by_cases hc : s.upper c
  · have hb := ab.mp ha
    have hd := cd.mp hc
    have outside {x} (h : s.upper x) : ¬ s.lower x := fun low => s.bands_disjoint low h
    apply fun alt => original (s.move_alternates_if_same_band _ _ _ _ _ _ _ _ |>.mp alt)
    all_goals simp [outside ha, outside hb, outside hc, outside hd]
  · exact s.no_alternates_upper_mixed ha (ab.mp ha) hc (mt cd.mpr hc)
  · exact fun alt => s.no_alternates_upper_mixed hc (cd.mp hc) ha (mt ab.mpr ha) (alternates_comm.mp alt)
  · apply fun alt => original (s.move_alternates_if_same_band _ _ _ _ _ _ _ _ |>.mp alt)
    all_goals simp [ha, hc, mt ab.mpr ha, mt cd.mpr hc]

private theorem fixed_below {x : Nat} (below : x < s.lo) : s.move x = x := by
  have le := s.lo_le_mid
  unfold move
  split_ifs <;> simp only [lower, upper] at * <;> omega

private theorem fixed_above {x : Nat} (above : s.hi ≤ x) : s.move x = x := by
  have le := s.mid_le_hi
  unfold move
  split_ifs <;> simp only [lower, upper] at * <;> omega

private theorem move_below_hi {x : Nat} (below : x < s.hi) : s.move x < s.hi := by
  have le := s.lo_le_mid
  unfold move
  split_ifs <;> simp only [lower, upper] at * <;> omega

private theorem lower_move {x : Nat} (h : s.lower x) : s.move x = x + (s.hi - s.mid) := by
  simp [move, h]

private theorem upper_move {x : Nat} (h : s.upper x) : s.move x = x - (s.mid - s.lo) := by
  have outside : ¬ s.lower x := fun low => s.bands_disjoint low h
  simp [move, outside, h]

end WallBandSwap


/-- The walls of the two deleted tunnels B and C and the retained inner
tunnel D. Ranks increase from the lower wall toward the upper wall. -/
private structure NestedWalls where
  b₀ : Nat
  c₀ : Nat
  d₀ : Nat
  d₁ : Nat
  c₁ : Nat
  b₁ : Nat
  bc₀ : b₀ < c₀
  cd₀ : c₀ < d₀
  d_order : d₀ < d₁
  dc₁ : d₁ < c₁
  cb₁ : c₁ < b₁

namespace NestedWalls

variable (w : NestedWalls)

private def lowerSwap : WallBandSwap :=
  ⟨w.b₀ + 1, w.c₀, w.d₀ + 1, w.bc₀, w.cd₀.le.trans (Nat.le_succ _)⟩

private def upperSwap : WallBandSwap :=
  ⟨w.d₁, w.c₁ + 1, w.b₁, w.dc₁.le.trans (Nat.le_succ _), w.cb₁⟩

private def relocate (x : Nat) : Nat := w.upperSwap.move (w.lowerSwap.move x)

private theorem relocate_injective : Function.Injective w.relocate :=
  w.upperSwap.move_injective.comp w.lowerSwap.move_injective

private def lowShift : Nat := w.d₀ + 1 - w.c₀
private def lowSize : Nat := w.c₀ - (w.b₀ + 1)
private def highShift : Nat := w.b₁ - (w.c₁ + 1)
private def highSize : Nat := w.c₁ + 1 - w.d₁

private theorem relocate_formula {x : Nat} :
    (x ≤ w.b₀ ∧ w.relocate x = x) ∨
    (w.b₀ < x ∧ x < w.c₀ ∧ w.relocate x = x + w.lowShift) ∨
    (w.c₀ ≤ x ∧ x ≤ w.d₀ ∧ w.relocate x = x - w.lowSize) ∨
    (w.d₀ < x ∧ x < w.d₁ ∧ w.relocate x = x) ∨
    (w.d₁ ≤ x ∧ x ≤ w.c₁ ∧ w.relocate x = x + w.highShift) ∨
    (w.c₁ < x ∧ x < w.b₁ ∧ w.relocate x = x - w.highSize) ∨
    (w.b₁ ≤ x ∧ w.relocate x = x) := by
  have hb := w.bc₀
  have hc := w.cd₀
  have hd := w.d_order
  have he := w.dc₁
  have hf := w.cb₁
  have zones : x ≤ w.b₀ ∨ (w.b₀ < x ∧ x < w.c₀) ∨ (w.c₀ ≤ x ∧ x ≤ w.d₀) ∨
      (w.d₀ < x ∧ x < w.d₁) ∨ (w.d₁ ≤ x ∧ x ≤ w.c₁) ∨ (w.c₁ < x ∧ x < w.b₁) ∨
      w.b₁ ≤ x := by omega
  have lowThenHigh (lo : x ≤ w.d₀) : w.relocate x = w.lowerSwap.move x := by
    have hx : x < w.lowerSwap.hi := Nat.lt_succ_of_le lo
    have hl := w.lowerSwap.move_below_hi hx
    change w.lowerSwap.move x < w.d₀ + 1 at hl
    exact w.upperSwap.fixed_below (show w.lowerSwap.move x < w.d₁ by omega)
  have hiOnly (hi : w.d₀ < x) : w.relocate x = w.upperSwap.move x := by
    unfold relocate
    rw [w.lowerSwap.fixed_above (Nat.succ_le_of_lt hi)]
  rcases zones with h | h | h | h | h | h | h
  · exact Or.inl ⟨h, (lowThenHigh (by omega)).trans (w.lowerSwap.fixed_below (Nat.lt_succ_of_le h))⟩
  · refine Or.inr (Or.inl ⟨h.1, h.2, (lowThenHigh (by omega)).trans (w.lowerSwap.lower_move ?_)⟩)
    exact ⟨Nat.succ_le_of_lt h.1, h.2⟩
  · refine Or.inr (Or.inr (Or.inl ⟨h.1, h.2, (lowThenHigh h.2).trans (w.lowerSwap.upper_move ?_)⟩))
    exact ⟨h.1, Nat.lt_succ_of_le h.2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2, (hiOnly h.1).trans (w.upperSwap.fixed_below h.2)⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2,
      (hiOnly (by omega)).trans (w.upperSwap.lower_move ?_)⟩))))
    exact ⟨h.1, Nat.lt_succ_of_le h.2⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2,
      (hiOnly (by omega)).trans (w.upperSwap.upper_move ?_)⟩)))))
    exact ⟨Nat.succ_le_of_lt h.1, h.2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h,
      (hiOnly (by omega)).trans (w.upperSwap.fixed_above h)⟩)))))


private theorem relocate_fixed_below {x : Nat} (lo : x < w.b₀) : w.relocate x = x := by
  rcases w.relocate_formula (x := x) with h | h | h | h | h | h | h
  · exact h.2
  all_goals have := w.bc₀; have := w.cd₀; have := w.d_order; have := w.dc₁; have := w.cb₁; omega

private theorem relocate_fixed_above {x : Nat} (hi : w.b₁ < x) : w.relocate x = x := by
  rcases w.relocate_formula (x := x) with h | h | h | h | h | h | h
  all_goals have := w.bc₀; have := w.cd₀; have := w.d_order; have := w.dc₁; have := w.cb₁; omega

private theorem relocate_inside {lo hi x : Nat}
    (left : lo < w.b₀) (right : w.b₁ < hi) (hx : lo < x) (hy : x < hi) :
    lo < w.relocate x ∧ w.relocate x < hi := by
  have := w.bc₀
  have := w.cd₀
  have := w.d_order
  have := w.dc₁
  have := w.cb₁
  rcases w.relocate_formula (x := x) with h | h | h | h | h | h | h <;>
    (try simp only [lowShift, lowSize, highShift, highSize] at h) <;> omega

private def IsSurvivingTunnel (a b : Nat) : Prop :=
  a < b ∧ LaminarTunnels (a, b) (w.b₀, w.b₁) ∧ LaminarTunnels (a, b) (w.c₀, w.c₁) ∧
    ((a, b) = (w.d₀, w.d₁) ∨ LaminarTunnels (a, b) (w.d₀, w.d₁))

private def placement (a b : Nat) : Prop :=
  (b ≤ w.b₀ ∧ w.relocate a = a ∧ w.relocate b = b) ∨
  (w.b₁ ≤ a ∧ w.relocate a = a ∧ w.relocate b = b) ∨
  (a ≤ w.b₀ ∧ w.b₁ ≤ b ∧ w.relocate a = a ∧ w.relocate b = b) ∨
  (w.b₀ < a ∧ b < w.c₀ ∧ w.relocate a = a + w.lowShift ∧ w.relocate b = b + w.lowShift) ∨
  (w.c₁ < a ∧ b < w.b₁ ∧ w.relocate a = a - w.highSize ∧ w.relocate b = b - w.highSize) ∨
  (w.b₀ < a ∧ a < w.c₀ ∧ w.c₁ < b ∧ b < w.b₁ ∧
    w.relocate a = a + w.lowShift ∧ w.relocate b = b - w.highSize) ∨
  (w.c₀ ≤ a ∧ b ≤ w.d₀ ∧ w.relocate a = a - w.lowSize ∧ w.relocate b = b - w.lowSize) ∨
  (w.d₁ ≤ a ∧ b ≤ w.c₁ ∧ w.relocate a = a + w.highShift ∧ w.relocate b = b + w.highShift) ∨
  (w.c₀ ≤ a ∧ a ≤ w.d₀ ∧ w.d₁ ≤ b ∧ b ≤ w.c₁ ∧
    w.relocate a = a - w.lowSize ∧ w.relocate b = b + w.highShift) ∨
  (w.d₀ < a ∧ b < w.d₁ ∧ w.relocate a = a ∧ w.relocate b = b)

private theorem placement_of_survives {a b : Nat} (survives : w.IsSurvivingTunnel a b) : w.placement a b := by
  have hb := w.bc₀
  have hc := w.cd₀
  have hd := w.d_order
  have he := w.dc₁
  have hf := w.cb₁
  have ordered := survives.1
  have ma := w.relocate_formula (x := a)
  have mb := w.relocate_formula (x := b)
  have places : (b ≤ w.b₀) ∨ (w.b₁ ≤ a) ∨ (a ≤ w.b₀ ∧ w.b₁ ≤ b) ∨
      (w.b₀ < a ∧ b < w.c₀) ∨ (w.c₁ < a ∧ b < w.b₁) ∨
      (w.b₀ < a ∧ a < w.c₀ ∧ w.c₁ < b ∧ b < w.b₁) ∨
      (w.c₀ ≤ a ∧ b ≤ w.d₀) ∨ (w.d₁ ≤ a ∧ b ≤ w.c₁) ∨
      (w.c₀ ≤ a ∧ a ≤ w.d₀ ∧ w.d₁ ≤ b ∧ b ≤ w.c₁) ∨
      (w.d₀ < a ∧ b < w.d₁) := by
    simp only [IsSurvivingTunnel, LaminarTunnels, BelowTunnel, InsideTunnel, Prod.mk.injEq] at survives
    clear ma mb
    omega
  unfold placement
  rcases places with h | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃, h₄⟩ |
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h, by clear mb; omega, by clear ma; omega⟩
  · exact Or.inr (Or.inl ⟨h, by clear mb; omega, by clear ma; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂, by clear mb; omega, by clear ma; omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, h₂, by clear mb; omega, by clear ma; omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, h₂, by clear mb; omega, by clear ma; omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, h₂, h₃, h₄, by clear mb; omega, by clear ma; omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, h₂, by clear mb; omega, by clear ma; omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, h₂, by clear mb; omega, by clear ma; omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, h₂, h₃, h₄, by clear mb; omega, by clear ma; omega⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h₁, h₂, by clear mb; omega, by clear ma; omega⟩)))))))))

/-- Exchanging the two pairs of bands preserves the order of the two
walls of every surviving tunnel. -/
private theorem relocated_order {a b : Nat} (survives : w.IsSurvivingTunnel a b) :
    w.relocate a < w.relocate b := by
  obtain old := survives.1
  have hb := w.bc₀
  have hc := w.cd₀
  have hd := w.d_order
  have he := w.dc₁
  have hf := w.cb₁
  have shape := w.placement_of_survives survives
  unfold placement lowShift lowSize highShift highSize at shape
  omega

set_option maxHeartbeats 4000000 in
/-- The two band exchanges preserve disjointness or nesting of every pair
of surviving tunnels. -/
private theorem relocated_laminar {a b c d : Nat} (ab : w.IsSurvivingTunnel a b)
    (cd : w.IsSurvivingTunnel c d) (original : LaminarTunnels (a, b) (c, d)) :
    LaminarTunnels (w.relocate a, w.relocate b) (w.relocate c, w.relocate d) := by
  have hb := w.bc₀
  have hc := w.cd₀
  have hd := w.d_order
  have he := w.dc₁
  have hf := w.cb₁
  have abOrd := ab.1
  have cdOrd := cd.1
  have pa := w.placement_of_survives ab
  have pc := w.placement_of_survives cd
  unfold placement lowShift lowSize highShift highSize at pa pc
  simp only [LaminarTunnels, BelowTunnel, InsideTunnel] at original ⊢
  rcases pa with h | h | h | h | h | h | h | h | h | h <;> omega

private theorem lower_preserves_upper_bands (x : Nat) :
    (w.upperSwap.lower (w.lowerSwap.move x) ↔ w.upperSwap.lower x) ∧
      (w.upperSwap.upper (w.lowerSwap.move x) ↔ w.upperSwap.upper x) := by
  have ordered := w.d_order
  have high := w.dc₁
  by_cases left : x ≤ w.d₀
  · have bound := w.lowerSwap.move_below_hi (x := x) (Nat.lt_succ_of_le left)
    change w.lowerSwap.move x < w.d₀ + 1 at bound
    simp only [WallBandSwap.lower, WallBandSwap.upper, upperSwap]
    omega
  · rw [w.lowerSwap.fixed_above (Nat.succ_le_of_lt (Nat.lt_of_not_ge left))]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- On the shortcut's folded side the bands from C to D are closed under
each surviving link. On the other side the bands from B to C are closed. -/
private def ClosedLink (onShortcutSide : Bool) (a b : Nat) : Prop :=
  if onShortcutSide then
    (w.lowerSwap.upper a ↔ w.lowerSwap.upper b) ∧ (w.upperSwap.lower a ↔ w.upperSwap.lower b)
  else
    (w.lowerSwap.lower a ↔ w.lowerSwap.lower b) ∧ (w.upperSwap.upper a ↔ w.upperSwap.upper b)

private theorem relocate_link_lt_iff {onShortcutSide : Bool} {a b : Nat}
    (closed : w.ClosedLink onShortcutSide a b) :
    w.relocate a < w.relocate b ↔ a < b := by
  have forbidsLower {s : WallBandSwap} {x y : Nat}
      (closed : s.lower x ↔ s.lower y) : ¬ (s.lower x ∧ s.upper y) := by
    rintro ⟨hx, hy⟩
    exact s.bands_disjoint (closed.mp hx) hy
  have forbidsUpper {s : WallBandSwap} {x y : Nat}
      (closed : s.upper x ↔ s.upper y) : ¬ (s.lower x ∧ s.upper y) := by
    rintro ⟨hx, hy⟩
    exact s.bands_disjoint hx (closed.mpr hy)
  have aBands := w.lower_preserves_upper_bands a
  have bBands := w.lower_preserves_upper_bands b
  unfold relocate
  cases onShortcutSide
  · obtain ⟨low, high⟩ := closed
    have high' := aBands.2.trans (high.trans bBands.2.symm)
    rw [w.upperSwap.move_lt_iff (forbidsUpper high') (forbidsUpper high'.symm)]
    exact w.lowerSwap.move_lt_iff (forbidsLower low) (forbidsLower low.symm)
  · obtain ⟨low, high⟩ := closed
    have high' := aBands.1.trans (high.trans bBands.1.symm)
    rw [w.upperSwap.move_lt_iff (forbidsLower high') (forbidsLower high'.symm)]
    exact w.lowerSwap.move_lt_iff (forbidsUpper low) (forbidsUpper low.symm)

private theorem relocate_no_alternates {onShortcutSide : Bool} {a b c d : Nat}
    (ab : w.ClosedLink onShortcutSide a b) (cd : w.ClosedLink onShortcutSide c d)
    (old : ¬ Alternates a b c d) :
    ¬ Alternates (w.relocate a) (w.relocate b) (w.relocate c) (w.relocate d) := by
  have aBands := w.lower_preserves_upper_bands a
  have bBands := w.lower_preserves_upper_bands b
  have cBands := w.lower_preserves_upper_bands c
  have dBands := w.lower_preserves_upper_bands d
  unfold relocate
  cases onShortcutSide
  · obtain ⟨lowAB, highAB⟩ := ab
    obtain ⟨lowCD, highCD⟩ := cd
    exact w.upperSwap.no_alternates_of_upper_closed
      (aBands.2.trans (highAB.trans bBands.2.symm)) (cBands.2.trans (highCD.trans dBands.2.symm))
      (w.lowerSwap.no_alternates_of_lower_closed lowAB lowCD old)
  · obtain ⟨lowAB, highAB⟩ := ab
    obtain ⟨lowCD, highCD⟩ := cd
    exact w.upperSwap.no_alternates_of_lower_closed
      (aBands.1.trans (highAB.trans bBands.1.symm)) (cBands.1.trans (highCD.trans dBands.1.symm))
      (w.lowerSwap.no_alternates_of_upper_closed lowAB lowCD old)

private def outerEndpoint (side : Bool) : Nat := if side then w.b₁ else w.b₀
private def middleEndpoint (side : Bool) : Nat := if side then w.c₁ else w.c₀
private def innerEndpoint (side : Bool) : Nat := if side then w.d₁ else w.d₀

private theorem relocate_between_endpoints (side : Bool) {x : Nat}
    (notC : x ≠ w.middleEndpoint side) (notD : x ≠ w.innerEndpoint side) :
    BetweenWalls (w.relocate (w.outerEndpoint side)) (w.relocate (w.innerEndpoint side)) (w.relocate x) ↔
      BetweenWalls (w.middleEndpoint side) (w.innerEndpoint side) x := by
  have hb := w.bc₀
  have hc := w.cd₀
  have hd := w.d_order
  have he := w.dc₁
  have hf := w.cb₁
  have mx := w.relocate_formula (x := x)
  cases side
  · have mb := w.relocate_formula (x := w.b₀)
    have md := w.relocate_formula (x := w.d₀)
    simp only [outerEndpoint, middleEndpoint, innerEndpoint, Bool.false_eq_true, ite_false] at notC notD ⊢
    unfold BetweenWalls lowShift lowSize highShift highSize at *
    omega
  · have mb := w.relocate_formula (x := w.b₁)
    have md := w.relocate_formula (x := w.d₁)
    simp only [outerEndpoint, middleEndpoint, innerEndpoint, ite_true] at notC notD ⊢
    unfold BetweenWalls lowShift lowSize highShift highSize at *
    omega

private theorem closed_of_outside_inner_bands {a : Nat}
    (low : ¬ BetweenWalls w.c₀ w.d₀ a) (high : ¬ BetweenWalls w.c₁ w.d₁ a)
    (notC : ∀ side, a ≠ w.middleEndpoint side)
    (notD : ∀ side, a ≠ w.innerEndpoint side) (side : Bool) :
    w.ClosedLink true a (w.outerEndpoint side) := by
  have bc := w.bc₀
  have cd := w.cd₀
  have order := w.d_order
  have dc := w.dc₁
  have cb := w.cb₁
  have c₀ : a ≠ w.c₀ := notC false
  have c₁ : a ≠ w.c₁ := notC true
  have d₀ : a ≠ w.d₀ := notD false
  have d₁ : a ≠ w.d₁ := notD true
  cases side <;>
    simp only [ClosedLink, outerEndpoint, Bool.false_eq_true, ite_false, ite_true, lowerSwap, upperSwap,
      WallBandSwap.upper, WallBandSwap.lower] at * <;>
    simp only [BetweenWalls] at low high <;> omega

private theorem switch_endpoint_lt {x : Nat} (side : Bool)
    (notB : x ≠ w.outerEndpoint side) (notC : x ≠ w.middleEndpoint side) (notD : x ≠ w.innerEndpoint side)
    (outside : ¬ BetweenWalls (w.middleEndpoint side) (w.innerEndpoint side) x) :
    (w.relocate x < w.relocate (w.innerEndpoint side) ↔
      w.relocate x < w.relocate (w.outerEndpoint side)) ∧
    (w.relocate (w.innerEndpoint side) < w.relocate x ↔
      w.relocate (w.outerEndpoint side) < w.relocate x) := by
  have between := (w.relocate_between_endpoints side notC notD).not.mpr outside
  have b : w.relocate x ≠ w.relocate (w.outerEndpoint side) := fun eq => notB (w.relocate_injective eq)
  have d : w.relocate x ≠ w.relocate (w.innerEndpoint side) := fun eq => notD (w.relocate_injective eq)
  unfold BetweenWalls at between
  omega

end NestedWalls

open StackAssembly TunnelWallOrder TurnSubdivision

variable {n : Nat}

private theorem keep_letter (word : Fin n → Junction) (pivot cut : Fin n) :
    TurnSubdivision.insertPair word pivot true (keepCut pivot cut) = word cut := by
  change (if pivot.val < (keepCut pivot cut).val ∧ (keepCut pivot cut).val ≤ pivot.val + 2 then
        .east else word ⟨min (keepCut pivot cut).val pivot.val +
          ((keepCut pivot cut).val - (pivot.val + 2)), _⟩) = word cut
  have read : ¬ (pivot.val < (keepCut pivot cut).val ∧ (keepCut pivot cut).val ≤ pivot.val + 2) := by
    change ¬ (pivot.val < (if cut.val ≤ pivot.val then cut.val else cut.val+2) ∧
      (if cut.val ≤ pivot.val then cut.val else cut.val+2) ≤ pivot.val+2)
    split_ifs <;> omega
  rw [ite_eq_right read]
  apply congrArg word
  apply Fin.ext
  change min (if cut.val ≤ pivot.val then cut.val else cut.val+2) pivot.val +
    ((if cut.val ≤ pivot.val then cut.val else cut.val+2) - (pivot.val+2)) = cut.val
  split_ifs <;> omega

private theorem turn_letter (word : Fin n → Junction) (pivot : Fin n) (i : Fin 3) (inserted : i ≠ 0) :
    TurnSubdivision.insertPair word pivot true (blockCut pivot i) = .east := by
  change (if pivot.val < pivot.val+i.val ∧ pivot.val+i.val ≤ pivot.val+2 then .east else word _) = _
  have ne : i.val ≠ 0 := fun eq => inserted (Fin.ext eq)
  have bound := i.isLt
  exact ite_eq_left ⟨by omega,by omega⟩

private theorem keep_ends_avoid_shortcut (pivot j : Fin n) (ne : j ≠ pivot)
    (parity : j.val % 2 = pivot.val % 2) :
    (keepCut pivot j).castSucc ≠ blockColumn pivot 0 ∧
    (keepCut pivot j).castSucc ≠ blockColumn pivot 3 ∧
    (keepCut pivot j).succ ≠ blockColumn pivot 0 ∧
    (keepCut pivot j).succ ≠ blockColumn pivot 3 := by
  have sides := keep_cut_separated pivot j ne
  have sameSide : (keepCut pivot j).val % 2 = pivot.val % 2 := (keep_parity pivot j).trans parity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> have eq := congrArg Fin.val same
  · change (keepCut pivot j).val = pivot.val + 0 at eq
    omega
  · change (keepCut pivot j).val = pivot.val + 3 at eq
    omega
  · change (keepCut pivot j).val + 1 = pivot.val + 0 at eq
    omega
  · change (keepCut pivot j).val + 1 = pivot.val + 3 at eq
    omega

section Layout

variable {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
  (layout : TunnelWallOrder first (TurnSubdivision.insertPair word pivot true))

private def turnWall (side : Bool) (i : Fin 4) : Nat :=
  (layout.wallRank (side, blockColumn pivot i)).val

private theorem east_inside (i : Fin 3) (inserted : i ≠ 0) :
    turnWall pivot layout false ⟨i.val, by omega⟩ < turnWall pivot layout false ⟨i.val + 1, by omega⟩ ∧
      turnWall pivot layout true ⟨i.val + 1, by omega⟩ < turnWall pivot layout true ⟨i.val, by omega⟩ := by
  have step := layout.step (blockCut pivot i)
  simpa only [turn_letter word pivot i inserted, TunnelStep, InsideTunnel, wallInterval, block_left, block_right, turnWall] using step

private def walls : NestedWalls :=
  ⟨turnWall pivot layout false 1, turnWall pivot layout false 2, turnWall pivot layout false 3,
    turnWall pivot layout true 3, turnWall pivot layout true 2, turnWall pivot layout true 1,
    (east_inside pivot layout 1 (by decide)).1, (east_inside pivot layout 2 (by decide)).1,
    layout.ordered (blockColumn pivot 3),
    (east_inside pivot layout 2 (by decide)).2, (east_inside pivot layout 1 (by decide)).2⟩

private def base (p : Wall n) : Nat := (layout.wallRank (p.1, keepColumn pivot p.2)).val

private def contracted  (p : Wall n) : Nat :=
  (walls pivot layout).relocate (base pivot layout p)

private theorem base_injective : Function.Injective (base pivot layout) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ eq
  have same := layout.distinct (Fin.ext eq)
  have eqs : a = b ∧ keepColumn pivot i = keepColumn pivot j := by simpa only [Prod.mk.injEq] using same
  exact Prod.ext eqs.1 (keep_injective pivot eqs.2)

private theorem contracted_injective  :
    Function.Injective (contracted pivot layout) :=
  (walls pivot layout).relocate_injective.comp (base_injective pivot layout)

private theorem base_survives  (i : Fin (n + 1)) :
    (walls pivot layout).IsSurvivingTunnel (base pivot layout (false, i)) (base pivot layout (true, i)) := by
  have keep := keep_away_from_removed pivot i
  refine ⟨layout.ordered _, layout.laminar keep.1, layout.laminar keep.2, ?_⟩
  by_cases same : keepColumn pivot i = blockColumn pivot 3
  · exact Or.inl (by simp [base, walls, turnWall, same])
  · exact Or.inr (layout.laminar same)

private theorem contracted_ordered  (i : Fin (n + 1)) :
    contracted pivot layout (false, i) < contracted pivot layout (true, i) :=
  (walls pivot layout).relocated_order (base_survives pivot layout i)

private theorem contracted_laminar  {i j : Fin (n + 1)} (ne : i ≠ j) :
    LaminarTunnels (coordinateInterval (contracted pivot layout) i)
      (coordinateInterval (contracted pivot layout) j) :=
  (walls pivot layout).relocated_laminar (base_survives pivot layout i)
    (base_survives pivot layout j) (layout.laminar (fun h => ne (keep_injective pivot h)))


private theorem old_link (j : Fin n) (ne : j ≠ pivot) (side : Bool) :
    (layout.wallRank (link (TurnSubdivision.insertPair word pivot true) (keepCut pivot j) side).1).val =
      base pivot layout (link word j side).1 ∧
    (layout.wallRank (link (TurnSubdivision.insertPair word pivot true) (keepCut pivot j) side).2).val =
      base pivot layout (link word j side).2 := by
  simp [link, base, keep_left, keep_right pivot j ne, keep_letter]

private theorem base_away {i : Fin 4} {p : Wall n}
    (notSame : keepColumn pivot p.2 ≠ blockColumn pivot i) (side : Bool) :
    turnWall pivot layout side i ≠ base pivot layout p := by
  intro eq
  have same := layout.distinct (Fin.ext eq)
  have cols : blockColumn pivot i = keepColumn pivot p.2 :=
    congrArg (fun p : Bool × Fin (n + 3) => p.2) same
  exact notSame cols.symm

private theorem band_closed (i : Fin 3) (inserted : i ≠ 0) (j : Fin n) (ne : j ≠ pivot)
    (sameSide : (blockCut pivot i).val % 2 = j.val % 2) (side oldSide : Bool)
    (a₀ : keepColumn pivot (link word j oldSide).1.2 ≠ blockColumn pivot ⟨i.val, by omega⟩)
    (a₁ : keepColumn pivot (link word j oldSide).1.2 ≠ blockColumn pivot ⟨i.val + 1, by omega⟩)
    (b₀ : keepColumn pivot (link word j oldSide).2.2 ≠ blockColumn pivot ⟨i.val, by omega⟩)
    (b₁ : keepColumn pivot (link word j oldSide).2.2 ≠ blockColumn pivot ⟨i.val + 1, by omega⟩) :
    let a := turnWall pivot layout side ⟨i.val, by omega⟩
    let b := turnWall pivot layout side ⟨i.val + 1, by omega⟩
    TunnelWallOrder.BetweenWalls a b (base pivot layout (link word j oldSide).1) ↔
      TunnelWallOrder.BetweenWalls a b (base pivot layout (link word j oldSide).2) := by
  have different : blockCut pivot i ≠ keepCut pivot j := by
    intro eq
    have h := congrArg Fin.val eq
    have separated := keep_cut_separated pivot j ne
    change pivot.val + i.val = (keepCut pivot j).val at h
    omega
  have kept := old_link pivot layout j ne oldSide
  have noncrossing := layout.links (blockCut pivot i) (keepCut pivot j) different
      (sameSide.trans (keep_parity pivot j).symm) side oldSide
  change ¬ Alternates _ _ (layout.wallRank (link (TurnSubdivision.insertPair word pivot true)
      (keepCut pivot j) oldSide).1).val
      (layout.wallRank (link (TurnSubdivision.insertPair word pivot true) (keepCut pivot j) oldSide).2).val at noncrossing
  rw [kept.1, kept.2, turn_letter word pivot i inserted] at noncrossing
  simp only [Junction.switchWalls, Bool.xor_false, block_left, block_right] at noncrossing
  exact (not_alternates_iff_between_walls (base_away pivot layout a₀ side) (base_away pivot layout b₀ side)
    (base_away pivot layout a₁ side) (base_away pivot layout b₁ side)).mp noncrossing


private theorem old_link_closed  (j : Fin n) (ne : j ≠ pivot) (side : Bool) :
    (walls pivot layout).ClosedLink (decide (j.val % 2 = pivot.val % 2))
      (base pivot layout (link word j side).1) (base pivot layout (link word j side).2) := by
  let p := (link word j side).1
  let q := (link word j side).2
  let x := base pivot layout p
  let y := base pivot layout q
  have xp := keep_away_from_removed pivot p.2
  have yq := keep_away_from_removed pivot q.2
  have xB (side : Bool) : turnWall pivot layout side 1 ≠ x :=
    base_away pivot layout xp.1 side
  have xC (side : Bool) : turnWall pivot layout side 2 ≠ x :=
    base_away pivot layout xp.2 side
  have yB (side : Bool) : turnWall pivot layout side 1 ≠ y :=
    base_away pivot layout yq.1 side
  have yC (side : Bool) : turnWall pivot layout side 2 ≠ y :=
    base_away pivot layout yq.2 side
  have ⟨bc₀, cd₀⟩ := east_inside pivot layout 1 (by decide)
  have ⟨bc₁, cd₁⟩ := east_inside pivot layout 2 (by decide)
  by_cases same : j.val % 2 = pivot.val % 2
  · have ends := keep_ends_avoid_shortcut pivot j ne same
    have xD : keepColumn pivot p.2 ≠ blockColumn pivot 3 := by
      simpa only [p, link, keep_left] using ends.2.1
    have yD : keepColumn pivot q.2 ≠ blockColumn pivot 3 := by
      simpa only [q, link, keep_right pivot j ne] using ends.2.2.2
    have parity : (blockCut pivot 2).val % 2 = j.val % 2 := by
      change (pivot.val + 2) % 2 = j.val % 2
      omega
    have onLow := band_closed pivot layout 2 (by decide) j ne parity false side xp.2 xD yq.2 yD
    have onHigh := band_closed pivot layout 2 (by decide) j ne parity true side xp.2 xD yq.2 yD
    have xD' (side : Bool) : turnWall pivot layout side 3 ≠ x := base_away pivot layout xD side
    have yD' (side : Bool) : turnWall pivot layout side 3 ≠ y := base_away pivot layout yD side
    simp only [same, decide_true, NestedWalls.ClosedLink, ite_true, NestedWalls.lowerSwap,
      NestedWalls.upperSwap, WallBandSwap.upper, WallBandSwap.lower]
    change (turnWall pivot layout false 2 ≤ x ∧ x < turnWall pivot layout false 3 + 1 ↔
        turnWall pivot layout false 2 ≤ y ∧ y < turnWall pivot layout false 3 + 1) ∧
      (turnWall pivot layout true 3 ≤ x ∧ x < turnWall pivot layout true 2 + 1 ↔
        turnWall pivot layout true 3 ≤ y ∧ y < turnWall pivot layout true 2 + 1)
    change TunnelWallOrder.BetweenWalls (turnWall pivot layout false 2) (turnWall pivot layout false 3) x ↔
      TunnelWallOrder.BetweenWalls (turnWall pivot layout false 2) (turnWall pivot layout false 3) y at onLow
    change TunnelWallOrder.BetweenWalls (turnWall pivot layout true 2) (turnWall pivot layout true 3) x ↔
      TunnelWallOrder.BetweenWalls (turnWall pivot layout true 2) (turnWall pivot layout true 3) y at onHigh
    simp only [TunnelWallOrder.BetweenWalls] at onLow onHigh
    exact ⟨by have := xC false; have := yC false; have := xD' false; have := yD' false; omega,
      by have := xC true; have := yC true; have := xD' true; have := yD' true; omega⟩
  · have parity : (blockCut pivot 1).val % 2 = j.val % 2 := by
      change (pivot.val + 1) % 2 = j.val % 2
      omega
    have onLow := band_closed pivot layout 1 (by decide) j ne parity false side xp.1 xp.2 yq.1 yq.2
    have onHigh := band_closed pivot layout 1 (by decide) j ne parity true side xp.1 xp.2 yq.1 yq.2
    simp only [same, decide_false, NestedWalls.ClosedLink, NestedWalls.lowerSwap,
      NestedWalls.upperSwap, WallBandSwap.upper, WallBandSwap.lower]
    change (turnWall pivot layout false 1 + 1 ≤ x ∧ x < turnWall pivot layout false 2 ↔
        turnWall pivot layout false 1 + 1 ≤ y ∧ y < turnWall pivot layout false 2) ∧
      (turnWall pivot layout true 2 + 1 ≤ x ∧ x < turnWall pivot layout true 1 ↔
        turnWall pivot layout true 2 + 1 ≤ y ∧ y < turnWall pivot layout true 1)
    change TunnelWallOrder.BetweenWalls (turnWall pivot layout false 1) (turnWall pivot layout false 2) x ↔
      TunnelWallOrder.BetweenWalls (turnWall pivot layout false 1) (turnWall pivot layout false 2) y at onLow
    change TunnelWallOrder.BetweenWalls (turnWall pivot layout true 1) (turnWall pivot layout true 2) x ↔
      TunnelWallOrder.BetweenWalls (turnWall pivot layout true 1) (turnWall pivot layout true 2) y at onHigh
    simp only [TunnelWallOrder.BetweenWalls] at onLow onHigh
    exact ⟨by omega, by omega⟩


private theorem pivot_letter :
    TurnSubdivision.insertPair word pivot true (blockCut pivot 0) = word pivot := by
  have same : keepCut pivot pivot = blockCut pivot 0 := Fin.ext (by simp [keepCut,blockCut])
  exact same ▸ keep_letter word pivot pivot

private theorem pivot_wall_avoids (a : Bool) (k : Fin 4) (notZero : k ≠ 0) (b : Bool) :
    turnWall pivot layout a 0 ≠ turnWall pivot layout b k := by
  intro rank
  have same := layout.distinct (Fin.ext rank)
  have gap := congrArg Prod.snd same
  have sameIndex := congrArg Fin.val gap
  change pivot.val + 0 = pivot.val + k.val at sameIndex
  exact notZero (Fin.ext (by omega))

private theorem pivot_outside (side a : Bool) :
    ¬ BetweenWalls (turnWall pivot layout side 2) (turnWall pivot layout side 3)
      (turnWall pivot layout a 0) := by
  have sameSide : (blockCut pivot 2).val%2 = (blockCut pivot 0).val%2 := by
    change (pivot.val+2)%2=(pivot.val+0)%2
    omega
  have different : blockCut pivot 2 ≠ blockCut pivot 0 := by
    intro eq
    have same := congrArg Fin.val eq
    change pivot.val+2 = pivot.val+0 at same
    omega
  have closed := layout.link_between_iff different sameSide side a
  change BetweenWalls _ _ _ ↔ BetweenWalls _ _ _ at closed
  simp only [turn_letter word pivot 2 (by decide), pivot_letter,
    Junction.switchWalls, Bool.xor_false, block_left, block_right] at closed
  change BetweenWalls (turnWall pivot layout side 2) (turnWall pivot layout side 3) (turnWall pivot layout a 0) ↔
    BetweenWalls (turnWall pivot layout side 2) (turnWall pivot layout side 3)
      (turnWall pivot layout (a ^^ (word pivot).switchWalls) 1) at closed
  have bc₀ : turnWall pivot layout false 1 < turnWall pivot layout false 2 :=
    (east_inside pivot layout 1 (by decide)).1
  have cd₀ : turnWall pivot layout false 2 < turnWall pivot layout false 3 :=
    (east_inside pivot layout 2 (by decide)).1
  have dc₁ : turnWall pivot layout true 3 < turnWall pivot layout true 2 :=
    (east_inside pivot layout 2 (by decide)).2
  have cb₁ : turnWall pivot layout true 2 < turnWall pivot layout true 1 :=
    (east_inside pivot layout 1 (by decide)).2
  have ord : turnWall pivot layout false 3 < turnWall pivot layout true 3 := layout.ordered _
  intro between
  have inn := closed.mp between
  generalize (a ^^ (word pivot).switchWalls) = tag at inn
  cases side <;> cases tag <;> unfold BetweenWalls at inn <;> omega

private theorem pivot_closed (a b : Bool) :
    (walls pivot layout).ClosedLink true (turnWall pivot layout a 0) ((walls pivot layout).outerEndpoint b) := by
  apply (walls pivot layout).closed_of_outside_inner_bands (pivot_outside pivot layout false a)
    (pivot_outside pivot layout true a)
  · intro side
    cases side <;> exact pivot_wall_avoids pivot layout a 2 (by decide) _
  · intro side
    cases side <;> exact pivot_wall_avoids pivot layout a 3 (by decide) _

private theorem pivot_comparison (a b : Bool) :
    let w := walls pivot layout
    let v := turnWall pivot layout a 0
    (w.relocate v < w.relocate (w.innerEndpoint b) ↔ v < w.outerEndpoint b) ∧
    (w.relocate (w.innerEndpoint b) < w.relocate v ↔ w.outerEndpoint b < v) := by
  dsimp only
  have outer := (walls pivot layout).relocate_link_lt_iff (pivot_closed pivot layout a b)
  have inner := (walls pivot layout).relocate_link_lt_iff (onShortcutSide := true)
    ⟨(pivot_closed pivot layout a b).1.symm, (pivot_closed pivot layout a b).2.symm⟩
  have switch := (walls pivot layout).switch_endpoint_lt b
    (by cases b <;> exact pivot_wall_avoids pivot layout a 1 (by decide) _)
    (by cases b <;> exact pivot_wall_avoids pivot layout a 2 (by decide) _)
    (by cases b <;> exact pivot_wall_avoids pivot layout a 3 (by decide) _)
    (by cases b <;> exact pivot_outside pivot layout _ a)
  exact ⟨switch.1.trans outer, switch.2.trans inner⟩

private theorem pivot_step :
    TunnelStep (word pivot) (tunnelPhase first word pivot.castSucc)
      (coordinateInterval (contracted pivot layout) pivot.castSucc)
      (coordinateInterval (contracted pivot layout) pivot.succ) := by
  have ⟨atA,atD⟩ := pivot_columns pivot
  have phase : tunnelPhase first (TurnSubdivision.insertPair word pivot true) (blockColumn pivot 0) =
      tunnelPhase first word pivot.castSucc := by
    apply TurnSubdivision.tunnelPhase_insertPair pivot true
    change min (pivot.val+0) (pivot.val+1) + (pivot.val+0-(pivot.val+3)) = pivot.val
    omega
  have old := layout.step (blockCut pivot 0)
  rw [pivot_letter pivot, block_left, block_right] at old
  change TunnelStep (word pivot) (tunnelPhase first (TurnSubdivision.insertPair word pivot true) (blockColumn pivot 0))
    (wallInterval layout.wallRank (blockColumn pivot 0)) (wallInterval layout.wallRank (blockColumn pivot 1)) at old
  rw [phase] at old
  have cmp (a b : Bool) :
      (contracted pivot layout (a,pivot.castSucc) < contracted pivot layout (b,pivot.succ) ↔
        turnWall pivot layout a 0 < turnWall pivot layout b 1) ∧
      (contracted pivot layout (b,pivot.succ) < contracted pivot layout (a,pivot.castSucc) ↔
        turnWall pivot layout b 1 < turnWall pivot layout a 0) := by
    simp only [contracted, base, atA, atD]
    cases b
    · exact pivot_comparison pivot layout a false
    · exact pivot_comparison pivot layout a true
  have ll := cmp false false
  have hh := cmp true true
  have hl := cmp true false
  have lh := cmp false true
  cases letter : word pivot <;> cases orientation : tunnelPhase first word pivot.castSucc <;>
    simp only [letter,orientation,TunnelStep,coordinateInterval,wallInterval,BelowTunnel,InsideTunnel,
      ll.1,ll.2,hh.1,hh.2,hl.1,lh.2,turnWall] at old ⊢ <;> exact old

private theorem contracted_step  (j : Fin n) :
    TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (coordinateInterval (contracted pivot layout) j.castSucc)
      (coordinateInterval (contracted pivot layout) j.succ) := by
  by_cases ne : j = pivot
  · subst j
    exact pivot_step pivot layout
  · have phase : tunnelPhase first (TurnSubdivision.insertPair word pivot true) (keepColumn pivot j.castSucc) =
        tunnelPhase first word j.castSucc := by
      apply TurnSubdivision.tunnelPhase_insertPair pivot true
      change min (keepColumn pivot j.castSucc).val (pivot.val + 1) +
        ((keepColumn pivot j.castSucc).val - (pivot.val + 3)) = j.val
      change min (if j.val ≤ pivot.val then j.val else j.val + 2) (pivot.val + 1) +
        ((if j.val ≤ pivot.val then j.val else j.val + 2) - (pivot.val + 3)) = j.val
      split_ifs <;> omega
    have old := layout.step (keepCut pivot j)
    rw [keep_letter, ← keep_left, ← keep_right pivot j ne, phase] at old
    have move (side : Bool) :
        (contracted pivot layout (link word j side).1 < contracted pivot layout (link word j side).2 ↔
          base pivot layout (link word j side).1 < base pivot layout (link word j side).2) ∧
        (contracted pivot layout (link word j side).2 < contracted pivot layout (link word j side).1 ↔
          base pivot layout (link word j side).2 < base pivot layout (link word j side).1) := by
      have closed := old_link_closed pivot layout j ne side
      refine ⟨(walls pivot layout).relocate_link_lt_iff closed, ?_⟩
      refine (walls pivot layout).relocate_link_lt_iff (onShortcutSide := decide (j.val % 2 = pivot.val % 2)) ?_
      generalize decide (j.val % 2 = pivot.val % 2) = onSide at closed ⊢
      cases onSide <;> exact ⟨closed.1.symm, closed.2.symm⟩
    have low := move false
    have high := move true
    cases letter : word j <;> cases orientation : tunnelPhase first word j.castSucc <;>
      simp only [letter, orientation, TunnelStep, coordinateInterval, wallInterval, BelowTunnel, InsideTunnel,
        link, Junction.switchWalls, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
        ite_true, base] at low high old ⊢ <;>
      tauto


private theorem between_transfer {a b d x y : Nat}
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (dx : d ≠ x) (dy : d ≠ y)
    (before : BetweenWalls a b x ↔ BetweenWalls a b y)
    (moved : BetweenWalls b d x ↔ BetweenWalls b d y) :
    BetweenWalls a d x ↔ BetweenWalls a d y := by
  unfold BetweenWalls at *
  omega

private theorem shortcut_no_cross (j : Fin n) (ne : j ≠ pivot)
    (parity : j.val % 2 = pivot.val % 2) (side other : Bool) :
    ¬ linkCrosses (contracted pivot layout) (link word pivot side) (link word j other) := by
  let w := walls pivot layout
  let p := (link word j other).1
  let q := (link word j other).2
  let x := base pivot layout p
  let y := base pivot layout q
  let a := turnWall pivot layout side 0
  let wall := side ^^ (word pivot).switchWalls
  let b := w.outerEndpoint wall
  let d := w.innerEndpoint wall
  have ends := keep_ends_avoid_shortcut pivot j ne parity
  have xA : keepColumn pivot p.2 ≠ blockColumn pivot 0 := by simpa only [p, link, keep_left] using ends.1
  have yA : keepColumn pivot q.2 ≠ blockColumn pivot 0 := by simpa only [q, link, keep_right pivot j ne] using ends.2.2.1
  have xD : keepColumn pivot p.2 ≠ blockColumn pivot 3 := by simpa only [p, link, keep_left] using ends.2.1
  have yD : keepColumn pivot q.2 ≠ blockColumn pivot 3 := by simpa only [q, link, keep_right pivot j ne] using ends.2.2.2
  have xBC := keep_away_from_removed pivot p.2
  have yBC := keep_away_from_removed pivot q.2
  have x_ne_A : a ≠ x := base_away pivot layout xA side
  have y_ne_A : a ≠ y := base_away pivot layout yA side
  have readB : b = turnWall pivot layout wall 1 := by
    dsimp only [b]
    cases wall <;> rfl
  have x_ne_B : b ≠ x := readB ▸ base_away pivot layout xBC.1 wall
  have y_ne_B : b ≠ y := readB ▸ base_away pivot layout yBC.1 wall
  have x_ne_D : d ≠ x := by
    dsimp only [d]
    cases wall <;> exact base_away pivot layout xD _
  have y_ne_D : d ≠ y := by
    dsimp only [d]
    cases wall <;> exact base_away pivot layout yD _
  have page : (blockCut pivot 2).val%2 = j.val%2 := by
    change (pivot.val+2)%2=j.val%2
    omega
  have band := band_closed pivot layout 2 (by decide) j ne page wall other xBC.2 xD yBC.2 yD
  have sameBand :
      BetweenWalls (w.middleEndpoint wall) d x ↔ BetweenWalls (w.middleEndpoint wall) d y := by
    have cAt (tag : Bool) : w.middleEndpoint tag = turnWall pivot layout tag 2 := by
      cases tag <;> rfl
    have dAt (tag : Bool) : w.innerEndpoint tag = turnWall pivot layout tag 3 := by
      cases tag <;> rfl
    rw [cAt, show d = w.innerEndpoint wall from rfl, dAt]
    exact band
  have clear :
      ¬ Alternates a b x y := by
    have diff : keepCut pivot j ≠ blockCut pivot 0 := by
      intro eq
      have same := congrArg Fin.val eq
      have outside := keep_cut_separated pivot j ne
      change (keepCut pivot j).val = pivot.val + 0 at same
      omega
    have h := layout.links (blockCut pivot 0) (keepCut pivot j) diff.symm
      (by rw [keep_parity]; exact parity.symm) side other
    change ¬ Alternates (layout.wallRank (link (TurnSubdivision.insertPair word pivot true) (blockCut pivot 0) side).1).val
      (layout.wallRank (link (TurnSubdivision.insertPair word pivot true) (blockCut pivot 0) side).2).val
      (layout.wallRank (link (TurnSubdivision.insertPair word pivot true) (keepCut pivot j) other).1).val
      (layout.wallRank (link (TurnSubdivision.insertPair word pivot true) (keepCut pivot j) other).2).val at h
    have old := old_link pivot layout j ne other
    rw [old.1,old.2] at h
    simp only [link,pivot_letter,block_left,block_right] at h
    change ¬ Alternates a (turnWall pivot layout wall 1) x y at h
    simpa only [readB] using h
  have closed := old_link_closed pivot layout j ne other
  simp only [parity,decide_true] at closed
  have relocated := w.relocate_no_alternates (pivot_closed pivot layout side wall) closed clear
  have oldClear := (not_alternates_iff_between_walls
    (fun eq => x_ne_A (w.relocate_injective eq)) (fun eq => y_ne_A (w.relocate_injective eq))
    (fun eq => x_ne_B (w.relocate_injective eq)) (fun eq => y_ne_B (w.relocate_injective eq))).mp relocated
  have relX := w.relocate_between_endpoints wall
    (x := x) (by cases wall <;> exact (base_away pivot layout xBC.2 _).symm) x_ne_D.symm
  have relY := w.relocate_between_endpoints wall
    (x := y) (by cases wall <;> exact (base_away pivot layout yBC.2 _).symm) y_ne_D.symm
  have newBand := relX.trans (sameBand.trans relY.symm)
  have ⟨atA,atD⟩ := pivot_columns pivot
  simp only [linkCrosses,link,contracted,base,atA,atD]
  have rd : (layout.wallRank (wall,blockColumn pivot 3)).val = d := by
    dsimp only [d]
    cases wall <;> rfl
  change ¬ Alternates (w.relocate a) (w.relocate (layout.wallRank (wall,blockColumn pivot 3)).val)
    (w.relocate x) (w.relocate y)
  rw [rd]
  apply (not_alternates_iff_between_walls
    (fun eq => x_ne_A (w.relocate_injective eq)) (fun eq => y_ne_A (w.relocate_injective eq))
    (fun eq => x_ne_D (w.relocate_injective eq)) (fun eq => y_ne_D (w.relocate_injective eq))).mpr
  change BetweenWalls (w.relocate a) (w.relocate b) (w.relocate x) ↔
    BetweenWalls (w.relocate a) (w.relocate b) (w.relocate y) at oldClear
  change BetweenWalls (w.relocate b) (w.relocate d) (w.relocate x) ↔
    BetweenWalls (w.relocate b) (w.relocate d) (w.relocate y) at newBand
  exact between_transfer
    (fun eq => x_ne_A (w.relocate_injective eq)) (fun eq => y_ne_A (w.relocate_injective eq))
    (fun eq => x_ne_B (w.relocate_injective eq)) (fun eq => y_ne_B (w.relocate_injective eq))
    (fun eq => x_ne_D (w.relocate_injective eq)) (fun eq => y_ne_D (w.relocate_injective eq))
    oldClear newBand

private theorem contracted_noncrossing (j k : Fin n) (ne : j ≠ k)
    (parity : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses (contracted pivot layout) (link word j a) (link word k b) := by
  by_cases hj : j = pivot
  · subst j
    exact shortcut_no_cross pivot layout k (Ne.symm ne) parity.symm a b
  by_cases hk : k = pivot
  · subst k
    intro alt
    exact shortcut_no_cross pivot layout j ne parity b a (WallBandSwap.alternates_comm.mp alt)
  have old := layout.links (keepCut pivot j) (keepCut pivot k) (fun eq => ne (keep_cut_injective pivot eq))
    ((keep_parity pivot j).trans (parity.trans (keep_parity pivot k).symm)) a b
  have ja := old_link pivot layout j hj a
  have kb := old_link pivot layout k hk b
  change ¬ Alternates _ _ _ _ at old
  have noncross :
    ¬ Alternates (base pivot layout (link word j a).1) (base pivot layout (link word j a).2)
      (base pivot layout (link word k b).1) (base pivot layout (link word k b).2) := by
    rw [← ja.1, ← ja.2, ← kb.1, ← kb.2]
    exact old
  have same := old_link_closed pivot layout j hj a
  rw [parity] at same
  exact (walls pivot layout).relocate_no_alternates same
    (old_link_closed pivot layout k hk b) noncross

end Layout

/-- Contracting an east pair preserves any enclosing column which is not
one of the removed columns. -/
theorem exists_enclosing_contract_insert_east {first : Bool} {word : Fin n → Junction}
    (pivot : Fin n) (layout : TunnelWallOrder first (TurnSubdivision.insertPair word pivot true))
    (outer : Fin (n + 1))
    (encloses : ∀ q ≠ keepColumn pivot outer, InsideTunnel (wallInterval layout.wallRank q)
      (wallInterval layout.wallRank (keepColumn pivot outer))) :
    ∃ short : TunnelWallOrder first word, ∀ q ≠ outer, InsideTunnel (wallInterval short.wallRank q)
      (wallInterval short.wallRank outer) := by
  obtain ⟨short, compare⟩ := exists_wall_order_of_coordinates (contracted pivot layout)
    (contracted_injective pivot layout) (contracted_ordered pivot layout)
    (contracted_laminar pivot layout) (contracted_step pivot layout)
    (contracted_noncrossing pivot layout)
  have removed := (keep_away_from_removed pivot outer).1
  have outerBounds := encloses (blockColumn pivot 1) removed.symm
  change base pivot layout (false, outer) < (walls pivot layout).b₀ ∧
    (walls pivot layout).b₁ < base pivot layout (true, outer) at outerBounds
  have lowFixed := (walls pivot layout).relocate_fixed_below outerBounds.1
  have highFixed := (walls pivot layout).relocate_fixed_above outerBounds.2
  refine ⟨short, fun q ne => ?_⟩
  have old := encloses (keepColumn pivot q) (fun eq => ne (keep_injective pivot eq))
  change base pivot layout (false, outer) < base pivot layout (false, q) ∧
    base pivot layout (true, q) < base pivot layout (true, outer) at old
  have orderedQ : base pivot layout (false, q) < base pivot layout (true, q) := layout.ordered _
  have lower := (walls pivot layout).relocate_inside outerBounds.1 outerBounds.2 old.1 (orderedQ.trans old.2)
  have upper := (walls pivot layout).relocate_inside outerBounds.1 outerBounds.2 (old.1.trans orderedQ) old.2
  constructor
  · apply (compare _ _).mpr
    simpa only [contracted, lowFixed] using lower.1
  · apply (compare _ _).mpr
    simpa only [contracted, highFixed] using upper.2

private def endColumn (n : Nat) (right : Bool) : Fin (n + 1) :=
  if right then Fin.last n else 0

/-- Some static order encloses every other tunnel in the chosen end column. -/
def HasEnclosingEnd {n : Nat} (word : Fin n → Junction) (right : Bool) : Prop :=
  ∃ (first : Bool) (layout : TunnelWallOrder first word), ∀ q ≠ endColumn n right,
    InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (endColumn n right))

private theorem enclosingEnd_cast {m k : Nat} (len : m = k) (labels : Fin k → Junction) (right : Bool) :
    HasEnclosingEnd (fun i : Fin m => labels (i.cast len)) right ↔ HasEnclosingEnd labels right := by
  subst k
  rfl

private theorem HasEnclosingEnd.reverse {w : List Junction} {right : Bool}
    (enclosing : HasEnclosingEnd w.get right) : HasEnclosingEnd (reverseWord w).get (!right) := by
  obtain ⟨first, layout, outer⟩ := enclosing
  obtain ⟨reversed, compare⟩ := exists_reverseWord_with_ranks layout (v := reverseWord w) rfl
  let v := reverseWord w
  let len : w.length + 1 = v.length + 1 := congrArg (· + 1) (reverseWord_length w).symm
  have atEnd : (endColumn w.length right).rev.cast len = endColumn v.length (!right) := by
    cases right <;> apply Fin.ext <;> simp [endColumn,v]
  refine ⟨_,reversed,fun q ne => ?_⟩
  let old := (q.cast len.symm).rev
  have moved : old.rev.cast len = q := by simp [old]
  have different : old ≠ endColumn w.length right := by
    intro same
    exact ne (moved.symm.trans (same ▸ atEnd))
  have wall (a : Bool) (p : Fin (w.length + 1)) :
      (reversed.wallRank (a,p.rev.cast len)).val = (layout.wallRank (a,p)).val := compare a p
  have inOld := outer old different
  unfold InsideTunnel wallInterval at inOld ⊢
  rw [← atEnd, ← moved, wall, wall, wall, wall]
  exact inOld

private theorem HasEnclosingEnd.prefix_left {u v : List Junction}
    (enclosing : HasEnclosingEnd (u ++ v).get false) : HasEnclosingEnd u.get false := by
  obtain ⟨first, layout, outer⟩ := enclosing
  let interval : JunctionInterval (u ++ v).length u.length := ⟨0, by simp⟩
  have letters : interval.letters (u ++ v).get = u.get := by
    funext j
    simpa only [JunctionInterval.letters, Function.comp_apply, JunctionInterval.junction, interval,
      List.get_eq_getElem, Nat.zero_add] using (List.getElem_append_left (as := u) (bs := v) j.isLt)
  let old := (interval.restrictPartialWallOrder (TunnelInsertion.PartialWallOrder.restrict layout interval.columns))
  obtain ⟨result, compare⟩ := old.complete (fun _ => Finset.mem_univ _)
  have converted : HasEnclosingEnd (interval.letters (u ++ v).get) false := by
    refine ⟨_,result,fun q ne => ?_⟩
    have zero : interval.gap 0 = 0 := rfl
    have before : interval.gap q ≠ 0 := fun eq => ne (interval.gapEmbedding.injective (eq.trans zero.symm))
    have oldInside := outer (interval.gap q) before
    unfold InsideTunnel wallInterval at oldInside ⊢
    refine ⟨(compare (Finset.mem_univ _) (Finset.mem_univ _)).mpr ?_,
      (compare (Finset.mem_univ _) (Finset.mem_univ _)).mpr ?_⟩
    · simpa only [old, JunctionInterval.restrictPartialWallOrder, JunctionInterval.wall,
        TunnelInsertion.PartialWallOrder.restrict, endColumn, Bool.false_eq_true, ↓reduceIte, zero] using oldInside.1
    · simpa only [old, JunctionInterval.restrictPartialWallOrder, JunctionInterval.wall,
        TunnelInsertion.PartialWallOrder.restrict, endColumn, Bool.false_eq_true, ↓reduceIte, zero] using oldInside.2
  rwa [letters] at converted

private theorem keep_endColumn (pivot : Fin n) (right : Bool) :
    keepColumn pivot (endColumn n right) = endColumn (n + 2) right := by
  cases right <;> apply Fin.ext <;> simp [endColumn,keepColumn,pivot.isLt.not_ge]

/-- The two copies of the same turn used in a pair insertion. -/
def turnPair (east : Bool) : List Junction :=
  let j : Junction := if east then .east else .west
  [j,j]

theorem reverse_turnPair (east : Bool) : reverseWord (turnPair east) = turnPair (!east) := by
  cases east <;> rfl

private theorem HasEnclosingEnd.insert_after {leading trailing : List Junction} {j : Junction}
    {right : Bool} (east : Bool) (away : right = true → trailing ≠ [])
    (enclosing : HasEnclosingEnd (leading ++ j :: trailing).get right) :
    HasEnclosingEnd (leading ++ j :: (turnPair east ++ trailing)).get right := by
  let short := leading ++ j :: trailing
  let long := leading ++ j :: (turnPair east ++ trailing)
  let pivot : Fin short.length := ⟨leading.length, by simp [short]⟩
  have size : long.length = short.length + 2 := by simp [long,short,turnPair]; omega
  have letters := TurnSubdivision.insertPair_list_get leading trailing j east pivot rfl size
  obtain ⟨first, layout, outer⟩ := enclosing
  have noDup : endColumn short.length right ≠ pivot.succ := by
    cases dir : right
    · intro same
      have eq := congrArg Fin.val same
      simp [endColumn] at eq
    · intro same
      have n := List.length_pos_of_ne_nil (away dir)
      have eq := congrArg Fin.val same
      simp only [endColumn, ↓reduceIte, Fin.val_last, Fin.val_succ, pivot, short,
        List.length_append,List.length_cons] at eq
      omega
  obtain ⟨result, bounds⟩ := TurnSubdivision.exists_enclosing_insertPair layout pivot east
    (endColumn short.length right) noDup outer
  rw [keep_endColumn] at bounds
  have extended : HasEnclosingEnd (TurnSubdivision.insertPair short.get pivot east) right := ⟨_,result,bounds⟩
  rw [letters] at extended
  exact (enclosingEnd_cast size.symm long.get right).mp extended

private theorem HasEnclosingEnd.contract_east_after {leading trailing : List Junction}
    {j : Junction} {right : Bool}
    (enclosing : HasEnclosingEnd (leading ++ j :: (turnPair true ++ trailing)).get right) :
    HasEnclosingEnd (leading ++ j :: trailing).get right := by
  let short := leading ++ j :: trailing
  let long := leading ++ j :: (turnPair true ++ trailing)
  let pivot : Fin short.length := ⟨leading.length, by simp [short]⟩
  have size : long.length = short.length + 2 := by simp [long,short,turnPair]; omega
  have letters := TurnSubdivision.insertPair_list_get leading trailing j true pivot rfl size
  have aligned : TurnSubdivision.insertPair short.get pivot true =
      fun i => long.get (i.cast size.symm) := letters
  have cast : HasEnclosingEnd (TurnSubdivision.insertPair short.get pivot true) right := by
    rw [aligned]
    exact (enclosingEnd_cast size.symm long.get right).mpr enclosing
  obtain ⟨first, layout, outer⟩ := cast
  have enclosed : ∀ q ≠ keepColumn pivot (endColumn short.length right),
      InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank (keepColumn pivot (endColumn short.length right))) := by
    simpa only [keep_endColumn] using outer
  obtain ⟨result, bounds⟩ := exists_enclosing_contract_insert_east pivot layout _ enclosed
  exact ⟨_,result,bounds⟩

private theorem HasEnclosingEnd.contract_east_of_nonempty_leading {leading trailing : List Junction}
    {right : Bool} (nonempty : leading ≠ [])
    (enclosing : HasEnclosingEnd (leading ++ (turnPair true ++ trailing)).get right) :
    HasEnclosingEnd (leading ++ trailing).get right := by
  rw [← List.dropLast_append_getLast nonempty, List.append_assoc, List.singleton_append] at enclosing ⊢
  exact enclosing.contract_east_after

private theorem HasEnclosingEnd.insert_of_nonempty_leading {leading trailing : List Junction}
    {right : Bool} (east : Bool) (nonempty : leading ≠ []) (away : right = true → trailing ≠ [])
    (enclosing : HasEnclosingEnd (leading ++ trailing).get right) :
    HasEnclosingEnd (leading ++ (turnPair east ++ trailing)).get right := by
  rw [← List.dropLast_append_getLast nonempty, List.append_assoc, List.singleton_append] at enclosing ⊢
  exact enclosing.insert_after east away

/-- Equal-turn pairs before the last junction preserve the existence of an
order with a terminal tunnel enclosing all the others. -/
theorem enclosingEnd_turn_pair_iff {leading trailing : List Junction} (nonempty : trailing ≠ [])
    (east : Bool) :
    HasEnclosingEnd (leading ++ (turnPair east ++ trailing)).get true ↔
      HasEnclosingEnd (leading ++ trailing).get true := by
  constructor
  · intro enclosing
    cases east
    · have back := enclosing.reverse
      rw [reverseWord_append, reverseWord_append,reverse_turnPair, Bool.not_false, List.append_assoc] at back
      change HasEnclosingEnd (reverseWord trailing ++ (turnPair true ++ reverseWord leading)).get false at back
      have short := back.contract_east_of_nonempty_leading (by simpa [reverseWord] using nonempty)
      have result := short.reverse
      change HasEnclosingEnd (reverseWord (reverseWord trailing ++ reverseWord leading)).get true at result
      rwa [reverseWord_append, reverseWord_reverseWord, reverseWord_reverseWord] at result
    · by_cases empty : leading = []
      · subst leading
        simp only [List.nil_append] at enclosing ⊢
        have back := enclosing.reverse
        rw [reverseWord_append, reverse_turnPair] at back
        have short := back.prefix_left
        have result := short.reverse
        change HasEnclosingEnd (reverseWord (reverseWord trailing)).get true at result
        rwa [reverseWord_reverseWord] at result
      · exact enclosing.contract_east_of_nonempty_leading empty
  · intro enclosing
    by_cases empty : leading = []
    · subst leading
      simp only [List.nil_append] at enclosing ⊢
      have back := enclosing.reverse
      have before : HasEnclosingEnd (reverseWord trailing ++ []).get false := by
        rw [List.append_nil]
        exact back
      have inserted := before.insert_of_nonempty_leading (leading := reverseWord trailing) (trailing := [])
        (right := false) (!east) (by simpa [reverseWord] using nonempty) (by simp)
      have result := inserted.reverse
      rw [List.append_nil, reverseWord_append, reverse_turnPair, Bool.not_not, reverseWord_reverseWord] at result
      exact result
    · exact enclosing.insert_of_nonempty_leading east empty (fun _ => nonempty)

/-- Contract a pair of east turns inserted immediately after a junction. -/
theorem flatFoldable_contract_insert_east {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
    (folded : FlatFoldable (Assignment.fromJunctions first (TurnSubdivision.insertPair word pivot true))) :
    FlatFoldable (Assignment.fromJunctions first word) := by
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first _).mp folded
  obtain ⟨short, _⟩ := exists_wall_order_of_coordinates (contracted pivot layout)
    (contracted_injective pivot layout) (contracted_ordered pivot layout)
    (contracted_laminar pivot layout) (contracted_step pivot layout)
    (contracted_noncrossing pivot layout)
  exact (flatFoldable_iff_tunnelWallOrder first _).mpr ⟨short⟩

/-- Contracting three consecutive east turns to one preserves foldability. -/
theorem flatFoldable_contract_east {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
    (east : word pivot = .east)
    (folded : FlatFoldable (Assignment.fromJunctions first (TurnSubdivision.expand word pivot))) :
    FlatFoldable (Assignment.fromJunctions first word) := by
  apply flatFoldable_contract_insert_east pivot
  rw [TurnSubdivision.insertPair_eq_expand pivot true east]
  exact folded

private theorem flatFoldable_contract_insert_east_list (first : Bool) (leading trailing : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ .east :: .east :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ trailing).get) := by
  by_cases empty : leading = []
  · subst leading
    exact (flatFoldable_iff_prepend_terminal_turns first [.east,.east] trailing (by simp)).mp folded
  let pre := leading.dropLast
  let last := leading.getLast empty
  have split : pre ++ [last] = leading := List.dropLast_append_getLast empty
  let short := pre ++ last :: trailing
  let long := pre ++ last :: .east :: .east :: trailing
  have shortEq : short = leading ++ trailing := by
    rw [← split]
    simp [short,List.append_assoc]
  have longEq : long = leading ++ .east :: .east :: trailing := by
    rw [← split]
    simp [long,List.append_assoc]
  let pivot : Fin short.length := ⟨pre.length, by simp [short]⟩
  have size : long.length = short.length+2 := by simp [long,short]; omega
  have letters := TurnSubdivision.insertPair_list_get pre trailing last true pivot rfl size
  rw [← shortEq]
  apply flatFoldable_contract_insert_east pivot
  rw [letters]
  have transfer {m k : Nat} (eq : m = k) (word : Fin k → Junction) :
      FlatFoldable (Assignment.fromJunctions first word) →
        FlatFoldable (Assignment.fromJunctions first (fun j => word (j.cast eq))) := by
    subst k
    exact id
  exact transfer _ long.get (by rw [longEq]; exact folded)

/-- Deleting two consecutive equal turns preserves static flat foldability. -/
theorem flatFoldable_contract_turn_pair (first : Bool) (leading trailing : List Junction) (east : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first
      (leading ++ (if east then .east else .west) :: (if east then .east else .west) :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ trailing).get) := by
  cases east
  · have rev : reverseWord (leading ++ .west :: .west :: trailing) =
        reverseWord trailing ++ .east :: .east :: reverseWord leading := by
      change reverseWord (leading ++ ([.west,.west] ++ trailing)) = _
      simp only [reverseWord_append,List.append_assoc]
      rfl
    change FlatFoldable (Assignment.fromJunctions first (leading ++ .west :: .west :: trailing).get) at folded
    have fold := (flatFoldable_iff_reverseWord first _).mp folded
    rw [rev] at fold
    apply (flatFoldable_iff_reverseWord first _).mpr
    rw [reverseWord_append]
    exact flatFoldable_contract_insert_east_list first _ _ fold
  · exact flatFoldable_contract_insert_east_list first leading trailing folded

/-- A pair of consecutive equal turns can be inserted or removed
at any gap without changing static flat foldability. -/
theorem flatFoldable_turn_pair_iff (first : Bool) (leading trailing : List Junction) (east : Bool) :
    FlatFoldable (Assignment.fromJunctions first
      (leading ++ (if east then .east else .west) :: (if east then .east else .west) :: trailing).get) ↔
    FlatFoldable (Assignment.fromJunctions first (leading ++ trailing).get) := by
  refine ⟨flatFoldable_contract_turn_pair first leading trailing east,?_⟩
  intro fold
  by_cases empty : leading = []
  · subst leading
    exact (flatFoldable_iff_prepend_terminal_turns first
      [if east then .east else .west, if east then .east else .west] trailing
      (by cases east <;> simp)).mpr fold
  let pre := leading.dropLast
  let last := leading.getLast empty
  have split : pre ++ [last] = leading := List.dropLast_append_getLast empty
  rw [← split, List.append_assoc, List.singleton_append] at fold ⊢
  exact TurnSubdivision.flatFoldable_insert_pair first pre trailing last east fold

/-- A triple east or west turn in any context can be contracted to one
turn of the same kind. -/
theorem flatFoldable_contract (first : Bool) (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: turn :: turn :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: trailing).get) := by
  cases turn with
  | north => simp [Junction.switchWalls] at isTurn
  | south => simp [Junction.switchWalls] at isTurn
  | east => exact flatFoldable_contract_turn_pair first leading (.east :: trailing) true folded
  | west => exact flatFoldable_contract_turn_pair first leading (.west :: trailing) false folded

theorem flatFoldable_triple_turn_iff (first : Bool) (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: turn :: turn :: trailing).get) ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: trailing).get) :=
  ⟨flatFoldable_contract first leading trailing turn isTurn,
    TurnSubdivision.flatFoldable_triple_turn first leading trailing turn isTurn⟩

/-- The word contains neither two consecutive east turns nor two
consecutive west turns. -/
def NoEqualTurnPair (w : List Junction) : Prop :=
  ¬ ∃ (leading trailing : List Junction) (east : Bool),
    w = leading ++ (if east then .east else .west) :: (if east then .east else .west) :: trailing

/-- Every maximal run of equal east or west turns has length at most two. -/
def IsReduced (w : List Junction) : Prop :=
  ¬ ∃ (leading trailing : List Junction) (turn : Junction),
    turn.switchWalls = false ∧ w = leading ++ turn :: turn :: turn :: trailing

theorem NoEqualTurnPair.isReduced {w : List Junction} (reduced : NoEqualTurnPair w) : IsReduced w := by
  rintro ⟨leading,trailing,turn,kind,rfl⟩
  cases turn with
  | north | south => simp [Junction.switchWalls] at kind
  | east => exact reduced ⟨leading,.east :: trailing,true,rfl⟩
  | west => exact reduced ⟨leading,.west :: trailing,false,rfl⟩

end MapFolding.TurnContraction
