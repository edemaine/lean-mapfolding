import MapFolding.TunnelLinkOrder
import Mathlib.Tactic.SplitIfs

/-! Exchanging the two pairs of wall bands when a pair of east
turns is removed. The arithmetic of the exchange only depends
on the order of the six walls. -/

namespace MapFolding.TurnContraction

open TunnelWallOrder

/-- Two consecutive half-open intervals of layer ranks. -/
structure WallBandSwap where
  lo : Nat
  mid : Nat
  hi : Nat
  lo_le_mid : lo ≤ mid
  mid_le_hi : mid ≤ hi

namespace WallBandSwap

variable (s : WallBandSwap)

def lower (x : Nat) : Prop := s.lo ≤ x ∧ x < s.mid
def upper (x : Nat) : Prop := s.mid ≤ x ∧ x < s.hi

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

theorem alternates_comm {a b c d : Nat} : Alternates a b c d ↔ Alternates c d a b := by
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
structure NestedWalls where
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

def lowerSwap : WallBandSwap :=
  ⟨w.b₀ + 1, w.c₀, w.d₀ + 1, w.bc₀, w.cd₀.le.trans (Nat.le_succ _)⟩

def upperSwap : WallBandSwap :=
  ⟨w.d₁, w.c₁ + 1, w.b₁, w.dc₁.le.trans (Nat.le_succ _), w.cb₁⟩

def relocate (x : Nat) : Nat := w.upperSwap.move (w.lowerSwap.move x)

theorem relocate_injective : Function.Injective w.relocate :=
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


theorem relocate_fixed_below {x : Nat} (lo : x < w.b₀) : w.relocate x = x := by
  rcases w.relocate_formula (x := x) with h | h | h | h | h | h | h
  · exact h.2
  all_goals have := w.bc₀; have := w.cd₀; have := w.d_order; have := w.dc₁; have := w.cb₁; omega

theorem relocate_fixed_above {x : Nat} (hi : w.b₁ < x) : w.relocate x = x := by
  rcases w.relocate_formula (x := x) with h | h | h | h | h | h | h
  all_goals have := w.bc₀; have := w.cd₀; have := w.d_order; have := w.dc₁; have := w.cb₁; omega

theorem relocate_inside {lo hi x : Nat}
    (left : lo < w.b₀) (right : w.b₁ < hi) (hx : lo < x) (hy : x < hi) :
    lo < w.relocate x ∧ w.relocate x < hi := by
  have := w.bc₀
  have := w.cd₀
  have := w.d_order
  have := w.dc₁
  have := w.cb₁
  rcases w.relocate_formula (x := x) with h | h | h | h | h | h | h <;>
    (try simp only [lowShift, lowSize, highShift, highSize] at h) <;> omega

def IsSurvivingTunnel (a b : Nat) : Prop :=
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
theorem relocated_order {a b : Nat} (survives : w.IsSurvivingTunnel a b) :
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
theorem relocated_laminar {a b c d : Nat} (ab : w.IsSurvivingTunnel a b)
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
def ClosedLink (onShortcutSide : Bool) (a b : Nat) : Prop :=
  if onShortcutSide then
    (w.lowerSwap.upper a ↔ w.lowerSwap.upper b) ∧ (w.upperSwap.lower a ↔ w.upperSwap.lower b)
  else
    (w.lowerSwap.lower a ↔ w.lowerSwap.lower b) ∧ (w.upperSwap.upper a ↔ w.upperSwap.upper b)

theorem relocate_link_lt_iff {onShortcutSide : Bool} {a b : Nat}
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

theorem relocate_no_alternates {onShortcutSide : Bool} {a b c d : Nat}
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

def outerEndpoint (side : Bool) : Nat := if side then w.b₁ else w.b₀
def middleEndpoint (side : Bool) : Nat := if side then w.c₁ else w.c₀
def innerEndpoint (side : Bool) : Nat := if side then w.d₁ else w.d₀

theorem relocate_between_endpoints (side : Bool) {x : Nat}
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

theorem closed_of_outside_inner_bands {a : Nat}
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

theorem switch_endpoint_lt {x : Nat} (side : Bool)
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

end MapFolding.TurnContraction
