import MapFolding.Stack
import MapFolding.TunnelLinkOrder
import MapFolding.TurnSubdivision
import MapFolding.WordReversal
import Mathlib.Tactic.SplitIfs

/-! Contract three consecutive east or west turns in a static stack.

For east turns, the four tunnels are nested. Before removing the middle
two, we exchange the intervening wall bands on either side of the
innermost tunnel. Noncrossing of the old creases gives a closed band on
each folded side. The band exchanges also preserve laminarity of the
retained tunnels. Reversing the word gives the west-turn construction. -/

namespace MapFolding.TurnContraction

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

/-- A surviving wall lies within the new lower crease exactly when it
lay within the first or the third old lower crease. -/
private theorem relocate_between_lower {outer x : Nat} (outerLow : outer < w.b₀)
    (notB : x ≠ w.b₀) (notC : x ≠ w.c₀) (notD : x ≠ w.d₀) :
    TunnelWallOrder.BetweenWalls (w.relocate outer) (w.relocate w.d₀) (w.relocate x) ↔
      (outer < x ∧ x < w.b₀) ∨ (w.c₀ < x ∧ x < w.d₀) := by
  have hb := w.bc₀
  have hc := w.cd₀
  have hd := w.d_order
  have he := w.dc₁
  have hf := w.cb₁
  have mo := w.relocate_formula (x := outer)
  have md := w.relocate_formula (x := w.d₀)
  have mx := w.relocate_formula (x := x)
  have mo' : w.relocate outer = outer := by omega
  have md' : w.relocate w.d₀ = w.d₀ - w.lowSize := by omega
  rw [mo', md']
  unfold TunnelWallOrder.BetweenWalls
  unfold lowShift lowSize highShift highSize at *
  omega

/-- The corresponding exposure characterization for the upper crease. -/
private theorem relocate_between_upper {outer x : Nat} (outerHigh : w.b₁ < outer)
    (notB : x ≠ w.b₁) (notC : x ≠ w.c₁) (notD : x ≠ w.d₁) :
    TunnelWallOrder.BetweenWalls (w.relocate outer) (w.relocate w.d₁) (w.relocate x) ↔
      (w.b₁ < x ∧ x < outer) ∨ (w.d₁ < x ∧ x < w.c₁) := by
  have hb := w.bc₀
  have hc := w.cd₀
  have hd := w.d_order
  have he := w.dc₁
  have hf := w.cb₁
  have mo := w.relocate_formula (x := outer)
  have md := w.relocate_formula (x := w.d₁)
  have mx := w.relocate_formula (x := x)
  have mo' : w.relocate outer = outer := by omega
  have md' : w.relocate w.d₁ = w.d₁ + w.highShift := by omega
  rw [mo', md']
  unfold TunnelWallOrder.BetweenWalls
  unfold lowShift lowSize highShift highSize at *
  omega

end NestedWalls

open StackAssembly TunnelWallOrder

variable {n : Nat}

private def keepColumn (pivot : Fin n) (col : Fin (n + 1)) : Fin (n + 3) :=
  ⟨if col.val ≤ pivot.val then col.val else col.val + 2, by split_ifs <;> omega⟩

private def keepCut (pivot cut : Fin n) : Fin (n + 2) :=
  ⟨if cut.val ≤ pivot.val then cut.val else cut.val + 2, by split_ifs <;> omega⟩

private theorem keep_injective (pivot : Fin n) : Function.Injective (keepColumn pivot) := by
  intro a b same
  apply Fin.ext
  have eq := congrArg Fin.val same
  change (if a.val ≤ pivot.val then a.val else a.val + 2) =
    (if b.val ≤ pivot.val then b.val else b.val + 2) at eq
  split_ifs at eq <;> omega

private theorem keep_left (pivot cut : Fin n) :
    keepColumn pivot cut.castSucc = (keepCut pivot cut).castSucc := Fin.ext rfl

private theorem keep_right (pivot cut : Fin n) (different : cut ≠ pivot) :
    keepColumn pivot cut.succ = (keepCut pivot cut).succ := by
  apply Fin.ext
  have h := mt Fin.ext different
  change (if cut.val + 1 ≤ pivot.val then cut.val + 1 else cut.val + 1 + 2) =
    (if cut.val ≤ pivot.val then cut.val else cut.val + 2) + 1
  split_ifs <;> omega

private theorem keep_parity (pivot cut : Fin n) :
    (keepCut pivot cut).val % 2 = cut.val % 2 := by
  change (if cut.val ≤ pivot.val then cut.val else cut.val + 2) % 2 = cut.val % 2
  split_ifs <;> omega

private theorem keep_letter (word : Fin n → Junction) (pivot cut : Fin n) :
    TurnSubdivision.expand word pivot (keepCut pivot cut) = word cut := by
  unfold TurnSubdivision.expand
  apply congrArg word
  apply Fin.ext
  change min (keepCut pivot cut).val pivot.val + ((keepCut pivot cut).val - (pivot.val + 2)) = cut.val
  change min (if cut.val ≤ pivot.val then cut.val else cut.val + 2) pivot.val +
    ((if cut.val ≤ pivot.val then cut.val else cut.val + 2) - (pivot.val + 2)) = cut.val
  split_ifs <;> omega

private def turnCut (pivot : Fin n) (offset : Fin 3) : Fin (n + 2) :=
  ⟨pivot.val + offset.val, by omega⟩

private theorem turn_letter (word : Fin n → Junction) (pivot : Fin n) (i : Fin 3) :
    TurnSubdivision.expand word pivot (turnCut pivot i) = word pivot := by
  unfold TurnSubdivision.expand
  apply congrArg word
  apply Fin.ext
  change min (pivot.val + i.val) pivot.val + (pivot.val + i.val - (pivot.val + 2)) = pivot.val
  omega

private def turnColumn (pivot : Fin n) (offset : Fin 4) : Fin (n + 3) :=
  ⟨pivot.val + offset.val, by omega⟩

private theorem keep_away_from_removed (pivot : Fin n) (col : Fin (n + 1)) :
    keepColumn pivot col ≠ turnColumn pivot 1 ∧ keepColumn pivot col ≠ turnColumn pivot 2 := by
  change (⟨if col.val ≤ pivot.val then col.val else col.val + 2, _⟩ : Fin (n + 3)) ≠
    ⟨pivot.val + 1, _⟩ ∧ (⟨if col.val ≤ pivot.val then col.val else col.val + 2, _⟩ : Fin (n + 3)) ≠
    ⟨pivot.val + 2, _⟩
  simp only [ne_eq, Fin.mk.injEq]
  split_ifs <;> omega


private theorem keep_cut_separated (pivot j : Fin n) (ne : j ≠ pivot) :
    (keepCut pivot j).val < pivot.val ∨ pivot.val + 2 < (keepCut pivot j).val := by
  have h := mt Fin.ext ne
  change (if j.val ≤ pivot.val then j.val else j.val + 2) < pivot.val ∨
    pivot.val + 2 < (if j.val ≤ pivot.val then j.val else j.val + 2)
  split_ifs <;> omega

private theorem keep_ends_avoid_shortcut (pivot j : Fin n) (ne : j ≠ pivot)
    (parity : j.val % 2 = pivot.val % 2) :
    (keepCut pivot j).castSucc ≠ turnColumn pivot 0 ∧
    (keepCut pivot j).castSucc ≠ turnColumn pivot 3 ∧
    (keepCut pivot j).succ ≠ turnColumn pivot 0 ∧
    (keepCut pivot j).succ ≠ turnColumn pivot 3 := by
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

private theorem turn_left (pivot : Fin n) (i : Fin 3) :
    (turnCut pivot i).castSucc = turnColumn pivot ⟨i.val, by omega⟩ := Fin.ext rfl

private theorem turn_right (pivot : Fin n) (i : Fin 3) :
    (turnCut pivot i).succ = turnColumn pivot ⟨i.val + 1, by omega⟩ := Fin.ext (by
  change pivot.val + i.val + 1 = pivot.val + (i.val + 1)
  omega)

section Layout

variable {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
  (layout : TunnelWallOrder first (TurnSubdivision.expand word pivot))

private def turnWall (side : Bool) (i : Fin 4) : Nat :=
  (layout.wallRank (side, turnColumn pivot i)).val

private theorem east_inside (east : word pivot = .east) (i : Fin 3) :
    turnWall pivot layout false ⟨i.val, by omega⟩ < turnWall pivot layout false ⟨i.val + 1, by omega⟩ ∧
      turnWall pivot layout true ⟨i.val + 1, by omega⟩ < turnWall pivot layout true ⟨i.val, by omega⟩ := by
  have step := layout.step (turnCut pivot i)
  simpa only [turn_letter, east, TunnelStep, InsideTunnel, wallInterval, turn_left, turn_right, turnWall] using step

private def walls (east : word pivot = .east) : NestedWalls :=
  ⟨turnWall pivot layout false 1, turnWall pivot layout false 2, turnWall pivot layout false 3,
    turnWall pivot layout true 3, turnWall pivot layout true 2, turnWall pivot layout true 1,
    (east_inside pivot layout east 1).1, (east_inside pivot layout east 2).1,
    layout.ordered (turnColumn pivot 3),
    (east_inside pivot layout east 2).2, (east_inside pivot layout east 1).2⟩

private def base (p : Wall n) : Nat := (layout.wallRank (p.1, keepColumn pivot p.2)).val

private def contracted (east : word pivot = .east) (p : Wall n) : Nat :=
  (walls pivot layout east).relocate (base pivot layout p)

private theorem base_injective : Function.Injective (base pivot layout) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ eq
  have same := layout.distinct (Fin.ext eq)
  have eqs : a = b ∧ keepColumn pivot i = keepColumn pivot j := by simpa only [Prod.mk.injEq] using same
  exact Prod.ext eqs.1 (keep_injective pivot eqs.2)

private theorem contracted_injective (east : word pivot = .east) :
    Function.Injective (contracted pivot layout east) :=
  (walls pivot layout east).relocate_injective.comp (base_injective pivot layout)

private theorem base_survives (east : word pivot = .east) (i : Fin (n + 1)) :
    (walls pivot layout east).IsSurvivingTunnel (base pivot layout (false, i)) (base pivot layout (true, i)) := by
  have keep := keep_away_from_removed pivot i
  refine ⟨layout.ordered _, layout.laminar keep.1, layout.laminar keep.2, ?_⟩
  by_cases same : keepColumn pivot i = turnColumn pivot 3
  · exact Or.inl (by simp [base, walls, turnWall, same])
  · exact Or.inr (layout.laminar same)

private theorem contracted_ordered (east : word pivot = .east) (i : Fin (n + 1)) :
    contracted pivot layout east (false, i) < contracted pivot layout east (true, i) :=
  (walls pivot layout east).relocated_order (base_survives pivot layout east i)

private theorem contracted_laminar (east : word pivot = .east) {i j : Fin (n + 1)} (ne : i ≠ j) :
    LaminarTunnels (coordinateInterval (contracted pivot layout east) i)
      (coordinateInterval (contracted pivot layout east) j) :=
  (walls pivot layout east).relocated_laminar (base_survives pivot layout east i)
    (base_survives pivot layout east j) (layout.laminar (fun h => ne (keep_injective pivot h)))


private theorem old_link (j : Fin n) (ne : j ≠ pivot) (side : Bool) :
    (layout.wallRank (link (TurnSubdivision.expand word pivot) (keepCut pivot j) side).1).val =
      base pivot layout (link word j side).1 ∧
    (layout.wallRank (link (TurnSubdivision.expand word pivot) (keepCut pivot j) side).2).val =
      base pivot layout (link word j side).2 := by
  simp [link, base, keep_left, keep_right pivot j ne, keep_letter]

private theorem base_away {i : Fin 4} {p : Wall n}
    (notSame : keepColumn pivot p.2 ≠ turnColumn pivot i) (side : Bool) :
    turnWall pivot layout side i ≠ base pivot layout p := by
  intro eq
  have same := layout.distinct (Fin.ext eq)
  have cols : turnColumn pivot i = keepColumn pivot p.2 :=
    congrArg (fun p : Bool × Fin (n + 3) => p.2) same
  exact notSame cols.symm

private theorem band_closed (east : word pivot = .east) (i : Fin 3) (j : Fin n) (ne : j ≠ pivot)
    (sameSide : (turnCut pivot i).val % 2 = j.val % 2) (side oldSide : Bool)
    (a₀ : keepColumn pivot (link word j oldSide).1.2 ≠ turnColumn pivot ⟨i.val, by omega⟩)
    (a₁ : keepColumn pivot (link word j oldSide).1.2 ≠ turnColumn pivot ⟨i.val + 1, by omega⟩)
    (b₀ : keepColumn pivot (link word j oldSide).2.2 ≠ turnColumn pivot ⟨i.val, by omega⟩)
    (b₁ : keepColumn pivot (link word j oldSide).2.2 ≠ turnColumn pivot ⟨i.val + 1, by omega⟩) :
    let a := turnWall pivot layout side ⟨i.val, by omega⟩
    let b := turnWall pivot layout side ⟨i.val + 1, by omega⟩
    TunnelWallOrder.BetweenWalls a b (base pivot layout (link word j oldSide).1) ↔
      TunnelWallOrder.BetweenWalls a b (base pivot layout (link word j oldSide).2) := by
  have different : turnCut pivot i ≠ keepCut pivot j := by
    intro eq
    have h := congrArg Fin.val eq
    have separated := keep_cut_separated pivot j ne
    change pivot.val + i.val = (keepCut pivot j).val at h
    omega
  have kept := old_link pivot layout j ne oldSide
  have noncrossing := layout.links (turnCut pivot i) (keepCut pivot j) different
      (sameSide.trans (keep_parity pivot j).symm) side oldSide
  change ¬ Alternates _ _ (layout.wallRank (link (TurnSubdivision.expand word pivot)
      (keepCut pivot j) oldSide).1).val
      (layout.wallRank (link (TurnSubdivision.expand word pivot) (keepCut pivot j) oldSide).2).val at noncrossing
  rw [kept.1, kept.2, turn_letter, east] at noncrossing
  simp only [Junction.switchWalls, Bool.xor_false, turn_left, turn_right] at noncrossing
  exact (not_alternates_iff_between_walls (base_away pivot layout a₀ side) (base_away pivot layout b₀ side)
    (base_away pivot layout a₁ side) (base_away pivot layout b₁ side)).mp noncrossing


private theorem old_link_closed (east : word pivot = .east) (j : Fin n) (ne : j ≠ pivot) (side : Bool) :
    (walls pivot layout east).ClosedLink (decide (j.val % 2 = pivot.val % 2))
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
  have ⟨bc₀, cd₀⟩ := east_inside pivot layout east 1
  have ⟨bc₁, cd₁⟩ := east_inside pivot layout east 2
  by_cases same : j.val % 2 = pivot.val % 2
  · have ends := keep_ends_avoid_shortcut pivot j ne same
    have xD : keepColumn pivot p.2 ≠ turnColumn pivot 3 := by
      simpa only [p, link, keep_left] using ends.2.1
    have yD : keepColumn pivot q.2 ≠ turnColumn pivot 3 := by
      simpa only [q, link, keep_right pivot j ne] using ends.2.2.2
    have parity : (turnCut pivot 2).val % 2 = j.val % 2 := by
      change (pivot.val + 2) % 2 = j.val % 2
      omega
    have onLow := band_closed pivot layout east 2 j ne parity false side xp.2 xD yq.2 yD
    have onHigh := band_closed pivot layout east 2 j ne parity true side xp.2 xD yq.2 yD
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
  · have parity : (turnCut pivot 1).val % 2 = j.val % 2 := by
      change (pivot.val + 1) % 2 = j.val % 2
      omega
    have onLow := band_closed pivot layout east 1 j ne parity false side xp.1 xp.2 yq.1 yq.2
    have onHigh := band_closed pivot layout east 1 j ne parity true side xp.1 xp.2 yq.1 yq.2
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


private theorem pivot_columns (pivot : Fin n) :
    keepColumn pivot pivot.castSucc = turnColumn pivot 0 ∧
      keepColumn pivot pivot.succ = turnColumn pivot 3 := by
  constructor <;> apply Fin.ext
  · change (if pivot.val ≤ pivot.val then pivot.val else pivot.val + 2) = pivot.val + 0
    simp
  · change (if pivot.val + 1 ≤ pivot.val then pivot.val + 1 else pivot.val + 1 + 2) = pivot.val + 3
    split_ifs <;> omega

private theorem shortcut_inside (east : word pivot = .east) :
    InsideTunnel (coordinateInterval (contracted pivot layout east) pivot.succ)
      (coordinateInterval (contracted pivot layout east) pivot.castSucc) := by
  let w := walls pivot layout east
  let a := turnWall pivot layout false 0
  let b := turnWall pivot layout true 0
  have old : a < w.b₀ ∧ w.b₁ < b := east_inside pivot layout east 0
  have ⟨keepA, keepD⟩ := pivot_columns pivot
  simp only [coordinateInterval, InsideTunnel, contracted, base, keepA, keepD]
  change w.relocate a < w.relocate w.d₀ ∧ w.relocate w.d₁ < w.relocate b
  have ha := w.relocate_formula (x := a)
  have hd₀ := w.relocate_formula (x := w.d₀)
  have hd₁ := w.relocate_formula (x := w.d₁)
  have hb := w.relocate_formula (x := b)
  have aeq : w.relocate a = a := by
    have := w.bc₀; have := w.cd₀; have := w.d_order; have := w.dc₁; have := w.cb₁
    omega
  have beq : w.relocate b = b := by
    have := w.bc₀; have := w.cd₀; have := w.d_order; have := w.dc₁; have := w.cb₁
    omega
  have d₀eq : w.relocate w.d₀ = w.d₀ - w.lowSize := by
    have := w.bc₀; have := w.cd₀; have := w.d_order; have := w.dc₁; have := w.cb₁
    omega
  have d₁eq : w.relocate w.d₁ = w.d₁ + w.highShift := by
    have := w.bc₀; have := w.cd₀; have := w.d_order; have := w.dc₁; have := w.cb₁
    omega
  rw [aeq, beq, d₀eq, d₁eq]
  have left : w.b₀ < w.d₀ - w.lowSize := by
    have h₁ := w.bc₀
    have h₂ := w.cd₀
    unfold NestedWalls.lowSize
    omega
  have right : w.d₁ + w.highShift < w.b₁ := by
    have h₁ := w.dc₁
    have h₂ := w.cb₁
    unfold NestedWalls.highShift
    omega
  exact ⟨old.1.trans left, right.trans old.2⟩

private theorem contracted_step (east : word pivot = .east) (j : Fin n) :
    TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (coordinateInterval (contracted pivot layout east) j.castSucc)
      (coordinateInterval (contracted pivot layout east) j.succ) := by
  by_cases ne : j = pivot
  · subst j
    simpa only [east, TunnelStep] using shortcut_inside pivot layout east
  · have phase : tunnelPhase first (TurnSubdivision.expand word pivot) (keepColumn pivot j.castSucc) =
        tunnelPhase first word j.castSucc := by
      apply TurnSubdivision.tunnelPhase_expand pivot (by rw [east]; rfl)
      change min (keepColumn pivot j.castSucc).val (pivot.val + 1) +
        ((keepColumn pivot j.castSucc).val - (pivot.val + 3)) = j.val
      change min (if j.val ≤ pivot.val then j.val else j.val + 2) (pivot.val + 1) +
        ((if j.val ≤ pivot.val then j.val else j.val + 2) - (pivot.val + 3)) = j.val
      split_ifs <;> omega
    have old := layout.step (keepCut pivot j)
    rw [keep_letter, ← keep_left, ← keep_right pivot j ne, phase] at old
    have move (side : Bool) :
        (contracted pivot layout east (link word j side).1 < contracted pivot layout east (link word j side).2 ↔
          base pivot layout (link word j side).1 < base pivot layout (link word j side).2) ∧
        (contracted pivot layout east (link word j side).2 < contracted pivot layout east (link word j side).1 ↔
          base pivot layout (link word j side).2 < base pivot layout (link word j side).1) := by
      have closed := old_link_closed pivot layout east j ne side
      refine ⟨(walls pivot layout east).relocate_link_lt_iff closed, ?_⟩
      refine (walls pivot layout east).relocate_link_lt_iff (onShortcutSide := decide (j.val % 2 = pivot.val % 2)) ?_
      generalize decide (j.val % 2 = pivot.val % 2) = onSide at closed ⊢
      cases onSide <;> exact ⟨closed.1.symm, closed.2.symm⟩
    have low := move false
    have high := move true
    cases letter : word j <;> cases orientation : tunnelPhase first word j.castSucc <;>
      simp only [letter, orientation, TunnelStep, coordinateInterval, wallInterval, BelowTunnel, InsideTunnel,
        link, Junction.switchWalls, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
        ite_true, base] at low high old ⊢ <;>
      tauto


private theorem shortcut_no_cross (east : word pivot = .east) (j : Fin n) (ne : j ≠ pivot)
    (parity : j.val % 2 = pivot.val % 2) (side other : Bool) :
    ¬ linkCrosses (contracted pivot layout east) (link word pivot side) (link word j other) := by
  let w := walls pivot layout east
  let p := (link word j other).1
  let q := (link word j other).2
  let x := base pivot layout p
  let y := base pivot layout q
  have remaining := keep_ends_avoid_shortcut pivot j ne parity
  have xCols : keepColumn pivot p.2 ≠ turnColumn pivot 0 ∧
      keepColumn pivot p.2 ≠ turnColumn pivot 3 := by
    simpa only [p, link, keep_left] using ⟨remaining.1, remaining.2.1⟩
  have yCols : keepColumn pivot q.2 ≠ turnColumn pivot 0 ∧
      keepColumn pivot q.2 ≠ turnColumn pivot 3 := by
    simpa only [q, link, keep_right pivot j ne] using remaining.2.2
  have xBC := keep_away_from_removed pivot p.2
  have yBC := keep_away_from_removed pivot q.2
  have firstParity : (turnCut pivot 0).val % 2 = j.val % 2 := by
    change (pivot.val + 0) % 2 = j.val % 2
    omega
  have thirdParity : (turnCut pivot 2).val % 2 = j.val % 2 := by
    change (pivot.val + 2) % 2 = j.val % 2
    omega
  have firstBand := band_closed pivot layout east 0 j ne firstParity side other xCols.1 xBC.1 yCols.1 yBC.1
  have thirdBand := band_closed pivot layout east 2 j ne thirdParity side other xBC.2 xCols.2 yBC.2 yCols.2
  have firstNested := east_inside pivot layout east 0
  have thirdNested := east_inside pivot layout east 2
  have ⟨keepA, keepD⟩ := pivot_columns pivot
  simp only [linkCrosses, link, east, Junction.switchWalls, Bool.xor_false, contracted, base, keepA, keepD]
  change ¬ Alternates (w.relocate (turnWall pivot layout side 0)) (w.relocate (turnWall pivot layout side 3))
    (w.relocate x) (w.relocate y)
  have xA := base_away pivot layout (p := p) xCols.1 side
  have yA := base_away pivot layout (p := q) yCols.1 side
  have xD := base_away pivot layout (p := p) xCols.2 side
  have yD := base_away pivot layout (p := q) yCols.2 side
  apply (not_alternates_iff_between_walls
    (fun eq => xA (w.relocate_injective eq)) (fun eq => yA (w.relocate_injective eq))
    (fun eq => xD (w.relocate_injective eq)) (fun eq => yD (w.relocate_injective eq))).mpr
  cases side
  · have low : turnWall pivot layout false 0 < w.b₀ := firstNested.1
    have xB : x ≠ w.b₀ := (base_away pivot layout (p := p) xBC.1 false).symm
    have yB : y ≠ w.b₀ := (base_away pivot layout (p := q) yBC.1 false).symm
    have xC : x ≠ w.c₀ := (base_away pivot layout (p := p) xBC.2 false).symm
    have yC : y ≠ w.c₀ := (base_away pivot layout (p := q) yBC.2 false).symm
    change TunnelWallOrder.BetweenWalls (w.relocate (turnWall pivot layout false 0)) (w.relocate w.d₀)
        (w.relocate x) ↔
      TunnelWallOrder.BetweenWalls (w.relocate (turnWall pivot layout false 0)) (w.relocate w.d₀)
        (w.relocate y)
    rw [w.relocate_between_lower low xB xC xD.symm, w.relocate_between_lower low yB yC yD.symm]
    change TunnelWallOrder.BetweenWalls (turnWall pivot layout false 0) w.b₀ x ↔
      TunnelWallOrder.BetweenWalls (turnWall pivot layout false 0) w.b₀ y at firstBand
    change TunnelWallOrder.BetweenWalls w.c₀ w.d₀ x ↔ TunnelWallOrder.BetweenWalls w.c₀ w.d₀ y at thirdBand
    have chain := w.cd₀
    simp only [TunnelWallOrder.BetweenWalls] at firstBand thirdBand
    omega
  · have high : w.b₁ < turnWall pivot layout true 0 := firstNested.2
    have xB : x ≠ w.b₁ := (base_away pivot layout (p := p) xBC.1 true).symm
    have yB : y ≠ w.b₁ := (base_away pivot layout (p := q) yBC.1 true).symm
    have xC : x ≠ w.c₁ := (base_away pivot layout (p := p) xBC.2 true).symm
    have yC : y ≠ w.c₁ := (base_away pivot layout (p := q) yBC.2 true).symm
    change TunnelWallOrder.BetweenWalls (w.relocate (turnWall pivot layout true 0)) (w.relocate w.d₁)
        (w.relocate x) ↔
      TunnelWallOrder.BetweenWalls (w.relocate (turnWall pivot layout true 0)) (w.relocate w.d₁)
        (w.relocate y)
    rw [w.relocate_between_upper high xB xC xD.symm, w.relocate_between_upper high yB yC yD.symm]
    change TunnelWallOrder.BetweenWalls (turnWall pivot layout true 0) w.b₁ x ↔
      TunnelWallOrder.BetweenWalls (turnWall pivot layout true 0) w.b₁ y at firstBand
    change TunnelWallOrder.BetweenWalls w.c₁ w.d₁ x ↔ TunnelWallOrder.BetweenWalls w.c₁ w.d₁ y at thirdBand
    have chain := w.dc₁
    simp only [TunnelWallOrder.BetweenWalls] at firstBand thirdBand
    omega

private theorem keep_cut_injective (pivot : Fin n) : Function.Injective (keepCut pivot) := by
  intro a b same
  have h := keep_injective pivot (show keepColumn pivot a.castSucc = keepColumn pivot b.castSucc by
    rw [keep_left, keep_left, same])
  exact Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) h)

private theorem contracted_noncrossing (east : word pivot = .east) (j k : Fin n) (ne : j ≠ k)
    (parity : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses (contracted pivot layout east) (link word j a) (link word k b) := by
  by_cases hj : j = pivot
  · subst j
    exact shortcut_no_cross pivot layout east k (Ne.symm ne) parity.symm a b
  by_cases hk : k = pivot
  · subst k
    intro alt
    exact shortcut_no_cross pivot layout east j ne parity b a (WallBandSwap.alternates_comm.mp alt)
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
  have same := old_link_closed pivot layout east j hj a
  rw [parity] at same
  exact (walls pivot layout east).relocate_no_alternates same
    (old_link_closed pivot layout east k hk b) noncross

end Layout

/-- A stack for an east-turn subdivision can be contracted to a stack for
the original word by swapping the wall bands of the two deleted tunnels. -/
theorem flatFoldable_contract_east {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
    (east : word pivot = .east)
    (folded : FlatFoldable (Assignment.fromJunctions first (TurnSubdivision.expand word pivot))) :
    FlatFoldable (Assignment.fromJunctions first word) := by
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first _).mp folded
  obtain ⟨short, _⟩ := exists_wall_order_of_coordinates (contracted pivot layout east)
    (contracted_injective pivot layout east) (contracted_ordered pivot layout east)
    (contracted_laminar pivot layout east) (contracted_step pivot layout east)
    (contracted_noncrossing pivot layout east)
  exact (flatFoldable_iff_tunnelWallOrder first _).mpr ⟨short⟩


private theorem flatFoldable_contract_east_list (first : Bool) (leading trailing : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ .east :: .east :: .east :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ .east :: trailing).get) := by
  let short := leading ++ .east :: trailing
  let long := leading ++ .east :: .east :: .east :: trailing
  let pivot : Fin short.length := ⟨leading.length, by simp [short]⟩
  have east : short.get pivot = .east := by
    simp [short, pivot, List.get_eq_getElem, List.getElem_append_right]
  have newLen : long.length = short.length + 2 := by simp [long, short]; omega
  have letters := TurnSubdivision.expand_list_get leading trailing .east pivot rfl newLen
  apply flatFoldable_contract_east pivot east
  rw [letters]
  have transfer {m k : Nat} (eq : m = k) (word : Fin k → Junction) :
      FlatFoldable (Assignment.fromJunctions first word) →
        FlatFoldable (Assignment.fromJunctions first (fun j => word (j.cast eq))) := by
    subst k
    exact id
  exact transfer _ _ folded

private theorem reverse_cons_west (w : List Junction) :
    reverseWord (.west :: w) = reverseWord w ++ [.east] := by
  simp [reverseWord, Junction.reverseTurn]

/-- A triple east or west turn in any context can be contracted to one
turn of the same kind. -/
theorem flatFoldable_contract (first : Bool) (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: turn :: turn :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: trailing).get) := by
  cases turn with
  | north => simp [Junction.switchWalls] at isTurn
  | south => simp [Junction.switchWalls] at isTurn
  | east => exact flatFoldable_contract_east_list first leading trailing folded
  | west =>
    let folds (w : List Junction) := FlatFoldable (Assignment.fromJunctions first w.get)
    have backward : folds (reverseWord (leading ++ .west :: .west :: .west :: trailing)) :=
      (flatFoldable_iff_reverseWord first (leading ++ .west :: .west :: .west :: trailing)).mp folded
    apply (flatFoldable_iff_reverseWord first (leading ++ .west :: trailing)).mpr
    change folds (reverseWord (leading ++ .west :: trailing))
    simp only [reverseWord_append, reverse_cons_west, List.append_assoc, List.cons_append, List.nil_append] at backward ⊢
    exact flatFoldable_contract_east_list first (reverseWord trailing) (reverseWord leading) backward

theorem flatFoldable_triple_turn_iff (first : Bool) (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: turn :: turn :: trailing).get) ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: trailing).get) :=
  ⟨flatFoldable_contract first leading trailing turn isTurn,
    TurnSubdivision.flatFoldable_triple_turn first leading trailing turn isTurn⟩

/-- Every maximal run of equal east or west turns has length at most two. -/
def IsReduced (w : List Junction) : Prop :=
  ¬ ∃ (leading trailing : List Junction) (turn : Junction),
    turn.switchWalls = false ∧ w = leading ++ turn :: turn :: turn :: trailing

end MapFolding.TurnContraction
