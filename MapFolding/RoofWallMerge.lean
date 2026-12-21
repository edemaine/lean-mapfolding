import MapFolding.TunnelLinkOrder
import MapFolding.TunnelInsertion
import Mathlib.Tactic.FinCases

namespace MapFolding.ComponentAssembly

open GluingCandidate StackAssembly TunnelInsertion

/-- Classify a wall by its relation to the lower and upper walls
of the roof in its own piece. -/
private def roofSlot (lo hi a : Nat) : Nat :=
  if a < lo then 0 else if a = lo then 1 else if a < hi then 2 else if a = hi then 3 else 4

private theorem roofSlot_zero {lo hi a : Nat} :
    roofSlot lo hi a = 0 ↔ a < lo := by unfold roofSlot; split_ifs <;> simp_all

private theorem roofSlot_one {lo hi a : Nat} :
    roofSlot lo hi a = 1 ↔ a = lo := by unfold roofSlot; split_ifs <;> simp_all; omega

private theorem roofSlot_two {lo hi a : Nat} :
    roofSlot lo hi a = 2 ↔ lo < a ∧ a < hi := by unfold roofSlot; split_ifs <;> simp_all <;> omega

private theorem roofSlot_three {lo hi a : Nat} (good : lo < hi) :
    roofSlot lo hi a = 3 ↔ a = hi := by unfold roofSlot; split_ifs <;> simp_all <;> omega

private theorem roofSlot_four {lo hi a : Nat} (good : lo < hi) :
    roofSlot lo hi a = 4 ↔ hi < a := by unfold roofSlot; split_ifs <;> simp_all <;> omega

private theorem roofSlot_mono {lo hi : Nat} (good : lo < hi) : Monotone (roofSlot lo hi) := by
  intro a b ab
  unfold roofSlot
  split_ifs <;> omega

/-- Keep the order inside each piece, identify the two roof walls
across all pieces, and reverse the piece order above the roof. -/
private def mergedRoofKey (piece : Fin 3) (lo hi rank : Nat) : Nat ×ₗ (Nat ×ₗ Nat) :=
  let slot := roofSlot lo hi rank
  if slot = 1 ∨ slot = 3 then toLex (slot, toLex (0, 0))
  else toLex (slot, toLex (if slot = 4 then 2 - piece.val else piece.val, rank))

private theorem mergedRoofKey_slot {p : Fin 3} {lo hi rank : Nat} :
    (ofLex (mergedRoofKey p lo hi rank)).1 = roofSlot lo hi rank := by
  simp only [mergedRoofKey]
  split <;> rfl

private theorem mergedRoofKey_lt_of_slot_lt {p q : Fin 3} {lo hi rank lo' hi' rank' : Nat}
    (before : roofSlot lo hi rank < roofSlot lo' hi' rank') :
    mergedRoofKey p lo hi rank < mergedRoofKey q lo' hi' rank' := by
  apply Prod.Lex.left
  change (ofLex (mergedRoofKey p lo hi rank)).1 < (ofLex (mergedRoofKey q lo' hi' rank')).1
  rwa [mergedRoofKey_slot, mergedRoofKey_slot]

private theorem mergedRoofKey_lt_within {p : Fin 3} {lo hi a b : Nat} (good : lo < hi) :
    mergedRoofKey p lo hi a < mergedRoofKey p lo hi b ↔ a < b := by
  have forward {a b : Nat} (ab : a < b) : mergedRoofKey p lo hi a < mergedRoofKey p lo hi b := by
    rcases lt_or_eq_of_le (roofSlot_mono good ab.le) with before | same
    · exact mergedRoofKey_lt_of_slot_lt before
    · have neither : ¬ (roofSlot lo hi a = 1 ∨ roofSlot lo hi a = 3) := by
        rintro (one | three)
        · have loA := roofSlot_one.mp one
          have loB := roofSlot_one.mp (same.symm.trans one)
          omega
        · have hiA := (roofSlot_three good).mp three
          have hiB := (roofSlot_three good).mp (same.symm.trans three)
          omega
      simp only [mergedRoofKey]
      rw [← same, ite_eq_right neither, ite_eq_right neither, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, ab⟩⟩
  exact ⟨fun before => Nat.lt_of_not_ge (fun ge => ge.eq_or_lt.elim
    (fun same => by rw [same] at before; exact (lt_irrefl _ before))
    (fun after => (forward after).not_gt before)), forward⟩

private theorem mergedRoofKey_lt_in_slot {p q : Fin 3} {lo hi a lo' hi' b : Nat}
    (same : roofSlot lo hi a = roofSlot lo' hi' b)
    (ordinary : ¬(roofSlot lo hi a = 1 ∨ roofSlot lo hi a = 3)) (different : p ≠ q) :
    mergedRoofKey p lo hi a < mergedRoofKey q lo' hi' b ↔
      if roofSlot lo hi a = 4 then q < p else p < q := by
  simp only [mergedRoofKey]
  rw [← same, ite_eq_right ordinary, ite_eq_right ordinary, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  have ne : p.val ≠ q.val := fun eq => different (Fin.ext eq)
  by_cases above : roofSlot lo hi a = 4
  · simp only [above, ite_true, lt_self_iff_false, true_and, false_or]
    change (2 - p.val < 2 - q.val ∨ 2 - p.val = 2 - q.val ∧ a < b) ↔ q.val < p.val
    have pb := p.isLt
    have qb := q.isLt
    omega
  · simp only [above, ite_false, lt_self_iff_false, true_and, false_or, false_and, or_false, ne, Fin.lt_def]

private theorem roofSlot_shape {lo hi a b : Nat} (width : a < b) (valid : lo < hi)
    (laminar : LaminarTunnels (a,b) (lo,hi)) :
    (roofSlot lo hi a = 0 ∧ roofSlot lo hi b = 0) ∨
    (roofSlot lo hi a = 2 ∧ roofSlot lo hi b = 2) ∨
    (roofSlot lo hi a = 4 ∧ roofSlot lo hi b = 4) ∨
    (roofSlot lo hi a = 0 ∧ roofSlot lo hi b = 4) := by
  simp only [roofSlot_zero, roofSlot_two, roofSlot_four valid]
  unfold LaminarTunnels BelowTunnel InsideTunnel at laminar
  dsimp only at laminar
  omega

/-- The three-piece roof merge keeps the tunnels of different
pieces strictly separated or nested. -/
private theorem mergedRoofKey_laminar_across {p q : Fin 3} (order : p < q)
    {lo hi a b lo' hi' c d : Nat} (width : a < b) (width' : c < d)
    (valid : lo < hi) (valid' : lo' < hi')
    (laminar : LaminarTunnels (a,b) (lo,hi)) (laminar' : LaminarTunnels (c,d) (lo',hi')) :
    let a' := mergedRoofKey p lo hi a
    let b' := mergedRoofKey p lo hi b
    let c' := mergedRoofKey q lo' hi' c
    let d' := mergedRoofKey q lo' hi' d
    b' < c' ∨ d' < a' ∨ (c' < a' ∧ b' < d') ∨ (a' < c' ∧ d' < b') := by
  dsimp only
  have before {x y : Nat} (xc : roofSlot lo hi x < roofSlot lo' hi' y) :
      mergedRoofKey p lo hi x < mergedRoofKey q lo' hi' y :=
    mergedRoofKey_lt_of_slot_lt xc
  have after {x y : Nat} (yc : roofSlot lo' hi' y < roofSlot lo hi x) :
      mergedRoofKey q lo' hi' y < mergedRoofKey p lo hi x :=
    mergedRoofKey_lt_of_slot_lt yc
  have forward {x y n : Nat} (xSlot : roofSlot lo hi x = n) (ySlot : roofSlot lo' hi' y = n)
      (usual : n = 0 ∨ n = 2) : mergedRoofKey p lo hi x < mergedRoofKey q lo' hi' y := by
    have regular : ¬ (roofSlot lo hi x = 1 ∨ roofSlot lo hi x = 3) := by omega
    apply (mergedRoofKey_lt_in_slot (xSlot.trans ySlot.symm) regular order.ne).mpr
    have notHigh : n ≠ 4 := by omega
    rwa [xSlot, ite_eq_right notHigh]
  have backward {x y : Nat} (xSlot : roofSlot lo hi x = 4) (ySlot : roofSlot lo' hi' y = 4) :
      mergedRoofKey q lo' hi' y < mergedRoofKey p lo hi x := by
    have regular : ¬ (roofSlot lo' hi' y = 1 ∨ roofSlot lo' hi' y = 3) := by omega
    apply (mergedRoofKey_lt_in_slot (ySlot.trans xSlot.symm) regular order.ne.symm).mpr
    rwa [ySlot, ite_eq_left rfl]
  rcases roofSlot_shape width valid laminar with ⟨aBand,bBand⟩ | ⟨aBand,bBand⟩ |
    ⟨aBand,bBand⟩ | ⟨aBand,bBand⟩ <;>
    rcases roofSlot_shape width' valid' laminar' with ⟨cBand,dBand⟩ | ⟨cBand,dBand⟩ |
    ⟨cBand,dBand⟩ | ⟨cBand,dBand⟩
  · exact Or.inl (forward bBand cBand (Or.inl rfl))
  · exact Or.inl (before (by omega))
  · exact Or.inl (before (by omega))
  · exact Or.inl (forward bBand cBand (Or.inl rfl))
  · exact Or.inr (Or.inl (after (by omega)))
  · exact Or.inl (forward bBand cBand (Or.inr rfl))
  · exact Or.inl (before (by omega))
  · exact Or.inr (Or.inr (Or.inl ⟨after (by omega), before (by omega)⟩))
  · exact Or.inr (Or.inl (after (by omega)))
  · exact Or.inr (Or.inl (after (by omega)))
  · exact Or.inr (Or.inl (backward aBand dBand))
  · exact Or.inr (Or.inl (backward aBand dBand))
  · exact Or.inr (Or.inr (Or.inr ⟨forward aBand cBand (Or.inl rfl), after (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨before (by omega), after (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨before (by omega), backward bBand dBand⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨forward aBand cBand (Or.inl rfl), backward bBand dBand⟩))

/-- Strict alternation of two links in any linear order. -/
def interleaves {α : Type} [LinearOrder α] (a b c d : α) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
    (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

private theorem interleaves_iff_of_lt {α β : Type} [LinearOrder α] [LinearOrder β]
    (a b c d : Fin 4) {old : Fin 4 → α} {new : Fin 4 → β}
    (compare : ∀ i j, new i < new j ↔ old i < old j) :
    interleaves (new a) (new b) (new c) (new d) ↔ interleaves (old a) (old b) (old c) (old d) := by
  simp only [interleaves, min_lt_iff, max_lt_iff, lt_min_iff, lt_max_iff, compare]

private theorem not_interleaves_of_outside {α : Type} [LinearOrder α] {a b c d : α}
    (cOut : (c < a ∧ c < b) ∨ (a < c ∧ b < c))
    (dOut : (d < a ∧ d < b) ∨ (a < d ∧ b < d)) : ¬ interleaves a b c d := by
  have outside (p : α) (out : (p < a ∧ p < b) ∨ (a < p ∧ b < p)) :
      ¬ (min a b < p ∧ p < max a b) := by
    intro ⟨before, after⟩
    rcases out with ⟨pa, pb⟩ | ⟨ap, bp⟩
    · exact (lt_min pa pb).not_gt before
    · exact (max_lt ap bp).not_gt after
  intro crosses
  rcases crosses with ⟨lo, hi, _⟩ | ⟨_, lo, hi⟩
  · rcases le_total c d with cd | dc
    · rw [min_eq_left cd] at lo hi
      exact outside c cOut ⟨lo, hi⟩
    · rw [min_eq_right dc] at lo hi
      exact outside d dOut ⟨lo, hi⟩
  · rcases le_total c d with cd | dc
    · rw [max_eq_right cd] at lo hi
      exact outside d dOut ⟨lo, hi⟩
    · rw [max_eq_left dc] at lo hi
      exact outside c cOut ⟨lo, hi⟩

/-- The three pieces in wall order and the two walls of the roof
copy in each piece. -/
structure RoofFrame (α : Type) where
  part : α → Fin 3
  rank : α → Nat
  roofLow : Fin 3 → Nat
  roofHigh : Fin 3 → Nat
  good : ∀ i, roofLow i < roofHigh i
  ordered : ∀ {a b}, part a < part b → rank a < rank b

namespace RoofFrame

def slot {α : Type} (frame : RoofFrame α) (a : α) : Nat :=
  roofSlot (frame.roofLow (frame.part a)) (frame.roofHigh (frame.part a)) (frame.rank a)

def key {α : Type} (frame : RoofFrame α) (a : α) : Nat ×ₗ (Nat ×ₗ Nat) :=
  mergedRoofKey (frame.part a) (frame.roofLow (frame.part a)) (frame.roofHigh (frame.part a)) (frame.rank a)

theorem lt_within {α : Type} {frame : RoofFrame α} {a b : α} (same : frame.part a = frame.part b) :
    frame.key a < frame.key b ↔ frame.rank a < frame.rank b := by
  unfold key
  rw [same]
  exact mergedRoofKey_lt_within (frame.good _)

private theorem lt_of_slot_lt {α : Type} {frame : RoofFrame α} {a b : α} (before : frame.slot a < frame.slot b) :
    frame.key a < frame.key b := mergedRoofKey_lt_of_slot_lt before

private theorem within_slot_lt {α : Type} {frame : RoofFrame α} {a b : α}
    (same : frame.slot a = frame.slot b) (ordinary : ¬(frame.slot a = 1 ∨ frame.slot a = 3))
    (different : frame.part a ≠ frame.part b) :
    frame.key a < frame.key b ↔ if frame.slot a = 4 then frame.part b < frame.part a else frame.part a < frame.part b :=
  mergedRoofKey_lt_in_slot same ordinary different

theorem lt_iff_at_inside {α : Type} {frame : RoofFrame α} {a b : α}
    (ha : frame.slot a = 2) (hb : frame.slot b = 2) : frame.key a < frame.key b ↔ frame.rank a < frame.rank b := by
  by_cases same : frame.part a = frame.part b
  · exact lt_within same
  have compare : frame.key a < frame.key b ↔ frame.part a < frame.part b := by
    rw [within_slot_lt (ha.trans hb.symm) (by omega) same, ha]
    rfl
  exact compare.trans ⟨frame.ordered, fun old => lt_of_not_ge fun ge =>
    (frame.ordered (lt_of_le_of_ne ge (Ne.symm same))).not_gt old⟩

private theorem outside_shared_slot {α : Type} {frame : RoofFrame α} {a b c : α}
    (ab : frame.slot a = frame.slot b)
    (regular : ¬(frame.slot a = 1 ∨ frame.slot a = 3))
    (separate : (frame.part c < frame.part a ∧ frame.part c < frame.part b) ∨
      (frame.part a < frame.part c ∧ frame.part b < frame.part c)) :
    (frame.key c < frame.key a ∧ frame.key c < frame.key b) ∨
      (frame.key a < frame.key c ∧ frame.key b < frame.key c) := by
  rcases lt_trichotomy (frame.slot c) (frame.slot a) with early | eq | late
  · exact Or.inl ⟨lt_of_slot_lt early, lt_of_slot_lt (ab ▸ early)⟩
  · have regC : ¬(frame.slot c = 1 ∨ frame.slot c = 3) := eq.symm ▸ regular
    have regB : ¬(frame.slot b = 1 ∨ frame.slot b = 3) := ab ▸ regular
    by_cases high : frame.slot a = 4
    · rcases separate with ⟨loA, loB⟩ | ⟨hiA, hiB⟩
      · exact Or.inr ⟨(within_slot_lt eq.symm regular loA.ne.symm).mpr (by simpa only [high, ite_true] using loA),
          (within_slot_lt (ab.symm.trans eq.symm) regB loB.ne.symm).mpr (by simpa only [← ab, high, ite_true] using loB)⟩
      · exact Or.inl ⟨(within_slot_lt eq regC hiA.ne.symm).mpr (by simpa only [eq, high, ite_true] using hiA),
          (within_slot_lt (eq.trans ab) regC hiB.ne.symm).mpr (by simpa only [eq, high, ite_true] using hiB)⟩
    · rcases separate with ⟨loA, loB⟩ | ⟨hiA, hiB⟩
      · exact Or.inl ⟨(within_slot_lt eq regC loA.ne).mpr (by simpa only [eq, high, ite_false] using loA),
          (within_slot_lt (eq.trans ab) regC loB.ne).mpr (by simpa only [eq, high, ite_false] using loB)⟩
      · exact Or.inr ⟨(within_slot_lt eq.symm regular hiA.ne).mpr (by simpa only [high, ite_false] using hiA),
          (within_slot_lt (ab.symm.trans eq.symm) regB hiB.ne).mpr (by simpa only [← ab, high, ite_false] using hiB)⟩
  · exact Or.inr ⟨lt_of_slot_lt late, lt_of_slot_lt (ab ▸ late)⟩

end RoofFrame

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly.RoofFrame

private theorem compare_four {α : Type} (frame : RoofFrame α) {a b c d : α}
    (compare : ∀ p ∈ [a,b,c,d], ∀ q ∈ [a,b,c,d], frame.key p < frame.key q ↔ frame.rank p < frame.rank q) :
    interleaves (frame.key a) (frame.key b) (frame.key c) (frame.key d) ↔
      interleaves (frame.rank a) (frame.rank b) (frame.rank c) (frame.rank d) := by
  let walls : Fin 4 → α := ![a,b,c,d]
  have member (i : Fin 4) : walls i ∈ [a,b,c,d] := by fin_cases i <;> simp [walls]
  exact interleaves_iff_of_lt 0 1 2 3 (old := fun i => frame.rank (walls i))
    (new := fun i => frame.key (walls i)) (fun i j => compare _ (member i) _ (member j))

/-- A link in the two pieces joined on its page. A link that
joins the pieces lies strictly inside both roof copies. -/
structure ActiveLink {α : Type} (frame : RoofFrame α) (inactive : Fin 3) (a b : α) : Prop where
  active₁ : frame.part a ≠ inactive
  active₂ : frame.part b ≠ inactive
  sameSlot : frame.slot a = frame.slot b
  ordinary : ¬ (frame.slot a = 1 ∨ frame.slot a = 3)
  across : frame.slot a ≠ 2 → frame.part a = frame.part b

private theorem active_inside {α : Type} {frame : RoofFrame α} {inactive : Fin 3} {a b c d : α}
    (e : ActiveLink frame inactive a b) (f : ActiveLink frame inactive c d)
    (same : frame.slot a = frame.slot c) (inside : frame.slot a = 2)
    (old : ¬ interleaves (frame.rank a) (frame.rank b) (frame.rank c) (frame.rank d)) :
    ¬ interleaves (frame.key a) (frame.key b) (frame.key c) (frame.key d) := by
  have allInside (u : α) (um : u ∈ [a,b,c,d]) : frame.slot u = 2 := by
    have bInside := e.sameSlot.symm.trans inside
    have cInside := same.symm.trans inside
    have dInside := f.sameSlot.symm.trans cInside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at um
    rcases um with rfl | rfl | rfl | rfl
    · exact inside
    · exact bInside
    · exact cInside
    · exact dInside
  exact (compare_four frame (fun p pm q qm => lt_iff_at_inside (allInside p pm) (allInside q qm))).not.mpr old

private theorem active_same_slot {α : Type} {frame : RoofFrame α} {inactive : Fin 3} {a b c d : α}
    (e : ActiveLink frame inactive a b) (f : ActiveLink frame inactive c d)
    (same : frame.slot a = frame.slot c) (external : frame.slot a ≠ 2)
    (old : ¬ interleaves (frame.rank a) (frame.rank b) (frame.rank c) (frame.rank d)) :
    ¬ interleaves (frame.key a) (frame.key b) (frame.key c) (frame.key d) := by
  have ab := e.across external
  have cd := f.across (same ▸ external)
  rcases lt_trichotomy (frame.part a) (frame.part c) with forward | exactSame | backward
  · have cNe : frame.part c ≠ frame.part a := forward.ne.symm
    have dNe : frame.part d ≠ frame.part a := cd ▸ cNe
    have pNe : frame.part c ≠ frame.part b := ab ▸ cNe
    have qNe : frame.part d ≠ frame.part b := ab ▸ dNe
    exact not_interleaves_of_outside
      (outside_shared_slot e.sameSlot e.ordinary (Or.inr ⟨forward, ab ▸ forward⟩))
      (outside_shared_slot e.sameSlot e.ordinary (Or.inr ⟨cd ▸ forward, ab ▸ cd ▸ forward⟩))
  · have allPart (p : α) (pm : p ∈ [a,b,c,d]) : frame.part p = frame.part a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pm
      rcases pm with rfl | rfl | rfl | rfl
      · rfl
      · exact ab.symm
      · exact exactSame.symm
      · exact cd.symm.trans exactSame.symm
    exact (compare_four frame (fun p pm q qm => lt_within ((allPart p pm).trans (allPart q qm).symm))).not.mpr old
  · exact not_interleaves_of_outside
      (outside_shared_slot e.sameSlot e.ordinary (Or.inl ⟨backward, ab ▸ backward⟩))
      (outside_shared_slot e.sameSlot e.ordinary (Or.inl ⟨cd ▸ backward, ab ▸ cd ▸ backward⟩))

/-- A pair of links lying on the active pieces stays noncrossing
when the roof copies merge. -/
private theorem active_links_preserved {α : Type} {frame : RoofFrame α} {inactive : Fin 3} {a b c d : α}
    (e : ActiveLink frame inactive a b) (f : ActiveLink frame inactive c d)
    (old : ¬ interleaves (frame.rank a) (frame.rank b) (frame.rank c) (frame.rank d)) :
    ¬ interleaves (frame.key a) (frame.key b) (frame.key c) (frame.key d) := by
  rcases lt_trichotomy (frame.slot a) (frame.slot c) with before | same | after
  · exact not_interleaves_of_outside
      (Or.inr ⟨lt_of_slot_lt before, lt_of_slot_lt (e.sameSlot ▸ before)⟩)
      (Or.inr ⟨lt_of_slot_lt (f.sameSlot ▸ before), lt_of_slot_lt (e.sameSlot ▸ f.sameSlot ▸ before)⟩)
  · by_cases inside : frame.slot a = 2
    · exact active_inside e f same inside old
    · exact active_same_slot e f same inside old
  · exact not_interleaves_of_outside
      (Or.inl ⟨lt_of_slot_lt after, lt_of_slot_lt (e.sameSlot ▸ after)⟩)
      (Or.inl ⟨lt_of_slot_lt (f.sameSlot ▸ after), lt_of_slot_lt (e.sameSlot ▸ f.sameSlot ▸ after)⟩)

/-- An internal link in the inactive outer piece cannot cross a
link lying on the two pieces joined on the same page. -/
private theorem inactive_link_preserved {α : Type} {frame : RoofFrame α} {inactive : Fin 3} {a b c d : α}
    (outer : inactive = 0 ∨ inactive = 2)
    (e : ActiveLink frame inactive a b) (hc : frame.part c = inactive) (hd : frame.part d = inactive) :
    ¬ interleaves (frame.key a) (frame.key b) (frame.key c) (frame.key d) := by
  have outside (p : α) (part : frame.part p = inactive) :
      (frame.part p < frame.part a ∧ frame.part p < frame.part b) ∨
      (frame.part a < frame.part p ∧ frame.part b < frame.part p) := by
    have pA := e.active₁
    have pB := e.active₂
    have aBound := (frame.part a).isLt
    have bBound := (frame.part b).isLt
    have pa : (frame.part a).val ≠ inactive.val := fun eq => pA (Fin.ext eq)
    have pb : (frame.part b).val ≠ inactive.val := fun eq => pB (Fin.ext eq)
    rw [part]
    rcases outer with zero | two
    · left
      rw [zero] at pa pb ⊢
      change 0 < (frame.part a).val ∧ 0 < (frame.part b).val
      exact ⟨Nat.pos_of_ne_zero pa, Nat.pos_of_ne_zero pb⟩
    · right
      rw [two] at pa pb ⊢
      change (frame.part a).val < 2 ∧ (frame.part b).val < 2
      omega
  exact not_interleaves_of_outside
    (outside_shared_slot e.sameSlot e.ordinary (outside c hc))
    (outside_shared_slot e.sameSlot e.ordinary (outside d hd))

end MapFolding.ComponentAssembly.RoofFrame

namespace MapFolding.ComponentAssembly.RoofFrame

open TunnelWallOrder

theorem key_at_lower_roof {α : Type} {frame : RoofFrame α} {a : α}
    (lo : frame.rank a = frame.roofLow (frame.part a)) :
    frame.key a = toLex (1, toLex (0,0)) := by
  have band : roofSlot (frame.roofLow (frame.part a)) (frame.roofHigh (frame.part a))
      (frame.rank a) = 1 := roofSlot_one.mpr lo
  simp [key, mergedRoofKey, band]

theorem key_at_upper_roof {α : Type} {frame : RoofFrame α} {a : α}
    (hi : frame.rank a = frame.roofHigh (frame.part a)) :
    frame.key a = toLex (3, toLex (0,0)) := by
  have band := (roofSlot_three (frame.good _)).mpr hi
  simp [key, mergedRoofKey, band]

private theorem key_slot {α : Type} {frame : RoofFrame α} {a : α} :
    (ofLex (frame.key a)).1 = frame.slot a := mergedRoofKey_slot

theorem eq_of_key_eq_ordinary {α : Type} {frame : RoofFrame α} {a b : α}
    (inj : Function.Injective frame.rank)
    (ordinary : ¬ (frame.slot a = 1 ∨ frame.slot a = 3)) (keyEq : frame.key a = frame.key b) : a = b := by
  have same : frame.slot a = frame.slot b := key_slot.symm.trans
    ((congrArg (fun key => (ofLex key).1) keyEq).trans key_slot)
  have partEq : frame.part a = frame.part b := by
    by_contra ne
    have compare := within_slot_lt same ordinary ne
    have compare' := within_slot_lt same.symm (same ▸ ordinary) (Ne.symm ne)
    have sameOrder := lt_trichotomy (frame.part a) (frame.part b)
    rcases sameOrder with before | eq | after
    · by_cases above : frame.slot a = 4
      · exact (compare'.mpr (by rwa [← same, ite_eq_left above])).ne keyEq.symm
      · exact (compare.mpr (by rwa [ite_eq_right above])).ne keyEq
    · exact ne eq
    · by_cases above : frame.slot a = 4
      · exact (compare.mpr (by rwa [ite_eq_left above])).ne keyEq
      · exact (compare'.mpr (by rwa [← same, ite_eq_right above])).ne keyEq.symm
  apply inj
  apply le_antisymm
  · exact le_of_not_gt fun after => ((lt_within partEq.symm).mpr after).ne keyEq.symm
  · exact le_of_not_gt fun before => ((lt_within partEq).mpr before).ne keyEq

private theorem roofSlot_eq_of_outside {lo hi a b : Nat} (valid : lo < hi)
    (alo : a ≠ lo) (ahi : a ≠ hi) (blo : b ≠ lo) (bhi : b ≠ hi)
    (outsideLo : ¬ BetweenWalls a b lo) (outsideHi : ¬ BetweenWalls a b hi) :
    roofSlot lo hi a = roofSlot lo hi b := by
  unfold roofSlot
  unfold BetweenWalls at outsideLo outsideHi
  split_ifs <;> omega

private theorem not_between_roof_of_clear_link {a b roof outside : Nat}
    (neA : a ≠ roof) (neB : b ≠ roof)
    (far : (outside < a ∧ outside < b) ∨ (a < outside ∧ b < outside))
    (clear : ¬ Alternates a b roof outside) : ¬ BetweenWalls a b roof := by
  have noFar : ¬ BetweenWalls a b outside := by
    unfold BetweenWalls
    omega
  have na : a ≠ outside := by omega
  have nb : b ≠ outside := by omega
  exact fun hit => noFar ((not_alternates_iff_between_walls neA na neB nb).mp clear |>.mp hit)

/-- The two ghost links prevent any original internal link on their
page from passing through either wall of its own roof. -/
theorem active_internal_link {α : Type} {frame : RoofFrame α} {inactive : Fin 3} {a b : α}
    (active : frame.part a ≠ inactive) (same : frame.part a = frame.part b)
    (aLo : frame.rank a ≠ frame.roofLow (frame.part a))
    (aHi : frame.rank a ≠ frame.roofHigh (frame.part a))
    (bLo : frame.rank b ≠ frame.roofLow (frame.part a))
    (bHi : frame.rank b ≠ frame.roofHigh (frame.part a))
    {lowerGhost upperGhost : α}
    (loOther : frame.part lowerGhost ≠ frame.part a) (hiOther : frame.part upperGhost ≠ frame.part a)
    (loClear : ¬ Alternates (frame.rank a) (frame.rank b) (frame.roofLow (frame.part a)) (frame.rank lowerGhost))
    (hiClear : ¬ Alternates (frame.rank a) (frame.rank b) (frame.roofHigh (frame.part a)) (frame.rank upperGhost)) :
    ActiveLink frame inactive a b := by
  have apart (p : α) (other : frame.part p ≠ frame.part a) :
      (frame.rank p < frame.rank a ∧ frame.rank p < frame.rank b) ∨
        (frame.rank a < frame.rank p ∧ frame.rank b < frame.rank p) := by
    rcases lt_or_gt_of_ne other with lo | hi
    · exact Or.inl ⟨frame.ordered lo, frame.ordered (same ▸ lo)⟩
    · exact Or.inr ⟨frame.ordered hi, frame.ordered (same ▸ hi)⟩
  have loFree := not_between_roof_of_clear_link aLo bLo (apart lowerGhost loOther) loClear
  have hiFree := not_between_roof_of_clear_link aHi bHi (apart upperGhost hiOther) hiClear
  have eq := roofSlot_eq_of_outside (frame.good (frame.part a)) aLo aHi bLo bHi loFree hiFree
  refine ⟨active, same ▸ active, ?_, ?_, fun _ => same⟩
  · unfold slot
    rw [← same]
    exact eq
  · change ¬(roofSlot (frame.roofLow (frame.part a)) (frame.roofHigh (frame.part a)) (frame.rank a) = 1 ∨
      roofSlot (frame.roofLow (frame.part a)) (frame.roofHigh (frame.part a)) (frame.rank a) = 3)
    rw [roofSlot_one, roofSlot_three (frame.good _)]
    exact not_or.mpr ⟨aLo, aHi⟩

end MapFolding.ComponentAssembly.RoofFrame

namespace MapFolding.ComponentAssembly.RoofFrame

private theorem interleaves_comm {α : Type} [LinearOrder α] {a b c d : α} :
    interleaves a b c d ↔ interleaves c d a b := by unfold interleaves; tauto

/-- Identifying the three roof copies preserves same-page
noncrossing for the active pieces and the inactive outer piece. -/
theorem merge_links {α : Type} {frame : RoofFrame α} {inactive : Fin 3} {a b c d : α}
    (outer : inactive = 0 ∨ inactive = 2)
    (e : ActiveLink frame inactive a b ∨ (frame.part a = inactive ∧ frame.part b = inactive))
    (f : ActiveLink frame inactive c d ∨ (frame.part c = inactive ∧ frame.part d = inactive))
    (old : ¬ interleaves (frame.rank a) (frame.rank b) (frame.rank c) (frame.rank d)) :
    ¬ interleaves (frame.key a) (frame.key b) (frame.key c) (frame.key d) := by
  rcases e with e | ⟨aAt,bAt⟩ <;> rcases f with f | ⟨cAt,dAt⟩
  · exact active_links_preserved e f old
  · exact inactive_link_preserved outer e cAt dAt
  · exact interleaves_comm.not.mpr (inactive_link_preserved outer f aAt bAt)
  · have same (p : α) (pm : p ∈ [a,b,c,d]) : frame.part p = inactive := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pm
      rcases pm with rfl | rfl | rfl | rfl
      · exact aAt
      · exact bAt
      · exact cAt
      · exact dAt
    exact (compare_four frame (fun p pm q qm => lt_within ((same p pm).trans (same q qm).symm))).not.mpr old

end MapFolding.ComponentAssembly.RoofFrame

namespace MapFolding.ComponentAssembly.RoofFrame

/-- Merging the three roof copies preserves laminarity of all other
tunnels. Across pieces, every tunnel was laminar with its own copy
of the roof. -/
theorem merge_laminar_except_roof {α : Type} {frame : RoofFrame α} {a b c d : α}
    (abPart : frame.part a = frame.part b) (cdPart : frame.part c = frame.part d)
    (ab : frame.rank a < frame.rank b) (cd : frame.rank c < frame.rank d)
    (localLaminar : frame.part a = frame.part c →
      LaminarTunnels (frame.rank a, frame.rank b) (frame.rank c, frame.rank d))
    (first : LaminarTunnels (frame.rank a, frame.rank b)
      (frame.roofLow (frame.part a), frame.roofHigh (frame.part a)))
    (second : LaminarTunnels (frame.rank c, frame.rank d)
      (frame.roofLow (frame.part c), frame.roofHigh (frame.part c))) :
    frame.key b < frame.key c ∨ frame.key d < frame.key a ∨
      (frame.key c < frame.key a ∧ frame.key b < frame.key d) ∨
      (frame.key a < frame.key c ∧ frame.key d < frame.key b) := by
  rcases lt_trichotomy (frame.part a) (frame.part c) with firstBefore | same | secondBefore
  · have caseAC := mergedRoofKey_laminar_across firstBefore ab cd (frame.good _) (frame.good _) first second
    unfold key
    rw [← abPart, ← cdPart]
    exact caseAC
  · have kept := localLaminar same
    unfold LaminarTunnels BelowTunnel InsideTunnel at kept
    rcases kept with lower | higher | inner | outer
    · exact Or.inl ((lt_within (abPart.symm.trans same)).mpr lower)
    · exact Or.inr (Or.inl ((lt_within (cdPart.symm.trans same.symm)).mpr higher))
    · exact Or.inr (Or.inr (Or.inl ⟨(lt_within same.symm).mpr inner.1,
        (lt_within (abPart.symm.trans (same.trans cdPart))).mpr inner.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(lt_within same).mpr outer.1,
        (lt_within (cdPart.symm.trans (same.symm.trans abPart))).mpr outer.2⟩))
  · have caseCA := mergedRoofKey_laminar_across secondBefore cd ab (frame.good _) (frame.good _) second first
    unfold key
    rw [← abPart, ← cdPart]
    tauto

end MapFolding.ComponentAssembly.RoofFrame

namespace MapFolding.ComponentAssembly

open GluingCandidate StackAssembly TunnelInsertion

def keyInside {α : Type} [LT α] {n : Nat} (key : Wall n → α) (p q : Column n) : Prop :=
  key (false,q) < key (false,p) ∧ key (true,p) < key (true,q)

def keyBelow {α : Type} [LT α] {n : Nat} (key : Wall n → α) (p q : Column n) : Prop :=
  key (true,p) < key (false,q)

def keyStep {α : Type} [LT α] {n : Nat} (key : Wall n → α) (letter : Junction)
    (below : Bool) (p q : Column n) : Prop :=
  match letter with
  | .north => if below then keyBelow key q p else keyBelow key p q
  | .south => if below then keyBelow key p q else keyBelow key q p
  | .east => keyInside key q p
  | .west => keyInside key p q

/-- Rank a linear order on wall keys without changing its tunnel
or link relations. -/
theorem exists_wall_order_of_keys {α : Type} [LinearOrder α] {n : Nat}
    {first : Bool} {letters : Fin n → Junction}
    (key : Wall n → α) (injective : Function.Injective key)
    (ordered : ∀ p, key (false,p) < key (true,p))
    (laminar : ∀ {p q}, p ≠ q →
      keyBelow key p q ∨ keyBelow key q p ∨ keyInside key p q ∨ keyInside key q p)
    (step : ∀ j, keyStep key (letters j) (tunnelPhase first letters j.castSucc) j.castSucc j.succ)
    (links : ∀ (j k : Fin n), j ≠ k → j.val % 2 = k.val % 2 → ∀ a b,
      ¬ interleaves (key (link letters j a).1) (key (link letters j a).2)
        (key (link letters k b).1) (key (link letters k b).2)) :
    ∃ layout : TunnelWallOrder first letters, ∀ a b, layout.wallRank a < layout.wallRank b ↔ key a < key b := by
  obtain ⟨rank, distinct, cmp⟩ :=
    exists_rank_of_coordinates (n := 2 * (n + 1)) (by simp [Fintype.card_prod]) injective
  have rkBelow (p q : Column n) : BelowTunnel (wallInterval rank p) (wallInterval rank q) ↔ keyBelow key p q :=
    cmp _ _
  have rkInside (p q : Column n) : InsideTunnel (wallInterval rank p) (wallInterval rank q) ↔ keyInside key p q :=
    and_congr (cmp _ _) (cmp _ _)
  refine ⟨⟨rank, distinct, fun p => (cmp _ _).mpr (ordered p), ?_, ?_, ?_⟩, cmp⟩
  · intro p q neq
    simp only [rkBelow, rkInside]
    exact laminar neq
  · intro j
    have read := step j
    cases kind : letters j <;> cases phase : tunnelPhase first letters j.castSucc <;>
      simpa only [kind, phase, TunnelStep, keyStep, Bool.false_eq_true, ite_false, ite_true, rkBelow, rkInside] using read
  · intro j k ne page a b
    let ends : Fin 4 → Wall n := ![(link letters j a).1, (link letters j a).2, (link letters k b).1, (link letters k b).2]
    have bridge := interleaves_iff_of_lt 0 1 2 3 (old := key ∘ ends) (new := fun i => (rank (ends i)).val)
      (fun i j => cmp (ends i) (ends j))
    change ¬ interleaves (rank (ends 0)).val (rank (ends 1)).val (rank (ends 2)).val (rank (ends 3)).val
    exact bridge.not.mpr (links j k ne page a b)

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly.RoofFrame

open StackAssembly TunnelInsertion

/-- Assemble the order after identifying the roof walls. The
retained crease links can choose the roof copy in their own piece. -/
theorem exists_merged_layout {n m : Nat} {first : Bool} {letters : Fin n → Junction} {extended : Fin m → Junction}
    (old : PartialWallOrder first extended Finset.univ)
    (frame : RoofFrame (Wall m)) (rankEq : frame.rank = old.coord)
    (byColumn : ∀ p : Column m, frame.part (false,p) = frame.part (true,p))
    (lift : Wall n → Wall m) (cut : Fin n → Fin m)
    (injective : Function.Injective cut)
    (label : ∀ j, extended (cut j) = letters j)
    (phase : ∀ j, tunnelPhase first extended (cut j).castSucc = tunnelPhase first letters j.castSucc)
    (parity : ∀ j, (cut j).val % 2 = j.val % 2)
    (wallKeys : ∀ j a,
      frame.key (lift (a,j.castSucc)) = frame.key (a,(cut j).castSucc) ∧
      frame.key (lift (a,j.succ)) = frame.key (a,(cut j).succ))
    (localOrInside : ∀ j, frame.part (false,(cut j).castSucc) = frame.part (false,(cut j).succ) ∨
      (∀ a, frame.slot (a,(cut j).castSucc) = 2 ∧ frame.slot (a,(cut j).succ) = 2))
    (inactive : Nat → Fin 3) (outer : ∀ page, inactive page = 0 ∨ inactive page = 2)
    (classified : ∀ j a, let ends := link extended (cut j) a
      ActiveLink frame (inactive (j.val % 2)) ends.1 ends.2 ∨
        (frame.part ends.1 = inactive (j.val % 2) ∧ frame.part ends.2 = inactive (j.val % 2)))
    (distinctKeys : Function.Injective (frame.key ∘ lift))
    (ordered : ∀ p, frame.key (lift (false,p)) < frame.key (lift (true,p)))
    (laminar : ∀ {p q}, p ≠ q → keyBelow (frame.key ∘ lift) p q ∨ keyBelow (frame.key ∘ lift) q p ∨
      keyInside (frame.key ∘ lift) p q ∨ keyInside (frame.key ∘ lift) q p) :
    ∃ layout : TunnelWallOrder first letters, ∀ p q,
      layout.wallRank p < layout.wallRank q ↔ frame.key (lift p) < frame.key (lift q) := by
  have parts (a : Bool) (p : Column m) : frame.part (a,p) = frame.part (false,p) := by
    cases a
    · rfl
    · exact (byColumn p).symm
  have comparisons (j : Fin n) (a b : Bool) :
      (frame.key (a,(cut j).castSucc) < frame.key (b,(cut j).succ) ↔
        old.coord (a,(cut j).castSucc) < old.coord (b,(cut j).succ)) ∧
      (frame.key (a,(cut j).succ) < frame.key (b,(cut j).castSucc) ↔
        old.coord (a,(cut j).succ) < old.coord (b,(cut j).castSucc)) := by
    rw [← rankEq]
    rcases localOrInside j with same | both
    · have eq : frame.part (a,(cut j).castSucc) = frame.part (b,(cut j).succ) :=
        (parts a _).trans (same.trans (parts b _).symm)
      have eq' : frame.part (a,(cut j).succ) = frame.part (b,(cut j).castSucc) :=
        (parts a _).trans (same.symm.trans (parts b _).symm)
      exact ⟨lt_within eq, lt_within eq'⟩
    · exact ⟨lt_iff_at_inside (both a).1 (both b).2, lt_iff_at_inside (both a).2 (both b).1⟩
  apply exists_wall_order_of_keys (frame.key ∘ lift) distinctKeys ordered laminar
  · intro j
    have oldStep := old.step (cut j) ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    rw [label j, phase j] at oldStep
    have sameLC (a b : Bool) :
        frame.key (lift (a,j.castSucc)) < frame.key (lift (b,j.succ)) ↔
          old.coord (a,(cut j).castSucc) < old.coord (b,(cut j).succ) := by
      rw [(wallKeys j a).1, (wallKeys j b).2]
      exact (comparisons j a b).1
    have sameRC (a b : Bool) :
        frame.key (lift (a,j.succ)) < frame.key (lift (b,j.castSucc)) ↔
          old.coord (a,(cut j).succ) < old.coord (b,(cut j).castSucc) := by
      rw [(wallKeys j a).2, (wallKeys j b).1]
      exact (comparisons j a b).2
    cases letter : letters j <;> cases ph : tunnelPhase first letters j.castSucc <;>
      simpa only [letter, ph, TunnelStep, keyStep, keyBelow, keyInside, coordinateInterval, BelowTunnel,
        InsideTunnel, Function.comp_apply, ite_true, ite_false, Bool.false_eq_true, sameLC, sameRC] using oldStep
  · intro j k ne same a b
    let e := link extended (cut j) a
    let f := link extended (cut k) b
    have oldClear : ¬ interleaves (frame.rank e.1) (frame.rank e.2) (frame.rank f.1) (frame.rank f.2) := by
      have folded := (parity j).trans (same.trans (parity k).symm)
      rw [rankEq]
      exact old.links (cut j) (cut k) ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩ (fun eq => ne (injective eq)) folded a b
    have ce := classified j a
    have cf := classified k b
    change ActiveLink frame (inactive _) f.1 f.2 ∨
      (frame.part f.1 = inactive _ ∧ frame.part f.2 = inactive _) at cf
    rw [← same] at cf
    have safe := merge_links (outer (j.val % 2)) ce cf oldClear
    unfold e f at safe
    simpa only [Function.comp_apply, link, label, (wallKeys j a).1, (wallKeys k b).1, (wallKeys j (a ^^ (letters j).switchWalls)).2,
      (wallKeys k (b ^^ (letters k).switchWalls)).2] using safe

end MapFolding.ComponentAssembly.RoofFrame

namespace MapFolding.ComponentAssembly.RoofFrame

theorem slot_eq_inside {α : Type} {frame : RoofFrame α} {a : α} :
    frame.slot a = 2 ↔ frame.roofLow (frame.part a) < frame.rank a ∧
      frame.rank a < frame.roofHigh (frame.part a) := roofSlot_two

theorem slot_eq_lower_wall {α : Type} {frame : RoofFrame α} {a : α} :
    frame.slot a = 1 ↔ frame.rank a = frame.roofLow (frame.part a) := roofSlot_one

theorem slot_eq_upper_wall {α : Type} {frame : RoofFrame α} {a : α} :
    frame.slot a = 3 ↔ frame.rank a = frame.roofHigh (frame.part a) := roofSlot_three (frame.good _)

end MapFolding.ComponentAssembly.RoofFrame
