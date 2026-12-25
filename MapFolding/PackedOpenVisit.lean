import MapFolding.PackedReturnShade
import MapFolding.PackedStrictFan

/-! Open visits between consecutive zone crossings and `StrictFanCut`.

Suppose `jL < jR` are consecutive zone crossings (`ConsecutiveCrossings r jL jR`)
for a zone partition `F : Zones s r`, with no same-page requirement on `jL, jR`.
If one boundary crossing `i` is a `TerminalRay` that does NOT split across the
other boundary crossing `j` (`¬ Split s i j`), then the columns strictly outside
the visit `V = [jL.succ, jR.castSucc]` inside `Y = r jL.succ` whose `visitShade`
is `1` form a `StrictFanCut` across `j` (leaving both endpoints of `j` fixed).

Consequently, in a `FewestSplits` stack, `j` is also a `TerminalRay`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k jL jR : Fin w.length} {f : Bool}
    {r : Column w → Column w}

/-- An open visit between consecutive zone crossings `jL < jR` (on the same or
opposite pages), where one boundary crossing `i` is terminal and does not split
across the other boundary crossing `j`.
Order-independent: covers both `j = jL < jR = i` and `i = jL < jR = j`. -/
structure OpenVisit (s : TunnelWallOrder first w.get) (r : Column w → Column w)
    (jL jR j i : Fin w.length) (x y u v : Column w) : Prop where
  cc : ConsecutiveCrossings r jL jR
  term : TerminalRay s i
  noSplit : ¬ Split s i j
  endsJ : Ends j x y
  endsI : Ends i u v
  orient : (j = jL ∧ i = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
           (j = jR ∧ i = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc)

namespace OpenVisit

/-- Construct an `OpenVisit` when `j < i` (`i` terminal, `¬ Split s i j`). -/
theorem of_left (cc : ConsecutiveCrossings r j i) (term : TerminalRay s i)
    (no : ¬ Split s i j) :
    OpenVisit s r j i j i j.castSucc j.succ i.succ i.castSucc :=
  ⟨cc, term, no, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Construct an `OpenVisit` when `i < j` (`i` terminal, `¬ Split s i j`). -/
theorem of_right (cc : ConsecutiveCrossings r i j) (term : TerminalRay s i)
    (no : ¬ Split s i j) :
    OpenVisit s r i j j i j.succ j.castSucc i.castSucc i.succ :=
  ⟨cc, term, no, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem visit_root (h : OpenVisit s r jL jR j i x y u v) (hc : InVisit jL jR c) :
    r c = r jL.succ :=
  inVisit_zone h.cc hc

theorem y_in (h : OpenVisit s r jL jR j i x y u v) : InVisit jL jR y := by
  have lt := h.cc.1
  rcases h.orient with ⟨_, _, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _, _⟩
  · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩

theorem v_in (h : OpenVisit s r jL jR j i x y u v) : InVisit jL jR v := by
  have lt := h.cc.1
  rcases h.orient with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
  · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩

theorem y_root (h : OpenVisit s r jL jR j i x y u v) : r y = r jL.succ :=
  h.visit_root h.y_in

theorem v_root (h : OpenVisit s r jL jR j i x y u v) : r v = r jL.succ :=
  h.visit_root h.v_in

theorem x_root_ne (h : OpenVisit s r jL jR j i x y u v) : r x ≠ r jL.succ := by
  rcases h.orient with ⟨_, _, rfl, _, _, _⟩ | ⟨_, _, rfl, rfl, _, _⟩
  · exact h.cc.2.1
  · rw [← h.y_root]
    exact h.cc.2.2.1.symm

theorem x_root_ne_y (h : OpenVisit s r jL jR j i x y u v) : r x ≠ r y := by
  rw [h.y_root]
  exact h.x_root_ne

theorem j_ray (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r) :
    (w.get j).switchWalls = true := by
  rcases h.orient with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact F.crossing_ray h.cc.2.1
  · exact F.crossing_ray h.cc.2.2.1

/-- No exterior exit on `i`'s page can lie strictly inside the terminal contact `v`. -/
theorem not_inner_v_of_exit (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (rb : r b ≠ r jL.succ) (kpage : k.val % 2 = i.val % 2) :
    ¬ Inner s a v := by
  intro av
  have bv : ¬ Inner s b v := fun inn => rb ((F.same (.inr inn)).trans h.v_root)
  have sp : Split s k i :=
    split_of_exit e av bv h.endsI.reverse kpage h.term.1
  exact h.term.2 k sp

/-- At any exterior exit outside `V`, the `i`-contribution vanishes by terminality of `i`,
leaving only the `j`-term regardless of whether `j` and `i` share a page. -/
theorem shade_exit (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a) (rb : r b ≠ r jL.succ) (f : Bool) :
    visitShade s jL jR (wallAt s f a) =
      if k.val % 2 = j.val % 2 then
        if Inner s a y then (1 : ZMod 2) else 0
      else 0 := by
  rw [visitShade_exit F h.cc e ha rb f]
  rcases h.orient with ⟨rfl, rfl, _, rfl, rfl, _⟩ | ⟨rfl, rfl, _, rfl, rfl, _⟩
  · have hzero : (if k.val % 2 = i.val % 2 then
        if Inner s a i.castSucc then (1 : ZMod 2) else 0 else 0) = 0 := by
      by_cases kp : k.val % 2 = i.val % 2
      · have hnv := h.not_inner_v_of_exit F e rb kp
        rw [ite_eq_left kp, ite_eq_right hnv]
      · exact ite_eq_right kp
    rw [hzero, add_zero]
  · have hzero : (if k.val % 2 = i.val % 2 then
        if Inner s a i.succ then (1 : ZMod 2) else 0 else 0) = 0 := by
      by_cases kp : k.val % 2 = i.val % 2
      · have hnv := h.not_inner_v_of_exit F e rb kp
        rw [ite_eq_left kp, ite_eq_right hnv]
      · exact ite_eq_right kp
    rw [hzero, zero_add]

/-- At any exterior exit outside `V`, `visitShade = 1` iff `k` splits across `j`. -/
theorem shade_exit_eq_one_iff (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a) (rb : r b ≠ r jL.succ) (f : Bool) :
    visitShade s jL jR (wallAt s f a) = 1 ↔ Split s k j := by
  rw [h.shade_exit F e ha rb f]
  constructor
  · intro h1
    by_cases kp : k.val % 2 = j.val % 2
    · rw [ite_eq_left kp] at h1
      have ay : Inner s a y := by
        by_contra hno
        rw [ite_eq_right hno] at h1
        exact (by decide : (0 : ZMod 2) ≠ 1) h1
      have by' : ¬ Inner s b y := fun inn => rb ((F.same (.inr inn)).trans h.y_root)
      exact split_of_exit e ay by' h.endsJ.reverse kp (h.j_ray F)
    · rw [ite_eq_right kp] at h1
      exact ((by decide : (0 : ZMod 2) ≠ 1) h1).elim
  · intro sp
    have kp : k.val % 2 = j.val % 2 := sp.2.2.1
    have ay : Inner s a y := by
      have one := sp.one_in h.endsJ.reverse
      have by' : ¬ Inner s b y := fun inn => rb ((F.same (.inr inn)).trans h.y_root)
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact one.resolve_right by'
      · exact one.resolve_left by'
    rw [ite_eq_left kp, ite_eq_left ay]

/-- The open-visit block inside `Y`: columns in `Y \ V` whose shade is `1`
(automatically on both walls). Unlike `ReturnVisit.block`, the visit `V` itself
is excluded. -/
def block (s : TunnelWallOrder first w.get) (r : Column w → Column w)
    (jL jR : Fin w.length) (a : Column w) : Prop :=
  r a = r jL.succ ∧ ¬ InVisit jL jR a ∧ visitShade s jL jR (wallAt s false a) = 1

theorem mem_block_iff_both_walls :
    block s r jL jR a ↔
      r a = r jL.succ ∧ ¬ InVisit jL jR a ∧
      visitShade s jL jR (wallAt s false a) = 1 ∧
      visitShade s jL jR (wallAt s true a) = 1 := by
  unfold block
  constructor
  · rintro ⟨hr, ha, h0⟩
    exact ⟨hr, ha, h0, (visitShade_wall_indep ha (s := s)).symm.trans h0⟩
  · rintro ⟨hr, ha, h0, _⟩
    exact ⟨hr, ha, h0⟩

private theorem inVisit_exit_cases (h : OpenVisit s r jL jR j i x y u v)
    (e : Ends k a b) (ha : InVisit jL jR a) (hb : ¬ InVisit jL jR b) :
    (k = j ∧ a = y ∧ b = x) ∨ (k = i ∧ a = v ∧ b = u) := by
  have hcases := inVisit_exit_boundary h.cc.1 e ha hb
  rcases h.orient with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hcases
  · exact hcases.symm

/-- Every step leaving `OpenVisit.block` is a split descendant of `j`, with its
`block` endpoint strictly inside `y` and its exterior endpoint strictly inside `x`. -/
theorem block_exit (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (ma : block s r jL jR a) (nb : ¬ block s r jL jR b) :
    Split s k j ∧ Inner s a y ∧ Inner s b x := by
  rcases ma with ⟨hra, haV, hsh⟩
  have hbV : ¬ InVisit jL jR b := by
    intro hbV
    rcases inVisit_exit_boundary h.cc.1 e.reverse hbV haV with ⟨_, _, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact h.cc.2.1 hra
    · exact h.cc.2.2.1.symm (hra.trans (inVisit_zone h.cc hbV).symm)
  have hrb : r b ≠ r jL.succ := by
    intro hrb
    apply nb
    refine ⟨hrb, hbV, ?_⟩
    rw [← visitShade_step_internal F h.cc e haV hbV hra hrb false false]
    exact hsh
  have sp : Split s k j := (h.shade_exit_eq_one_iff F e haV hrb false).mp hsh
  have hay : Inner s a y := by
    have one := sp.one_in h.endsJ.reverse
    have by' : ¬ Inner s b y := fun inn => hrb ((F.same (.inr inn)).trans h.y_root)
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact one.resolve_right by'
    · exact one.resolve_left by'
  have hbx : Inner s b x := by
    have one := sp.one_in h.endsJ
    have ax : ¬ Inner s a x := fun inn => h.x_root_ne ((F.same (.inr inn)).symm.trans hra)
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact one.resolve_left ax
    · exact one.resolve_right ax
  exact ⟨sp, hay, hbx⟩

/-- Conversely, every split descendant of `j` crosses out of `OpenVisit.block`,
from its `y`-side endpoint (in `block`) to its `x`-side endpoint (outside `block`). -/
theorem block_exit_of_split (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (sp : Split s k j) (hay : Inner s a y) (hbx : Inner s b x) :
    block s r jL jR a ∧ ¬ block s r jL jR b := by
  have hrb : r b ≠ r jL.succ := by
    rw [F.same (.inr hbx)]
    exact h.x_root_ne
  have nb : ¬ block s r jL jR b := fun mb => hrb mb.1
  have hbV : ¬ InVisit jL jR b := fun hb => hrb (inVisit_zone h.cc hb)
  have haV : ¬ InVisit jL jR a := by
    intro haV
    rcases h.inVisit_exit_cases e haV hbV with ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩
    · exact Nat.lt_irrefl _ hay.1
    · exact h.noSplit sp
  refine ⟨⟨(F.same (.inr hay)).trans h.y_root, haV,
    (h.shade_exit_eq_one_iff F e haV hrb false).mpr sp⟩, nb⟩

/-- Exact characterization of steps leaving `OpenVisit.block`: they are precisely
the split descendants of `j` (oriented from the strict interior of `y` to the
strict interior of `x`). -/
theorem block_exit_iff (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) :
    (block s r jL jR a ∧ ¬ block s r jL jR b) ↔
      Split s k j ∧ Inner s a y ∧ Inner s b x :=
  ⟨fun ⟨ma, nb⟩ => h.block_exit F e ma nb,
   fun ⟨sp, hay, hbx⟩ => h.block_exit_of_split F e sp hay hbx⟩

/-- `OpenVisit.block` satisfies `StrictFanCut s j x y`. -/
theorem strictFanCut (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r) :
    StrictFanCut s j x y (block s r jL jR) where
  step := h.endsJ
  ray := h.j_ray F
  fixed := fun mx => h.x_root_ne mx.1
  fixed_y := fun my => my.2.1 h.y_in
  flank := fun _ ma => F.flank h.x_root_ne_y (ma.1.trans h.y_root.symm)
  bridge := fun _ _ _ ek nu mv => by
    obtain ⟨sp, hvy, hux⟩ := h.block_exit F ek.reverse mv nu
    exact ⟨sp.2.2.1, sp.1, hux, hvy⟩
  split_cross := fun k sp => by
    have pair : (Inner s k.castSucc x ∧ Inner s k.succ y) ∨
        (Inner s k.castSucc y ∧ Inner s k.succ x) := by
      rcases h.endsJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sp.2.2.2
      · exact sp.2.2.2.symm
    rcases pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨m2, n1⟩ := h.block_exit_of_split F (.inr ⟨rfl, rfl⟩) sp h2 h1
      exact iff_of_false n1 (not_not.mpr m2)
    · obtain ⟨m1, n2⟩ := h.block_exit_of_split F (.inl ⟨rfl, rfl⟩) sp h1 h2
      exact iff_of_true m1 n2

/-- In a `FewestSplits` stack, the non-terminal boundary `j` of an `OpenVisit`
must itself be a `TerminalRay`. -/
theorem terminal (h : OpenVisit s r jL jR j i x y u v) (F : Zones s r)
    (minim : FewestSplits s) : TerminalRay s j :=
  ⟨h.j_ray F, fun _ sp => (h.strictFanCut F).impossible minim sp⟩

end OpenVisit

namespace Zones

/-- For consecutive zone crossings `j < i` with `i` terminal and `¬ Split s i j`,
there exists a `StrictFanCut` across `j` (`j.castSucc` to `j.succ`). -/
theorem exists_strictFanCut_left (F : Zones s r) (cc : ConsecutiveCrossings r j i)
    (term : TerminalRay s i) (no : ¬ Split s i j) :
    ∃ A, StrictFanCut s j j.castSucc j.succ A :=
  ⟨OpenVisit.block s r j i, (OpenVisit.of_left cc term no).strictFanCut F⟩

/-- Mirror: for consecutive zone crossings `i < j` with `i` terminal and
`¬ Split s i j`, there exists a `StrictFanCut` across `j` (`j.succ` to `j.castSucc`). -/
theorem exists_strictFanCut_right (F : Zones s r) (cc : ConsecutiveCrossings r i j)
    (term : TerminalRay s i) (no : ¬ Split s i j) :
    ∃ A, StrictFanCut s j j.succ j.castSucc A :=
  ⟨OpenVisit.block s r i j, (OpenVisit.of_right cc term no).strictFanCut F⟩

/-- In a `FewestSplits` stack, if `j < i` are consecutive zone crossings with
`i` terminal and `¬ Split s i j`, then `j` is also terminal. -/
theorem terminal_of_open_left (F : Zones s r) (minim : FewestSplits s)
    (cc : ConsecutiveCrossings r j i) (term : TerminalRay s i) (no : ¬ Split s i j) :
    TerminalRay s j :=
  (OpenVisit.of_left cc term no).terminal F minim

/-- Mirror: in a `FewestSplits` stack, if `i < j` are consecutive zone crossings
with `i` terminal and `¬ Split s i j`, then `j` is also terminal. -/
theorem terminal_of_open_right (F : Zones s r) (minim : FewestSplits s)
    (cc : ConsecutiveCrossings r i j) (term : TerminalRay s i) (no : ¬ Split s i j) :
    TerminalRay s j :=
  (OpenVisit.of_right cc term no).terminal F minim

end Zones

end MapFolding.RayDiagram.Sweep.Packed
