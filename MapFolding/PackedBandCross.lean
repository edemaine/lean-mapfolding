import MapFolding.PackedBand
import MapFolding.PackedBandStrand

/-! Strand crossing parity for two disjoint visits of a single `WallBand`.

For two disjoint visits `P = BandPair B j m y v` and `Q = BandPair B k l a b`
of one band `B` (`WallBand s B`), the single-strand shade of strand `t` over `P`
evaluated at strand `f` along `Q` is invariant through `Q`, and at each gate
`(k, a)` of `Q` equals `bandBit s j y k a t f + bandBit s m v k a t f` in
`ZMod 2`. Equating the two ends of `Q` yields `BandPair.strands`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k l m : Fin w.length} {B : Column w → Prop}
    {a b c x y u v : Column w} {t f : Bool}

/-- In a `WallBand`, any wall of a column outside `B` lies either strictly below
all walls of `B` or strictly above all walls of `B`. -/
theorem WallBand.outside_side (band : WallBand s B) (ha : B a) (hx : ¬ B x) (dx : Bool) :
    (∀ ⦃c⦄, B c → ∀ dc, wallAt s dx x < wallAt s dc c) ∨
    (∀ ⦃c⦄, B c → ∀ dc, wallAt s dc c < wallAt s dx x) := by
  have hxa : x ≠ a := fun eq => hx (eq ▸ ha)
  have hne0 : wallAt s dx x ≠ wallAt s false a := wall_diff s hxa dx false
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · left
    intro c hc dc
    have hxc : x ≠ c := fun eq => hx (eq ▸ hc)
    have hne : wallAt s dx x ≠ wallAt s dc c := wall_diff s hxc dx dc
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact (band hc ha hx dc false dx (.inl ⟨h, hlt⟩)).elim
  · right
    intro c hc dc
    have hcx : c ≠ x := fun eq => hx (eq ▸ hc)
    have hne : wallAt s dc c ≠ wallAt s dx x := wall_diff s hcx dc dx
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact (band ha hc hx false dc dx (.inl ⟨hgt, h⟩)).elim

namespace BandPair

/-- Canonical word-order description of a `BandPair B j m y v` when `j < m`. -/
theorem canonical_of_lt (h : BandPair B j m y v) (lt : j.val < m.val) :
    y = j.succ ∧ v = m.castSucc ∧ ¬ B j.castSucc ∧ ¬ B m.succ ∧
      ∀ ⦃c : Column w⦄, InVisit j m c → B c := by
  obtain ⟨x, ej, hnx⟩ := h.left.exit
  obtain ⟨u, em, hnu⟩ := h.right.exit
  have hy : y = j.succ ∧ ¬ B j.castSucc := by
    rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have hvge : j.succ.val ≤ v.val := by
        rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
      have hB : B j.succ := h.seg j.succ
        (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        (by simp only [Fin.val_castSucc, Fin.val_succ] at hvge ⊢; omega)
      exact hnx hB
    · exact ⟨rfl, hnx⟩
  have hv : v = m.castSucc ∧ ¬ B m.succ := by
    rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, hnu⟩
    · exfalso
      have hyle : y.val ≤ m.castSucc.val := by
        rw [hy.1]; simp only [Fin.val_succ, Fin.val_castSucc]; omega
      have hB : B m.castSucc := h.seg m.castSucc
        (by simp only [Fin.val_castSucc, Fin.val_succ] at hyle ⊢; omega)
        (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      exact hnu hB
  refine ⟨hy.1, hv.1, hy.2, hv.2, ?_⟩
  intro c hc
  apply h.seg c
  · rw [hy.1, hv.1]
    have := hc.1
    simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
    omega
  · rw [hy.1, hv.1]
    have := hc.2
    simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
    omega

/-- Two canonically oriented visits `j < m` and `k < l` of `B` with distinct
boundary steps are completely disjoint: every column in `[k.castSucc, l.succ]`
lies outside `InVisit j m`. -/
theorem disjoint_of_lt (h : BandPair B j m y v) (g : BandPair B k l a b)
    (hjm : j.val < m.val) (hkl : k.val < l.val) (jk : j ≠ k) :
    ∀ ⦃c : Column w⦄, k.castSucc.val ≤ c.val → c.val ≤ l.succ.val → ¬ InVisit j m c := by
  obtain ⟨_, _, hnj, _, hBjm⟩ := h.canonical_of_lt hjm
  obtain ⟨_, _, hnk, hnl, hBkl⟩ := g.canonical_of_lt hkl
  intro c hlo hhi hcin
  by_cases hck : c.val = k.castSucc.val
  · exact hnk (Fin.ext hck ▸ hBjm hcin)
  by_cases hcl : c.val = l.succ.val
  · exact hnl (Fin.ext hcl ▸ hBjm hcin)
  have hckl : InVisit k l c := by
    refine ⟨?_, ?_⟩ <;> simp only [Fin.val_succ, Fin.val_castSucc] at hlo hhi hck hcl ⊢ <;> omega
  have hnkIn : ¬ InVisit j m k.castSucc := fun hk => hnk (hBjm hk)
  have hkj : k.val < j.val := by
    have h1 := hcin.1
    have h2 := hcin.2
    have hjkNe : j.val ≠ k.val := Fin.val_ne_of_ne jk
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at h1 h2 hnkIn hckl
    omega
  have hjIn : InVisit k l j.castSucc := by
    have h1 := hcin.1
    have h2 := hckl.2
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at h1 h2 ⊢
    omega
  exact hnj (hBkl hjIn)

/-- Single-strand shade of `visitCols j m` evaluated at any gate `(k, a)` of `B`
whose inside column lies outside `InVisit j m`. -/
theorem shade_gate_eq (h : BandPair B j m y v) (band : WallBand s B)
    (hjm : j.val < m.val) (ga : BandGate B k a) (ha : ¬ InVisit j m a)
    (t f : Bool) :
    shade s (visitCols j m) t (strandWall s f a) =
      bandBit s j y k a t f + bandBit s m v k a t f := by
  obtain ⟨rfl, rfl, _, _, hBjm⟩ := h.canonical_of_lt hjm
  obtain ⟨x, ek, hnx⟩ := ga.exit
  have hx : ¬ InVisit j m x := fun hxV => hnx (hBjm hxV)
  refine shade_strand_gate hjm ek.reverse hx ha t f ?_
  rcases band.outside_side ga.mem hnx (tunnelPhase f w.get x) with hbelow | habove
  · exact .inl ⟨hbelow ga.mem _, fun _ hc => hbelow (hBjm hc) _⟩
  · exact .inr ⟨habove ga.mem _, fun _ hc => habove (hBjm hc) _⟩

/-- Single-strand shade of `visitCols j m` is constant along any disjoint
canonically oriented visit `Q = BandPair B k l a b` of the same band `B`. -/
theorem shade_const_of_disjoint (h : BandPair B j m y v) (g : BandPair B k l a b)
    (band : WallBand s B) (hjm : j.val < m.val) (hkl : k.val < l.val) (jk : j ≠ k)
    (t f : Bool) :
    shade s (visitCols j m) t (strandWall s f a) =
      shade s (visitCols j m) t (strandWall s f b) := by
  obtain ⟨_, _, hnj, hnm, _⟩ := h.canonical_of_lt hjm
  obtain ⟨rfl, rfl, _, _, hBkl⟩ := g.canonical_of_lt hkl
  have hdisj := h.disjoint_of_lt g hjm hkl jk
  have hstep : ∀ u : Fin w.length, k.succ.val ≤ u.castSucc.val → u.succ.val ≤ l.castSucc.val →
      shade s (visitCols j m) t (strandWall s f u.castSucc) =
        shade s (visitCols j m) t (strandWall s f u.succ) := by
    intro u hlo hhi
    have hu1In : InVisit k l u.castSucc :=
      ⟨hlo, by simp only [Fin.val_castSucc, Fin.val_succ] at hhi ⊢; omega⟩
    have hu2In : InVisit k l u.succ :=
      ⟨by simp only [Fin.val_castSucc, Fin.val_succ] at hlo ⊢; omega, hhi⟩
    have hBu1 : B u.castSucc := hBkl hu1In
    have hBu2 : B u.succ := hBkl hu2In
    have hnu1 : ¬ InVisit j m u.castSucc :=
      hdisj (by simp only [Fin.val_castSucc, Fin.val_succ] at hlo ⊢; omega)
        (by simp only [Fin.val_castSucc, Fin.val_succ] at hhi ⊢; omega)
    have hnu2 : ¬ InVisit j m u.succ :=
      hdisj (by simp only [Fin.val_castSucc, Fin.val_succ] at hlo ⊢; omega)
        (by simp only [Fin.val_castSucc, Fin.val_succ] at hhi ⊢; omega)
    have hneJ : u ≠ j := by rintro rfl; exact hnj hBu1
    have hneM : u ≠ m := by rintro rfl; exact hnm hBu2
    exact shade_step_zero hjm u hnu1 hnu2 t f
      (fun hp hbt => band hBu1 hBu2 hnj _ _ _ ((between_strandWall_iff hneJ hp f t).mpr hbt))
      (fun hp hbt => band hBu1 hBu2 hnm _ _ _ ((between_strandWall_iff hneM hp f t).mp hbt))
  suffices ∀ n (c : Column w), c.val = k.succ.val + n → c.val ≤ l.castSucc.val →
      shade s (visitCols j m) t (strandWall s f k.succ) =
        shade s (visitCols j m) t (strandWall s f c) by
    exact this (l.castSucc.val - k.succ.val) l.castSucc
      (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) le_rfl
  intro n
  induction n with
  | zero =>
    intro c hc _
    have hck : c = k.succ := Fin.ext (by omega)
    rw [hck]
  | succ n ih =>
    intro c hc hle
    let u : Fin w.length := ⟨k.succ.val + n, by have := c.isLt; omega⟩
    have huc : u.succ = c := Fin.ext (by change k.succ.val + n + 1 = c.val; omega)
    have hprev := ih u.castSucc rfl (by show k.succ.val + n ≤ l.castSucc.val; omega)
    have hst := hstep u (by show k.succ.val ≤ k.succ.val + n; omega) (by rw [huc]; exact hle)
    rw [← huc]
    exact hprev.trans hst

private theorem strands_of_lt (h : BandPair B j m y v) (g : BandPair B k l a b)
    (band : WallBand s B) (hjm : j.val < m.val) (hkl : k.val < l.val) (jk : j ≠ k)
    (t f : Bool) :
    bandBit s j y k a t f + bandBit s m v k a t f =
      bandBit s j y l b t f + bandBit s m v l b t f := by
  have hdisj := h.disjoint_of_lt g hjm hkl jk
  obtain ⟨rfl, rfl, _, _, _⟩ := g.canonical_of_lt hkl
  have hna : ¬ InVisit j m k.succ :=
    hdisj (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      (by simp only [Fin.val_succ]; omega)
  have hnb : ¬ InVisit j m l.castSucc :=
    hdisj (by simp only [Fin.val_castSucc]; omega)
      (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  rw [← h.shade_gate_eq band hjm g.left hna t f,
      ← h.shade_gate_eq band hjm g.right hnb t f]
  exact h.shade_const_of_disjoint g band hjm hkl jk t f

/-- Strand crossing parity identity for two disjoint visits `P = (j, m, y, v)`
and `Q = (k, l, a, b)` of one band `B`. -/
theorem strands (h : BandPair B j m y v) (g : BandPair B k l a b)
    (band : WallBand s B) (jk : j ≠ k) (jl : j ≠ l) (mk : m ≠ k) (ml : m ≠ l) (t f : Bool) :
    bandBit s j y k a t f + bandBit s m v k a t f =
      bandBit s j y l b t f + bandBit s m v l b t f := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h.ne) with hjm | hmj <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne g.ne) with hkl | hlk
  · exact h.strands_of_lt g band hjm hkl jk t f
  · exact (h.strands_of_lt g.symm band hjm hlk jl t f).symm
  · rw [add_comm (bandBit s j y k a t f), add_comm (bandBit s j y l b t f)]
    exact h.symm.strands_of_lt g band hmj hkl mk t f
  · rw [add_comm (bandBit s j y k a t f), add_comm (bandBit s j y l b t f)]
    exact (h.symm.strands_of_lt g.symm band hmj hlk ml t f).symm

end BandPair

end MapFolding.RayDiagram.Sweep.Packed
