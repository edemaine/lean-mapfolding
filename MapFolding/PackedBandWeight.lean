import MapFolding.PackedBand
import Mathlib.Data.ZMod.Basic

/-! A `ZMod 2`-valued weight on word steps that is constant across `BandPair`s
and whose nonzero steps always cross out of one of two bands avoiding a fixed
column `g` must vanish identically. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

/-- Distance in word-step index from a step `k` to a target column `g`,
measured from whichever endpoint of `k` is closer to `g`. -/
def stepDist {w : List Junction} (g : Column w) (k : Fin w.length) : Nat :=
  if k.val < g.val then g.val - (k.val + 1) else k.val - g.val

/-- Walking rightward from a right-facing gate `BandGate B k k.succ` toward an
outside column `g` (`k.val < g.val`, `¬ B g`) produces a paired gate `l`
strictly between `k` and `g`. -/
theorem exists_bandPair_right {w : List Junction} {B : Column w → Prop}
    {k : Fin w.length} {g : Column w}
    (gate : BandGate B k k.succ) (hkg : k.val < g.val) (hg : ¬ B g) :
    ∃ l : Fin w.length, BandPair B k l k.succ l.castSucc ∧ k.val < l.val ∧ l.val < g.val := by
  classical
  let P : Nat → Prop := fun r =>
    ∃ h : k.val + 1 + r < w.length + 1, ¬ B ⟨k.val + 1 + r, h⟩
  have hEx : ∃ r, P r := by
    refine ⟨g.val - (k.val + 1), ?_, ?_⟩
    · have := g.isLt; omega
    · have heq : (⟨k.val + 1 + (g.val - (k.val + 1)), by have := g.isLt; omega⟩ : Column w) = g :=
        Fin.ext (by dsimp; omega)
      rwa [heq]
  let r := Nat.find hEx
  obtain ⟨hr_lt, hr_out⟩ := Nat.find_spec hEx
  have hr_le : r ≤ g.val - (k.val + 1) := by
    refine Nat.find_min' hEx ⟨by have := g.isLt; omega, ?_⟩
    have heq : (⟨k.val + 1 + (g.val - (k.val + 1)), by have := g.isLt; omega⟩ : Column w) = g :=
      Fin.ext (by dsimp; omega)
    rwa [heq]
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have heq : (⟨k.val + 1 + r, hr_lt⟩ : Column w) = k.succ := Fin.ext (by simp [hr0])
    exact hr_out (heq ▸ gate.mem)
  let r' := r - 1
  have hr_eq : r = r' + 1 := by omega
  let l : Fin w.length := ⟨k.val + 1 + r', by have := g.isLt; omega⟩
  have hl_succ_out : ¬ B l.succ := by
    have heq : (⟨k.val + 1 + r, hr_lt⟩ : Column w) = l.succ := Fin.ext (by simp [l, hr_eq]; omega)
    rwa [← heq]
  have hseg : InRegionSegment B k.succ l.castSucc := by
    intro c hlo hhi
    have hle : k.succ.val ≤ l.castSucc.val := by simp [l]
    rw [min_eq_left hle] at hlo
    rw [max_eq_right hle] at hhi
    simp only [Fin.val_succ, Fin.val_castSucc, l] at hlo hhi
    let s := c.val - (k.val + 1)
    have hsr : s < r := by omega
    have hns := Nat.find_min hEx hsr
    by_contra hnc
    refine hns ⟨by omega, ?_⟩
    have heq : (⟨k.val + 1 + s, by omega⟩ : Column w) = c := Fin.ext (by dsimp [s]; omega)
    rwa [heq]
  have hl_gate : BandGate B l l.castSucc :=
    ⟨hseg.right_mem, l.succ, Or.inl ⟨rfl, rfl⟩, hl_succ_out⟩
  have hkl : k.val < l.val := by dsimp [l]; omega
  have hne : k ≠ l := fun h => Nat.ne_of_lt hkl (congrArg Fin.val h)
  exact ⟨l, ⟨gate, hl_gate, hne, hseg⟩, hkl, by dsimp [l]; omega⟩

/-- Walking leftward from a left-facing gate `BandGate B k k.castSucc` toward an
outside column `g` (`g.val ≤ k.val`, `¬ B g`) produces a paired gate `l` with
`g.val ≤ l.val < k.val`. -/
theorem exists_bandPair_left {w : List Junction} {B : Column w → Prop}
    {k : Fin w.length} {g : Column w}
    (gate : BandGate B k k.castSucc) (hgk : g.val ≤ k.val) (hg : ¬ B g) :
    ∃ l : Fin w.length, BandPair B k l k.castSucc l.succ ∧ g.val ≤ l.val ∧ l.val < k.val := by
  classical
  let P : Nat → Prop := fun r =>
    ∃ h : k.val - r < w.length + 1, ¬ B ⟨k.val - r, h⟩
  have hEx : ∃ r, P r := by
    refine ⟨k.val - g.val, ?_, ?_⟩
    · have := g.isLt; omega
    · have heq : (⟨k.val - (k.val - g.val), by have := g.isLt; omega⟩ : Column w) = g :=
        Fin.ext (by dsimp; omega)
      rwa [heq]
  let r := Nat.find hEx
  obtain ⟨hr_lt, hr_out⟩ := Nat.find_spec hEx
  have hr_le : r ≤ k.val - g.val := by
    refine Nat.find_min' hEx ⟨by have := g.isLt; omega, ?_⟩
    have heq : (⟨k.val - (k.val - g.val), by have := g.isLt; omega⟩ : Column w) = g :=
      Fin.ext (by dsimp; omega)
    rwa [heq]
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have heq : (⟨k.val - r, hr_lt⟩ : Column w) = k.castSucc := Fin.ext (by simp [hr0])
    exact hr_out (heq ▸ gate.mem)
  let l : Fin w.length := ⟨k.val - r, by have := k.isLt; omega⟩
  have hl_cast_out : ¬ B l.castSucc := by
    have heq : (⟨k.val - r, hr_lt⟩ : Column w) = l.castSucc := Fin.ext (by simp [l])
    rwa [← heq]
  have hseg : InRegionSegment B k.castSucc l.succ := by
    intro c hlo hhi
    have hle : l.succ.val ≤ k.castSucc.val := by simp [l]; omega
    rw [min_eq_right hle] at hlo
    rw [max_eq_left hle] at hhi
    simp only [Fin.val_succ, Fin.val_castSucc, l] at hlo hhi
    let s := k.val - c.val
    have hsr : s < r := by omega
    have hns := Nat.find_min hEx hsr
    by_contra hnc
    refine hns ⟨by have := k.isLt; omega, ?_⟩
    have heq : (⟨k.val - s, by have := k.isLt; omega⟩ : Column w) = c := Fin.ext (by dsimp [s]; omega)
    rwa [heq]
  have hl_gate : BandGate B l l.succ :=
    ⟨hseg.right_mem, l.castSucc, Or.inr ⟨rfl, rfl⟩, hl_cast_out⟩
  have hlk : l.val < k.val := by dsimp [l]; omega
  have hne : k ≠ l := fun h => Nat.ne_of_gt hlk (congrArg Fin.val h)
  exact ⟨l, ⟨gate, hl_gate, hne, hseg⟩, by dsimp [l]; omega, hlk⟩

/-- Any `ZMod 2`-valued step weight constant along `BandPair`s whose nonzero steps
cross out of one of two bands avoiding `g` must vanish everywhere. -/
theorem band_weight_zero {w : List Junction} (B : Bool → Column w → Prop) (g : Column w)
    (outside : ∀ d, ¬ B d g) (Z : Fin w.length → ZMod 2)
    (cross : ∀ k, Z k ≠ 0 → ∀ c t, Ends k c t → ∃ d, B d c ∧ ¬ B d t)
    (paired : ∀ d k l a b, BandPair (B d) k l a b → Z k = Z l) :
    ∀ k, Z k = 0 := by
  classical
  intro k₀
  by_contra hk₀
  have hEx : ∃ m : Nat, ∃ k : Fin w.length, Z k ≠ 0 ∧ stepDist g k = m :=
    ⟨stepDist g k₀, k₀, hk₀, rfl⟩
  obtain ⟨k, hk, hdist⟩ := Nat.find_spec hEx
  by_cases hkg : k.val < g.val
  · obtain ⟨d, hc, ht⟩ := cross k hk k.succ k.castSucc (Or.inr ⟨rfl, rfl⟩)
    have gate : BandGate (B d) k k.succ := ⟨hc, k.castSucc, Or.inr ⟨rfl, rfl⟩, ht⟩
    obtain ⟨l, hpair, hkl, hlg⟩ := exists_bandPair_right gate hkg (outside d)
    have hl : Z l ≠ 0 := (paired d k l k.succ l.castSucc hpair) ▸ hk
    have hlt : stepDist g l < Nat.find hEx := by
      rw [← hdist]
      simp only [stepDist, hkg, hlg, ↓reduceIte]
      omega
    exact Nat.find_min hEx hlt ⟨l, hl, rfl⟩
  · have hgk : g.val ≤ k.val := by omega
    obtain ⟨d, hc, ht⟩ := cross k hk k.castSucc k.succ (Or.inl ⟨rfl, rfl⟩)
    have gate : BandGate (B d) k k.castSucc := ⟨hc, k.succ, Or.inl ⟨rfl, rfl⟩, ht⟩
    obtain ⟨l, hpair, hgl, hlk⟩ := exists_bandPair_left gate hgk (outside d)
    have hl : Z l ≠ 0 := (paired d k l k.castSucc l.succ hpair) ▸ hk
    have hlt : stepDist g l < Nat.find hEx := by
      rw [← hdist]
      have hnl : ¬ l.val < g.val := by omega
      simp only [stepDist, hkg, hnl, ↓reduceIte]
      omega
    exact Nat.find_min hEx hlt ⟨l, hl, rfl⟩

end MapFolding.RayDiagram.Sweep.Packed
