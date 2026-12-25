import MapFolding.PackedInsideStep
import MapFolding.PackedParityClasses

/-! Reindex the labels of both bands by word steps. This common domain
lets one parity calculation apply to both bands. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {g : Column w} {B : Bool → Column w → Prop}
    {d : Bool} {i j k : Fin w.length}

noncomputable def ancestorBit (s : TunnelWallOrder first w.get) (i k : Fin w.length) :
    ZMod 2 := bit₂ (i = k ∨ Split s i k)

noncomputable def stepLabel (s : TunnelWallOrder first w.get) (D : Column w → Prop)
    (i : Fin w.length) (P : Fin w.length × Fin w.length) : ZMod 2 :=
  bit₂ (∃ a b, BandPair D P.1 P.2 a b) * (ancestorBit s i P.1 + ancestorBit s i P.2)

theorem ChildBands.label_eq (h : ChildBands s g B) {j : Site (B d)}
    (hj : InsideStep B j.step) (a b : Site (B d)) :
    (h.band d).tree.label j (a, b) = stepLabel s (B d) j.step (a.step, b.step) := by
  have iff : (h.band d).tree.mate a b ↔ ∃ x y, BandPair (B d) a.step b.step x y := by
    constructor
    · exact fun pair => ⟨a.col, b.col, pair⟩
    · rintro ⟨x, y, pair⟩
      obtain rfl := pair.left.unique_col a.gate
      obtain rfl := pair.right.unique_col b.gate
      exact pair
  simp only [ContactTree.label, stepLabel, ancestorBit, iff, h.under_iff hj]

theorem ChildBands.stepLabel_ne (h : ChildBands s g B) {j : Site (B d)}
    (hj : InsideStep B j.step) (ne : stepLabel s (B d) j.step ≠ 0) :
    (h.band d).tree.label j ≠ 0 := by
  intro zero
  apply ne
  funext ⟨k,l⟩
  by_cases pair : ∃ a b, BandPair (B d) k l a b
  · obtain ⟨a, b, p⟩ := pair
    exact (h.label_eq hj ⟨k, a, p.left⟩ ⟨l, b, p.right⟩).symm.trans
      (congrFun zero (⟨k, a, p.left⟩, ⟨l, b, p.right⟩))
  · exact (congrArg (· * (ancestorBit s j.step k + ancestorBit s j.step l))
      (bit₂_false _ pair)).trans (zero_mul _)

theorem ChildBands.stepLabel_eq (h : ChildBands s g B) {j m : Site (B d)}
    (hj : InsideStep B j.step) (hm : InsideStep B m.step)
    (eq : (h.band d).tree.label j = (h.band d).tree.label m) :
    stepLabel s (B d) j.step = stepLabel s (B d) m.step := by
  funext ⟨k,l⟩
  by_cases pair : ∃ a b, BandPair (B d) k l a b
  · obtain ⟨a, b, p⟩ := pair
    let A : Site (B d) := ⟨k, a, p.left⟩
    let D : Site (B d) := ⟨l, b, p.right⟩
    exact (h.label_eq hj A D).symm.trans ((congrFun eq (A, D)).trans (h.label_eq hm A D))
  · simp only [stepLabel, bit₂_false _ pair, zero_mul]

theorem stepLabel_pair {D : Column w → Prop} {a b : Column w}
    (p : BandPair D j k a b) (s : TunnelWallOrder first w.get) (i : Fin w.length) :
    ancestorBit s i j + ancestorBit s i k = stepLabel s D i (j, k) := by
  have ex : ∃ a b, BandPair D j k a b := ⟨a, b, p⟩
  simp only [stepLabel, bit₂_true _ ex, one_mul]

end MapFolding.RayDiagram.Sweep.Packed
