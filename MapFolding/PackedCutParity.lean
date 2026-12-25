import MapFolding.PackedStepLabel
import MapFolding.PackedParitySupport
import MapFolding.PackedBandWeight
import MapFolding.PackedSplitBranch

/-! On two sides of a cut the branch labels cannot all repeat. Repetition
would give a nonzero weight on the crossings constant across each band
visit, even though the word reaches a column outside both bands. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {g : Column w} {B : Bool → Column w → Prop} {j : Fin w.length}

/-- Some branch has a nonzero label unique among the branches at this cut.
The member of the label class forced by event parity must be external. -/
theorem ChildBands.unique_label (h : ChildBands s g B)
    (hj : InsideStep B j) (bj : SplitBranch s j) :
    ∃ d k, InsideStep B k ∧ SplitBranch s k ∧ stepLabel s (B d) k ≠ 0 ∧
      ∀ l, InsideStep B l → SplitBranch s l →
        stepLabel s (B d) k = stepLabel s (B d) l → k = l := by
  classical
  let A := {k : Fin w.length // InsideStep B k ∧ SplitBranch s k}
  let c := fun (d : Bool) (a : A) => stepLabel s (B d) a.val
  have : Nonempty A := ⟨⟨j, hj, bj⟩⟩
  by_contra no
  have reps : ∀ d a, c d a ≠ 0 → ∃ b, b ≠ a ∧ c d a = c d b := by
    intro d a nz
    by_contra un
    refine no ⟨d, a.val, a.property.1, a.property.2, nz, ?_⟩
    intro l il bl eq
    by_contra diff
    exact un ⟨⟨l, il, bl⟩, fun e => diff (congrArg Subtype.val e.symm), eq⟩
  obtain ⟨f, ⟨a, ha⟩, bal⟩ := parity_support c 0 reps
  let Z : Fin w.length → ZMod 2 :=
    fun k => ∑ b : A, ancestorBit s b.val k * f b
  have cross : ∀ k, Z k ≠ 0 → ∀ x y, Ends k x y → ∃ d, B d x ∧ ¬ B d y := by
    intro k nz x y ek
    have ink : InsideStep B k := by
      by_contra nk
      apply nz
      apply Finset.sum_eq_zero
      intro b _
      have noAnc : ¬ (b.val = k ∨ Split s b.val k) := by
        rintro (e | sp)
        · exact nk (e ▸ b.property.1)
        · exact nk (b.property.1.ascend h sp)
      rw [ancestorBit, bit₂_false _ noAnc, zero_mul]
    obtain ⟨d, hx, hy⟩ := ink.ends ek
    exact ⟨d, hx, fun m => h.disjoint d y m hy⟩
  have paired : ∀ d k l x y, BandPair (B d) k l x y → Z k = Z l := by
    intro d k l x y pair
    exact parity_class_sum_eq (c d) 0 f (bal d)
      (fun a => ancestorBit s a.val k) (fun a => ancestorBit s a.val l)
      (fun L => L (k,l)) (fun a => stepLabel_pair pair s a.val) rfl
  have zero := band_weight_zero B g h.outside Z cross paired
  let rel : A → A → Prop := fun u v => u.val = v.val ∨ Split s u.val v.val
  let rank : A → Nat := fun u => depth s u.val.castSucc + depth s u.val.succ
  have strict : ∀ u v, rel u v → u ≠ v → rank v < rank u :=
    fun _ _ r ne => split_rank_lt (r.resolve_left (fun e => ne (Subtype.ext e)))
  obtain ⟨b, nz⟩ := exists_triangular_sum_ne_zero_of_exists f
    ⟨a, ha ▸ one_ne_zero⟩ rel rank (fun _ => .inl rfl) strict
  apply nz
  refine Eq.trans ?_ (zero b.val)
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases r : rel a b
  · rw [ite_eq_left r, ancestorBit, bit₂_true _ r, one_mul]
  · rw [ite_eq_right r, ancestorBit, bit₂_false _ r, zero_mul]

end MapFolding.RayDiagram.Sweep.Packed
