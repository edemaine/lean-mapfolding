import MapFolding.PackedRootShore

/-! General (non-root) same-visit exclusion for same-page exits from an
arbitrary column `g`, together with a `BandPair` segment bridge under `g`.

1. `same_page_visit_ends_nested` and `same_page_visit_not_separate`: for any
   column `g` (not necessarily a root), two distinct same-page steps exiting
   `Under s · g` from inside the same `Under s · g`-visit containing `g` must
   have strictly nested inside endpoints (`Inner s b z ∨ Inner s z b`), and in
   particular cannot be separated (`¬ Separate s b z`).
2. `bandPair_under_segment`: composing `BandPair B k l a b`, an
   `Under s · g`-segment from `a` to `y`, `BandPair B j m y v`, and
   `Ends m v g` (with `B ⊆ Inner s · g`) yields
   `InRegionSegment (fun c => Under s c g) b g`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {j k l m n : Fin w.length} {B : Column w → Prop}
    {a b g o u v y z : Column w}

private theorem same_page_visit_ends_nested_lt
    (el : Ends l b o) (en : Ends n z u)
    (lt : l.val < n.val) (page : l.val % 2 = n.val % 2)
    (outL : ¬ Under s o g) (outR : ¬ Under s u g)
    (seg1 : InRegionSegment (fun c => Under s c g) b g)
    (seg2 : InRegionSegment (fun c => Under s c g) z g) :
    Inner s b z ∨ Inner s z b := by
  have seg12 : InRegionSegment (fun c => Under s c g) b z := seg1.trans seg2.symm
  rcases el with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (outL (seg12 l.succ
      (min_le_of_left_le (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)) ?_)).elim
    rcases en with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact le_max_of_le_right (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  rcases en with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hl_g : l.succ.val ≤ g.val := by
      by_contra hlt
      exact outL (seg1 l.castSucc
        (min_le_of_right_le (by simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega))
        (le_max_of_le_left (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)))
    have hg_n : g.val ≤ n.castSucc.val := by
      by_contra hlt
      exact outR (seg2 n.succ
        (min_le_of_left_le (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
        (le_max_of_le_right (by simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega)))
    have under : ∀ c : Column w, l.succ.val ≤ c.val → c.val ≤ n.castSucc.val → Under s c g :=
      fun c hc1 hc2 => seg12 c (min_le_of_left_le hc1) (le_max_of_le_right hc2)
    exact visit_ends_nested hl_g hg_n under rfl rfl outL outR page
  · exact (outR (seg12 n.castSucc
      (min_le_of_left_le (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      (le_max_of_le_right (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)))).elim

/-- For any column `g`, two distinct same-page steps exiting `Under s · g` from
the same `Under s · g`-visit containing `g` have strictly nested inside
endpoints. -/
theorem same_page_visit_ends_nested
    (el : Ends l b o) (en : Ends n z u)
    (ne : l ≠ n) (page : l.val % 2 = n.val % 2)
    (outL : ¬ Under s o g) (outR : ¬ Under s u g)
    (seg1 : InRegionSegment (fun c => Under s c g) b g)
    (seg2 : InRegionSegment (fun c => Under s c g) z g) :
    Inner s b z ∨ Inner s z b := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt | lt
  · exact same_page_visit_ends_nested_lt el en lt page outL outR seg1 seg2
  · exact (same_page_visit_ends_nested_lt en el lt page.symm outR outL seg2 seg1).symm

/-- For any column `g`, two distinct same-page steps exiting `Under s · g` from
the same `Under s · g`-visit containing `g` cannot have separated inside
endpoints. -/
theorem same_page_visit_not_separate
    (el : Ends l b o) (en : Ends n z u)
    (ne : l ≠ n) (page : l.val % 2 = n.val % 2)
    (outL : ¬ Under s o g) (outR : ¬ Under s u g)
    (seg1 : InRegionSegment (fun c => Under s c g) b g)
    (seg2 : InRegionSegment (fun c => Under s c g) z g) :
    ¬ Separate s b z := by
  intro sep
  rcases same_page_visit_ends_nested el en ne page outL outR seg1 seg2 with bz | zb
  · exact sep.1 (.inr bz)
  · exact sep.2 (.inr zb)

/-- Bridge connecting a band exit `b` to an enclosing column `g` along a single
`Under s · g`-visit, composing `BandPair B k l a b`, an `Under s · g`-segment
from `a` to `y`, `BandPair B j m y v`, and `Ends m v g`. -/
theorem bandPair_under_segment
    (pkl : BandPair B k l a b) (pjm : BandPair B j m y v) (em : Ends m v g)
    (hBg : ∀ ⦃c⦄, B c → Inner s c g)
    (segAY : InRegionSegment (fun c => Under s c g) a y) :
    InRegionSegment (fun c => Under s c g) b g := by
  have seg_ba : InRegionSegment (fun c => Under s c g) b a :=
    fun c lo hi => .inr (hBg (pkl.seg.symm c lo hi))
  have seg_yv : InRegionSegment (fun c => Under s c g) y v :=
    fun c lo hi => .inr (hBg (pjm.seg c lo hi))
  have seg_vg : InRegionSegment (fun c => Under s c g) v g :=
    InRegionSegment.of_ends em (.inr (hBg pjm.right.mem)) (.inl rfl)
  exact seg_ba.trans (segAY.trans (seg_yv.trans seg_vg))

end MapFolding.RayDiagram.Sweep.Packed
