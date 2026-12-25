import MapFolding.PackedBandEscape
import MapFolding.PackedZoneReturns

/-! Same-visit exclusion for same-page root crossings and a segment bridge
connecting a band exit back to its enclosing root.

1. `Forest.no_two_same_page_crossings_in_visit`: in a `FewestSplits` stack, a
   single root visit containing `g` cannot meet two distinct root crossings on
   the same page (via `Forest.same_page_visit` and `Forest.crossing_unspanned`).
2. `Forest.split_ends_segment` and `Forest.bandPair_root_segment`: given a split
   `Split s k j` with `r y = g`, band pairs `(k, l, a, b)` and `(j, m, y, v)` in
   a band strictly inside `g`, and `Ends m v g`, the band exit `b` lies in the
   same root visit `r · = g` as `g`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {j k l m n : Fin w.length} {r : Column w → Column w}
    {B : Column w → Prop} {a b g o1 o2 u v x y z1 z2 : Column w}

private theorem no_two_same_page_crossings_lt (F : Forest s r) (minim : FewestSplits s)
    (el : Ends l z1 o1) (en : Ends n z2 o2)
    (lt : l.val < n.val) (page : l.val % 2 = n.val % 2)
    (crl : RootCrossing r l) (crn : RootCrossing r n)
    (seg1 : InRegionSegment (fun c => r c = g) z1 g)
    (seg2 : InRegionSegment (fun c => r c = g) z2 g) : False := by
  have rz1 : r z1 = g := seg1.left_mem
  have rz2 : r z2 = g := seg2.left_mem
  have ho1 : r o1 ≠ g := by
    rcases el with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← rz1]; exact crl.symm
    · rw [← rz1]; exact crl
  have ho2 : r o2 ≠ g := by
    rcases en with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← rz2]; exact crn.symm
    · rw [← rz2]; exact crn
  have seg12 : InRegionSegment (fun c => r c = g) z1 z2 := seg1.trans seg2.symm
  rcases el with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ho1 (seg12 l.succ
      (min_le_of_left_le (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)) ?_)
    rcases en with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact le_max_of_le_right (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  rcases en with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hl_g : l.succ.val ≤ g.val := by
      by_contra hlt
      exact ho1 (seg1 l.castSucc
        (min_le_of_right_le (by simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega))
        (le_max_of_le_left (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)))
    have hg_n : g.val ≤ n.castSucc.val := by
      by_contra hlt
      exact ho2 (seg2 n.succ
        (min_le_of_left_le (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
        (le_max_of_le_right (by simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega)))
    have visit : ∀ c : Column w, l.succ.val ≤ c.val → c.val ≤ n.castSucc.val → r c = g :=
      fun c hc1 hc2 => seg12 c (min_le_of_left_le hc1) (le_max_of_le_right hc2)
    have ⟨_, hsp⟩ := F.same_page_visit hl_g hg_n visit rfl rfl ho1 ho2 page
    rcases hsp with sp | sp
    · exact F.crossing_unspanned minim crl ⟨l, n, sp, by unfold Straddles; omega⟩
    · exact F.crossing_unspanned minim crn ⟨n, l, sp, by unfold Straddles; omega⟩
  · exact ho2 (seg12 n.castSucc
      (min_le_of_left_le (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      (le_max_of_le_right (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)))

/-- In a minimum-split stack, a single root visit containing `g` cannot meet
two distinct root crossings on the same page. -/
theorem Forest.no_two_same_page_crossings_in_visit (F : Forest s r) (minim : FewestSplits s)
    (el : Ends l z1 o1) (en : Ends n z2 o2)
    (ne : l ≠ n) (page : l.val % 2 = n.val % 2)
    (crl : RootCrossing r l) (crn : RootCrossing r n)
    (seg1 : InRegionSegment (fun c => r c = g) z1 g)
    (seg2 : InRegionSegment (fun c => r c = g) z2 g) : False := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt | lt
  · exact no_two_same_page_crossings_lt F minim el en lt page crl crn seg1 seg2
  · exact no_two_same_page_crossings_lt F minim en el lt page.symm crn crl seg2 seg1

/-- In a minimum-split stack, any endpoint `a` of `k` and endpoint `y` of `j`
for a split pair `Split s k j` lie in the same root visit `r · = r y`. -/
theorem Forest.split_ends_segment (F : Forest s r) (minim : FewestSplits s)
    (kj : Split s k j) (ek : Ends k a u) (ej : Ends j x y) :
    InRegionSegment (fun c => r c = r y) a y := by
  have ha : k.val ≤ a.val ∧ a.val ≤ k.val + 1 := by
    rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  have hy : j.val ≤ y.val ∧ y.val ≤ j.val + 1 := by
    rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  intro c lo hi
  have hlo_c : min k.val j.val ≤ c.val := by
    rcases min_le_iff.mp lo with h1 | h2
    · exact min_le_of_left_le (ha.1.trans h1)
    · exact min_le_of_right_le (hy.1.trans h2)
  have hhi_c : c.val ≤ max k.val j.val + 1 := by
    rcases le_max_iff.mp hi with h1 | h2
    · exact h1.trans (ha.2.trans (Nat.add_le_add_right (le_max_left _ _) 1))
    · exact h2.trans (hy.2.trans (Nat.add_le_add_right (le_max_right _ _) 1))
  have hlo_y : min k.val j.val ≤ y.val := min_le_of_right_le hy.1
  have hhi_y : y.val ≤ max k.val j.val + 1 :=
    hy.2.trans (Nat.add_le_add_right (le_max_right _ _) 1)
  rcases le_total c.val y.val with cy | yc
  · exact F.zones.split_interval minim kj hlo_c cy hhi_y
  · exact (F.zones.split_interval minim kj hlo_y yc hhi_c).symm

/-- Bridge connecting a band exit `b` back to the enclosing root `g` along the
same root visit `r · = g`, composing the band visits `(b, a)` and `(y, v)`, the
split interval `(a, y)`, and the boundary step `Ends m v g`. -/
theorem Forest.bandPair_root_segment (F : Forest s r) (minim : FewestSplits s)
    (ej : Ends j x y) (ry : r y = g) (kj : Split s k j)
    (pkl : BandPair B k l a b) (hBg : ∀ ⦃c⦄, B c → Inner s c g)
    (pjm : BandPair B j m y v) (em : Ends m v g) :
    InRegionSegment (fun c => r c = g) b g := by
  have hg : r g = g := ry ▸ F.fixed y
  have hBr : ∀ ⦃c⦄, B c → r c = g := fun _ hc => (F.same (.inr (hBg hc))).trans hg
  have seg_ba : InRegionSegment (fun c => r c = g) b a :=
    fun c lo hi => hBr (pkl.seg.symm c lo hi)
  obtain ⟨u, ek, _⟩ := pkl.left.exit
  have seg_ay : InRegionSegment (fun c => r c = g) a y := by
    have h := F.split_ends_segment minim kj ek ej
    rw [ry] at h
    exact h
  have seg_yv : InRegionSegment (fun c => r c = g) y v :=
    fun c lo hi => hBr (pjm.seg c lo hi)
  have seg_vg : InRegionSegment (fun c => r c = g) v g :=
    InRegionSegment.of_ends em (hBr pjm.right.mem) hg
  exact seg_ba.trans (seg_ay.trans (seg_yv.trans seg_vg))

end MapFolding.RayDiagram.Sweep.Packed
