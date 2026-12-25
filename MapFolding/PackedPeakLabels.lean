import MapFolding.PackedBandWeight
import MapFolding.PackedBandTree
import MapFolding.PackedBandRegion
import MapFolding.PackedContactLink

/-! At a peak column `u`, two distinct maximal sites incident to `u` in the
strict-interior band `fun c => Inner s c u` cannot have equal `ContactTree.label`
when one of them branches. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}

private theorem no_mate_of_root_label_zero {B : Column w → Prop} {band : WallBand s B}
    {m : Site B} (hmax : ∀ t, ¬ band.tree.below m t)
    (h0 : band.tree.label m = 0) (a : Site B) : ¬ band.tree.mate m a := by
  intro hma
  have hval : band.tree.label m (m, a) = 0 := congrFun h0 (m, a)
  have hna : ¬ band.tree.under m a := by
    rintro (rfl | hlt)
    · exact band.tree.diff hma rfl
    · exact hmax a hlt
  unfold ContactTree.label at hval
  rw [bit₂_true _ hma, bit₂_true _ (band.tree.under_refl m), bit₂_false _ hna,
      add_zero, mul_one] at hval
  exact (by decide : (1 : ZMod 2) ≠ 0) hval

private theorem peak_left_right {B : Column w → Prop} {u : Column w} {m n : Site B}
    (em : Ends m.step m.col u) (en : Ends n.step n.col u) (diff : m ≠ n) :
    (m.col = m.step.castSucc ∧ u = m.step.succ ∧ n.col = n.step.succ ∧ u = n.step.castSucc) ∨
    (n.col = n.step.castSucc ∧ u = n.step.succ ∧ m.col = m.step.succ ∧ u = m.step.castSucc) := by
  have hne : m.step ≠ n.step := Site.step_injective.ne diff
  rcases em with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> rcases en with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
  · exfalso
    apply hne
    apply Fin.ext
    have hval := congrArg Fin.val (hm2.symm.trans hn2)
    simp only [Fin.val_succ] at hval
    omega
  · exact .inl ⟨hm1, hm2, hn1, hn2⟩
  · exact .inr ⟨hn1, hn2, hm1, hm2⟩
  · exfalso
    apply hne
    apply Fin.ext
    have hval := congrArg Fin.val (hm2.symm.trans hn2)
    simp only [Fin.val_castSucc] at hval
    exact hval

private theorem peak_not_mate {u : Column w} {m n : Site (fun c => Inner s c u)}
    (em : Ends m.step m.col u) (en : Ends n.step n.col u) (diff : m ≠ n) :
    ¬ (wallBand_inner s u).tree.mate m n := by
  intro hpair
  have hbu : Inner s u u := by
    rcases peak_left_right em en diff with ⟨hm1, hm2, hn1, hn2⟩ | ⟨hn1, hn2, hm1, hm2⟩
    · have h1 := congrArg Fin.val hm1
      have h2 := congrArg Fin.val hm2
      have h3 := congrArg Fin.val hn1
      have h4 := congrArg Fin.val hn2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 h4
      exact hpair.seg u (by omega) (by omega)
    · have h1 := congrArg Fin.val hm1
      have h2 := congrArg Fin.val hm2
      have h3 := congrArg Fin.val hn1
      have h4 := congrArg Fin.val hn2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 h4
      exact hpair.seg u (by omega) (by omega)
  exact hbu.asymm hbu

private theorem exists_mate_of_peak_outside {B : Column w → Prop} {band : WallBand s B}
    {u x : Column w} {L R : Site B}
    (hL1 : L.col = L.step.castSucc) (hL2 : u = L.step.succ)
    (hR1 : R.col = R.step.succ) (hR2 : u = R.step.castSucc)
    (hxu : x ≠ u) (hnx : ¬ B x) :
    (∃ a : Site B, band.tree.mate L a) ∨ (∃ a : Site B, band.tree.mate R a) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxu) with hlt | hgt
  · left
    have hle : x.val ≤ L.step.val := by
      have hu := congrArg Fin.val hL2
      simp only [Fin.val_succ] at hu
      omega
    have gateL : BandGate B L.step L.step.castSucc := hL1 ▸ L.gate
    obtain ⟨l, hpair, _, _⟩ := exists_bandPair_left gateL hle hnx
    refine ⟨⟨l, l.succ, hpair.right⟩, ?_⟩
    change BandPair B L.step l L.col l.succ
    rwa [hL1]
  · right
    have hltR : R.step.val < x.val := by
      have hu := congrArg Fin.val hR2
      simp only [Fin.val_castSucc] at hu
      omega
    have gateR : BandGate B R.step R.step.succ := hR1 ▸ R.gate
    obtain ⟨l, hpair, _, _⟩ := exists_bandPair_right gateR hltR hnx
    refine ⟨⟨l, l.castSucc, hpair.right⟩, ?_⟩
    change BandPair B R.step l R.col l.castSucc
    rwa [hR1]

/-- At a peak column `u`, two distinct maximal sites incident to `u` in
`wallBand_inner s u` have distinct `ContactTree.label`s whenever one of them
branches. -/
theorem peak_labels_ne {u : Column w} {m n : Site (fun c => Inner s c u)}
    (em : Ends m.step m.col u) (en : Ends n.step n.col u) (diff : m ≠ n)
    (maxm : ∀ t, ¬ (wallBand_inner s u).tree.below m t)
    (maxn : ∀ t, ¬ (wallBand_inner s u).tree.below n t)
    (br : (wallBand_inner s u).tree.branch m) :
    (wallBand_inner s u).tree.label m ≠ (wallBand_inner s u).tree.label n := by
  intro heq
  let T := (wallBand_inner s u).tree
  have hnmate : ¬ T.mate m n := peak_not_mate em en diff
  by_cases h0 : T.label m = 0
  · have h0n : T.label n = 0 := heq.symm.trans h0
    have hnoM : ∀ a, ¬ T.mate m a := no_mate_of_root_label_zero maxm h0
    have hnoN : ∀ a, ¬ T.mate n a := no_mate_of_root_label_zero maxn h0n
    obtain ⟨c, _, hc, _, _⟩ := br
    have hcm : c ≠ m := T.ne_of_below hc.1
    have hcn : c ≠ n := fun eq => maxn m (eq ▸ hc.1)
    have hcsm : c.step ≠ m.step := Site.step_injective.ne hcm
    have hcsn : c.step ≠ n.step := Site.step_injective.ne hcn
    obtain ⟨x, ec, hnx⟩ := c.gate.exit
    have hlr := peak_left_right em en diff
    have hxu : x ≠ u := by
      rintro rfl
      rcases hlr with ⟨_, hm2, _, hn2⟩ | ⟨_, hn2, _, hm2⟩
      · rcases ec with ⟨_, hc2⟩ | ⟨_, hc2⟩
        · exact hcsm (Fin.ext (by
            have h1 := congrArg Fin.val (hc2.symm.trans hm2)
            simp only [Fin.val_succ] at h1; omega))
        · exact hcsn (Fin.ext (by
            have h1 := congrArg Fin.val (hc2.symm.trans hn2)
            simp only [Fin.val_castSucc] at h1; exact h1))
      · rcases ec with ⟨_, hc2⟩ | ⟨_, hc2⟩
        · exact hcsn (Fin.ext (by
            have h1 := congrArg Fin.val (hc2.symm.trans hn2)
            simp only [Fin.val_succ] at h1; omega))
        · exact hcsm (Fin.ext (by
            have h1 := congrArg Fin.val (hc2.symm.trans hm2)
            simp only [Fin.val_castSucc] at h1; exact h1))
    rcases hlr with ⟨hm1, hm2, hn1, hn2⟩ | ⟨hn1, hn2, hm1, hm2⟩
    · rcases exists_mate_of_peak_outside (band := wallBand_inner s u) hm1 hm2 hn1 hn2 hxu hnx
        with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact hnoM a ha
      · exact hnoN a ha
    · rcases exists_mate_of_peak_outside (band := wallBand_inner s u) hn1 hn2 hm1 hm2 hxu hnx
        with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact hnoN a ha
      · exact hnoM a ha
  · have hnu : ¬ T.under m n := by
      rintro (rfl | hlt)
      · exact diff rfl
      · exact maxm n hlt
    obtain ⟨a, hma, han⟩ := T.root_mate_of_eq h0 heq hnu maxn
    have hmeq : m = a := hma.resolve_right (maxm a)
    exact hnmate (hmeq ▸ han)

end MapFolding.RayDiagram.Sweep.Packed
