import MapFolding.PackedBranchStrands
import MapFolding.PackedBranchEscape
import MapFolding.PackedBandRegion
import MapFolding.PackedContactEvent

/-! Nonzero local `ContactTree.event` at any branching ray site of a `WallBand`
under `FewestSplits`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {B : Column w → Prop}

/-- At any branching ray site `j` of a `WallBand` under `FewestSplits`, there
exist two visits `P` and `Q` in `band.tree` with nonzero local event
`band.tree.event j P Q ≠ 0`. -/
theorem WallBand.branch_event (band : WallBand s B) (j : Site B)
    (ray : (w.get j.step).switchWalls = true) (br : band.tree.branch j)
    (minim : FewestSplits s) :
    ∃ P Q : Site B × Site B,
      band.tree.mate P.1 P.2 ∧ band.tree.mate Q.1 Q.2 ∧ band.tree.event j P Q ≠ 0 := by
  obtain ⟨x, ej', nx⟩ := j.gate.exit
  have ej : Ends j.step x j.col := ej'.reverse
  have fl := j.gate.onFlank band ej ray
  obtain ⟨b₁, b₂, hb₁, hb₂, hne12⟩ := br
  have nontriv : ∃ i, Split s i j.step := by
    have ch₁ : BandChild s B b₁.step b₁.col j.step j.col := ⟨b₁.gate, hb₁.1⟩
    obtain ⟨u₁, e₁, nu₁⟩ := b₁.gate.exit
    obtain ⟨sp₁, _, _⟩ := ch₁.split_ends ej ray band j.gate.mem e₁.reverse nu₁
    exact ⟨b₁.step, sp₁⟩
  obtain ⟨k, a, l, b, cha, hp, hnb⟩ :=
    branch_band_escape ray nontriv minim ej band j.gate nx fl
  let aSite : Site B := ⟨k, a, cha.1⟩
  let bSite : Site B := ⟨l, b, hp.right⟩
  have pMate : band.tree.mate aSite bSite := hp
  have ha : band.tree.below aSite j := cha.2
  have hb : ¬ band.tree.below bSite j := hnb
  obtain ⟨t, ht, hat⟩ := band.tree.exists_child ha
  obtain ⟨t', ht', htne⟩ : ∃ t', band.tree.child t' j ∧ t' ≠ t := by
    by_cases h1 : b₁ = t
    · exact ⟨b₂, hb₂, fun eq => hne12 (h1.trans eq.symm)⟩
    · exact ⟨b₁, hb₁, h1⟩
  have hsep : Separate s t.col t'.col := by
    have hpg : t.step.val % 2 = t'.step.val % 2 := ht.1.1.trans ht'.1.1.symm
    refine ⟨fun h1 => htne ?_, fun h2 => htne ?_⟩
    · have hu : band.tree.under t t' := (band.tree_under_iff t t').mpr ⟨hpg, h1⟩
      exact (band.tree.child_unique_of_under ht ht' (band.tree.under_refl t) hu).symm
    · have hu : band.tree.under t' t := (band.tree_under_iff t' t).mpr ⟨hpg.symm, h2⟩
      exact band.tree.child_unique_of_under ht' ht (band.tree.under_refl t') hu
  obtain ⟨f, hflf⟩ := hsep.flank
  have ct : BandChild s B t.step t.col j.step j.col := ⟨t.gate, ht.1⟩
  have maximal : ∀ ⦃l c⦄, BandChild s B l c j.step j.col → ¬ Inner s t.col c := by
    intro l' c' chl htc
    let cSite' : Site B := ⟨l', c', chl.1⟩
    exact ht.2 cSite' ⟨ht.1.1.trans chl.2.1.symm, htc⟩ chl.2
  have nonempty : ∃ l c, BandChild s B l c j.step j.col ∧ Flank s f t.col c :=
    ⟨t'.step, t'.col, ⟨t'.gate, ht'.1⟩, hflf⟩
  obtain ⟨i, c, m, z, chc, hflc, hq, hnot⟩ :=
    branch_band_escape_side ray minim ej band j.gate nx fl ct maximal f nonempty
  let cSite : Site B := ⟨i, c, chc.1⟩
  let dSite : Site B := ⟨m, z, hq.right⟩
  have qMate : band.tree.mate cSite dSite := hq
  have hc : band.tree.below cSite j := chc.2
  have hct : ¬ band.tree.under cSite t := fun hu =>
    hflc.apart.2 ((band.tree_under_iff cSite t).mp hu).2
  have hd : ¬ band.tree.below dSite j ∨ band.tree.under dSite t :=
    band.escape_dir pMate qMate ht hb hat hc hflc hnot
  have hev : band.tree.event j (aSite, bSite) (cSite, dSite) = 1 :=
    band.tree.event_eq_one_of_distinct_dir ha hb ht hat hc hct hd
  exact ⟨(aSite, bSite), (cSite, dSite), pMate, qMate, by rw [hev]; decide⟩

end MapFolding.RayDiagram.Sweep.Packed
