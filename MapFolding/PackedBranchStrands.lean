import MapFolding.PackedBandTree

/-! Strand non-straddling and directional escape at a branching site in
`WallBand.tree`.

1. `WallBand.no_straddle`: if visit `(a, b)` exits `j` from inside a site `t`
   (`under a t`, `below a j`, `¬ below b j`), then no visit `(c, d)` staying
   inside `j` can straddle `t` on opposite flanks (`Flank s f t.col c.col` and
   `Flank s (!f) t.col d.col`).
2. `WallBand.escape_dir`: when `t` is an immediate child of `j`, any visit
   `(c, d)` entering from flank `f` of `t` that does not stay on flank `f` of
   `t` inside `j` must either exit `j` (`¬ below d j`) or enter `t` (`under d t`). -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {B : Column w → Prop}

private theorem bandBit_of_under_flank {a c t : Site B} {f : Bool}
    (hpg : a.step.val % 2 = c.step.val % 2)
    (hat : Under s a.col t.col) (hct : Flank s f t.col c.col) :
    bandBit s a.step a.col c.step c.col false false = if f then 1 else 0 := by
  have ha := hat.bounds (tunnelPhase false w.get a.col)
  have hc := (show Under s c.col c.col from .inl rfl).bounds (tunnelPhase false w.get c.col)
  change wallAt s false t.col ≤ _ ∧ _ ≤ wallAt s true t.col at ha
  change wallAt s false c.col ≤ _ ∧ _ ≤ wallAt s true c.col at hc
  unfold bandBit strandWall
  rw [ite_eq_left hpg]
  cases f <;> simp only [Flank, Bool.false_eq_true, ↓reduceIte] at hct ⊢
  · exact ite_eq_right (by omega)
  · exact ite_eq_left (by omega)

private theorem bandBit_eq_of_not_inner {b c d j : Site B}
    (hb : ¬ Inner s b.col j.col) (hc : Inner s c.col j.col) (hd : Inner s d.col j.col)
    (hcpg : c.step.val % 2 = j.step.val % 2) (hdpg : d.step.val % 2 = j.step.val % 2) :
    bandBit s b.step b.col c.step c.col false false =
      bandBit s b.step b.col d.step d.col false false := by
  unfold bandBit
  rw [hcpg, hdpg]
  by_cases hp : b.step.val % 2 = j.step.val % 2
  · rw [ite_eq_left hp, ite_eq_left hp]
    have hnb : ¬ BetweenWalls (wallAt s false j.col) (wallAt s true j.col) (strandWall s false b.col) :=
      fun hbt => hb ((wall_inside_iff s b.col j.col _).mp hbt)
    have hbc : wallAt s false j.col < strandWall s false c.col ∧
        strandWall s false c.col < wallAt s true j.col := by
      have hc' := (show Under s c.col c.col from .inl rfl).bounds (tunnelPhase false w.get c.col)
      change wallAt s false c.col ≤ _ ∧ _ ≤ wallAt s true c.col at hc'
      have h1 : wallAt s false j.col < wallAt s false c.col := hc.1
      have h2 : wallAt s true c.col < wallAt s true j.col := hc.2
      unfold strandWall
      omega
    have hbd : wallAt s false j.col < strandWall s false d.col ∧
        strandWall s false d.col < wallAt s true j.col := by
      have hd' := (show Under s d.col d.col from .inl rfl).bounds (tunnelPhase false w.get d.col)
      change wallAt s false d.col ≤ _ ∧ _ ≤ wallAt s true d.col at hd'
      have h1 : wallAt s false j.col < wallAt s false d.col := hd.1
      have h2 : wallAt s true d.col < wallAt s true j.col := hd.2
      unfold strandWall
      omega
    have hside : strandWall s false b.col ≤ wallAt s false j.col ∨
        wallAt s true j.col ≤ strandWall s false b.col := by
      unfold BetweenWalls at hnb
      omega
    rcases hside with hlo | hhi
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- No visit `(c, d)` inside `j` can connect opposite flanks of `t` while a
visit `(a, b)` exits `j` from under `t`. -/
theorem WallBand.no_straddle {B : Column w → Prop} (band : WallBand s B)
    {a b c d j t : Site B} {f : Bool}
    (p : band.tree.mate a b) (q : band.tree.mate c d)
    (ha : band.tree.below a j) (hb : ¬ band.tree.below b j)
    (hat : band.tree.under a t)
    (hc : band.tree.below c j) (hd : band.tree.below d j)
    (hct : Flank s f t.col c.col) (hdt : Flank s (!f) t.col d.col) : False := by
  have hat' : Under s a.col t.col := ((band.tree_under_iff a t).mp hat).2
  have hac : a ≠ c := fun eq => hct.apart.2 (eq ▸ hat')
  have had : a ≠ d := fun eq => hdt.apart.2 (eq ▸ hat')
  have hbc : b ≠ c := fun eq => hb (eq ▸ hc)
  have hbd : b ≠ d := fun eq => hb (eq ▸ hd)
  have hstr := p.strands q band
    (Site.step_injective.ne hac) (Site.step_injective.ne had)
    (Site.step_injective.ne hbc) (Site.step_injective.ne hbd) false false
  have hbeq : bandBit s b.step b.col c.step c.col false false =
      bandBit s b.step b.col d.step d.col false false := by
    by_cases hbp : b.step.val % 2 = j.step.val % 2
    · exact bandBit_eq_of_not_inner (fun inn => hb ⟨hbp, inn⟩) hc.2 hd.2 hc.1 hd.1
    · unfold bandBit
      rw [hc.1, hd.1, ite_eq_right hbp, ite_eq_right hbp]
  rw [hbeq] at hstr
  have haeq := add_right_cancel hstr
  rw [bandBit_of_under_flank (ha.1.trans hc.1.symm) hat' hct,
      bandBit_of_under_flank (ha.1.trans hd.1.symm) hat' hdt] at haeq
  cases f <;> simp at haeq

/-- Directional escape at an immediate child `t` of `j`: if `(a, b)` exits `j`
from under `t`, and `(c, d)` enters inside `j` on flank `f` of `t` without
ending inside `j` on flank `f` of `t`, then `d` either exits `j` or enters `t`. -/
theorem WallBand.escape_dir {B : Column w → Prop} (band : WallBand s B)
    {a b c d j t : Site B} {f : Bool}
    (p : band.tree.mate a b) (q : band.tree.mate c d)
    (ht : band.tree.child t j)
    (hb : ¬ band.tree.below b j)
    (hat : band.tree.under a t)
    (hc : band.tree.below c j)
    (hct : Flank s f t.col c.col)
    (hd' : ¬ (band.tree.below d j ∧ Flank s f t.col d.col)) :
    ¬ band.tree.below d j ∨ band.tree.under d t := by
  by_cases hdj : band.tree.below d j
  · right
    have ha : band.tree.below a j := band.tree.under_below_of_below hat ht.1
    have hnf : ¬ Flank s f t.col d.col := fun hf => hd' ⟨hdj, hf⟩
    have hnnf : ¬ Flank s (!f) t.col d.col := fun hf =>
      band.no_straddle p q ha hb hat hc hdj hct hf
    have hnsep : ¬ Separate s t.col d.col := by
      intro hsep
      obtain ⟨e, he⟩ := hsep.flank
      cases f <;> cases e
      · exact hnf he
      · exact hnnf he
      · exact hnnf he
      · exact hnf he
    have hpg : d.step.val % 2 = t.step.val % 2 := hdj.1.trans ht.1.1.symm
    have hud : Under s d.col t.col := by
      by_contra hnd
      have htd : Under s t.col d.col := by
        by_contra hnt
        exact hnsep ⟨hnt, hnd⟩
      rcases htd with eq | inn
      · exact hnd (.inl eq.symm)
      · exact ht.2 d ⟨hpg.symm, inn⟩ hdj
    exact (band.tree_under_iff d t).mpr ⟨hpg, hud⟩
  · exact .inl hdj

end MapFolding.RayDiagram.Sweep.Packed
