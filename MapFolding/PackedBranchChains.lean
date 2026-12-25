import MapFolding.PackedBandRegion
import MapFolding.PackedBandTree

/-! Relationship between `ChainAt` linearity of same-page outlets and branching
in `WallBand.tree`:
1. A site whose column already satisfies `ChainAt` on its page cannot branch in
   `band.tree`.
2. Conversely, if every proper exit leaving `Under s · u` lands at a `ChainAt`
   column while `u` itself fails `ChainAt` on the page of an outward turn `m`
   to `u`, then `m` branches in `(wallBand_inner s u).tree`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {B : Column w → Prop} {u : Column w}

/-- If the outlets at `m.col` on `m.step`'s page form a chain, then `m` cannot
branch in `band.tree`. -/
theorem WallBand.not_branch_of_chain (band : WallBand s B) (m : Site B)
    (ch : ChainAt s m.col (m.step.val % 2)) : ¬ band.tree.branch m := by
  rintro ⟨b, c, hb, hc, hne⟩
  have ob : Outlet s m.col (m.step.val % 2) b.col :=
    BandChild.outlet ⟨b.gate, hb.1⟩ band m.gate
  have oc : Outlet s m.col (m.step.val % 2) c.col :=
    BandChild.outlet ⟨c.gate, hc.1⟩ band m.gate
  have hpg : b.step.val % 2 = c.step.val % 2 := hb.1.1.trans hc.1.1.symm
  rcases ch ob oc with bc | cb
  · rcases (band.tree_under_iff b c).mpr ⟨hpg, bc⟩ with rfl | hlt
    · exact hne rfl
    · exact hb.2 c hlt hc.1
  · rcases (band.tree_under_iff c b).mpr ⟨hpg.symm, cb⟩ with rfl | hlt
    · exact hne rfl
    · exact hc.2 b hlt hb.1

/-- If `m` is an outward turn to `u` whose page fails `ChainAt` at `u`, while
every strict interior exit leaving `Under s · u` satisfies `ChainAt`, then `m`
branches in `(wallBand_inner s u).tree`. -/
theorem peak_branch_of_not_chain {m : Site (fun c => Inner s c u)}
    (em : Ends m.step m.col u)
    (ext : ∀ ⦃k : Fin w.length⦄ ⦃a b : Column w⦄,
      Ends k a b → Inner s a u → ¬ Under s b u → ChainAt s a (k.val % 2))
    (bad : ¬ ChainAt s u (m.step.val % 2)) :
    (wallBand_inner s u).tree.branch m := by
  let band := wallBand_inner s u
  have hmu : Inner s m.col u := m.gate.mem
  have badm : ¬ ChainAt s m.col (m.step.val % 2) :=
    fun ch => bad ((chainAt_outer_turn_iff em rfl hmu).mpr ch)
  have hex : ∃ a₁ a₂, Outlet s m.col (m.step.val % 2) a₁ ∧
      Outlet s m.col (m.step.val % 2) a₂ ∧ ¬ Under s a₁ a₂ ∧ ¬ Under s a₂ a₁ := by
    by_contra hno
    apply badm
    intro a₁ a₂ o₁ o₂
    by_contra hnc
    exact hno ⟨a₁, a₂, o₁, o₂, fun h => hnc (.inl h), fun h => hnc (.inr h)⟩
  obtain ⟨a₁, a₂, o₁, o₂, hna₁₂, hna₂₁⟩ := hex
  have mkSite : ∀ {a : Column w}, Outlet s m.col (m.step.val % 2) a →
      ∃ s' : Site (fun c => Inner s c u), s'.col = a ∧ band.tree.below s' m := by
    intro a o
    have oa : Outlet s u (m.step.val % 2) a := o.ascend_turn em rfl hmu
    obtain ⟨k, b, hk, ek, hnb⟩ := oa.link
    exact ⟨⟨k, a, ⟨oa.inner, b, ek, hnb⟩⟩, rfl, ⟨hk, o.inner⟩⟩
  obtain ⟨s₁, hs₁col, hs₁m⟩ := mkSite o₁
  obtain ⟨s₂, hs₂col, hs₂m⟩ := mkSite o₂
  obtain ⟨c₁, hc₁, hs₁c₁⟩ := band.tree.exists_child hs₁m
  obtain ⟨c₂, hc₂, hs₂c₂⟩ := band.tree.exists_child hs₂m
  by_cases hne : c₁ = c₂
  · subst hne
    obtain ⟨b, ec, hnb⟩ := c₁.gate.exit
    have hbu : b ≠ u := by
      intro hEq
      subst hEq
      have hstep : c₁.step = m.step :=
        em.unique hc₁.1.1.symm (ec.reverse.imp And.left And.left)
      exact band.tree.irr m (Site.ext_step hstep ▸ hc₁.1)
    have hnbu : ¬ Under s b u := fun h => h.elim hbu hnb
    have chc : ChainAt s c₁.col (m.step.val % 2) :=
      hc₁.1.1 ▸ ext ec c₁.gate.mem hnbu
    have hu₁ : Under s a₁ c₁.col := hs₁col ▸ ((band.tree_under_iff s₁ c₁).mp hs₁c₁).2
    have hu₂ : Under s a₂ c₁.col := hs₂col ▸ ((band.tree_under_iff s₂ c₁).mp hs₂c₂).2
    have hcmp : Under s a₁ a₂ ∨ Under s a₂ a₁ := by
      rcases hu₁ with rfl | ha₁c
      · exact .inr hu₂
      · rcases hu₂ with rfl | ha₂c
        · exact .inl (.inr ha₁c)
        · exact chc (o₁.descend ha₁c hc₁.1.2) (o₂.descend ha₂c hc₁.1.2)
    exact (hcmp.elim hna₁₂ hna₂₁).elim
  · exact ⟨c₁, c₂, hc₁, hc₂, hne⟩

end MapFolding.RayDiagram.Sweep.Packed
