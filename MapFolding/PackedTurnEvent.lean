import MapFolding.PackedTurnSlice
import MapFolding.PackedBranchEvent

/-! Nonzero local `ContactTree.event` at a branching inward-turn site `m` of
`wallBand_inner s u`, given avoidance of nonempty `TurnSlice`s at `m`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}

private theorem flank_of_maximal_not_flank {d : Bool} {t a x : Column w}
    (hfla : Flank s d t a) (hnflx : ¬ Flank s d t x) (hnot : ¬ Inner s t x) :
    Flank s d x a := by
  have ot := s.ordered t
  have oa := s.ordered a
  have ox := s.ordered x
  by_cases heq : x = t
  · subst x
    exact hfla
  · have hlam := s.laminar heq
    cases d <;>
      simp only [Flank, Inner, InsideTunnel, BelowTunnel, wallInterval, wallAt,
        Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at ot oa ox hfla hnflx hnot hlam ⊢ <;>
      omega

private theorem turn_gate_of_exit {u : Column w} {m : Site (fun c => Inner s c u)}
    (em : Ends m.step m.col u) {j : Fin w.length} {x y : Column w}
    (ej : Ends j x y) (hpg : j.val % 2 = m.step.val % 2)
    (hxv : Inner s x m.col) (hnyv : ¬ Inner s y m.col) :
    ∃ xSite : Site (fun c => Inner s c u),
      xSite.step = j ∧ xSite.col = x ∧ (wallBand_inner s u).tree.below xSite m ∧ ¬ Under s y u := by
  have hne : j ≠ m.step := by
    rintro rfl
    have hxu : Inner s x u := hxv.trans m.gate.mem
    rcases em with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ej with ⟨h3, _⟩ | ⟨h3, _⟩
    · have h : x = m.col := h3.trans h1.symm; exact hxv.asymm (h ▸ hxv)
    · have h : x = u := h3.trans h2.symm; exact hxu.asymm (h ▸ hxu)
    · have h : x = u := h3.trans h2.symm; exact hxu.asymm (h ▸ hxu)
    · have h : x = m.col := h3.trans h1.symm; exact hxv.asymm (h ▸ hxv)
  have hnyu : ¬ Under s y u := outer_turn_exit_not_under em m.gate.mem ej hne hpg hxv hnyv
  have hwx : Inner s x u := hxv.trans m.gate.mem
  have gx : BandGate (fun c => Inner s c u) j x := ⟨hwx, y, ej, fun hy => hnyu (.inr hy)⟩
  exact ⟨⟨j, x, gx⟩, rfl, rfl, ⟨hpg, hxv⟩, hnyu⟩

private theorem turn_band_escape (u : Column w) (m : Site (fun c => Inner s c u))
    (em : Ends m.step m.col u)
    (nontriv : ∃ c : Site (fun c => Inner s c u), (wallBand_inner s u).tree.below c m)
    (avoid : ∀ d A, TurnSlice s m.step u m.col d A → (∃ a, A a) → False) :
    ∃ a b : Site (fun c => Inner s c u),
      (wallBand_inner s u).tree.below a m ∧
      (wallBand_inner s u).tree.mate a b ∧
      ¬ (wallBand_inner s u).tree.below b m := by
  let W : Column w → Prop := fun c => Inner s c u
  let band := wallBand_inner s u
  by_contra no
  let A : Column w → Prop := fun q =>
    ∃ a : Site W, band.tree.below a m ∧ InRegionSegment W a.col q
  have hfixed : ¬ A m.col := by
    rintro ⟨a, ham, seg⟩
    have hne : a.step ≠ m.step := by
      rintro heq
      have hcol : a.col = m.col := a.gate.unique_col (heq ▸ m.gate)
      exact ham.2.asymm (hcol ▸ ham.2)
    exact no ⟨a, m, ham, ⟨a.gate, m.gate, hne, seg⟩, band.tree.irr m⟩
  have hinside : ∀ ⦃q⦄, A q → Inner s q u := fun _ ⟨_, _, seg⟩ => seg.right_mem
  have hbridge : ∀ ⦃k a b⦄, Ends k a b → A a → ¬ A b →
      k.val % 2 = m.step.val % 2 ∧ Inner s a m.col ∧ ¬ Under s b u := by
    intro k a b ek ⟨a₀, ha₀, seg⟩ hnb
    have hwb : ¬ W b := fun wb =>
      hnb ⟨a₀, ha₀, seg.trans (InRegionSegment.of_ends ek seg.right_mem wb)⟩
    have gk : BandGate W k a := ⟨seg.right_mem, b, ek, hwb⟩
    let bSite : Site W := ⟨k, a, gk⟩
    have hbm : band.tree.below bSite m := by
      by_contra hnbm
      have hne : a₀.step ≠ k := by
        intro heq
        exact hnbm ((Site.ext_step heq : a₀ = bSite) ▸ ha₀)
      exact no ⟨a₀, bSite, ha₀, ⟨a₀.gate, gk, hne, seg⟩, hnbm⟩
    have hnbv : ¬ Inner s b m.col := fun hbv => hwb (hbv.trans m.gate.mem)
    have hkne : k ≠ m.step := by
      rintro rfl
      exact hbm.2.asymm (gk.unique_col m.gate ▸ hbm.2)
    exact ⟨hbm.1, hbm.2, outer_turn_exit_not_under em m.gate.mem ek hkne hbm.1 hbm.2 hnbv⟩
  have hside : ∀ ⦃i j a b x y⦄, Ends i a b → Ends j x y → A a → ¬ A b →
      ¬ A x → ¬ A y → j.val % 2 = m.step.val % 2 → Inner s x m.col → ¬ Inner s y m.col →
      Flank s false x a := by
    intro _ j _ _ x y _ ej _ _ hnx _ hpg hxv hnyv
    obtain ⟨xSite, _, hcol, hxm, _⟩ := turn_gate_of_exit em ej hpg hxv hnyv
    exact (hnx ⟨xSite, hxm, hcol ▸ InRegionSegment.refl xSite.gate.mem⟩).elim
  obtain ⟨c, hcm⟩ := nontriv
  exact avoid false A ⟨em, m.gate.mem, hfixed, hinside, hbridge, hside⟩
    ⟨c.col, ⟨c, hcm, InRegionSegment.refl c.gate.mem⟩⟩

private theorem turn_band_escape_side (u : Column w) (m : Site (fun c => Inner s c u))
    (em : Ends m.step m.col u)
    (t : Site (fun c => Inner s c u)) (ht : (wallBand_inner s u).tree.child t m)
    (d : Bool)
    (nonempty : ∃ c : Site (fun c => Inner s c u),
      (wallBand_inner s u).tree.below c m ∧ Flank s d t.col c.col)
    (avoid : ∀ d A, TurnSlice s m.step u m.col d A → (∃ a, A a) → False) :
    ∃ c z : Site (fun c => Inner s c u),
      (wallBand_inner s u).tree.below c m ∧ Flank s d t.col c.col ∧
      (wallBand_inner s u).tree.mate c z ∧
      ¬ ((wallBand_inner s u).tree.below z m ∧ Flank s d t.col z.col) := by
  let W : Column w → Prop := fun c => Inner s c u
  let band := wallBand_inner s u
  by_contra no
  let A : Column w → Prop := fun q =>
    ∃ c : Site W, band.tree.below c m ∧ Flank s d t.col c.col ∧ InRegionSegment W c.col q
  have hfixed : ¬ A m.col := by
    rintro ⟨c, hcm, hflc, seg⟩
    have hne : c.step ≠ m.step := by
      rintro heq
      have hcol : c.col = m.col := c.gate.unique_col (heq ▸ m.gate)
      exact hcm.2.asymm (hcol ▸ hcm.2)
    exact no ⟨c, m, hcm, hflc, ⟨c.gate, m.gate, hne, seg⟩, fun h => band.tree.irr m h.1⟩
  have hinside : ∀ ⦃q⦄, A q → Inner s q u := fun _ ⟨_, _, _, seg⟩ => seg.right_mem
  have hbridge_full : ∀ ⦃k a b⦄, Ends k a b → A a → ¬ A b →
      k.val % 2 = m.step.val % 2 ∧ Inner s a m.col ∧ ¬ Under s b u ∧ Flank s d t.col a := by
    intro k a b ek ⟨c, hcm, hflc, seg⟩ hnb
    have hwb : ¬ W b := fun wb =>
      hnb ⟨c, hcm, hflc, seg.trans (InRegionSegment.of_ends ek seg.right_mem wb)⟩
    have gk : BandGate W k a := ⟨seg.right_mem, b, ek, hwb⟩
    let zSite : Site W := ⟨k, a, gk⟩
    have hgood : band.tree.below zSite m ∧ Flank s d t.col zSite.col := by
      by_contra hnot
      have hne : c.step ≠ k := by
        intro heq
        have hcz : c = zSite := Site.ext_step heq
        exact hnot ⟨hcz ▸ hcm, hcz ▸ hflc⟩
      exact no ⟨c, zSite, hcm, hflc, ⟨c.gate, gk, hne, seg⟩, hnot⟩
    have hnbv : ¬ Inner s b m.col := fun hbv => hwb (hbv.trans m.gate.mem)
    have hkne : k ≠ m.step := by
      rintro rfl
      exact hgood.1.2.asymm (gk.unique_col m.gate ▸ hgood.1.2)
    exact ⟨hgood.1.1, hgood.1.2,
      outer_turn_exit_not_under em m.gate.mem ek hkne hgood.1.1 hgood.1.2 hnbv, hgood.2⟩
  have hbridge : ∀ ⦃k a b⦄, Ends k a b → A a → ¬ A b →
      k.val % 2 = m.step.val % 2 ∧ Inner s a m.col ∧ ¬ Under s b u := fun _ _ _ ek ma nb =>
    let ⟨h1, h2, h3, _⟩ := hbridge_full ek ma nb
    ⟨h1, h2, h3⟩
  have hside : ∀ ⦃i j a b x y⦄, Ends i a b → Ends j x y → A a → ¬ A b →
      ¬ A x → ¬ A y → j.val % 2 = m.step.val % 2 → Inner s x m.col → ¬ Inner s y m.col →
      Flank s d x a := by
    intro i j a b x y ei ej ma nb nx _ hpg hxv hnyv
    have hfla : Flank s d t.col a := (hbridge_full ei ma nb).2.2.2
    obtain ⟨xSite, _, hcol, hxm, _⟩ := turn_gate_of_exit em ej hpg hxv hnyv
    have hnflx : ¬ Flank s d t.col x := fun hflx =>
      nx ⟨xSite, hxm, hcol ▸ hflx, hcol ▸ InRegionSegment.refl xSite.gate.mem⟩
    have hnot : ¬ Inner s t.col x := fun htx =>
      ht.2 xSite ⟨ht.1.1.trans hxm.1.symm, hcol ▸ htx⟩ hxm
    exact flank_of_maximal_not_flank hfla hnflx hnot
  obtain ⟨c, hcm, hflc⟩ := nonempty
  exact avoid d A ⟨em, m.gate.mem, hfixed, hinside, hbridge, hside⟩
    ⟨c.col, ⟨c, hcm, hflc, InRegionSegment.refl c.gate.mem⟩⟩

/-- At a branching inward-turn site `m` (`Ends m.step m.col u`) of
`wallBand_inner s u`, avoiding nonempty `TurnSlice`s yields two visits `P` and
`Q` with nonzero local event `(wallBand_inner s u).tree.event m P Q ≠ 0`. -/
theorem turn_branch_event (u : Column w) (m : Site (fun c => Inner s c u))
    (em : Ends m.step m.col u) (br : (wallBand_inner s u).tree.branch m)
    (avoid : ∀ d A, TurnSlice s m.step u m.col d A → (∃ a, A a) → False) :
    ∃ P Q : Site (fun c => Inner s c u) × Site (fun c => Inner s c u),
      (wallBand_inner s u).tree.mate P.1 P.2 ∧
      (wallBand_inner s u).tree.mate Q.1 Q.2 ∧
      (wallBand_inner s u).tree.event m P Q ≠ 0 := by
  let band := wallBand_inner s u
  obtain ⟨b₁, b₂, hb₁, hb₂, hne12⟩ := br
  obtain ⟨aSite, bSite, ha, pMate, hb⟩ := turn_band_escape u m em ⟨b₁, hb₁.1⟩ avoid
  obtain ⟨t, ht, hat⟩ := band.tree.exists_child ha
  obtain ⟨t', ht', htne⟩ : ∃ t', band.tree.child t' m ∧ t' ≠ t := by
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
  obtain ⟨d, hfld⟩ := hsep.flank
  obtain ⟨cSite, dSite, hc, hflc, qMate, hnot⟩ :=
    turn_band_escape_side u m em t ht d ⟨t', ht'.1, hfld⟩ avoid
  have hct : ¬ band.tree.under cSite t := fun hu =>
    hflc.apart.2 ((band.tree_under_iff cSite t).mp hu).2
  have hd : ¬ band.tree.below dSite m ∨ band.tree.under dSite t :=
    band.escape_dir pMate qMate ht hb hat hc hflc hnot
  have hev : band.tree.event m (aSite, bSite) (cSite, dSite) = 1 :=
    band.tree.event_eq_one_of_distinct_dir ha hb ht hat hc hct hd
  exact ⟨(aSite, bSite), (cSite, dSite), pMate, qMate, by rw [hev]; decide⟩

end MapFolding.RayDiagram.Sweep.Packed
