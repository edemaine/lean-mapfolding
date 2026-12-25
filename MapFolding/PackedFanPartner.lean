import MapFolding.PackedFlankVisit
import MapFolding.PackedZoneReturns

/-! Partner and uniqueness-of-side properties of a `FanCut` in a minimum-split
stack.

1. `FanCut.partner`: whenever `h : FanCut s j x y A` and `j` has a split
   descendant `kj : Split s k j` in a `FewestSplits` stack, travelling in word
   order from `y` into `A` must exit `A` at a split descendant `i` of `j`
   (never reaching a free end of the word), with the entire visit `InVisit jL jR`
   contained in `A`.
2. `FanCut.one_side`: in a `FewestSplits` stack, a nonterminal ray `j` cannot
   simultaneously admit a `FanCut s j x y A` and an opposite-side
   `FanCut s j y x B`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m : Fin w.length} {A B : Column w → Prop}

namespace FanCut

private theorem split_of_ends_ne {u' v' : Column w} (h : FanCut s j x y A)
    (ek : Ends k u' v') (hpage : k.val % 2 = j.val % 2)
    (hray : (w.get k).switchWalls = true)
    (hux : Under s u' x) (hvy : Under s v' y) (hne : k ≠ j) :
    Split s k j ∧ Inner s u' x ∧ Inner s v' y := by
  have ne_ux : u' ≠ x := by
    intro eq
    apply hne
    rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Fin.ext (by simpa using congrArg Fin.val eq)
    · exfalso; have := congrArg Fin.val eq; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
    · exfalso; have := congrArg Fin.val eq; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
    · exact Fin.ext (by simpa using congrArg Fin.val eq)
  have ne_vy : v' ≠ y := by
    intro eq
    apply hne
    rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Fin.ext (by simpa using congrArg Fin.val eq)
    · exfalso; have := congrArg Fin.val eq; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
    · exfalso; have := congrArg Fin.val eq; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
    · exact Fin.ext (by simpa using congrArg Fin.val eq)
  have hux' : Inner s u' x := hux.resolve_left ne_ux
  have hvy' : Inner s v' y := hvy.resolve_left ne_vy
  have hpair : (Inner s k.castSucc j.castSucc ∧ Inner s k.succ j.succ) ∨
      (Inner s k.castSucc j.succ ∧ Inner s k.succ j.castSucc) := by
    rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hux', hvy'⟩
    · exact .inr ⟨hvy', hux'⟩
    · exact .inr ⟨hux', hvy'⟩
    · exact .inl ⟨hvy', hux'⟩
  exact ⟨⟨hray, h.ray, hpage, hpair⟩, hux', hvy'⟩

private theorem split_ne (sp : Split s m j) : m ≠ j := by
  rintro rfl
  rcases sp.2.2.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Nat.lt_irrefl _ h1.1
  · exact Nat.lt_asymm h1.1 h2.1

/-- Travelling from `y` along `A`-columns in word order away from `x` cannot
reach a free end of the word when `j` has a split descendant in a `FewestSplits`
stack; it must first exit `A` at a split descendant `i` of `j`. -/
theorem partner (h : FanCut s j x y A) (minim : FewestSplits s) (kj : Split s k j) :
    ∃ (jL jR i : Fin w.length) (u v : Column w), Ends i u v ∧ Split s i j ∧
      Inner s v y ∧ Inner s u x ∧ jL.val < jR.val ∧
      ((j = jL ∧ i = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
       (j = jR ∧ i = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc)) ∧
      (∀ ⦃c⦄, InVisit jL jR c → A c) := by
  classical
  rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Left orientation: `x = j.castSucc`, `y = j.succ`, walk right.
    let S : Finset (Column w) :=
      Finset.univ.filter fun c => j.succ.val ≤ c.val ∧ ¬ A c
    by_cases hne : S.Nonempty
    · let u : Column w := S.min' hne
      have huMem : u ∈ S := Finset.min'_mem S hne
      have huGe : j.succ.val ≤ u.val := (Finset.mem_filter.mp huMem).2.1
      have hnu : ¬ A u := (Finset.mem_filter.mp huMem).2.2
      have huGt : j.succ.val < u.val := by
        refine lt_of_le_of_ne huGe ?_
        intro eq
        exact hnu (Fin.ext eq ▸ h.moving)
      have hmin : ∀ c : Column w, j.succ.val ≤ c.val → c.val < u.val → A c := by
        intro c hlo hhi
        by_contra hnc
        have hcMem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hnc⟩
        have hle : u ≤ c := Finset.min'_le S c hcMem
        exact Nat.not_lt_of_ge hle hhi
      let i : Fin w.length := ⟨u.val - 1, by have := u.isLt; omega⟩
      have hlt : j.val < i.val := by
        simp only [i, Fin.val_succ] at huGt ⊢; omega
      have hiu : i.succ = u := Fin.ext (by simp only [i, Fin.val_succ]; omega)
      have hvA : A i.castSucc :=
        hmin i.castSucc (by simp only [i, Fin.val_succ, Fin.val_castSucc] at huGt ⊢; omega)
          (by simp only [i, Fin.val_castSucc, Fin.val_succ] at huGt ⊢; omega)
      have hnu' : ¬ A i.succ := hiu ▸ hnu
      obtain ⟨hpage, hrayI, hux, hvy⟩ := h.bridge (.inr ⟨rfl, rfl⟩) hnu' hvA
      obtain ⟨hsp, hux', hvy'⟩ :=
        h.split_of_ends_ne (.inr ⟨rfl, rfl⟩) hpage hrayI hux hvy (Fin.ne_of_gt hlt)
      refine ⟨j, i, i, i.succ, i.castSucc, .inr ⟨rfl, rfl⟩, hsp, hvy', hux', hlt,
        .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro c hc
      exact hmin c hc.1 (by have := hc.2; simp only [i, Fin.val_castSucc] at this; omega)
    · -- All columns `≥ j.succ` lie in `A`: restricting `A` to `< j.succ` gives a `StrictFanCut`.
      have hall : ∀ c : Column w, j.succ.val ≤ c.val → A c := by
        intro c hge
        by_contra hnc
        exact hne ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hnc⟩⟩
      let A' : Column w → Prop := fun c => A c ∧ c.val < j.succ.val
      have sf : StrictFanCut s j j.castSucc j.succ A' := by
        refine ⟨.inl ⟨rfl, rfl⟩, h.ray, fun h0 => h.fixed h0.1, fun h0 => Nat.lt_irrefl _ h0.2,
          fun _ ha => h.flank ha.1, ?_, ?_⟩
        · intro m u' v' em nu' mv'
          have huLt : u'.val < j.succ.val := by
            by_contra hge
            have hvx : v' = j.castSucc := by
              rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have := mv'.2; simp only [Fin.val_succ, Fin.val_castSucc] at hge this; omega
              · apply Fin.ext
                have := mv'.2; simp only [Fin.val_succ, Fin.val_castSucc] at hge this ⊢; omega
            exact h.fixed (hvx ▸ mv'.1)
          have hnu : ¬ A u' := fun hu => nu' ⟨hu, huLt⟩
          obtain ⟨hpage, hrayM, hux, hvy⟩ := h.bridge em hnu mv'.1
          have hneM : m ≠ j := by
            rintro rfl
            rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Nat.lt_irrefl _ mv'.2
            · exact h.fixed mv'.1
          obtain ⟨_, hux', hvy'⟩ := h.split_of_ends_ne em hpage hrayM hux hvy hneM
          exact ⟨hpage, hrayM, hux', hvy'⟩
        · intro m spm
          have hmlt : m.val < j.val := by
            by_contra hge
            have hneM : m ≠ j := split_ne spm
            have hgt : j.val < m.val :=
              lt_of_le_of_ne (Nat.le_of_not_lt hge) (Fin.val_ne_of_ne hneM.symm)
            have h1 : A m.castSucc := hall m.castSucc (by simp; omega)
            have h2 : A m.succ := hall m.succ (by simp; omega)
            exact ((h.split_cross spm).mp h1) h2
          have hc1 : m.castSucc.val < j.succ.val := by simp; omega
          have hc2 : m.succ.val < j.succ.val := by simp; omega
          have hiff := h.split_cross spm
          exact ⟨fun h1 h2 => (hiff.mp h1.1) h2.1, fun h2 => ⟨hiff.mpr fun hm => h2 ⟨hm, hc2⟩, hc1⟩⟩
      exact (sf.impossible minim kj).elim
  · -- Right orientation: `x = j.succ`, `y = j.castSucc`, walk left.
    let S : Finset (Column w) :=
      Finset.univ.filter fun c => c.val ≤ j.castSucc.val ∧ ¬ A c
    by_cases hne : S.Nonempty
    · let u : Column w := S.max' hne
      have huMem : u ∈ S := Finset.max'_mem S hne
      have huLe : u.val ≤ j.castSucc.val := (Finset.mem_filter.mp huMem).2.1
      have hnu : ¬ A u := (Finset.mem_filter.mp huMem).2.2
      have huLt : u.val < j.castSucc.val := by
        refine lt_of_le_of_ne huLe ?_
        intro eq
        exact hnu (Fin.ext eq ▸ h.moving)
      have hmax : ∀ c : Column w, u.val < c.val → c.val ≤ j.castSucc.val → A c := by
        intro c hlo hhi
        by_contra hnc
        have hcMem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi, hnc⟩
        have hle : c ≤ u := Finset.le_max' S c hcMem
        exact Nat.not_lt_of_ge hle hlo
      let i : Fin w.length := ⟨u.val, by have := j.isLt; simp only [Fin.val_castSucc] at huLt; omega⟩
      have hlt : i.val < j.val := by
        simp only [i, Fin.val_castSucc] at huLt ⊢; exact huLt
      have hiu : i.castSucc = u := Fin.ext rfl
      have hvA : A i.succ :=
        hmax i.succ (by simp only [i, Fin.val_succ]; omega)
          (by simp only [i, Fin.val_succ, Fin.val_castSucc] at huLt ⊢; omega)
      have hnu' : ¬ A i.castSucc := hiu ▸ hnu
      obtain ⟨hpage, hrayI, hux, hvy⟩ := h.bridge (.inl ⟨rfl, rfl⟩) hnu' hvA
      obtain ⟨hsp, hux', hvy'⟩ :=
        h.split_of_ends_ne (.inl ⟨rfl, rfl⟩) hpage hrayI hux hvy (Fin.ne_of_lt hlt)
      refine ⟨i, j, i, i.castSucc, i.succ, .inl ⟨rfl, rfl⟩, hsp, hvy', hux', hlt,
        .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro c hc
      exact hmax c (by have := hc.1; simp only [i, Fin.val_succ] at this; omega) hc.2
    · -- All columns `≤ j.castSucc` lie in `A`: restricting `A` to `> j.castSucc` gives a `StrictFanCut`.
      have hall : ∀ c : Column w, c.val ≤ j.castSucc.val → A c := by
        intro c hle
        by_contra hnc
        exact hne ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hnc⟩⟩
      let A' : Column w → Prop := fun c => A c ∧ j.castSucc.val < c.val
      have sf : StrictFanCut s j j.succ j.castSucc A' := by
        refine ⟨.inr ⟨rfl, rfl⟩, h.ray, fun h0 => h.fixed h0.1, fun h0 => Nat.lt_irrefl _ h0.2,
          fun _ ha => h.flank ha.1, ?_, ?_⟩
        · intro m u' v' em nu' mv'
          have huGt : j.castSucc.val < u'.val := by
            by_contra hle
            have hvx : v' = j.succ := by
              rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · apply Fin.ext
                have := mv'.2; simp only [Fin.val_succ, Fin.val_castSucc] at hle this ⊢; omega
              · have := mv'.2; simp only [Fin.val_succ, Fin.val_castSucc] at hle this; omega
            exact h.fixed (hvx ▸ mv'.1)
          have hnu : ¬ A u' := fun hu => nu' ⟨hu, huGt⟩
          obtain ⟨hpage, hrayM, hux, hvy⟩ := h.bridge em hnu mv'.1
          have hneM : m ≠ j := by
            rintro rfl
            rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h.fixed mv'.1
            · exact Nat.lt_irrefl _ mv'.2
          obtain ⟨_, hux', hvy'⟩ := h.split_of_ends_ne em hpage hrayM hux hvy hneM
          exact ⟨hpage, hrayM, hux', hvy'⟩
        · intro m spm
          have hmgt : j.val < m.val := by
            by_contra hle
            have hneM : m ≠ j := split_ne spm
            have hlt' : m.val < j.val :=
              lt_of_le_of_ne (Nat.le_of_not_lt hle) (Fin.val_ne_of_ne hneM)
            have h1 : A m.castSucc := hall m.castSucc (by simp; omega)
            have h2 : A m.succ := hall m.succ (by simp; omega)
            exact ((h.split_cross spm).mp h1) h2
          have hc1 : j.castSucc.val < m.castSucc.val := by simp; omega
          have hc2 : j.castSucc.val < m.succ.val := by simp; omega
          have hiff := h.split_cross spm
          exact ⟨fun h1 h2 => (hiff.mp h1.1) h2.1, fun h2 => ⟨hiff.mpr fun hm => h2 ⟨hm, hc2⟩, hc1⟩⟩
      exact (sf.impossible minim kj).elim

private theorem cross_iff (h : FanCut s j x y A) (m : Fin w.length) :
    (A m.castSucc ↔ ¬ A m.succ) ↔ (m = j ∨ Split s m j) := by
  constructor
  · intro hcross
    by_cases h1 : A m.castSucc
    · have h2 : ¬ A m.succ := hcross.mp h1
      obtain ⟨hpage, hrayM, hux, hvy⟩ := h.bridge (.inr ⟨rfl, rfl⟩) h2 h1
      by_cases hmj : m = j
      · exact .inl hmj
      · exact .inr (h.split_of_ends_ne (.inr ⟨rfl, rfl⟩) hpage hrayM hux hvy hmj).1
    · have h2 : A m.succ := by_contra fun hn => h1 (hcross.mpr hn)
      obtain ⟨hpage, hrayM, hux, hvy⟩ := h.bridge (.inl ⟨rfl, rfl⟩) h1 h2
      by_cases hmj : m = j
      · exact .inl hmj
      · exact .inr (h.split_of_ends_ne (.inl ⟨rfl, rfl⟩) hpage hrayM hux hvy hmj).1
  · rintro (rfl | sp)
    · rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_false h.fixed (not_not.mpr h.moving)
      · exact iff_of_true h.moving h.fixed
    · exact h.split_cross sp

private theorem not_under_of_flank (h : FanCut s j x y A) (ma : A a) : ¬ Under s x a := by
  intro xa
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s h.step.different false false
  have ox : wallAt s false x < wallAt s true x := s.ordered x
  have hlo : wallAt s false a ≤ wallAt s false x := (xa.bounds false).1
  have hhi : wallAt s true x ≤ wallAt s true a := (xa.bounds true).2
  rcases lt_or_gt_of_ne wne with lt | lt
  · have := (h.flank ma).1 lt
    omega
  · have := (h.flank ma).2 lt
    omega

/-- In a `FewestSplits` stack, a nonterminal ray `j` cannot admit both a
`FanCut` on the `y`-side of `x` and a `FanCut` on the `x`-side of `y`. -/
theorem one_side (h : FanCut s j x y A) (minim : FewestSplits s)
    (kj : Split s k j) (h' : FanCut s j y x B) : False := by
  have hstep : ∀ m : Fin w.length, (A m.castSucc ↔ ¬ B m.castSucc) ↔ (A m.succ ↔ ¬ B m.succ) := by
    intro m
    have heq : (A m.castSucc ↔ ¬ A m.succ) ↔ (B m.castSucc ↔ ¬ B m.succ) :=
      (h.cross_iff m).trans (h'.cross_iff m).symm
    tauto
  have hzero : ∀ c : Column w, (A c ↔ ¬ B c) ↔ (A 0 ↔ ¬ B 0) := by
    intro c
    induction c using Fin.induction with
    | zero => exact Iff.rfl
    | succ m ih => exact (hstep m).symm.trans ih
  have hx : A x ↔ ¬ B x := iff_of_false h.fixed (not_not.mpr h'.moving)
  have hcomp : ∀ c : Column w, A c ↔ ¬ B c := fun c =>
    (hzero c).mpr ((hzero x).mp hx)
  obtain ⟨g, hg⟩ := minim.split_enclosure kj
  have hgx : Under s x g := by
    rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hg j.castSucc (by simp) (by simp; omega)
    · exact hg j.succ (by simp) (by simp)
  have hgy : Under s y g := by
    rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hg j.succ (by simp) (by simp)
    · exact hg j.castSucc (by simp) (by simp; omega)
  by_cases hAg : A g
  · exact h.not_under_of_flank hAg hgx
  · exact h'.not_under_of_flank (by_contra fun hBg => hAg ((hcomp g).mpr hBg)) hgy

end FanCut

end MapFolding.RayDiagram.Sweep.Packed
