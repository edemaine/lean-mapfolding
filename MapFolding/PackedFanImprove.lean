import MapFolding.PackedFan

/-! Split-count improvement for a `FanCut`. Compacting `A` into a single
block beside the stationary anchor `x` creates no new split pairs and
destroys every split `Split s j k` with `j` as the inner ray. Hence in a
minimum-split stack, the ray `j` of a `FanCut` cannot split across any ray. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m : Fin w.length}
    {A : Column w → Prop}

namespace FanCut

/-- Any containment in the compacted stack `z` either already held in `s`,
or puts a moving column inside a stationary proper ancestor of `x`. -/
theorem new_inner (h : FanCut s j x y A)
    (ins : BlockInsertion s A (slot s y x) z.wallRank)
    (keep : Retained s A z.wallRank) (ab : Inner z a b) :
    Inner s a b ∨ (A a ∧ ¬ A b ∧ Inner z x b) := by
  by_cases ma : A a <;> by_cases mb : A b
  · left
    exact ⟨(keep (iff_of_true mb ma) false false).mp ab.1,
      (keep (iff_of_true ma mb) true true).mp ab.2⟩
  · right
    have xb : Inner s x b := (ins.near ma mb).mp ab
    exact ⟨ma, mb, (ins.inner h.fixed mb).mpr xb⟩
  · exact (ma (ins.down ab mb)).elim
  · left
    exact (ins.inner ma mb).mp ab

/-- If a step `i` touches `A` at `a` and `a` lies inside a stationary column `b`
in the compacted stack `z`, then the other endpoint of `i` also lies inside `b`. -/
theorem touch_inner (h : FanCut s j x y A)
    (ins : BlockInsertion s A (slot s y x) z.wallRank)
    (e : Ends i a c) (ma : A a) (nb : ¬ A b) (ab : Inner z a b) :
    Inner z c b := by
  have xb : Inner s x b := (ins.near ma nb).mp ab
  by_cases mc : A c
  · exact (ins.near mc nb).mpr xb
  · have cx : Under s c x := (h.bridge e.reverse mc ma).2.2.1
    exact (ins.inner mc nb).mpr (cx.inner xb)

/-- Compacting a `FanCut` introduces no new split pairs. -/
theorem split_before (h : FanCut s j x y A)
    (ins : BlockInsertion s A (slot s y x) z.wallRank)
    (keep : Retained s A z.wallRank) (sp : Split z k m) : Split s k m := by
  have old {a c b u : Column w} (ek : Ends k a c) (em : Ends m b u)
      (ab : Inner z a b) : Inner s a b := by
    rcases h.new_inner ins keep ab with sab | ⟨ma, nb, _⟩
    · exact sab
    · exfalso
      have cb : Inner z c b := h.touch_inner ins ek ma nb ab
      have no := sp.not_both (em.imp And.left And.left)
      rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no ab cb
      · exact no cb ab
  refine ⟨sp.1, sp.2.1, sp.2.2.1, ?_⟩
  rcases sp.2.2.2 with ⟨l, r⟩ | ⟨l, r⟩
  · exact .inl ⟨old (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) l,
      old (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) r⟩
  · exact .inr ⟨old (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) l,
      old (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) r⟩

/-- After compacting a `FanCut`, the cut ray `j` cannot split across any ray. -/
theorem not_split_after (h : FanCut s j x y A)
    (ins : BlockInsertion s A (slot s y x) z.wallRank) (sp : Split z j m) : False := by
  have no {b u : Column w} (em : Ends m b u) (yb : Inner z y b) (xu : Inner z x u) : False := by
    by_cases mb : A b
    · by_cases mu : A u
      · exact h.fixed (ins.down xu mu)
      · have ux : Under s u x := (h.bridge em.reverse mu mb).2.2.1
        have sxu : Inner s x u := (ins.inner h.fixed mu).mp xu
        exact (ux.inner sxu).asymm (ux.inner sxu)
    · have xb : Inner z x b := h.touch_inner ins h.step.reverse h.moving mb yb
      have no2 := sp.not_both (em.imp And.left And.left)
      rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no2 xb yb
      · exact no2 yb xb
  rcases h.step with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases sp.2.2.2 with ⟨l, r⟩ | ⟨l, r⟩
    · exact no (.inr ⟨rfl, rfl⟩) (hy ▸ r) (hx ▸ l)
    · exact no (.inl ⟨rfl, rfl⟩) (hy ▸ r) (hx ▸ l)
  · rcases sp.2.2.2 with ⟨l, r⟩ | ⟨l, r⟩
    · exact no (.inl ⟨rfl, rfl⟩) (hy ▸ l) (hx ▸ r)
    · exact no (.inr ⟨rfl, rfl⟩) (hy ▸ l) (hx ▸ r)

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) :
    Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

/-- If the cut ray `j` of a `FanCut` splits across some ray `m`, then compacting
`A` beside `x` strictly decreases the split count. -/
theorem splits_lt (h : FanCut s j x y A) (sp : Split s j m) :
    ∃ z : TunnelWallOrder first w.get, splits z < splits s := by
  obtain ⟨z, ins, keep⟩ := h.compact
  refine ⟨z, ?_⟩
  unfold splits
  apply Finset.card_lt_card
  refine ⟨fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    h.split_before ins keep (Finset.mem_filter.mp hp).2⟩, ?_⟩
  intro sub
  have after : Split z j m :=
    (Finset.mem_filter.mp (sub (x := (j, m)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sp⟩))).2
  exact h.not_split_after ins after

/-- In a minimum-split stack, the ray `j` of a `FanCut` cannot split across any ray. -/
theorem not_split (h : FanCut s j x y A) (minim : FewestSplits s) (m : Fin w.length) :
    ¬ Split s j m := fun sp =>
  let ⟨z, lt⟩ := h.splits_lt sp
  (minim z).not_gt lt

/-- Corollary: a `FanCut` whose cut ray `j` splits across some ray `m` is
impossible in a minimum-split stack. -/
theorem impossible_of_split (h : FanCut s j x y A) (minim : FewestSplits s)
    (sp : Split s j m) : False :=
  h.not_split minim m sp

end FanCut

end MapFolding.RayDiagram.Sweep.Packed
