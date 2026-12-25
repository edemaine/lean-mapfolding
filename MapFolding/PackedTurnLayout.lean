import MapFolding.PackedTurnSlice

/-! A group of visits supported on one side of the contacts of a turn
can be reinserted immediately outside its containing column. The only
new comparison needed for links is between a stationary link and a link
with one moving endpoint. -/

namespace MapFolding.RayDiagram.Sweep.Packed.TurnSlice

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {u v a b c : Column w} {j k m : Fin w.length} {A : Column w → Prop} {D : Bool}
    {r : NewRank w}

/-- Moving walls keep their order relative to every exterior wall. -/
theorem exterior (h : TurnSlice s j u v D A) (ins : BlockInsertion s A (turnSlot s u D) r)
    (ma : A a) (out : ¬ Under s b u) (d f : Bool) :
    (atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b) ∧
    (atRank r f b < atRank r d a ↔ wallAt s f b < wallAt s d a) := by
  have nb : ¬ A b := fun mb => out (.inr (h.inside mb))
  have ne : b ≠ u := fun e => out (.inl e)
  have diff0 := wall_diff s ne f false
  have diff1 := wall_diff s ne f true
  have outer : ¬ BetweenWalls (wallAt s false u) (wallAt s true u) (wallAt s f b) :=
    fun bt => out (.inr ((wall_inside_iff s b u f).mp bt))
  have inner : BetweenWalls (wallAt s false u) (wallAt s true u) (wallAt s d a) :=
    (wall_inside_iff s a u d).mpr (h.inside ma)
  have ord : wallAt s false u < wallAt s true u := s.ordered u
  rw [ins.reverse ma nb, ins.cross nb ma]
  unfold BetweenWalls at inner outer
  unfold turnSlot
  split <;> constructor <;> omega

private theorem good (h : TurnSlice s j u v D A) (t : Touches A k) :
    (A k.castSucc ∨ ¬ Under s k.castSucc u) ∧ (A k.succ ∨ ¬ Under s k.succ u) := by
  constructor
  · by_cases l : A k.castSucc
    · exact .inl l
    · exact .inr (h.bridge (.inr ⟨rfl, rfl⟩) (t.resolve_left l) l).2.2
  · by_cases r : A k.succ
    · exact .inl r
    · exact .inr (h.bridge (.inl ⟨rfl, rfl⟩) (t.resolve_right r) r).2.2

theorem order (h : TurnSlice s j u v D A) (ins : BlockInsertion s A (turnSlot s u D) r)
    (keep : Retained s A r) (ga : A a ∨ ¬ Under s a u) (gb : A b ∨ ¬ Under s b u)
    (d f : Bool) :
    atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b := by
  rcases ga with ma | oa <;> rcases gb with mb | ob
  · exact keep (iff_of_true ma mb) d f
  · exact (h.exterior ins ma ob d f).1
  · exact (h.exterior ins mb oa f d).2
  · exact ins.same (fun ma => oa (.inr (h.inside ma))) (fun mb => ob (.inr (h.inside mb))) d f

private theorem between (h : TurnSlice s j u v D A) (ins : BlockInsertion s A (turnSlot s u D) r)
    (keep : Retained s A r) (ga : A a ∨ ¬ Under s a u) (gb : A b ∨ ¬ Under s b u)
    (gc : A c ∨ ¬ Under s c u) (d f l : Bool) :
    BetweenWalls (atRank r d a) (atRank r f b) (atRank r l c) ↔
    BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s l c) := by
  simp only [BetweenWalls, h.order ins keep ga gc, h.order ins keep gc gb,
    h.order ins keep gb gc, h.order ins keep gc ga]

def Face (A : Column w → Prop) (r : NewRank w) : Prop :=
  ∀ ⦃k m : Fin w.length⦄, k ≠ m → k.val % 2 = m.val % 2 →
    ¬ A k.castSucc → ¬ A k.succ →
    (¬ A m.castSucc ∧ A m.succ) ∨ (A m.castSucc ∧ ¬ A m.succ) → ∀ d f,
    ¬ Alternates (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r f m.castSucc) (atRank r (f ^^ (w.get m).switchWalls) m.succ)

private theorem fixed_first (ins : BlockInsertion s A (turnSlot s u D) r) (face : Face A r)
    (diff : k ≠ m) (page : k.val % 2 = m.val % 2) (free : ¬ Touches A k) (d f : Bool) :
    ¬ Alternates (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r f m.castSucc) (atRank r (f ^^ (w.get m).switchWalls) m.succ) := by
  have n1 : ¬ A k.castSucc := fun h => free (.inl h)
  have n2 : ¬ A k.succ := fun h => free (.inr h)
  obtain ⟨a1, a2, b1, b2⟩ := separated_cuts diff page
  by_cases m1 : A m.castSucc <;> by_cases m2 : A m.succ
  · refine (not_alternates_iff_between_walls (ins.wall_ne a1 _ _) (ins.wall_ne a2 _ _)
      (ins.wall_ne b1 _ _) (ins.wall_ne b2 _ _)).mpr ?_
    rw [ins.uniform n1 n2 m1, ins.uniform n1 n2 m2]
  · exact face diff page n1 n2 (.inr ⟨m1, m2⟩) d f
  · exact face diff page n1 n2 (.inl ⟨m1, m2⟩) d f
  · refine (not_alternates_iff_between_walls (ins.wall_ne a1 _ _) (ins.wall_ne a2 _ _)
      (ins.wall_ne b1 _ _) (ins.wall_ne b2 _ _)).mpr ?_
    rw [ins.fixed n1 n2 m1, ins.fixed n1 n2 m2]
    exact s.link_between_iff diff page d f

theorem layout (h : TurnSlice s j u v D A)
    (ins : BlockInsertion s A (turnSlot s u D) r) (keep : Retained s A r) (face : Face A r) :
    ∃ z : TunnelWallOrder first w.get, z.wallRank = r := by
  have ord : ∀ a : Column w, r (false, a) < r (true, a) := fun a =>
    (keep (iff_of_eq rfl) false true).mpr (s.ordered a)
  have lam : ∀ ⦃a b : Column w⦄, a ≠ b → LaminarTunnels (wallInterval r a) (wallInterval r b) := by
    intro a b ne
    by_cases ma : A a <;> by_cases mb : A b
    · have cmp := keep (iff_of_true ma mb)
      have inn : InsideTunnel (wallInterval r a) (wallInterval r b) ↔ Inner s a b :=
        and_congr (keep (iff_of_true mb ma) false false) (cmp true true)
      have inn' : InsideTunnel (wallInterval r b) (wallInterval r a) ↔ Inner s b a :=
        and_congr (cmp false false) (keep (iff_of_true mb ma) true true)
      exact (s.laminar ne).imp (cmp true false).mpr
        (Or.imp (keep (iff_of_true mb ma) true false).mpr (Or.imp inn.mpr inn'.mpr))
    · exact (ins.crossed ma mb).imp_right (Or.imp_right Or.inl)
    · exact LaminarTunnels.symm ((ins.crossed mb ma).imp_right (Or.imp_right Or.inl))
    · exact (s.laminar ne).imp (ins.same ma mb true false).mpr
        (Or.imp (ins.same mb ma true false).mpr
          (Or.imp (ins.inner ma mb).mpr (ins.inner mb ma).mpr))
  refine ⟨⟨r, ins.inj, ord, fun ne => lam ne, ?_, ?_⟩, rfl⟩
  · intro k
    by_cases t : Touches A k
    · obtain ⟨l, r⟩ := h.good t
      exact step_of_same (h.order ins keep l r) (h.order ins keep r l)
    · have l : ¬ A k.castSucc := fun m => t (.inl m)
      have r : ¬ A k.succ := fun m => t (.inr m)
      exact step_of_same (ins.same l r) (ins.same r l)
  · intro k m diff page d f
    by_cases tk : Touches A k
    · by_cases tm : Touches A m
      · obtain ⟨a1, a2, b1, b2⟩ := separated_cuts diff page
        refine (not_alternates_iff_between_walls (ins.wall_ne a1 _ _) (ins.wall_ne a2 _ _)
          (ins.wall_ne b1 _ _) (ins.wall_ne b2 _ _)).mpr ?_
        obtain ⟨k1, k2⟩ := h.good tk
        obtain ⟨m1, m2⟩ := h.good tm
        rw [h.between ins keep k1 k2 m1, h.between ins keep k1 k2 m2]
        exact s.link_between_iff diff page d f
      · exact fun alt => fixed_first ins face diff.symm page.symm tm f d (Or.symm alt)
    · exact fixed_first ins face diff page tk d f

end MapFolding.RayDiagram.Sweep.Packed.TurnSlice
