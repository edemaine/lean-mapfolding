import MapFolding.PackedRejoin

/-! Rejoining at a terminal ray removes all split pairs that straddle
the word cut. In particular the ray itself no longer participates. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

structure CompactPiece (s z : TunnelWallOrder first w.get) (A : Column w → Prop)
    (y : Column w) : Prop where
  keep : ∀ ⦃a b⦄, (A a ↔ A b) → (Inner z a b ↔ Inner s a b)
  down : ∀ ⦃a b⦄, Inner z a b → A b → A a
  near : ∀ ⦃a b⦄, A a → ¬ A b → (Inner z a b ↔ Inner z y b)

theorem WordCut.compact (cut : WordCut i x y A) (term : TerminalRay s i)
    (clear : ¬ Covered s i x A) :
    ∃ z : TunnelWallOrder first w.get, CompactPiece s z A y := by
  obtain ⟨r,h⟩ := insert_exists s A (slot s x y)
  obtain ⟨z,eq⟩ := h.layout cut term clear
  subst r
  refine ⟨z,fun _ _ same => h.inner same,?_,?_⟩
  · intro a b ab mb
    by_contra na
    have lo := (h.reverse mb na false false).mp ab.1
    have hi := (h.cross na mb true true).mp ab.2
    exact hi.not_ge (lo.trans (s.ordered a).le)
  · intro a b ma nb
    have step : Inner z a b ↔ wallAt s false b < slot s x y ∧ slot s x y ≤ wallAt s true b :=
      and_congr (h.cross nb ma false false) (h.reverse ma nb true true)
    have old : Inner z y b ↔ Inner s y b := h.inner (iff_of_false cut.right nb)
    rw [step,old]
    by_cases by' : b = y
    · subst b
      have o : wallAt s false y < wallAt s true y := s.ordered y
      unfold slot
      split <;> simp only [Inner,InsideTunnel,wallInterval,wallAt] at o ⊢ <;> omega
    have ln := wall_diff s by' false false
    have rn := wall_diff s by' true true
    have lam := s.laminar by'
    have ob := s.ordered b
    have oy := s.ordered y
    unfold slot
    split <;> simp only [Inner,BelowTunnel,InsideTunnel,wallInterval,wallAt,Fin.lt_def]
      at ln rn lam ob oy ⊢ <;> omega

namespace CompactPiece

theorem link (h : CompactPiece s z A y) (cut : WordCut i x y A)
    (e : Ends k a c) (ma : A a) (nb : ¬ A b) (ab : Inner z a b) : Inner z c b := by
  have yb := (h.near ma nb).mp ab
  by_cases eq : k = i
  · subst k
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases cut.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact yb | exact (cut.right ma).elim
  exact (h.near ((cut.same e eq).mp ma) nb).mpr yb

theorem match_side (h : CompactPiece s z A y) (cut : WordCut i x y A)
    (sp : Split z k j) (e : Ends k a c) (l : Ends j b u)
    (ab : Inner z a b) : A a ↔ A b := by
  refine ⟨fun ma => ?_,h.down ab⟩
  by_contra nb
  have cb := h.link cut e ma nb ab
  have no := sp.not_both (l.imp And.left And.left)
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no ab cb
  · exact no cb ab

theorem before (h : CompactPiece s z A y) (cut : WordCut i x y A)
    (sp : Split z k j) : Split s k j ∧ (A k.castSucc ↔ A k.succ) ∧
      (A k.castSucc ↔ A j.castSucc) ∧ (A j.castSucc ↔ A j.succ) := by
  have kl : Ends k k.castSucc k.succ := .inl ⟨rfl,rfl⟩
  have jl : Ends j j.castSucc j.succ := .inl ⟨rfl,rfl⟩
  have same : (A k.castSucc ↔ A k.succ) ∨ (A j.castSucc ↔ A j.succ) := by
    by_cases eq : k = i
    · subst k
      exact .inr (cut.same jl (fun e => Split.irrefl (e ▸ sp)))
    exact .inl (cut.same kl eq)
  rcases sp.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩
  · have a := h.match_side cut sp kl jl l
    have b := h.match_side cut sp kl.reverse jl.reverse r
    have c := same.elim id (fun t => a.trans (t.trans b.symm))
    exact ⟨⟨sp.1,sp.2.1,sp.2.2.1,.inl ⟨(h.keep a).mp l,(h.keep b).mp r⟩⟩,
      c,a,a.symm.trans (c.trans b)⟩
  · have a := h.match_side cut sp kl jl.reverse l
    have b := h.match_side cut sp kl.reverse jl r
    have c := same.elim id (fun t => a.trans (t.symm.trans b.symm))
    exact ⟨⟨sp.1,sp.2.1,sp.2.2.1,.inr ⟨(h.keep a).mp l,(h.keep b).mp r⟩⟩,
      c,c.trans b,b.symm.trans (c.symm.trans a)⟩

end CompactPiece
local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) :
    Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

/-- An uncovered terminal cut can be made free of all split pairs
crossing it, with no change to either piece's internal order. -/
theorem WordCut.repair (cut : WordCut i x y A) (term : TerminalRay s i)
    (clear : ¬ Covered s i x A) (pair : Split s k j)
    (crosses : ¬ (A k.castSucc ↔ A k.succ) ∨ ¬ (A k.castSucc ↔ A j.castSucc) ∨
      ¬ (A j.castSucc ↔ A j.succ)) :
    ∃ z : TunnelWallOrder first w.get, CompactPiece s z A y ∧ splits z < splits s := by
  obtain ⟨z,h⟩ := cut.compact term clear
  refine ⟨z,h,?_⟩
  unfold splits
  apply Finset.card_lt_card
  refine ⟨fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (h.before cut (Finset.mem_filter.mp m).2).1⟩,?_⟩
  intro sub
  have after : Split z k j :=
    (Finset.mem_filter.mp (sub (x := (k,j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pair⟩))).2
  obtain ⟨_,l,m,r⟩ := h.before cut after
  exact crosses.elim (fun n => n l) (fun alt => alt.elim (fun n => n m) (fun n => n r))

def Straddles (k i j : Fin w.length) :=
  min k.val j.val ≤ i.val ∧ i.val ≤ max k.val j.val

theorem TerminalRay.covered (term : TerminalRay s i) (minim : FewestSplits s)
    (pair : Split s k j) (span : Straddles k i j) :
    Covered s i i.castSucc (fun a => a.val ≤ i.val) ∧
    Covered s i i.succ (fun a => ¬ a.val ≤ i.val) := by
  have closed {x y A} (cut : WordCut i x y A)
      (m : ¬ (A k.castSucc ↔ A k.succ) ∨ ¬ (A k.castSucc ↔ A j.castSucc) ∨
        ¬ (A j.castSucc ↔ A j.succ)) : Covered s i x A := by
    by_contra clear
    obtain ⟨z,_,lt⟩ := cut.repair term clear pair m
    exact (minim z).not_gt lt
  unfold Straddles at span
  constructor
  · apply closed (WordCut.prefix i)
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  · apply closed (WordCut.prefix i).reverse
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega

theorem TerminalRay.away (term : TerminalRay s i) (minim : FewestSplits s)
    (pair : Split s k j) (span : Straddles k i j) :
    2 ≤ i.val ∧ i.val + 2 < w.length := by
  obtain ⟨⟨a,na,ma,la,_⟩,⟨b,nb,mb,lb,_⟩⟩ := term.covered minim pair span
  have := Fin.val_injective.ne na
  simp only [Fin.val_castSucc] at la lb
  omega

end MapFolding.RayDiagram.Sweep.Packed
