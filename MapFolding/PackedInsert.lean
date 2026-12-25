import MapFolding.PackedWordCut

/-! Insert one entire piece of the word beside its partner at the cut.
All internal links keep their order. At the join, the moving side has
an uncovered attachment and the stationary side presents a single face. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

variable {r : NewRank w} {t : Nat}

namespace BlockInsertion

theorem reverse (h : BlockInsertion s A t r) (ma : A a) (nb : ¬ A b) (d f : Bool) :
    atRank r d a < atRank r f b ↔ t ≤ wallAt s f b := by
  have diff : atRank r f b ≠ atRank r d a := fun eq =>
    nb (Eq.mpr (congrArg A (show b = a from congrArg Prod.snd (h.inj (Fin.ext eq)))) ma)
  have := h.cross nb ma f d
  omega

theorem ordered (h : BlockInsertion s A t r) (a : Column w) :
    atRank r false a < atRank r true a :=
  (h.same (Iff.rfl (a := A a)) false true).mpr (s.ordered a)

theorem inner (h : BlockInsertion s A t r) (eq : A a ↔ A b) :
    InsideTunnel (wallInterval r a) (wallInterval r b) ↔ Inner s a b :=
  and_congr (h.same eq.symm false false) (h.same eq true true)

theorem crossed (h : BlockInsertion s A t r) (ma : A a) (nb : ¬ A b) :
    BelowTunnel (wallInterval r a) (wallInterval r b) ∨
    BelowTunnel (wallInterval r b) (wallInterval r a) ∨
    InsideTunnel (wallInterval r a) (wallInterval r b) := by
  rcases le_or_gt t (wallAt s false b) with l | l
  · exact .inl ((h.reverse ma nb true false).mpr l)
  rcases lt_or_ge (wallAt s true b) t with u | u
  · exact .inr (.inl ((h.cross nb ma true false).mpr u))
  exact .inr (.inr ⟨(h.cross nb ma false false).mpr l,(h.reverse ma nb true true).mpr u⟩)

theorem laminar (h : BlockInsertion s A t r) (ne : a ≠ b) :
    LaminarTunnels (wallInterval r a) (wallInterval r b) := by
  by_cases eq : A a ↔ A b
  · exact (s.laminar ne).imp (h.same eq true false).mpr
      (Or.imp (h.same eq.symm true false).mpr (Or.imp (h.inner eq).mpr (h.inner eq.symm).mpr))
  by_cases ma : A a
  · exact (h.crossed ma (fun mb => eq (iff_of_true ma mb))).imp_right (Or.imp_right Or.inl)
  have mb : A b := by_contra fun nb => eq (iff_of_false ma nb)
  exact LaminarTunnels.symm ((h.crossed mb ma).imp_right (Or.imp_right Or.inl))

theorem beside (h : BlockInsertion s A (slot s x y) r) (mx : A x) (ny : ¬ A y) (sep : Separate s x y) :
    (BelowTunnel (wallInterval r x) (wallInterval r y) ↔
      BelowTunnel (wallInterval s.wallRank x) (wallInterval s.wallRank y)) ∧
    (BelowTunnel (wallInterval r y) (wallInterval r x) ↔
      BelowTunnel (wallInterval s.wallRank y) (wallInterval s.wallRank x)) := by
  have l := h.reverse mx ny true false
  have u := h.cross ny mx true false
  have oy := s.ordered y
  have ox := s.ordered x
  have lam := s.laminar (show x ≠ y from fun eq => ny (eq ▸ mx))
  have dis : ¬ Inner s x y ∧ ¬ Inner s y x := ⟨fun a => sep.1 (.inr a),fun b => sep.2 (.inr b)⟩
  by_cases eq : wallAt s false x < wallAt s false y <;>
    simp only [slot,eq,↓reduceIte] at l u <;>
    simp only [Inner,BelowTunnel,InsideTunnel,wallInterval,wallAt,atRank,Fin.lt_def] at eq l u oy ox lam dis ⊢ <;> omega

theorem step (h : BlockInsertion s A (slot s x y) r) (cut : WordCut i x y A)
    (ray : (w.get i).switchWalls = true) (k : Fin w.length) :
    TunnelStep (w.get k) (tunnelPhase first w.get k.castSucc)
      (wallInterval r k.castSucc) (wallInterval r k.succ) := by
  by_cases eq : k = i
  · subst k
    have pair := h.beside cut.left cut.right (cut.step.ray_apart ray s)
    rcases cut.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases c : w.get i <;> cases ph : tunnelPhase first w.get i.castSucc <;>
      simp only [c,Junction.switchWalls] at ray <;> first | contradiction |
        simpa only [c,ph,TunnelStep,↓reduceIte,Bool.false_eq_true,pair.1,pair.2] using s.step i
  have m := cut.same (k := k) (.inl ⟨rfl,rfl⟩) eq
  have low : BelowTunnel (wallInterval r k.castSucc) (wallInterval r k.succ) ↔
      BelowTunnel (wallInterval s.wallRank k.castSucc) (wallInterval s.wallRank k.succ) := h.same m true false
  have high : BelowTunnel (wallInterval r k.succ) (wallInterval r k.castSucc) ↔
      BelowTunnel (wallInterval s.wallRank k.succ) (wallInterval s.wallRank k.castSucc) := h.same m.symm true false
  cases letter : w.get k <;> cases ph : tunnelPhase first w.get k.castSucc <;>
    simpa only [letter,ph,TunnelStep,↓reduceIte,Bool.false_eq_true,low,high,h.inner m,
      h.inner m.symm,Inner] using s.step k

end BlockInsertion

end MapFolding.RayDiagram.Sweep.Packed
