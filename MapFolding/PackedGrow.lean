import MapFolding.PackedCompactPiece

/-! Rebuild the moving piece from its free end. Each new wall goes
above or below all earlier walls. This works if each new tunnel is
disjoint from its predecessor or surrounds it. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

variable {age : Column w → Nat} {r : NewRank w}

/-- Number the columns from the free endpoint towards the cut. -/
structure Outward (s : TunnelWallOrder first w.get) (A : Column w → Prop)
    (x : Column w) (age : Column w → Nat) : Prop where
  inj : Function.Injective age
  last : ∀ ⦃a⦄, A a → age a ≤ age x
  step : ∀ ⦃k a b⦄, Ends k a b → A a → A b → age a < age b →
    age b = age a + 1 ∧ ¬ Inner s b a

def High (s : TunnelWallOrder first w.get) (age : Column w → Nat) (d : Bool) (a : Column w) :=
  ∃ b, age a = age b + 1 ∧ wallAt s true b < wallAt s d a

structure Grown (s : TunnelWallOrder first w.get) (A : Column w → Prop)
    (age : Column w → Nat) (r : NewRank w) : Prop where
  inj : Function.Injective r
  ord : ∀ ⦃a⦄, A a → atRank r false a < atRank r true a
  cmp : ∀ ⦃a b⦄, A a → A b → age a < age b → ∀ d f,
    atRank r d a < atRank r f b ↔ High s age f b

theorem grow_exists (s : TunnelWallOrder first w.get) (A : Column w → Prop) (t : Nat)
    (age : Column w → Nat) :
    ∃ r, BlockInsertion s A t r ∧ Grown s A age r := by
  classical
  let zone := fun a : Walls w => if A a.2 then 1 else if oldRank s a < t then 0 else 2
  let tag := fun a : Walls w => if A a.2 then
    (if High s age a.1 a.2 then (age a.2 : Int) + 1 else -(age a.2 : Int) - 1) else 0
  let key := fun a : Walls w => toLex (zone a,toLex (tag a,oldRank s a))
  have inj : Function.Injective key := by
    intro a b eq
    exact s.distinct (Fin.ext (congrArg Prod.snd
      (toLex.injective (congrArg Prod.snd (toLex.injective eq)))))
  obtain ⟨r,dist,cmp⟩ := exists_rank_of_coordinates (n := 2*(w.length+1))
    (by simp [Walls,Column,Fintype.card_prod]) inj
  have order (a b : Column w) (d f : Bool) :
      atRank r d a < atRank r f b ↔ zone (d,a) < zone (f,b) ∨
        zone (d,a) = zone (f,b) ∧ (tag (d,a) < tag (f,b) ∨
          tag (d,a) = tag (f,b) ∧ wallAt s d a < wallAt s f b) := by
    unfold atRank
    rw [← Fin.lt_def,cmp]
    simp only [key,Prod.Lex.toLex_lt_toLex,oldRank,wallAt]
  refine ⟨r,⟨dist,?_,?_⟩,dist,?_,?_⟩
  · intro a b na nb d f
    rw [order]
    by_cases l : oldRank s (d,a) < t <;> by_cases u : oldRank s (f,b) < t <;>
      simp [zone,tag,l,u,na,nb] <;> unfold oldRank at l u <;> unfold wallAt <;> omega
  · intro a b na mb d f
    rw [order]
    by_cases l : oldRank s (d,a) < t <;> simp [zone,l,na,mb] <;> first | exact l | exact le_of_not_gt l
  · intro a ma
    have o : wallAt s false a < wallAt s true a := s.ordered a
    have high : High s age false a → High s age true a := by
      rintro ⟨b,eq,lt⟩
      exact ⟨b,eq,lt.trans o⟩
    rw [order]
    by_cases l : High s age false a <;> by_cases u : High s age true a <;>
      simp [zone,tag,ma,l,u,o] <;> first | exact (u (high l)).elim | omega
  · intro a b ma mb lt d f
    rw [order]
    by_cases l : High s age d a <;> by_cases u : High s age f b <;>
      simp [zone,tag,ma,mb,l,u] <;> omega

namespace Grown

theorem rev (h : Grown s A age r) (ma : A a) (mb : A b) (lt : age a < age b) (d f : Bool) :
    atRank r f b < atRank r d a ↔ ¬ High s age f b := by
  have ne : atRank r d a ≠ atRank r f b := fun eq => lt.ne
    (congrArg age (show a = b from congrArg Prod.snd (h.inj (Fin.ext eq))))
  rw [← h.cmp ma mb lt d f]
  omega

theorem apart (h : Grown s A age r) (ma : A a) (mb : A b) (lt : age a < age b) :
    ¬ InsideTunnel (wallInterval r b) (wallInterval r a) := by
  intro ba
  have left := (h.cmp ma mb lt false false).mp ba.1
  have right := (h.rev ma mb lt true true).mp ba.2
  obtain ⟨u,eq,l⟩ := left
  exact right ⟨u,eq,l.trans (s.ordered b)⟩

theorem lam (h : Grown s A age r) (ma : A a) (mb : A b) (lt : age a < age b) :
    LaminarTunnels (wallInterval r a) (wallInterval r b) := by
  by_cases low : High s age false b
  · exact .inl ((h.cmp ma mb lt true false).mpr low)
  by_cases high : High s age true b
  · exact .inr (.inr (.inl ⟨(h.rev ma mb lt false false).mpr low,(h.cmp ma mb lt true true).mpr high⟩))
  exact .inr (.inl ((h.rev ma mb lt false true).mpr high))

theorem local_order (h : Grown s A age r) (walk : Outward s A x age)
    (e : Ends k a b) (ma : A a) (mb : A b) (lt : age a < age b) (d f : Bool) :
    atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b := by
  obtain ⟨adj,out⟩ := walk.step e ma mb lt
  rw [h.cmp ma mb lt]
  constructor
  · rintro ⟨c,eq,l⟩
    have same : c = a := walk.inj (by omega)
    subst c
    exact ((show Under s a a from .inl rfl).bounds d).2.trans_lt l
  · intro l
    refine ⟨a,adj,?_⟩
    have lam := s.laminar e.different
    have oa := s.ordered a
    have ob := s.ordered b
    cases d <;> cases f <;> simp only [Inner,InsideTunnel,BelowTunnel,wallAt,wallInterval,Fin.lt_def]
      at out lam oa ob l ⊢ <;> omega

end Grown
end MapFolding.RayDiagram.Sweep.Packed
