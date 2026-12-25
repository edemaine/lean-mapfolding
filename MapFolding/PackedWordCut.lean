import MapFolding.PackedEndpointEscape

/-! Cut the word at a terminal ray. One piece will be inserted as a
single block beside the other endpoint of the ray. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

/-- A partition into the two pieces at i, oriented with x on the
moving side. The original ranks of the two pieces may interleave. -/
structure WordCut (i : Fin w.length) (x y : Column w) (A : Column w → Prop) : Prop where
  step : Ends i x y
  left : A x
  right : ¬ A y
  same : ∀ ⦃k a b⦄, Ends k a b → k ≠ i → (A a ↔ A b)

theorem WordCut.prefix (i : Fin w.length) :
    WordCut i i.castSucc i.succ (fun a => a.val ≤ i.val) := by
  refine ⟨.inl ⟨rfl,rfl⟩,le_rfl,by simp,?_⟩
  intro k a b e ne
  have := Fin.val_injective.ne ne
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

theorem WordCut.reverse (c : WordCut i x y A) : WordCut i y x (fun a => ¬ A a) :=
  ⟨c.step.reverse,c.right,not_not.mpr c.left,fun _ _ _ e n => not_congr (c.same e n)⟩

/-- A link on the moving side covers the low wall at its attachment. -/
def Covered (s : TunnelWallOrder first w.get) (i : Fin w.length) (x : Column w)
    (A : Column w → Prop) :=
  ∃ k : Fin w.length, k ≠ i ∧ k.val % 2 = i.val % 2 ∧ A k.castSucc ∧ ∃ d,
    BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s false x)

theorem wall_inside_iff (s : TunnelWallOrder first w.get) (a b : Column w) (d : Bool) :
    BetweenWalls (wallAt s false b) (wallAt s true b) (wallAt s d a) ↔ Inner s a b := by
  have oa := s.ordered a
  have ob := s.ordered b
  by_cases eq : a = b
  · subst a
    cases d <;> simp only [Inner,BetweenWalls,InsideTunnel,wallInterval,wallAt,Fin.lt_def] at * <;> omega
  have lam := s.laminar eq
  cases d <;> simp only [Inner,BelowTunnel,BetweenWalls,InsideTunnel,wallInterval,wallAt,Fin.lt_def]
    at lam oa ob ⊢ <;> omega

theorem wall_diff (s : TunnelWallOrder first w.get) (ne : a ≠ b) (d f : Bool) :
    wallAt s d a ≠ wallAt s f b := fun eq => ne (congrArg Prod.snd (s.distinct (Fin.ext eq)))

/-- Both walls of either endpoint lie in the same face of the
remaining page after the two links of a terminal ray are deleted. -/
theorem TerminalRay.face (h : TerminalRay s i) (e : Ends i x y)
    (ne : k ≠ i) (m : k.val % 2 = i.val % 2) (d f : Bool) :
    BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s f x) ↔
    BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s false x) := by
  have no {a} (o : Outlet s x (i.val % 2) a) : False := by
    obtain ⟨j,_,_,ij,_⟩ := o.split rfl h.1 e
    exact h.2 j ij
  have agree : Inner s k.castSucc x ↔ Inner s k.succ x :=
    ⟨fun l => by_contra fun r => no ⟨l,k,_,m,.inl ⟨rfl,rfl⟩,r⟩,
     fun r => by_contra fun l => no ⟨r,k,_,m,.inr ⟨rfl,rfl⟩,l⟩⟩
  have ax : k.castSucc ≠ x := fun eq => ne (e.reverse.unique m.symm (.inl eq.symm))
  have bx : k.succ ≠ x := fun eq => ne (e.reverse.unique m.symm (.inr eq.symm))
  cases f
  · rfl
  · symm
    rw [← not_alternates_iff_between_walls (wall_diff s ax _ _) (wall_diff s ax _ _)
      (wall_diff s bx _ _) (wall_diff s bx _ _)]
    have swap (a b c d : Nat) : Alternates a b c d ↔ Alternates c d a b := by
      unfold Alternates
      exact or_comm
    rw [swap,not_alternates_iff_between_walls (wall_diff s ax.symm _ _) (wall_diff s bx.symm _ _)
      (wall_diff s ax.symm _ _) (wall_diff s bx.symm _ _),wall_inside_iff,wall_inside_iff]
    exact agree

abbrev NewRank (w : List Junction) := Walls w → Fin (2 * (w.length + 1))

def atRank (r : NewRank w) (d : Bool) (x : Column w) := (r (d,x)).val

def slot (s : TunnelWallOrder first w.get) (x y : Column w) :=
  if wallAt s false x < wallAt s false y then wallAt s false y else wallAt s true y + 1

structure BlockInsertion (s : TunnelWallOrder first w.get) (A : Column w → Prop)
    (t : Nat) (r : NewRank w) : Prop where
  inj : Function.Injective r
  same : ∀ ⦃a b⦄, ¬ A a → ¬ A b → ∀ d f,
    atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b
  cross : ∀ ⦃a b⦄, ¬ A a → A b → ∀ d f,
    atRank r d a < atRank r f b ↔ wallAt s d a < t

def Retained (s : TunnelWallOrder first w.get) (A : Column w → Prop) (r : NewRank w) :=
  ∀ ⦃a b⦄, (A a ↔ A b) → ∀ d f, atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b

structure PieceFits (first : Bool) (A : Column w → Prop) (i : Fin w.length)
    (x : Column w) (r : NewRank w) : Prop where
  ord : ∀ ⦃a⦄, A a → atRank r false a < atRank r true a
  lam : ∀ ⦃a b⦄, A a → A b → a ≠ b → LaminarTunnels (wallInterval r a) (wallInterval r b)
  step : ∀ k : Fin w.length, A k.castSucc → A k.succ →
    TunnelStep (w.get k) (tunnelPhase first w.get k.castSucc)
      (wallInterval r k.castSucc) (wallInterval r k.succ)
  clear : ∀ k : Fin w.length, k ≠ i → k.val % 2 = i.val % 2 → A k.castSucc → ∀ d f,
    ¬ BetweenWalls (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r f x)
  links : ∀ k j : Fin w.length, k ≠ j → k.val % 2 = j.val % 2 →
    A k.castSucc → A k.succ → A j.castSucc → A j.succ → ∀ d f,
    BetweenWalls (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r f j.castSucc) ↔
    BetweenWalls (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r (f ^^ (w.get j).switchWalls) j.succ)

theorem insert_exists (s : TunnelWallOrder first w.get) (A : Column w → Prop) (t : Nat) :
    ∃ r, BlockInsertion s A t r ∧ Retained s A r := by
  classical
  let zone := fun a : Walls w => if A a.2 then 1 else if oldRank s a < t then 0 else 2
  let key := fun a : Walls w => toLex (zone a,oldRank s a)
  have inj : Function.Injective key := by
    intro a b eq
    exact s.distinct (Fin.ext (congrArg Prod.snd (toLex.injective eq)))
  obtain ⟨r,dist,cmp⟩ := exists_rank_of_coordinates (n := 2*(w.length+1))
    (by simp [Walls,Column,Fintype.card_prod]) inj
  have order (a b : Column w) (d f : Bool) :
      atRank r d a < atRank r f b ↔ zone (d,a) < zone (f,b) ∨
        zone (d,a) = zone (f,b) ∧ wallAt s d a < wallAt s f b := by
    unfold atRank
    rw [← Fin.lt_def,cmp]
    exact Prod.Lex.toLex_lt_toLex
  have keep : Retained s A r := by
    intro a b eq d f
    rw [order]
    by_cases l : oldRank s (d,a) < t <;> by_cases u : oldRank s (f,b) < t <;>
      by_cases m : A b <;> simp [zone,eq,l,u,m] <;> unfold oldRank at l u <;>
      unfold wallAt <;> omega
  refine ⟨r,⟨dist,fun _ _ na nb => keep (iff_of_false na nb),?_⟩,keep⟩
  · intro a b na mb d f
    rw [order]
    by_cases l : oldRank s (d,a) < t <;> simp [zone,l,na,mb] <;> first | exact l | exact le_of_not_gt l

end MapFolding.RayDiagram.Sweep.Packed
