import MapFolding.PackedSplitLevels
import MapFolding.SweepCopies

/-! Unroll the projected graph at the outermost tunnels. When a
junction changes roots, reflect the copy index across a page-dependent
centre. At minimum nesting a branch cannot occupy two copies. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j : Fin w.length} {d f : Bool}
    {S : Finset (Column w)} {p : Nat}

structure Forest (s : TunnelWallOrder first w.get) (r : Column w → Column w) : Prop where
  under : ∀ x, Under s x (r x)
  apart : ∀ ⦃x y⦄, r x ≠ r y → Separate s (r x) (r y)

variable {r : Column w → Column w}

theorem forest_exists (s : TunnelWallOrder first w.get) : ∃ r, Forest s r := by
  obtain ⟨S,R⟩ := roots_exist s (fun _ => True)
  choose r m h using fun a => R.cover (a := a) trivial
  exact ⟨r,h,fun x y => R.ind (m x) (m y)⟩

theorem Forest.same (F : Forest s r) (h : Under s a b) : r a = r b :=
  by_contra fun ne => (F.apart ne).out (F.under a) (h.trans (F.under b))

theorem Forest.fixed (F : Forest s r) (a) : r (r a) = r a := (F.same (F.under a)).symm

theorem Forest.bridge (F : Forest s r) (e : Ends i a b) (m : i.val % 2 = p)
    (ne : r a ≠ r b) : Bridge s p (r a) (r b) :=
  ⟨F.apart ne,i,m,e.is_ray ((F.apart ne).sub (F.under a) (F.under b)),a,b,e,F.under a,F.under b⟩

theorem ChainAt.mate (chain : ChainAt s x p)
    (l : Departure s x i a b) (m : i.val % 2 = p)
    (k : Departure s x j u v) (n : j.val % 2 = p) :
    Under s a u ∨ Under s u a := by
  rcases l.inside with eq | ag
  · exact .inr (eq.symm ▸ k.inside)
  rcases k.inside with eq | ug
  · exact .inl (eq.symm ▸ l.inside)
  exact chain ⟨ag,i,b,m,l.ends,fun h => l.outside (.inr h)⟩
    ⟨ug,j,v,n,k.ends,fun h => k.outside (.inr h)⟩

theorem Forest.mate (F : Forest s r) (chain : ∀ x p, ChainAt s x p)
    (e : Ends i a b) (h : Ends j u v) (m : i.val % 2 = j.val % 2)
    (eq : r a = r u) (l : r a ≠ r b) (k : r u ≠ r v) : r b = r v := by
  have L : Departure s (r a) i a b := ⟨e,F.under a,(F.apart l).symm.out (F.under b)⟩
  have R : Departure s (r u) j u v := ⟨h,F.under u,(F.apart k).symm.out (F.under v)⟩
  rw [eq] at L
  rcases (chain _ _).mate L m R rfl with au | ua
  · exact F.same (R.follows L (h.is_ray ((F.apart k).sub (F.under u) (F.under v))) m.symm au)
  · exact (F.same (L.follows R (e.is_ray ((F.apart l).sub (F.under a) (F.under b))) m ua)).symm

def tag (r : Column w → Column w) : Column w → Int :=
  Fin.induction 0 fun i k => if r i.castSucc = r i.succ then k else (i.val % 2 : Nat) - k

theorem tag_step (i : Fin w.length) :
    tag r i.succ = if r i.castSucc = r i.succ then tag r i.castSucc
      else ((i.val % 2 : Nat) : Int) - tag r i.castSucc := Fin.induction_succ ..

abbrev Walls (w : List Junction) := Bool × Column w
def blockRank (s : TunnelWallOrder first w.get) (r : Column w → Column w) (x : Walls w) :=
  depth s (r x.2)

def oldRank (s : TunnelWallOrder first w.get) (x : Walls w) := (s.wallRank x).val

def copyIndex (r : Column w → Column w) (x : Walls w) := tag r x.2

theorem Forest.order (F : Forest s r) :
    ∃ rank : Walls w → Fin (2*(w.length+1)), Function.Injective rank ∧
      Copies.Order (oldRank s) (blockRank s r) (copyIndex r) (fun x => (rank x).val) := by
  let key := fun x : Walls w => toLex (blockRank s r x,toLex (copyIndex r x,oldRank s x))
  have inj : Function.Injective key := by
    intro a b eq
    exact s.distinct (Fin.ext (congrArg Prod.snd
      (toLex.injective (congrArg Prod.snd (toLex.injective eq)))))
  obtain ⟨rank,dist,cmp⟩ := exists_rank_of_coordinates (n := 2*(w.length+1))
    (by simp [Walls,Column,Fintype.card_prod]) inj
  refine ⟨rank,dist,?_,?_⟩
  · rintro ⟨d,a⟩ ⟨f,b⟩ lt
    have ne : r a ≠ r b := fun eq => lt.ne (congrArg (depth s) eq)
    exact (F.apart ne).order (F.under a) (F.under b) d f lt
  · intro x y
    rw [← Fin.lt_def,cmp]
    simp only [key,Prod.Lex.toLex_lt_toLex]

variable {rank : Walls w → Fin (2*(w.length+1))}

private theorem tag_link (i : Fin w.length) (d f : Bool) :
    Copies.Link (blockRank s r) (copyIndex r) (i.val % 2 : Nat) (d,i.castSucc) (f,i.succ) := by
  simp only [Copies.Link,blockRank,copyIndex,tag_step]
  by_cases eq : r i.castSucc = r i.succ
  · simp [eq]
  · simp only [ite_eq_right eq]
    exact .inr ⟨(depth_inj s).ne eq,by omega⟩

private theorem Forest.links (F : Forest s r) (chain : ∀ x p, ChainAt s x p)
    (o : Copies.Order (oldRank s) (blockRank s r) (copyIndex r) (fun x => (rank x).val))
    (ne : i ≠ j) (page : i.val % 2 = j.val % 2) (d f : Bool) :
    ¬ Alternates (rank (d,i.castSucc)).val (rank (d ^^ (w.get i).switchWalls,i.succ)).val
      (rank (f,j.castSucc)).val (rank (f ^^ (w.get j).switchWalls,j.succ)).val := by
  have k := tag_link (r := r) (s := s) j f (f ^^ (w.get j).switchWalls)
  rw [← page] at k
  refine o.planar (tag_link i _ _) k ?_ (s.links i j ne page d f)
  intro a b x y ab xy eq diff diff'
  have e : Ends i a.2 b.2 := by rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact .inl ⟨rfl,rfl⟩; exact .inr ⟨rfl,rfl⟩
  have h : Ends j x.2 y.2 := by rcases xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact .inl ⟨rfl,rfl⟩; exact .inr ⟨rfl,rfl⟩
  exact congrArg (depth s) (F.mate chain e h page (depth_inj s eq)
    (fun l => diff (congrArg (depth s) l)) (fun l => diff' (congrArg (depth s) l)))

private theorem Forest.unroll (F : Forest s r) (chain : ∀ x p, ChainAt s x p) :
    ∃ z : TunnelWallOrder first w.get, ∀ a b, Inner z a b ↔ Inner s a b ∧ tag r a = tag r b := by
  obtain ⟨rank,dist,o⟩ := F.order
  have cmp {a b} (same : r a = r b → tag r a = tag r b) (d f) :
      (rank (d,a)).val < (rank (f,b)).val ↔ wallAt s d a < wallAt s f b :=
    o.same (x := (d,a)) (y := (f,b)) (fun eq => same (depth_inj s eq))
  have both {a b} (same : r a = r b → tag r a = tag r b) :
      (BelowTunnel (wallInterval rank a) (wallInterval rank b) ↔
        BelowTunnel (wallInterval s.wallRank a) (wallInterval s.wallRank b)) ∧
      (InsideTunnel (wallInterval rank a) (wallInterval rank b) ↔ Inner s a b) := by
    have rev : r b = r a → tag r b = tag r a := fun eq => (same eq.symm).symm
    exact ⟨cmp same true false,and_congr (cmp rev false false) (cmp same true true)⟩
  have sep {a b} (eq : r a = r b) (lt : tag r a < tag r b) :
      BelowTunnel (wallInterval rank a) (wallInterval rank b) :=
    o.across (x := (true,a)) (y := (false,b)) (congrArg (depth s) eq) lt
  have ord (a) : rank (false,a) < rank (true,a) :=
    (cmp (a := a) (b := a) (fun _ => rfl) false true).mpr (s.ordered a)
  have lam {a b} (ne : a ≠ b) : LaminarTunnels (wallInterval rank a) (wallInterval rank b) := by
    by_cases h : r a = r b → tag r a = tag r b
    · have k := both (a := b) (b := a) (fun eq => (h eq.symm).symm)
      exact (s.laminar ne).imp (both h).1.mpr (Or.imp k.1.mpr (Or.imp (both h).2.mpr k.2.mpr))
    push Not at h
    rcases lt_or_gt_of_ne h.2 with lt | lt
    · exact .inl (sep h.1 lt)
    · exact .inr (.inl (sep h.1.symm lt))
  have step (j : Fin w.length) : TunnelStep (w.get j) (tunnelPhase first w.get j.castSucc)
      (wallInterval rank j.castSucc) (wallInterval rank j.succ) := by
    have h : r j.castSucc = r j.succ → tag r j.castSucc = tag r j.succ := by
      intro eq
      rw [tag_step,ite_eq_left eq]
    have k := both (a := j.succ) (b := j.castSucc) (fun eq => (h eq.symm).symm)
    cases letter : w.get j <;> cases ph : tunnelPhase first w.get j.castSucc <;>
      simpa only [letter,ph,TunnelStep,↓reduceIte,Bool.false_eq_true,(both h).1,(both h).2,
        k.1,k.2,Inner] using s.step j
  let z : TunnelWallOrder first w.get :=
    ⟨rank,dist,ord,fun ne => lam ne,step,fun _ _ ne page => F.links chain o ne page⟩
  refine ⟨z,?_⟩
  intro a b
  constructor
  · intro h
    have same : r a = r b → tag r a = tag r b := by
      intro eq
      by_contra diff
      have ol := ord a
      have or' := ord b
      have sub : InsideTunnel (wallInterval rank a) (wallInterval rank b) := h
      have dis := (lt_or_gt_of_ne diff).imp (sep eq) (sep eq.symm)
      simp only [BelowTunnel,InsideTunnel,wallInterval,Fin.lt_def] at dis sub ol or'
      omega
    have old := (both same).2.mp h
    exact ⟨old,same (F.same (.inr old))⟩
  · rintro ⟨old,eq⟩
    exact (both (a := a) (b := b) (fun _ => eq)).2.mpr old

local instance (s : TunnelWallOrder first w.get) (a b : Column w) : Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

/-- A refinement by copy indices cannot introduce a fork. Under a
common surviving parent, each side still has the parent's index. -/
theorem ForkFree.refine_copies {z : TunnelWallOrder first w.get} {idx : Column w → Int}
    (free : ForkFree s) (sub : ∀ a b, Inner z a b ↔ Inner s a b ∧ idx a = idx b) :
    ForkFree z := by
  intro i k j ij kj ne
  have old ⦃x y⦄ (h : Inner z x y) := ((sub _ _).mp h).1
  have ends : Ends j j.castSucc j.succ := .inl ⟨rfl,rfl⟩
  have sep := ends.ray_apart ij.2.1 s
  have retain {x y} (xy : Inner s x y)
      (l : Inner z x j.castSucc ∨ Inner z x j.succ)
      (r : Inner z y j.castSucc ∨ Inner z y j.succ) : Inner z x y := by
    refine (sub _ _).mpr ⟨xy,?_⟩
    rcases l with a | a <;> rcases r with b | b
    · exact ((sub _ _).mp a).2.trans ((sub _ _).mp b).2.symm
    · exact (sep.out (.inr (old a)) (.inr (xy.trans (old b)))).elim
    · exact (sep.out (.inr (xy.trans (old b))) (.inr (old a))).elim
    · exact ((sub _ _).mp a).2.trans ((sub _ _).mp b).2.symm
  have lift {i k} (l : Split z i j) (r : Split z k j) (ik : Split s i k) : Split z i k := by
    have a : Inner z i.castSucc j.castSucc ∨ Inner z i.castSucc j.succ :=
      l.2.2.2.imp And.left And.left
    by_contra no
    rcases ik.2.2.2 with ⟨h,_⟩ | ⟨h,_⟩
    · exact l.separate r no (.inl ⟨rfl,rfl⟩)
        (.inl (retain h a (r.2.2.2.imp And.left And.left)))
    · exact l.separate r no (.inr ⟨rfl,rfl⟩)
        (.inl (retain h a (r.2.2.2.symm.imp And.right And.right)))
  exact (free (ij.mono old) (kj.mono old) ne).imp (lift ij kj) (lift kj ij)

theorem Forest.constant (F : Forest s r) (chain : ∀ x p, ChainAt s x p)
    (minim : ReducedNesting s) (a : Column w) : tag r a = tag r (r a) := by
  by_contra diff
  obtain ⟨z,sub⟩ := F.unroll chain
  have lost := (F.under a).resolve_left (fun e => diff (congrArg _ e))
  apply (minim z (fun _ _ h => ((sub _ _).mp h).1) (fun h => h.refine_copies sub)).not_gt
  unfold nesting
  apply Finset.card_lt_card
  refine ⟨fun m h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((sub m.1 m.2).mp (Finset.mem_filter.mp h).2).1⟩,?_⟩
  intro h
  exact diff ((sub a (r a)).mp (Finset.mem_filter.mp
    (h (x := (a,r a)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lost⟩))).2).2

theorem Forest.reflect (F : Forest s r) (chain : ∀ x p, ChainAt s x p)
    (minim : ReducedNesting s) (e : Ends i a b) (ne : r a ≠ r b) :
    tag r (r a) + tag r (r b) = ((i.val % 2 : Nat) : Int) := by
  rw [← F.constant chain minim a,← F.constant chain minim b]
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [tag_step,ite_eq_right ne]; omega
  · rw [tag_step,ite_eq_right (Ne.symm ne)]; omega

end MapFolding.RayDiagram.Sweep.Packed
