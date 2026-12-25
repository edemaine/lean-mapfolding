import MapFolding.PackedUnroll
import MapFolding.PackedPacket

/-! Gather a collection of components of the word inside a tunnel.
The components may be interleaved in rank order. Only the order of
links leaving the tunnel needs to be respected. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

/-- The selected columns are closed along word steps inside g.
On each page their outlets are nearer side d than all other outlets. -/
structure Gather (s : TunnelWallOrder first w.get) (g : Column w) (d : Bool)
    (A : Column w → Prop) : Prop where
  inside : ∀ ⦃a⦄, A a → Inner s a g
  closed : ∀ ⦃i a b⦄, Ends i a b → A a → Inner s b g → A b
  order : ∀ ⦃p a b⦄, Outlet s g p a → Outlet s g p b → A a → ¬ A b →
    if d then wallAt s true b < wallAt s false a else wallAt s true a < wallAt s false b

namespace Gather

private def zone (s : TunnelWallOrder first w.get) (g : Column w) (x : Walls w) :=
  if oldRank s x ≤ wallAt s false g then 0 else
  if oldRank s x < wallAt s true g then 1 else 2

private theorem middle (b : Bool) : zone s g (b,a) = 1 ↔ Inner s a g := by
  have iff : zone s g (b,a) = 1 ↔ wallAt s false g < wallAt s b a ∧ wallAt s b a < wallAt s true g := by
    change (if wallAt s b a ≤ wallAt s false g then 0 else
      if wallAt s b a < wallAt s true g then 1 else 2) = (1 : Nat) ↔ _
    split_ifs <;> try omega
    simp only [false_iff]; omega
  rw [iff]
  have oa := s.ordered a
  have og := s.ordered g
  by_cases eq : a = g
  · subst a
    cases b <;> simp only [wallAt,Inner,InsideTunnel,wallInterval,Fin.lt_def] at og ⊢ <;> omega
  have lam := s.laminar eq
  cases b <;> simp only [wallAt,Inner,InsideTunnel,BelowTunnel,wallInterval,
    Fin.lt_def] at lam oa og ⊢ <;> omega

variable [DecidablePred A]

private def part (A : Column w → Prop) [DecidablePred A] (d : Bool) (x : Walls w) : Int :=
  if A x.2 then (if d then 1 else -1) else 0

private theorem order_exists (s : TunnelWallOrder first w.get) (g : Column w)
    (d : Bool) (A : Column w → Prop) [DecidablePred A] :
    ∃ rank : Walls w → Fin (2*(w.length+1)), Function.Injective rank ∧
      Copies.Order (oldRank s) (zone s g) (part A d) (fun x => (rank x).val) := by
  let key := fun x : Walls w => toLex (zone s g x,toLex (part A d x,oldRank s x))
  have inj : Function.Injective key := by
    intro a b eq
    exact s.distinct (Fin.ext (congrArg Prod.snd
      (toLex.injective (congrArg Prod.snd (toLex.injective eq)))))
  obtain ⟨rank,dist,cmp⟩ := exists_rank_of_coordinates (n := 2*(w.length+1))
    (by simp [Walls,Column,Fintype.card_prod]) inj
  refine ⟨rank,dist,?_,?_⟩
  · intro x y h
    unfold zone at h
    split_ifs at h <;> omega
  · intro x y
    rw [← Fin.lt_def,cmp]
    simp only [key,Prod.Lex.toLex_lt_toLex]

private theorem conflict (h : Gather s g d A) {l r : Bool}
    (eq : zone s g (l,a) = zone s g (r,b)) (ne : part A d (l,a) ≠ part A d (r,b)) :
    Inner s a g ∧ Inner s b g ∧ ((A a ∧ ¬ A b) ∨ (A b ∧ ¬ A a)) := by
  have diff : (A a ∧ ¬ A b) ∨ (A b ∧ ¬ A a) := by
    by_cases left : A a <;> by_cases right : A b <;> simp [part,left,right] at ne ⊢
  have ag : Inner s a g := diff.elim (fun m => h.inside m.1)
    (fun m => (middle _).mp (eq.trans ((middle _).mpr (h.inside m.1))))
  exact ⟨ag,(middle _).mp (eq.symm.trans ((middle _).mpr ag)),diff⟩

private theorem step_same (h : Gather s g d A) (e : Ends i a b) (l r : Bool)
    (eq : zone s g (l,a) = zone s g (r,b)) : part A d (l,a) = part A d (r,b) := by
  by_contra ne
  obtain ⟨ag,bg,⟨ma,nb⟩ | ⟨mb,na⟩⟩ := h.conflict eq ne
  · exact nb (h.closed e ma bg)
  · exact na (h.closed e.reverse mb ag)

variable {rank : Walls w → Fin (2*(w.length+1))}

private theorem ordered_exit (h : Gather s g d A) {l r : Bool}
    (e : Ends i a b) (k : Ends j x y) (page : i.val % 2 = j.val % 2)
    (ag : Inner s a g) (xg : Inner s x g) (out : ¬ Inner s b g) (out' : ¬ Inner s y g)
    (ma : A a) (nx : ¬ A x) :
    (part A d (l,a) < part A d (r,x) ↔ oldRank s (l,a) < oldRank s (r,x)) ∧
    (part A d (r,x) < part A d (l,a) ↔ oldRank s (r,x) < oldRank s (l,a)) := by
  have ord := h.order ⟨ag,i,b,page,e,out⟩ ⟨xg,j,y,rfl,k,out'⟩ ma nx
  have oa := s.ordered a
  have ox := s.ordered x
  cases d <;> cases l <;> cases r <;> simp only [part,ma,nx,↓reduceIte,oldRank,wallAt,
    Bool.false_eq_true,Fin.lt_def] at ord oa ox ⊢ <;> omega

private theorem links (h : Gather s g d A)
    (o : Copies.Order (oldRank s) (zone s g) (part A d) (fun x => (rank x).val))
    (ne : i ≠ j) (page : i.val % 2 = j.val % 2) (l r : Bool) :
    ¬ Alternates (rank (l,i.castSucc)).val (rank (l ^^ (w.get i).switchWalls,i.succ)).val
      (rank (r,j.castSucc)).val (rank (r ^^ (w.get j).switchWalls,j.succ)).val := by
  refine o.planar_fixed (h.step_same (.inl ⟨rfl,rfl⟩) _ _)
    (h.step_same (.inl ⟨rfl,rfl⟩) _ _) ?_ (s.links i j ne page l r)
  rintro ⟨m,a⟩ ⟨n,b⟩ ⟨p,x⟩ ⟨q,y⟩ ab xy diff diff' eq tags
  have e : Ends i a b := by
    rcases ab with ⟨h,k⟩ | ⟨h,k⟩
    · exact .inl ⟨congrArg Prod.snd h,congrArg Prod.snd k⟩
    · exact .inr ⟨congrArg Prod.snd h,congrArg Prod.snd k⟩
  have k : Ends j x y := by
    rcases xy with ⟨h,k⟩ | ⟨h,k⟩
    · exact .inl ⟨congrArg Prod.snd h,congrArg Prod.snd k⟩
    · exact .inr ⟨congrArg Prod.snd h,congrArg Prod.snd k⟩
  obtain ⟨ag,xg,cases'⟩ := h.conflict eq tags
  have out : ¬ Inner s b g := fun bg => diff (((middle _).mpr ag).trans ((middle _).mpr bg).symm)
  have out' : ¬ Inner s y g := fun yg => diff' (((middle _).mpr xg).trans ((middle _).mpr yg).symm)
  rcases cases' with ⟨ma,nx⟩ | ⟨mx,na⟩
  · exact h.ordered_exit e k page ag xg out out' ma nx
  · exact And.symm (h.ordered_exit k e page.symm xg ag out' out mx na)

private def Together (s : TunnelWallOrder first w.get) (g : Column w) (A : Column w → Prop)
    (a b : Column w) := Inner s a g → Inner s b g → (A a ↔ A b)

omit [DecidablePred A] in
private theorem Together.rev (k : Together s g A a b) : Together s g A b a :=
  fun bg ag => (k ag bg).symm

/-- Sorting changes no containment except between different parts of
the interior, where it removes all containments. -/
private theorem sort (h : Gather s g d A) :
    ∃ z : TunnelWallOrder first w.get,
      (∀ x y, Inner z x y ↔ Inner s x y ∧ Together s g A x y) ∧
      (∀ l r, wallAt z l g < wallAt z r v ↔ wallAt s l g < wallAt s r v) ∧
      (∀ ⦃x y⦄, A x → Inner s y g → ¬ A y →
        if d then wallAt z true y < wallAt z false x else wallAt z true x < wallAt z false y) := by
  obtain ⟨rank,dist,o⟩ := order_exists s g d A
  have cmp {a b} (same : Together s g A a b) (l r) :
      (rank (l,a)).val < (rank (r,b)).val ↔ wallAt s l a < wallAt s r b := by
    apply o.same (x := (l,a)) (y := (r,b))
    intro eq
    by_contra ne
    obtain ⟨ag,bg,diff⟩ := h.conflict eq ne
    exact diff.elim (fun m => m.2 ((same ag bg).mp m.1)) (fun m => m.2 ((same ag bg).mpr m.1))
  have both {a b} (same : Together s g A a b) :
      (BelowTunnel (wallInterval rank a) (wallInterval rank b) ↔
        BelowTunnel (wallInterval s.wallRank a) (wallInterval s.wallRank b)) ∧
      (InsideTunnel (wallInterval rank a) (wallInterval rank b) ↔ Inner s a b) :=
    ⟨cmp same true false,and_congr (cmp same.rev false false) (cmp same true true)⟩
  have before {a b} (ma : A a) (bg : Inner s b g) (nb : ¬ A b) :
      if d then BelowTunnel (wallInterval rank b) (wallInterval rank a)
      else BelowTunnel (wallInterval rank a) (wallInterval rank b) := by
    have ag := h.inside ma
    split <;> rename_i dir
    · exact o.across (x := (true,b)) (y := (false,a))
        (((middle _).mpr bg).trans ((middle _).mpr ag).symm) (by simp [part,ma,nb,dir])
    · exact o.across (x := (true,a)) (y := (false,b))
        (((middle _).mpr ag).trans ((middle _).mpr bg).symm) (by simp [part,ma,nb,dir])
  have sep {a b} (diff : ¬ Together s g A a b) :
      BelowTunnel (wallInterval rank a) (wallInterval rank b) ∨
      BelowTunnel (wallInterval rank b) (wallInterval rank a) := by
    unfold Together at diff
    push Not at diff
    obtain ⟨ag,bg,⟨ma,nb⟩ | ⟨na,mb⟩⟩ := diff
    · have := before ma bg nb
      split at this
      · exact .inr this
      · exact .inl this
    · have := before mb ag na
      split at this
      · exact .inl this
      · exact .inr this
  have ord (a) : rank (false,a) < rank (true,a) :=
    (cmp (a := a) (b := a) (fun _ _ => Iff.rfl) false true).mpr (s.ordered a)
  have lam {a b} (ne : a ≠ b) : LaminarTunnels (wallInterval rank a) (wallInterval rank b) := by
    by_cases k : Together s g A a b
    · exact (s.laminar ne).imp (both k).1.mpr
        (Or.imp (both k.rev).1.mpr (Or.imp (both k).2.mpr (both k.rev).2.mpr))
    exact (sep k).imp_right Or.inl
  have step (i : Fin w.length) : TunnelStep (w.get i) (tunnelPhase first w.get i.castSucc)
      (wallInterval rank i.castSucc) (wallInterval rank i.succ) := by
    have e : Ends i i.castSucc i.succ := .inl ⟨rfl,rfl⟩
    have same : Together s g A i.castSucc i.succ := fun ag bg =>
      ⟨fun m => h.closed e m bg,fun n => h.closed e.reverse n ag⟩
    cases letter : w.get i <;> cases ph : tunnelPhase first w.get i.castSucc <;>
      simpa only [letter,ph,TunnelStep,↓reduceIte,Bool.false_eq_true,(both same).1,
        (both same).2,(both same.rev).1,(both same.rev).2,Inner] using s.step i
  let z : TunnelWallOrder first w.get :=
    ⟨rank,dist,ord,fun ne => lam ne,step,fun _ _ ne page => h.links o ne page⟩
  refine ⟨z,?_,cmp (fun k => (k.asymm k).elim),?_⟩
  · intro a b
    constructor
    · intro ab
      have same : Together s g A a b := by
        by_contra diff
        have dis := sep diff
        have oa := ord a
        have ob := ord b
        change InsideTunnel (wallInterval rank a) (wallInterval rank b) at ab
        simp only [BelowTunnel,InsideTunnel,wallInterval,Fin.lt_def] at dis ab oa ob
        omega
      exact ⟨(both same).2.mp ab,same⟩
    · rintro ⟨old,k⟩
      exact (both k).2.mpr old
  · intro a b ma bg nb
    have lt := before ma bg nb
    split at lt <;> rename_i dir <;> simp only [dir,↓reduceIte] <;> exact lt

private theorem slice_exists {z : TunnelWallOrder first w.get} (ma : A a)
    (inside : ∀ ⦃x⦄, A x → Inner z x g)
    (ord : ∀ ⦃x y⦄, A x → Inner z y g → ¬ A y →
      if d then wallAt z true y < wallAt z false x else wallAt z true x < wallAt z false y) :
    ∃ t, wallAt z false g < t ∧ t ≤ wallAt z true g ∧
      ∀ x f, Slice z g d t (wallAt z f x) ↔ A x := by
  let S := Finset.univ.filter A
  have nonempty : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ma⟩⟩
  have bounds {x} (m : A x) :
      wallAt z false g < wallAt z false x ∧ wallAt z true x < wallAt z true g := inside m
  have ox (x) : wallAt z false x < wallAt z true x := z.ordered x
  cases d
  · obtain ⟨c,mc,maximal⟩ := Finset.exists_max_image S (wallAt z true) nonempty
    have ac := (Finset.mem_filter.mp mc).2
    have cc := bounds ac
    have co := ox c
    refine ⟨wallAt z true c + 1,by omega,by omega,?_⟩
    intro x f
    have xo := ox x
    constructor
    · intro m
      have xg := (middle (s := z) (g := g) (a := x) f).mp
        (by unfold zone oldRank; change (if wallAt z f x ≤ wallAt z false g then 0 else
              if wallAt z f x < wallAt z true g then 1 else 2) = (1 : Nat)
            simp only [Slice,Bool.false_eq_true,↓reduceIte] at m
            split_ifs <;> omega)
      by_contra nx
      have := ord ac xg nx
      cases f <;> simp only [Slice,Bool.false_eq_true,↓reduceIte] at m this <;> omega
    · intro mx
      have := maximal x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mx⟩)
      have := bounds mx
      cases f <;> simp only [Slice,Bool.false_eq_true,↓reduceIte] <;> omega
  · obtain ⟨c,mc,minimal⟩ := Finset.exists_min_image S (wallAt z false) nonempty
    have ac := (Finset.mem_filter.mp mc).2
    have cc := bounds ac
    have co := ox c
    refine ⟨wallAt z false c,by omega,by omega,?_⟩
    intro x f
    have xo := ox x
    constructor
    · intro m
      have xg := (middle (s := z) (g := g) (a := x) f).mp
        (by unfold zone oldRank; change (if wallAt z f x ≤ wallAt z false g then 0 else
              if wallAt z f x < wallAt z true g then 1 else 2) = (1 : Nat)
            simp only [Slice,↓reduceIte] at m
            split_ifs <;> omega)
      by_contra nx
      have := ord ac xg nx
      cases f <;> simp only [Slice,↓reduceIte] at m this <;> omega
    · intro mx
      have := minimal x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mx⟩)
      have := bounds mx
      cases f <;> simp only [Slice,↓reduceIte] <;> omega

local instance decideGatherSplit (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

omit [DecidablePred A] in
/-- A group that can be gathered on either side must meet the
outside on the opposite page. This applies even to nonconsecutive
groups and to destinations of arbitrary nesting depth. -/
theorem escape (h : Gather s g d A) (minim : FewestSplits s)
    (ends : Ends j g v) (ray : (w.get j).switchWalls = true)
    (ma : A a) :
    ∃ (i : Fin w.length), ∃ x y, Ends i x y ∧ A x ∧ ¬ Inner s y g ∧
      i.val % 2 ≠ j.val % 2 := by
  classical
  obtain ⟨z,keep,_,ord⟩ := h.sort (v := v)
  have sub ⦃x y⦄ (k : Inner z x y) : Inner s x y := ((keep x y).mp k).1
  have opt : FewestSplits z := by
    intro t
    apply le_trans _ (minim t)
    unfold splits
    apply Finset.card_le_card
    exact fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Split.mono (Finset.mem_filter.mp m).2 sub⟩
  have same (x) : Inner z x g ↔ Inner s x g :=
    ⟨fun k => sub k,fun k => (keep _ _).mpr ⟨k,fun _ gg => (gg.asymm gg).elim⟩⟩
  obtain ⟨t,lt,le,eq⟩ := slice_exists ma (g := g) (z := z)
    (fun _ m => (same _).mpr (h.inside m)) (fun _ _ mx yg => ord mx ((same _).mp yg))
  by_contra no
  have packet : Packet z A j g v := by
    refine ⟨ends,ray,fun _ m => (same _).mpr (h.inside m),?_⟩
    intro i x y r mx ny
    have out : ¬ Inner s y g := fun yg => ny (h.closed r mx yg)
    exact ⟨by_contra fun ne => no ⟨i,x,y,r,mx,out,ne⟩,mt (same _).mp out⟩
  have ex : ∃ u : TunnelWallOrder first w.get, splits u < splits z := by
    cases d
    · apply packet.improve ma (Nat.lt_succ_self _) le
      intro x f
      simpa only [Slice,Bool.false_eq_true,↓reduceIte,Nat.succ_le_iff] using eq x f
    · apply packet.improve ma lt le_rfl
      exact eq
  obtain ⟨u,less⟩ := ex
  exact (opt u).not_gt less

omit [DecidablePred A] in
/-- Turn a nonempty gatherable group into a rank interval.
The resulting order never adds a containment. -/
theorem as_slice (h : Gather s g d A) (ma : A a) :
    ∃ z : TunnelWallOrder first w.get, (∀ ⦃x y⦄, Inner z x y → Inner s x y) ∧
      ∃ t, wallAt z false g < t ∧ t ≤ wallAt z true g ∧
        ∀ x f, Slice z g d t (wallAt z f x) ↔ A x := by
  classical
  obtain ⟨z,keep,_,ord⟩ := h.sort (v := g)
  have sub ⦃x y⦄ (k : Inner z x y) : Inner s x y := ((keep x y).mp k).1
  refine ⟨z,sub,slice_exists ma ?_ ?_⟩
  · exact fun _ m => (keep _ _).mpr ⟨h.inside m,fun _ gg => (gg.asymm gg).elim⟩
  · exact fun _ _ mx yg => ord mx (sub yg)

end Gather
/-- No column between x and y in the word leaves the interior of g. -/
def InteriorSegment (s : TunnelWallOrder first w.get) (g x y : Column w) :=
  ∀ a : Column w, min x.val y.val ≤ a.val → a.val ≤ max x.val y.val → Inner s a g

theorem InteriorSegment.step (h : InteriorSegment s g x y) (e : Ends i y a)
    (ag : Inner s a g) : InteriorSegment s g x a := by
  intro b l r
  by_cases eq : b = a
  · exact eq.symm ▸ ag
  have ne : b.val ≠ a.val := fun e => eq (Fin.ext e)
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> apply h <;>
    simp only [Fin.val_succ,Fin.val_castSucc] at * <;> omega

/-- Some contiguous piece of the word inside g joins the two pages.
Otherwise gather precisely the pieces that exit on the ray's page. -/
theorem FewestSplits.through (minim : FewestSplits s) (ends : Ends j g v)
    (ray : (w.get j).switchWalls = true) (o : Outlet s g (j.val % 2) a) :
    ∃ x y, Outlet s g (j.val % 2) x ∧ Outlet s g (1 - j.val % 2) y ∧
      InteriorSegment s g x y := by
  let A := fun y => ∃ x, Outlet s g (j.val % 2) x ∧ InteriorSegment s g x y
  have mem {x} (k : Outlet s g (j.val % 2) x) : A x := by
    refine ⟨x,k,?_⟩
    intro y lo hi
    have eq : y = x := Fin.ext (by simp only [min_self,max_self] at lo hi; omega)
    exact eq.symm ▸ k.inner
  have inside ⦃y⦄ (m : A y) : Inner s y g := by
    obtain ⟨x,_,seg⟩ := m
    exact seg y (by omega) (by omega)
  by_contra none
  let d := decide (depth s g < depth s v)
  have h : Gather s g d A := by
    refine ⟨inside,?_,?_⟩
    · rintro i x y r ⟨b,exit,seg⟩ yg
      exact ⟨b,exit,seg.step r yg⟩
    · rintro p x y left right ⟨b,exit,seg⟩ ny
      by_cases eq : p = j.val % 2
      · exact (ny (mem (eq ▸ right))).elim
      obtain ⟨i,u,hi,_⟩ := left.link
      have diff : p = 1 - j.val % 2 := by omega
      exact (none ⟨b,x,exit,diff ▸ left,seg⟩).elim
  obtain ⟨i,x,y,r,m,out,diff⟩ := h.escape minim ends ray (mem o)
  obtain ⟨b,exit,seg⟩ := m
  exact none ⟨b,x,exit,⟨seg x (by omega) (by omega),i,y,by omega,r,out⟩,seg⟩

/-- Every split forces such a passage on each side of the outer ray. -/
theorem Split.through (ij : Split s i j) (minim : FewestSplits s) (ends : Ends j g v) :
    ∃ x y, Outlet s g (j.val % 2) x ∧ Outlet s g (1 - j.val % 2) y ∧
      InteriorSegment s g x y := by
  have no := ij.not_both (ends.imp And.left And.left)
  rcases ij.one_in ends with l | r
  · exact minim.through ends ij.2.1
      ⟨l,i,i.succ,ij.2.2.1,.inl ⟨rfl,rfl⟩,no l⟩
  · exact minim.through ends ij.2.1
      ⟨r,i,i.castSucc,ij.2.2.1,.inr ⟨rfl,rfl⟩,fun h => no h r⟩

end MapFolding.RayDiagram.Sweep.Packed
