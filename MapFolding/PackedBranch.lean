import MapFolding.PackedDeepFork

/-! Minimize nesting among the orders with the fewest splits.
Choose a tunnel with incomparable exits and with no such tunnel
strictly inside it. Both pages must branch there. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {p q : Nat}

def MinimalContainments (s : TunnelWallOrder first w.get) :=
  ∀ t : TunnelWallOrder first w.get, (∀ ⦃a b⦄, Inner t a b → Inner s a b) →
    ∀ ⦃a b⦄, Inner s a b → Inner t a b

local instance (s : TunnelWallOrder first w.get) (a b : Column w) : Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split
  infer_instance

theorem MinimalContainments.reduced (h : MinimalContainments s) : ReducedNesting s := by
  intro t sub _
  unfold nesting
  apply Finset.card_le_card
  exact fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h t sub (Finset.mem_filter.mp m).2⟩

theorem minimum_exists (old : TunnelWallOrder first w.get) :
    ∃ s : TunnelWallOrder first w.get, FewestSplits s ∧ MinimalContainments s := by
  classical
  obtain ⟨u,best⟩ := fewestSplits_exists old
  have ex : ∃ n, ∃ s : TunnelWallOrder first w.get, FewestSplits s ∧ nesting s = n :=
    ⟨_,u,best,rfl⟩
  obtain ⟨s,minim,eq⟩ := Nat.find_spec ex
  refine ⟨s,minim,?_⟩
  intro t sub a b ab
  have other : FewestSplits t := by
    intro z
    apply le_trans _ (minim z)
    unfold splits
    apply Finset.card_le_card
    exact fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Split.mono (Finset.mem_filter.mp m).2 sub⟩
  by_contra no
  apply (eq.trans_le (Nat.find_min' ex ⟨t,other,rfl⟩)).not_gt
  unfold nesting
  apply Finset.card_lt_card
  refine ⟨fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub (Finset.mem_filter.mp m).2⟩,?_⟩
  intro h
  exact no (Finset.mem_filter.mp (h (x := (a,b)) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,ab⟩))).2

def LinearInterior (s : TunnelWallOrder first w.get) (g : Column w) :=
  ∀ c, Inner s c g → ∀ p, ChainAt s c p

theorem LinearInterior.deep (below : LinearInterior s g) (e : Ends j g v)
    (ray : (w.get j).switchWalls = true) (bad : ¬ ChainAt s g (j.val % 2)) :
    DeepFork s j := by
  refine ⟨fun lin => bad (lin.chain rfl ray e),?_⟩
  intro i ij
  rcases ij.one_in e with l | r
  · exact (below _ l _).linearBelow (.inl ⟨rfl,rfl⟩)
  · exact (below _ r _).linearBelow (.inr ⟨rfl,rfl⟩)

theorem LinearInterior.tight_ray (below : LinearInterior s g) (bad : ¬ ChainAt s g p)
    (tight : ¬ Loose s g p) : IncidentRay g p := by
  by_contra no
  obtain ⟨i,u,e,m,_,ug⟩ := inward_of_tight tight no
  exact bad ((below u ug p).lift ug fun _ o => o.under_turn e m ug)

theorem LinearInterior.other (below : LinearInterior s g) (bad : ¬ ChainAt s g p)
    (hp : p < 2) (minim : FewestSplits s) (red : ReducedNesting s) :
    ¬ ChainAt s g (1-p) := by
  by_cases loose : Loose s g p
  · intro chain
    apply bad
    intro x y ox oy
    obtain ⟨a,o⟩ := loose.opposite hp red ox.inner
    obtain ⟨c,cg,ac⟩ := child_above o.inner
    have only {u : Column w} := loose.only_child (u := u) hp red chain (below c cg.1 _) cg o ac
    exact (below c cg.1 p).lift cg.1 (fun _ t => only t.inner) ox oy
  · obtain ⟨j,rfl,ray,v,e⟩ := below.tight_ray bad loose
    exact ((below.deep e ray bad).passages minim e).opposite

structure Branch (s : TunnelWallOrder first w.get) (g : Column w) : Prop where
  below : LinearInterior s g
  bad : ∀ p, p < 2 → ¬ ChainAt s g p

theorem branch_exists (minim : FewestSplits s) (red : ReducedNesting s)
    (bad : ¬ ForkFree s) : ∃ g, Branch s g := by
  classical
  let B := Finset.univ.filter fun g => ∃ p, ¬ ChainAt s g p ∧ p < 2
  have nonempty : B.Nonempty := by
    obtain ⟨j,h⟩ := deepFork_exists bad
    exact ⟨j.castSucc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.val % 2,
      (fun ch => h.fork (ch.linearBelow (.inl ⟨rfl,rfl⟩))),by omega⟩⟩
  obtain ⟨g,m,best⟩ := Finset.exists_max_image B (depth s) nonempty
  obtain ⟨q,bad,hq⟩ := (Finset.mem_filter.mp m).2
  have below : LinearInterior s g := by
    intro c cg p
    by_contra no
    have hp : p < 2 := by
      by_contra large
      apply no
      intro a b l _
      obtain ⟨i,_,eq,_⟩ := l.link
      omega
    exact (best c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,no,hp⟩)).not_gt (depth_lt cg)
  refine ⟨g,below,?_⟩
  intro p hp
  rcases show p = q ∨ p = 1-q by omega with rfl | rfl
  · exact bad
  · exact below.other bad hq minim red

theorem Branch.ray (h : Branch s g) (supp : Supported s) :
    ∃ (j : Fin w.length), ∃ v, Ends j g v ∧ DeepFork s j := by
  obtain ⟨i,u,r,out⟩ := supp g
  have bad := h.bad (i.val % 2) (by omega)
  obtain ⟨j,m,ray,v,e⟩ := h.below.tight_ray bad (fun l => out (l r rfl))
  exact ⟨j,v,e,h.below.deep e ray (h.bad _ (by omega))⟩

/-- A gap in rank order cuts neither a tunnel nor a word step
internal to g. Both halves have exits on both pages. -/
structure Divided (s : TunnelWallOrder first w.get) (g : Column w) (t : Nat) : Prop where
  whole : ∀ ⦃a⦄, Inner s a g → (wallAt s false a < t ↔ wallAt s true a < t)
  links : ∀ ⦃i a b⦄, Ends i a b → Inner s a g → Inner s b g →
    (wallAt s false a < t ↔ wallAt s false b < t)
  exits : ∀ p, p < 2 → ∃ x y, Outlet s g p x ∧ Outlet s g p y ∧
    wallAt s true x < t ∧ t ≤ wallAt s false y

private theorem divide {A : Column w → Prop} (h : Gather s g d A)
    (port : ∀ p, p < 2 → ∃ x y, Outlet s g p x ∧ Outlet s g p y ∧ A x ∧ ¬ A y)
    (small : MinimalContainments s) :
    ∃ z : TunnelWallOrder first w.get, (∀ x y, Inner z x y ↔ Inner s x y) ∧
      ∃ t, Divided z g t := by
  obtain ⟨a,_,_,_,ma,_⟩ := port 0 (by decide)
  obtain ⟨z,sub,t,_,_,cut⟩ := h.as_slice ma
  have same (x y) : Inner z x y ↔ Inner s x y := ⟨fun e => sub e,fun e => small z sub e⟩
  have translate {x p} (o : Outlet s g p x) : Outlet z g p x := by
    obtain ⟨i,b,m,e,no⟩ := o.link
    exact ⟨(same _ _).mpr o.inner,i,b,m,e,mt (same _ _).mp no⟩
  have tag {a} (ag : Inner z a g) (f : Bool) :
      wallAt z f a < t ↔ (if d then ¬ A a else A a) := by
    have bound : wallAt z false g < wallAt z f a ∧ wallAt z f a < wallAt z true g := by
      have l : wallAt z false g < wallAt z false a := ag.1
      have r : wallAt z true a < wallAt z true g := ag.2
      have o : wallAt z false a < wallAt z true a := z.ordered a
      cases f <;> omega
    rw [← cut a f]
    cases d <;> simp only [Slice,Bool.false_eq_true,↓reduceIte] <;> omega
  refine ⟨z,same,t,fun _ ag => (tag ag false).trans (tag ag true).symm,?_,?_⟩
  · intro i a b e ag bg
    have eq : A a ↔ A b := ⟨fun m => h.closed e m (sub bg),fun m => h.closed e.reverse m (sub ag)⟩
    rw [tag ag,tag bg,eq]
  · intro p hp
    obtain ⟨x,y,ox,oy,m,n⟩ := port p hp
    have l := translate ox
    have r := translate oy
    cases d
    · exact ⟨x,y,l,r,(tag l.inner true).mpr m,le_of_not_gt (mt (tag r.inner false).mp n)⟩
    · exact ⟨y,x,r,l,(tag r.inner true).mpr n,le_of_not_gt (mt (tag l.inner false).mp (not_not.mpr m))⟩

theorem Branch.divide (h : Branch s g) (minim : FewestSplits s)
    (small : MinimalContainments s) (e : Ends j g v) (deep : DeepFork s j) :
    ∃ z : TunnelWallOrder first w.get, (∀ x y, Inner z x y ↔ Inner s x y) ∧
      ∃ t, Divided z g t := by
  obtain ⟨x,y,u,_,ox,oy,seg,ou,_,_,apart,_⟩ := deep.passages minim e
  obtain ⟨S,l,r⟩ := strand_ends ox oy (by omega) seg
  obtain ⟨d,flank⟩ := apart.flank
  have gather := l.gather r (by omega) (fun p => localChains_of_inner (fun c cg => h.below c cg p)) d
  have mu := (l.side_iff ou).mpr flank
  obtain ⟨i,a,b,ab,ma,out,ne⟩ := gather.escape minim e deep.ray mu
  apply MapFolding.RayDiagram.Sweep.Packed.divide gather _ small
  intro p hp
  rcases show p = j.val % 2 ∨ p = 1 - j.val % 2 by omega with rfl | rfl
  · exact ⟨u,x,ou,ox,mu,fun m => m.2.1 l.mem⟩
  · exact ⟨a,y,⟨ma.1,i,b,by omega,ab,out⟩,oy,ma,fun m => m.2.1 r.mem⟩

theorem Branch.congr (h : Branch s g) (same : ∀ x y, Inner z x y ↔ Inner s x y) :
    Branch z g := by
  have outlet (c p a) : Outlet z c p a ↔ Outlet s c p a := by
    constructor
    · rintro ⟨ag,i,b,m,e,n⟩
      exact ⟨(same _ _).mp ag,i,b,m,e,mt (same _ _).mpr n⟩
    · rintro ⟨ag,i,b,m,e,n⟩
      exact ⟨(same _ _).mpr ag,i,b,m,e,mt (same _ _).mp n⟩
  have chain (c p) : ChainAt z c p ↔ ChainAt s c p := by
    simp only [ChainAt,outlet,Under,same]
  exact ⟨fun c cg p => (chain c p).mpr (h.below c ((same _ _).mp cg) p),
    fun p hp => mt (chain g p).mp (h.bad p hp)⟩

/-- In a counterexample one may assume a gap between two whole
groups of tunnels, each meeting both pages, at an innermost branch. -/
theorem divided_exists (minim : FewestSplits s) (small : MinimalContainments s)
    (supp : Supported s) (bad : ¬ ForkFree s) :
    ∃ z : TunnelWallOrder first w.get, FewestSplits z ∧ MinimalContainments z ∧
      ∃ g t j v, Branch z g ∧ Divided z g t ∧ Ends j g v ∧ DeepFork z j := by
  obtain ⟨g,h⟩ := branch_exists minim small.reduced bad
  obtain ⟨j,v,e,deep⟩ := h.ray supp
  obtain ⟨z,same,t,div⟩ := h.divide minim small e deep
  have sub ⦃a b⦄ (l : Inner z a b) := (same _ _).mp l
  have branch := h.congr same
  refine ⟨z,?_,?_,g,t,j,v,branch,div,e,branch.below.deep e deep.ray (branch.bad _ (by omega))⟩
  · intro u
    apply le_trans _ (minim u)
    unfold splits
    apply Finset.card_le_card
    exact fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Split.mono (Finset.mem_filter.mp m).2 sub⟩
  · intro u less a b ab
    exact small u (fun _ _ k => sub (less k)) (sub ab)

open List in
theorem solveAssignment_complete_of_divided
    (repair : ∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → ¬ [.east,.west] <:+: w →
      ∀ s : TunnelWallOrder false w.get, ∀ g t j v, Branch s g → Divided s g t →
        Ends j g v → DeepFork s j → TwoPassages s g (j.val % 2) →
        TwoPassages s v (j.val % 2) →
        ∃ z : TunnelWallOrder false w.get, splits z < splits s ∨
          ((∀ ⦃a b⦄, Inner z a b → Inner s a b) ∧ ∃ a b, Inner s a b ∧ ¬ Inner z a b))
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_no_forks ?_ mv folded
  intro w head tail noEW old
  obtain ⟨s,minim,small⟩ := minimum_exists old
  refine ⟨s,?_⟩
  by_contra bad
  obtain ⟨z,best,red,g,t,j,v,h,div,e,deep⟩ :=
    divided_exists minim small (supported_of_no_EW s (by rw [head]; rfl) tail noEW) bad
  obtain ⟨u,lt | ⟨sub,a,b,ab,no⟩⟩ := repair w head tail noEW z g t j v h div e deep
    (deep.passages best e) (deep.passages best e.reverse)
  · exact (best u).not_gt lt
  · exact no (red u sub ab)

end MapFolding.RayDiagram.Sweep.Packed
