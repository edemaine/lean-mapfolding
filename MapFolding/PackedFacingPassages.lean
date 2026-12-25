import MapFolding.PackedBranch

/-! Match passages across a deepest fork. At either extreme the
two passages hit comparable rays, and when all descendants are
terminal the passages join directly across a single ray. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {p q : Nat}

def OutermostOn (s : TunnelWallOrder first w.get) (g : Column w) (p : Nat)
    (d : Bool) (x : Column w) :=
  Outlet s g p x ∧ ∀ ⦃a⦄, Outlet s g p a → ¬ Flank s d x a

def ThroughAt (s : TunnelWallOrder first w.get) (g : Column w) (p : Nat) (x : Column w) :=
  Outlet s g p x ∧ ∃ y, Outlet s g (1-p) y ∧ InteriorSegment s g x y

theorem DeepFork.extreme (h : DeepFork s j) (minim : FewestSplits s)
    (e : Ends j g v) (d : Bool) :
    ∃ x, ThroughAt s g (j.val % 2) x ∧ OutermostOn s g (j.val % 2) d x := by
  classical
  let F := Finset.univ.filter (ThroughAt s g (j.val % 2))
  have ne : F.Nonempty := by
    obtain ⟨x,y,_,_,ox,oy,seg,_⟩ := h.passages minim e
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ox,y,oy,seg⟩⟩
  let score (a : Column w) := if d then depth s a else radius w - depth s a
  obtain ⟨x,m,best⟩ := Finset.exists_max_image F score ne
  have through := (Finset.mem_filter.mp m).2
  refine ⟨x,through,through.1,?_⟩
  intro a oa side
  obtain ⟨ox,y,oy,seg⟩ := through
  obtain ⟨_,l,r⟩ := strand_ends ox oy (by omega) seg
  obtain ⟨u,b,ou,ob,s',fu,_⟩ := minim.flank e h.ray (h.localChains e) l r oa side
  have le := best u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ou,b,ob,s'⟩)
  have bd := bounded s x
  have ox' := s.ordered x
  have ou' := s.ordered u
  cases d <;> simp only [score,Flank,depth,wallAt,Fin.lt_def,Bool.false_eq_true,↓reduceIte]
    at le fu bd ox' ou' <;> omega

/-- Rays crossing the same pair of tunnels reverse the order
of disjoint outlets, whichever tunnel is lower. -/
private theorem reverse_lt (e : Ends j g v) (l : Ends i x y) (r : Ends k a b)
    (ij : Split s i j) (kj : Split s k j)
    (xg : Inner s x g) (yv : Inner s y v) (ag : Inner s a g) (bv : Inner s b v)
    (lt : wallAt s true x < wallAt s false a) :
    wallAt s true b < wallAt s false y := by
  have ne : i ≠ k := by
    rintro rfl
    have sep := e.ray_apart ij.2.1 s
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact (Nat.not_lt_of_le (s.ordered _).le lt) | exact sep.out (.inr xg) (.inr bv)
  have cross := l.between (s := s) r ne (ij.2.2.1.trans kj.2.2.1.symm) true false
  rw [ij.1,kj.1] at cross
  have sep := e.ray_apart ij.2.1 s
  have diff : wallAt s true b ≠ wallAt s false y := by
    intro eq
    exact (by decide : true ≠ false) (congrArg Prod.fst (s.distinct (Fin.ext eq)))
  change BetweenWalls (wallAt s true x) (wallAt s false y) (wallAt s false a) ↔
    BetweenWalls (wallAt s true x) (wallAt s false y) (wallAt s true b) at cross
  unfold BetweenWalls at cross
  rcases lt_or_gt_of_ne ((depth_inj s).ne sep.ne) with h | h
  · have := sep.order (.inr ag) (.inr yv) false false h
    have := sep.order (.inr xg) (.inr bv) true true h
    omega
  · have := sep.symm.order (.inr yv) (.inr xg) false true h
    have := sep.symm.order (.inr bv) (.inr xg) true true h
    omega

theorem Outlet.partner (o : Outlet s g (j.val % 2) x)
    (e : Ends j g v) (ray : (w.get j).switchWalls = true) :
    ∃ i y, Ends i x y ∧ Split s i j ∧ Outlet s v (j.val % 2) y := by
  obtain ⟨i,y,l,ij,_⟩ := o.split rfl ray e
  have yv : Inner s y v := by
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (ij.one_in e.reverse).resolve_left (fun h => (e.ray_apart ray s).out (.inr o.inner) (.inr h))
    · exact (ij.one_in e.reverse).resolve_right (fun h => (e.ray_apart ray s).out (.inr o.inner) (.inr h))
  exact ⟨i,y,l,ij,yv,i,x,ij.2.2.1,l.reverse,fun h => (e.ray_apart ray s).out (.inr o.inner) (.inr h)⟩

theorem OutermostOn.cross (h : OutermostOn s g (j.val % 2) d x) (e : Ends j g v)
    (l : Ends i x y) (ij : Split s i j) (oy : Outlet s v (j.val % 2) y) :
    OutermostOn s v (j.val % 2) (!d) y := by
  refine ⟨oy,?_⟩
  intro b ob side
  obtain ⟨k,a,r,kj,oa⟩ := ob.partner e.reverse ij.2.1
  apply h.2 oa
  cases d
  · exact reverse_lt e.reverse l.reverse r ij kj oy.inner h.1.inner ob.inner oa.inner side
  · exact reverse_lt e.reverse r l.reverse kj ij ob.inner oa.inner oy.inner h.1.inner side

theorem OutermostOn.compare (l : OutermostOn s g p d x) (r : OutermostOn s g p d a) :
    Under s x a ∨ Under s a x := by
  by_contra no
  obtain ⟨f,h⟩ := Separate.flank (s := s) (x := x) (a := a)
    ⟨fun k => no (.inl k),fun k => no (.inr k)⟩
  cases d <;> cases f <;> first | exact l.2 r.1 h | exact r.2 l.1 h

def ExtremePassage (s : TunnelWallOrder first w.get) (g : Column w) (j : Fin w.length)
    (d : Bool) (i : Fin w.length) :=
  Split s i j ∧ ∃ x y, Ends i x y ∧ ThroughAt s g (j.val % 2) x ∧
    OutermostOn s g (j.val % 2) d x

theorem DeepFork.passes (h : DeepFork s j) (minim : FewestSplits s)
    (e : Ends j g v) (d : Bool) : ∃ i, ExtremePassage s g j d i := by
  obtain ⟨x,through,extreme⟩ := h.extreme minim e d
  obtain ⟨i,y,l,ij,_⟩ := through.1.partner e h.ray
  exact ⟨i,ij,x,y,l,through,extreme⟩

theorem ExtremePassage.other (h : ExtremePassage s g j d i) (e : Ends j g v) :
    ∃ x y, Ends i x y ∧ ThroughAt s g (j.val % 2) x ∧
      OutermostOn s v (j.val % 2) (!d) y := by
  obtain ⟨ij,x,y,l,through,extreme⟩ := h
  obtain ⟨k,b,r,kj,ob⟩ := through.1.partner e ij.2.1
  have eq : k = i := l.reverse.unique (ij.2.2.1.trans kj.2.2.1.symm) (r.imp And.left And.left)
  subst k
  have same : y = b := by
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;>
      first | rfl | (have := congrArg Fin.val h; simp at this)
  subst b
  exact ⟨x,y,l,through,extreme.cross e l ij ob⟩

theorem ExtremePassage.align (l : ExtremePassage s g j d i) (r : ExtremePassage s v j (!d) k)
    (e : Ends j g v) : i = k ∨ Split s i k ∨ Split s k i := by
  obtain ⟨_,y,ly,_,extreme⟩ := l.other e
  obtain ⟨a,b,ab,_,other⟩ := r.2
  rcases extreme.compare other with (eq | ya) | (eq | ay)
  · subst a
    exact .inl (ab.reverse.unique (r.1.2.2.1.trans l.1.2.2.1.symm)
      (ly.reverse.imp And.left And.left))
  · right; left
    by_contra no
    apply l.1.separate r.1 no ab
    rcases ly with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .inr ya
    · exact .inl ya
  · subst a
    exact .inl (ab.reverse.unique (r.1.2.2.1.trans l.1.2.2.1.symm)
      (ly.reverse.imp And.left And.left))
  · right; right
    by_contra no
    apply r.1.separate l.1 no ly.reverse
    rcases ab with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl ay
    · exact .inr ay

theorem DeepFork.join (h : DeepFork s j) (minim : FewestSplits s) (e : Ends j g v)
    (flat : ∀ ⦃i⦄, Split s i j → TerminalRay s i) (d : Bool) :
    ∃ i x y, Split s i j ∧ Ends i x y ∧ ThroughAt s g (j.val % 2) x ∧
      ThroughAt s v (j.val % 2) y ∧ OutermostOn s g (j.val % 2) d x := by
  obtain ⟨i,l⟩ := h.passes minim e d
  obtain ⟨k,r⟩ := h.passes minim e.reverse (!d)
  have eq : i = k := (l.align r e).resolve_right (fun alt =>
    alt.elim ((flat r.1).2 i) ((flat l.1).2 k))
  subst k
  obtain ⟨x,y,l',through,extreme⟩ := l.2
  obtain ⟨a,b,r',through',_⟩ := r.2
  have diff : x ≠ a := fun eq => (e.ray_apart h.ray s).out (.inr through.1.inner)
    (.inr (eq.symm ▸ through'.1.inner))
  have same : y = a := by
    rcases l' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | rfl | contradiction
  exact ⟨i,x,y,l.1,l',through,same.symm ▸ through',extreme⟩

theorem DeepFork.extremes_apart (h : DeepFork s j) (e : Ends j g v)
    (l : OutermostOn s g (j.val % 2) false x) (r : OutermostOn s g (j.val % 2) true y) :
    Separate s x y := by
  have loc := h.localChains e
  have no {c} (oc : Outlet s g (j.val % 2) c) (xc : Under s x c) (yc : Under s y c) : False := by
    have comp {a} (oa : Outlet s g (j.val % 2) a) : Under s a c ∨ Under s c a := by
      by_contra bad
      have sep : Separate s a c := ⟨fun k => bad (.inl k),fun k => bad (.inr k)⟩
      rcases lt_or_gt_of_ne ((depth_inj s).ne sep.ne) with lt | gt
      · exact l.2 oa (sep.order (.inl rfl) xc true false lt)
      · exact r.2 oa (sep.symm.order yc (.inl rfl) true false gt)
    apply h.fork
    have chain : ChainAt s g (j.val % 2) := by
      intro a b oa ob
      rcases comp oa with ac | ca <;> rcases comp ob with bc | cb
      · exact loc oa ob oc ac bc
      · exact .inl (ac.trans cb)
      · exact .inr (bc.trans ca)
      · exact ca.compare cb
    exact chain.linearBelow e
  exact ⟨fun xy => no r.1 xy (.inl rfl),fun yx => no l.1 (.inl rfl) yx⟩

theorem ExtremePassage.distinct (h : DeepFork s j) (e : Ends j g v)
    (l : ExtremePassage s g j false i) (r : ExtremePassage s g j true k) :
    i ≠ k ∧ ¬ Split s i k ∧ ¬ Split s k i := by
  obtain ⟨x,y,a,_,ox⟩ := l.2
  obtain ⟨u,b,c,_,ou⟩ := r.2
  have sep := h.extremes_apart e ox ou
  have off {i a b} (ij : Split s i j) (ab : Ends i a b) (ag : Inner s a g) : ¬ Inner s b g := by
    have no := ij.not_both (e.imp And.left And.left)
    rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact no ag
    · exact fun bg => no bg ag
  refine ⟨?_,fun ik => sep.1 (.inr (split_compare ik a c ox.1.inner ou.1.inner (off r.1 c ou.1.inner))),
    fun ki => sep.2 (.inr (split_compare ki c a ou.1.inner ox.1.inner (off l.1 a ox.1.inner)))⟩
  rintro rfl
  have out := off l.1 a ox.1.inner
  have diff := sep.ne
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | contradiction | exact out ou.1.inner

/-- At the two extremes the passages hit two different branches.
Each pair of opposite passages hits comparable rays within its branch. -/
theorem DeepFork.aligned (h : DeepFork s j) (minim : FewestSplits s) (e : Ends j g v) :
    ∃ i k a b, ExtremePassage s g j false i ∧ ExtremePassage s g j true k ∧
      ExtremePassage s v j true a ∧ ExtremePassage s v j false b ∧
      (i ≠ k ∧ ¬ Split s i k ∧ ¬ Split s k i) ∧
      (i = a ∨ Split s i a ∨ Split s a i) ∧ (k = b ∨ Split s k b ∨ Split s b k) := by
  obtain ⟨i,l⟩ := h.passes minim e false
  obtain ⟨k,r⟩ := h.passes minim e true
  obtain ⟨a,u⟩ := h.passes minim e.reverse (!false)
  obtain ⟨b,v'⟩ := h.passes minim e.reverse (!true)
  exact ⟨i,k,a,b,l,r,u,v',ExtremePassage.distinct h e l r,l.align u e,r.align v' e⟩

theorem Divided.left {t : Nat} (gap : Divided s g t)
    (h : OutermostOn s g p false x) : wallAt s true x < t := by
  obtain ⟨i,_,_,_⟩ := h.1.link
  obtain ⟨a,_,oa,_,lt,_⟩ := gap.exits p (by omega)
  apply (gap.whole h.1.inner).mp
  by_contra no
  exact h.2 oa (lt.trans_le (le_of_not_gt no))

theorem Divided.right {t : Nat} (gap : Divided s g t)
    (h : OutermostOn s g p true x) : t ≤ wallAt s false x := by
  obtain ⟨i,_,_,_⟩ := h.1.link
  obtain ⟨_,a,_,oa,_,le⟩ := gap.exits p (by omega)
  apply le_of_not_gt
  intro lt
  exact h.2 oa (((gap.whole h.1.inner).mp lt).trans_le le)

open List in
/-- The two extreme branches of a divided tunnel can be used
simultaneously in the remaining repair problem. -/
theorem solveAssignment_complete_of_aligned
    (repair : ∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → ¬ [.east,.west] <:+: w →
      ∀ s : TunnelWallOrder false w.get, ∀ g t j v, Branch s g → Divided s g t →
        Ends j g v → DeepFork s j → ∀ i k a b,
        ExtremePassage s g j false i → ExtremePassage s g j true k →
        ExtremePassage s v j true a → ExtremePassage s v j false b →
        (i ≠ k ∧ ¬ Split s i k ∧ ¬ Split s k i) →
        (i = a ∨ Split s i a ∨ Split s a i) → (k = b ∨ Split s k b ∨ Split s b k) →
        ∃ z : TunnelWallOrder false w.get, splits z < splits s ∨
          ((∀ ⦃x y⦄, Inner z x y → Inner s x y) ∧ ∃ x y, Inner s x y ∧ ¬ Inner z x y))
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_no_forks ?_ mv folded
  intro w head tail noEW old
  obtain ⟨s,minim,small⟩ := minimum_exists old
  refine ⟨s,?_⟩
  by_contra bad
  obtain ⟨z,best,red,g,t,j,v,h,div,e,deep⟩ :=
    divided_exists minim small (supported_of_no_EW s (by rw [head]; rfl) tail noEW) bad
  obtain ⟨i,k,a,b,l,r,u,v',diff,one,two⟩ := deep.aligned best e
  obtain ⟨other,lt | ⟨sub,x,y,xy,no⟩⟩ :=
    repair w head tail noEW z g t j v h div e deep i k a b l r u v' diff one two
  · exact (best other).not_gt lt
  · exact no (red other sub xy)

end MapFolding.RayDiagram.Sweep.Packed
