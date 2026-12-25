import MapFolding.PackedProjected

/-! Solve the matching equations in each generation, then add the
resulting offsets along root-to-leaf paths. The cumulative levels
have the word's prescribed changes and agree at every exit. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {s : TunnelWallOrder false w.get}
    {a b c u v g x y : Column w} {i j : Fin w.length} {d f : Bool}
    {S : Finset (Column w)} {p : Nat}

variable {D : Column w → Prop} {q : Bool}

open Potential

private theorem parity_bool (i : Fin w.length) : ∃ q : Bool, q.toNat = i.val % 2 := by
  by_cases h : i.val % 2 = 0
  · exact ⟨false,h.symm⟩
  · exact ⟨true,by simp; omega⟩

private theorem bridge_delta (e : Ends i a b) (ax : Under s a x) (by' : Under s b y)
    (sep : Separate s x y) (p : q.toNat = i.val % 2) :
    level w b - level w a = delta q (heightKey s (some x)) (heightKey s (some y)) := by
  have ray := e.is_ray (sep.sub ax by')
  have step : Meander.Step (depth s) (if i.val % 2 = 0 then level w else -level w) a b := by
    have st := ray_step s ray
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases dir : goingRight w i.val <;>
      simp only [leftTunnelColumn,rightTunnelColumn,dir,Bool.false_eq_true,↓reduceIte] at st <;>
      first | exact st | exact st.symm
  have cmp : depth s x < depth s y ↔ depth s a < depth s b := by
    rcases lt_or_gt_of_ne ((depth_inj s).ne sep.ne) with lt | lt
    · exact iff_of_true lt (sep.order ax by' false false lt)
    · exact iff_of_false lt.not_gt (sep.symm.order by' ax false false lt).not_gt
  rw [← p] at step
  cases q <;> simp [Meander.Step,delta,heightKey] at step ⊢ <;> split <;> omega

structure Balanced (s : TunnelWallOrder false w.get) (D : Column w → Prop)
    (h : Column w → Int) : Prop where
  step : ∀ ⦃i a b⦄, Ends i a b → D a → D b → h b - h a = level w b - level w a
  boundary : ∀ ⦃i a b⦄, Ends i a b → D a → ¬ D b → h a = 0
  agree : ∀ ⦃i a b g⦄, Ends i a b → D g → Inner s a g → ¬ Inner s b g → h a = h g

theorem Roots.balance (roots : Roots s D S) (dom : Domain s D) (chain : Chains s)
    (free : OpenSides s S) (below : ∀ x ∈ S, ∃ h, Balanced s (fun a => Under s a x) h) :
    ∃ h, Balanced s D h := by
  classical
  have inj : Function.Injective (heightKey s) := by
    rintro (_|a) (_|b) h <;> simp [heightKey] at h ⊢
    exact depth_inj s h
  obtain ⟨z,sol⟩ := (roots.graph dom chain free).solve inj
  have get (x) : ∃ h, x ∈ S → Balanced s (fun a => Under s a x) h := by
    by_cases m : x ∈ S
    · obtain ⟨h,t⟩ := below x m
      exact ⟨h,fun _ => t⟩
    exact ⟨fun _ => 0,fun hx => (m hx).elim⟩
  choose H good using get
  have pick (a) : ∃ x, D a → x ∈ S ∧ Under s a x := by
    by_cases ma : D a
    · obtain ⟨x,hx⟩ := roots.cover ma
      exact ⟨x,fun _ => hx⟩
    exact ⟨a,fun h => (ma h).elim⟩
  choose root cert using pick
  let h := fun a => z (some (root a)) - z none + H (root a) a
  have down {a x} (mx : D x) (ax : Under s a x) : D a := by
    rcases dom with rfl | ⟨g,rfl⟩
    · trivial
    · exact ax.inner mx
  have atRoot {x a} (mx : x ∈ S) (ax : Under s a x) :
      h a = z (some x) - z none + H x a := by
    obtain ⟨m,r⟩ := cert a (down (roots.mem mx) ax)
    have eq : root a = x := by_contra fun ne => (roots.ind m mx ne).out r ax
    simp only [h,eq]
  refine ⟨h,?_,?_,?_⟩
  · intro i a b e ma mb
    obtain ⟨x,mx,ax⟩ := roots.cover ma
    obtain ⟨y,my,by'⟩ := roots.cover mb
    rw [atRoot mx ax,atRoot my by']
    by_cases same : x = y
    · subst y
      have := (good x mx).step e ax by'
      omega
    obtain ⟨q,m⟩ := parity_bool i
    have sep := roots.ind mx my same
    have br : Bridge s q.toNat x y := ⟨sep,i,m.symm,e.is_ray (sep.sub ax by'),a,b,e,ax,by'⟩
    have link := sol (.bridge mx my br)
    rw [(good x mx).boundary e ax (sep.symm.out by'),(good y my).boundary e.reverse by'
      (sep.out ax),bridge_delta e ax by' sep m]
    omega
  · intro i a b e ma out
    obtain ⟨x,mx,ax⟩ := roots.cover ma
    obtain ⟨q,m⟩ := parity_bool i
    have pin : ExitAt s D q.toNat x := ⟨i,a,b,m.symm,e,ax,out⟩
    have := sol (.enter mx pin)
    simp [heightKey,delta] at this
    rw [atRoot mx ax,(good x mx).boundary e ax (fun h => out (down (roots.mem mx) h)),this]
    omega
  · intro i a b g e mg ag out
    obtain ⟨x,mx,gx⟩ := roots.cover mg
    rw [atRoot mx gx,atRoot mx (.inr (gx.outer ag)),(good x mx).agree e gx ag out]

theorem Balanced.wrap {h} (t : Balanced s (fun a => Inner s a g) h) :
    ∃ k, Balanced s (fun a => Under s a g) k := by
  let k := fun a => if a = g then 0 else h a
  have self : k g = 0 := by simp [k]
  have child {a} (m : Inner s a g) : k a = h a := by
    have ne : a ≠ g := fun eq => (depth_lt m).ne (congrArg _ eq.symm)
    simp [k,ne]
  have touch {i a} (e : Ends i a g) (ag : Inner s a g) :
      k a - k g = level w a - level w g := by
    have turn : (w.get i).switchWalls = false := by
      cases ri : (w.get i).switchWalls
      · rfl
      · exact ((e.ray_apart ri s).1 (.inr ag)).elim
    rw [child ag,self,t.boundary e ag (fun l => l.asymm l)]
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [turn_level turn] <;> omega
  refine ⟨k,?_,?_,?_⟩
  · intro i a b e ma mb
    rcases ma with rfl | ag <;> rcases mb with rfl | bg
    · exact (e.different rfl).elim
    · have := touch e.reverse bg; omega
    · have := touch e ag; omega
    · rw [child ag,child bg,t.step e ag bg]
  · intro i a b e ma out
    rcases ma with rfl | ag
    · exact self
    · rw [child ag,t.boundary e ag (fun l => out (.inr l))]
  · intro i a b c e mc ac out
    rcases mc with rfl | cg
    · rw [child ac,self,t.boundary e ac out]
    · rw [child cg,child (ac.trans cg),t.agree e cg ac out]

theorem Chains.branch (chain : Chains s) (g : Column w) :
    ∃ h, Balanced s (fun a => Under s a g) h := by
  obtain ⟨S,R⟩ := roots_exist s (fun x => Inner s x g)
  have sub : ∀ x ∈ S, ∃ h, Balanced s (fun a => Under s a x) h :=
    fun x _ => chain.branch x
  obtain ⟨h,t⟩ := R.balance (.inr ⟨g,rfl⟩) chain (R.inner_open chain) sub
  exact t.wrap
termination_by radius w - depth s g
decreasing_by
  have := bounded s x
  have := depth_lt (R.mem ‹x ∈ S›)
  omega

/-- At minimum nesting within the fork-free class or globally, nesting the exits page by page
already forces agreement of all boundary levels. -/
theorem Chains.levels_of_reduced (chain : Chains s) (minim : ReducedNesting s) : BoundaryLevels s := by
  obtain ⟨S,R⟩ := roots_exist s (fun _ => True)
  obtain ⟨h,t⟩ := R.balance (.inl rfl) chain (R.top_open chain minim) (fun x _ => chain.branch x)
  have fixed (a : Column w) : h a - level w a = h 0 - level w 0 := by
    induction a using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have := t.step (i := i) (.inl ⟨rfl,rfl⟩) trivial trivial
      omega
  intro i a b g e ag out
  have := t.agree e trivial ag out
  have := fixed a
  have := fixed g
  omega

theorem Chains.levels (chain : Chains s) (minim : Shallow s) : BoundaryLevels s :=
  chain.levels_of_reduced minim.reduced

theorem ReducedNesting.spans (minim : ReducedNesting s) (free : ForkFree s)
    (supp : Supported s) : Spans s (walk s) := by
  have chain : Chains s := minim.chains free supp
  have lev := chain.levels_of_reduced minim
  exact (spans_iff_ports s).mpr ⟨ChainAt.linear lev chain,lev⟩

theorem spans_iff_chains (minim : Shallow s) : Spans s (walk s) ↔ Chains s := by
  refine ⟨fun h => h.chainAt,fun chain => ?_⟩
  have lev := chain.levels minim
  exact (spans_iff_ports s).mpr ⟨ChainAt.linear lev chain,lev⟩

theorem spans_iff_forkFree (minim : Shallow s) (supp : Supported s) :
    Spans s (walk s) ↔ ForkFree s :=
  ⟨fun h => fun _ _ _ => h.no_fork,fun free =>
    (spans_iff_chains minim).mpr (minim.chains free supp)⟩

theorem ForkFree.splitLevels (free : ForkFree s) (minim : Shallow s) (supp : Supported s) :
    SplitLevels s :=
  ((spans_iff_forkFree minim supp).mpr free).boundaryLevels.split

open List in
/-- The remaining existence problem for completeness only concerns
forks in the split forest. -/
theorem solveAssignment_complete_of_forkFree
    (choose : ∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → ¬ [.east,.west] <:+: w →
      TunnelWallOrder false w.get →
      ∃ s : TunnelWallOrder false w.get, Shallow s ∧ ForkFree s)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_splits ?_ mv folded
  intro w head tail noEW old
  obtain ⟨s,minim,free⟩ := choose w head tail noEW old
  have supp := supported_of_no_EW s (by rw [head]; rfl) tail noEW
  exact ⟨s,minim,free,free.splitLevels minim supp⟩

open List in
/-- Existence of a fork-free stack is enough. Its nesting, levels
and canonical walk need not satisfy any further hypotheses. -/
theorem exists_spans_iff_exists_forkFree
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true) (noEW : ¬ [.east,.west] <:+: w) :
    (∃ s : TunnelWallOrder false w.get, Spans s (walk s)) ↔
    (∃ s : TunnelWallOrder false w.get, ForkFree s) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,fun _ _ _ => h.no_fork⟩
  · rintro ⟨s,free⟩
    obtain ⟨t,h,minim⟩ := free.reduce
    exact ⟨t,minim.spans h (supported_of_no_EW t head tail noEW)⟩

open List in
theorem solveAssignment_complete_of_no_forks
    (choose : ∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → ¬ [.east,.west] <:+: w →
      TunnelWallOrder false w.get →
      ∃ s : TunnelWallOrder false w.get, ForkFree s)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_iff_no_long_alternating_runs.mpr ?_ mv folded
  intro w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ noEW _ _ head tail _ flat
  obtain ⟨old⟩ := (flatFoldable_iff_tunnelWallOrder false w.get).mp flat
  obtain ⟨s,span⟩ := (exists_spans_iff_exists_forkFree (by rw [head]; rfl) tail noEW).mpr
    (choose w head tail noEW old)
  exact span.solve

end MapFolding.RayDiagram.Sweep.Packed
