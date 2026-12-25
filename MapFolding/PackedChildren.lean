import MapFolding.PackedSqueeze

/-! A turn towards an inner tunnel confines all same-page outlets
to that tunnel. In the other direction, minimal nesting forces the
child carrying the opposite page's outlets to be the only child. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g : Column w} {i j : Fin w.length} {d f : Bool}
    {p q t : Nat} {x y : Column w}

theorem Ends.between (l : Ends i a b) (r : Ends j x y)
    (ne : i ≠ j) (page : i.val % 2 = j.val % 2) (d f : Bool) :
    BetweenWalls (wallAt s d a) (wallAt s (d ^^ (w.get i).switchWalls) b) (wallAt s f x) ↔
    BetweenWalls (wallAt s d a) (wallAt s (d ^^ (w.get i).switchWalls) b)
      (wallAt s (f ^^ (w.get j).switchWalls) y) := by
  have step := s.link_between_iff ne page
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact step d f
  · simpa only [wallAt,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using
      (step d (f ^^ (w.get j).switchWalls)).symm
  · simpa only [wallAt,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,BetweenWalls,or_comm] using
      step (d ^^ (w.get i).switchWalls) f
  · simpa only [wallAt,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,BetweenWalls,or_comm] using
      (step (d ^^ (w.get i).switchWalls) (f ^^ (w.get j).switchWalls)).symm

private theorem outside_walls (out : ¬ Inner s b g) (ne : b ≠ g) (d : Bool) :
    ¬ BetweenWalls (wallAt s false g) (wallAt s true g) (wallAt s d b) := by
  have dis := s.laminar ne
  have bg := s.ordered b
  have og := s.ordered g
  cases d <;> simp only [BetweenWalls,wallAt,Inner,InsideTunnel,BelowTunnel,wallInterval,
    Fin.lt_def] at dis out bg og ⊢ <;> omega

theorem Outlet.under_turn (o : Outlet s g p a) (h : Ends i g u) (page : i.val % 2 = p)
    (ug : Inner s u g) : Under s a u := by
  obtain ⟨j,b,n,e,out⟩ := o.link
  have ag := o.inner
  have turn : (w.get i).switchWalls = false := by
    cases k : (w.get i).switchWalls
    · rfl
    · exact ((h.ray_apart k s).2 (.inr ug)).elim
  by_cases ne : i = j
  · subst j
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact .inl rfl | exact (out ug).elim
  have bg : b ≠ g := by
    intro eq
    exact Ne.symm ne (h.reverse.unique (page.trans n.symm) (eq ▸ e.reverse.imp And.left And.left))
  have au : a ≠ u := by
    intro eq
    exact Ne.symm ne (h.unique (page.trans n.symm) (eq ▸ e.imp And.left And.left))
  have off (d) : ¬ BetweenWalls (wallAt s d g) (wallAt s d u) (wallAt s d a) := by
    have link := h.between (s := s) e ne (page.trans n.symm) d d
    rw [turn,Bool.xor_false] at link
    have no := outside_walls out bg (d ^^ (w.get j).switchWalls)
    have ou := s.ordered u
    intro k
    have band := link.mp k
    cases d <;> simp only [BetweenWalls,wallAt,Inner,InsideTunnel,wallInterval,Fin.lt_def]
      at no ou band ug <;> omega
  have l := off false
  have r := off true
  have dis := s.laminar au
  have oa := s.ordered a
  have ou := s.ordered u
  right
  simp only [BetweenWalls,wallAt,Inner,InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def]
    at l r dis oa ou ag ⊢
  omega

theorem Outlet.descend (o : Outlet s g p a) (ac : Inner s a c) (cg : Inner s c g) :
    Outlet s c p a := by
  obtain ⟨i,b,m,e,out⟩ := o.link
  exact ⟨ac,i,b,m,e,fun bc => out (bc.trans cg)⟩

theorem ChainAt.lift (h : ChainAt s c p) (cg : Inner s c g)
    (all : ∀ a, Outlet s g p a → Under s a c) : ChainAt s g p := by
  intro a b l r
  rcases all a l with rfl | ac
  · exact .inr (all _ r)
  rcases all b r with rfl | bc
  · exact .inl (.inr ac)
  exact h (l.descend ac cg) (r.descend bc cg)

def ChildOf (s : TunnelWallOrder first w.get) (c g : Column w) :=
  Inner s c g ∧ ∀ u, Inner s c u → ¬ Inner s u g

theorem child_above (ag : Inner s a g) : ∃ c, ChildOf s c g ∧ Under s a c := by
  obtain ⟨S,R⟩ := roots_exist s (fun x => Inner s x g)
  obtain ⟨c,m,ac⟩ := R.cover ag
  refine ⟨c,⟨R.mem m,?_⟩,ac⟩
  intro u cu ug
  obtain ⟨v,n,uv⟩ := R.cover ug
  have cv := uv.outer cu
  exact (R.ind m n (fun eq => (depth_lt cv).ne (congrArg _ eq.symm))).1 (.inr cv)

theorem ChildOf.apart (h : ChildOf s c g) (xg : Inner s x g) (nx : ¬ Under s x c) :
    Separate s x c := ⟨nx,fun l => h.2 x (l.resolve_left (fun e => nx (.inl e.symm))) xg⟩

theorem one_target (chain : ChainAt s c q) (cg : ChildOf s c g)
    (l : Ends i a b) (r : Ends j x y) (m : i.val % 2 = q) (n : j.val % 2 = q)
    (ac : Under s a c) (out : ¬ Inner s b g) (xg : Inner s x g)
    (nx : ¬ Under s x c) (yc : Under s y c) : False := by
  have sep := cg.apart xg nx
  have ray := r.is_ray (sep.sub (.inl rfl) yc)
  have L : Departure s c i a b := ⟨l,ac,fun k => out (k.inner cg.1)⟩
  have R : Departure s c j y x := ⟨r.reverse,yc,nx⟩
  have cmp : Under s a y ∨ Under s y a := by
    rcases ac with rfl | ac
    · exact .inr yc
    rcases yc with rfl | yc
    · exact .inl (.inr ac)
    exact chain ⟨ac,i,b,m,l,fun k => L.outside (.inr k)⟩
      ⟨yc,j,x,n,r.reverse,fun k => nx (.inr k)⟩
  rcases cmp with ay | ya
  · exact out ((R.follows L ray (n.trans m.symm) ay).inner xg)
  have ag := ac.inner cg.1
  have above {u z} (ug : Inner s u g) (zg : Inner s z g) (zb : Under s z b) : Inner s u b := by
    rcases Under.compare (.inr zg) zb with gb | bg
    · exact gb.outer ug
    · exact (bg.resolve_right out).symm ▸ ug
  cases ri : (w.get i).switchWalls
  · have ab := (l.turn_inner ri s).resolve_right (fun ba => out (ba.trans ag))
    exact turn_band r.reverse l (n.trans m.symm) ray ri ya ab (above xg ag (.inr ab))
      (sep.symm.sub ac (.inl rfl))
  · have xb := L.follows R ri (m.trans n.symm) ya
    exact (l.ray_apart ri s).1 (.inr (above ag xg xb))

private theorem wall_in (xg : Inner s x g) (d : Bool) :
    wallAt s false g < wallAt s d x ∧ wallAt s d x < wallAt s true g := by
  have ox := s.ordered x
  cases d <;> simp only [Inner,InsideTunnel,wallInterval,wallAt,Fin.lt_def] at xg ox ⊢ <;> omega

theorem across_child (l : Ends i a b) (r : Ends j x y)
    (page : i.val % 2 = j.val % 2) (ac : Under s a c) (cg : ChildOf s c g)
    (out : ¬ Inner s b g) (xg : Inner s x g) (yg : Inner s y g)
    (sx : Separate s x c) (sy : Separate s y c) :
    depth s x < depth s c ↔ depth s y < depth s c := by
  have bg : b ≠ g ∨ b = g := ne_or_eq _ _
  have ne : i ≠ j := by
    rintro rfl
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact out xg | exact out yg
  have link := l.between (s := s) r ne page false false
  have ext : ¬ BetweenWalls (wallAt s false g) (wallAt s true g)
      (wallAt s (false ^^ (w.get i).switchWalls) b) := by
    rcases bg with diff | rfl
    · exact outside_walls out diff _
    cases (w.get i).switchWalls <;> simp [BetweenWalls]
  have ord {x} (xg : Inner s x g) (sep : Separate s x c) (d : Bool) :
      wallAt s false g < wallAt s d x ∧ wallAt s d x < wallAt s true g ∧
      ((depth s x < depth s c ∧ wallAt s d x < wallAt s false a) ∨
       (depth s c < depth s x ∧ wallAt s false a < wallAt s d x)) := by
    have h := wall_in xg d
    refine ⟨h.1,h.2,?_⟩
    rcases lt_or_gt_of_ne ((depth_inj s).ne sep.ne) with lt | lt
    · exact .inl ⟨lt,sep.order (.inl rfl) ac d false lt⟩
    · exact .inr ⟨lt,sep.symm.order ac (.inl rfl) false d lt⟩
  have low := ord xg sx false
  have high := ord yg sy (false ^^ (w.get j).switchWalls)
  unfold BetweenWalls at link ext
  omega

private theorem wall_inner (l : wallAt s false g < wallAt s d x)
    (h : wallAt s d x < wallAt s true g) : Inner s x g := by
  by_contra out
  have ne : x ≠ g := by
    rintro rfl
    cases d <;> omega
  exact outside_walls out ne d (.inl ⟨l,h⟩)

private def sideCut (s : TunnelWallOrder first w.get) (c : Column w) (d : Bool) :=
  if d then wallAt s true c + 1 else wallAt s false c

private theorem ChildOf.slice (cg : ChildOf s c g) (d f : Bool) (x : Column w) :
    Slice s g d (sideCut s c d) (wallAt s f x) ↔
    Inner s x g ∧ ¬ Under s x c ∧ (if d then depth s c < depth s x else depth s x < depth s c) := by
  have l := wall_in cg.1 false
  have r := wall_in cg.1 true
  by_cases xg : Inner s x g
  · have w := wall_in xg f
    by_cases xc : Under s x c
    · have := xc.bounds f
      cases d <;> simp only [Slice,sideCut,xc,depth,wallAt,Bool.false_eq_true,↓reduceIte] at * <;>
        simp <;> omega
    have sep := cg.apart xg xc
    have oc : wallAt s false c < wallAt s true c := s.ordered c
    rcases lt_or_gt_of_ne ((depth_inj s).ne sep.ne) with lt | lt
    · have := sep.order (.inl rfl) (.inl rfl) f false lt
      cases d <;> simp [Slice,sideCut,xg,xc,lt,lt.not_gt] <;> omega
    · have := sep.symm.order (.inl rfl) (.inl rfl) true f lt
      cases d <;> simp [Slice,sideCut,xg,xc,lt,lt.not_gt] <;> omega
  · simp only [xg,false_and,iff_false]
    intro h
    apply xg
    apply wall_inner (d := f) <;> cases d <;> simp [Slice,sideCut] at h <;> omega

theorem Loose.opposite (l : Loose s g p) (hp : p < 2) (minim : ReducedNesting s)
    (ag : Inner s a g) : ∃ x, Outlet s g (1-p) x := by
  have interior (x : Column w) (f : Bool) :
      Slice s g false (wallAt s true g) (wallAt s f x) ↔ Inner s x g := by
    exact ⟨fun h => wall_inner (d := f) h.1 h.2,fun k => wall_in k f⟩
  obtain ⟨i,x,y,e,ne,m,n⟩ := l.escape hp minim (t := wallAt s true g)
    (s.ordered g) le_rfl (fun x => (interior x false).trans (interior x true).symm)
    ((interior a false).mpr ag)
  exact ⟨x,(interior x false).mp m,i,y,by omega,e,fun h => n ((interior y false).mpr h)⟩

/-- A sibling on either side would force a link across that side of
the child. The link can neither pass over the outlet, enter the child,
nor leave the parent independently of the outlet. -/
theorem Loose.only_child (l : Loose s g p) (hp : p < 2) (minim : ReducedNesting s)
    (top : ChainAt s g (1-p)) (below : ChainAt s c (1-p))
    (cg : ChildOf s c g) (o : Outlet s g (1-p) a) (ac : Under s a c)
    (ug : Inner s u g) : Under s u c := by
  by_contra nu
  have sep := cg.apart ug nu
  obtain ⟨d,m⟩ : ∃ d, Slice s g d (sideCut s c d) (wallAt s false u) := by
    rcases lt_or_gt_of_ne ((depth_inj s).ne sep.ne) with lt | lt
    · exact ⟨false,(cg.slice false false u).mpr ⟨ug,nu,lt⟩⟩
    · exact ⟨true,(cg.slice true false u).mpr ⟨ug,nu,lt⟩⟩
  have lo := wall_in cg.1 false
  have hi := wall_in cg.1 true
  obtain ⟨j,x,y,r,ne,mx,my⟩ := l.escape hp minim (t := sideCut s c d)
    (by cases d <;> simp [sideCut] <;> omega) (by cases d <;> simp [sideCut] <;> omega)
    (fun x => (cg.slice d false x).trans (cg.slice d true x).symm) m
  have n : j.val % 2 = 1 - p := by omega
  obtain ⟨xg,nx,lt⟩ := (cg.slice d false x).mp mx
  have sx := cg.apart xg nx
  have yg : Inner s y g := by
    by_contra out
    exact (top ⟨xg,j,y,n,r,out⟩ o).elim (fun xa => nx (xa.trans ac)) (fun ax => sx.symm.out ac ax)
  obtain ⟨i,b,h,e,out⟩ := o.link
  have ny : ¬ Under s y c := one_target below cg e r h n ac out xg nx
  have sy := cg.apart yg ny
  have cmp := across_child e r (h.trans n.symm) ac cg out xg yg sx sy
  have diff := (depth_inj s).ne sy.ne
  apply my
  refine (cg.slice d false y).mpr ⟨yg,ny,?_⟩
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at lt ⊢ <;> omega

theorem inward_of_tight (tight : ¬ Loose s g p) (ray : ¬ IncidentRay g p) :
    ∃ (i : Fin w.length), ∃ u, Ends i g u ∧ i.val % 2 = p ∧
      (w.get i).switchWalls = false ∧ Inner s u g := by
  have someLink : ∃ (i : Fin w.length), ∃ u, Ends i g u ∧ i.val % 2 = p ∧ ¬ Inner s g u := by
    by_contra no
    exact tight fun i u e m => by_contra fun out => no ⟨i,u,e,m,out⟩
  obtain ⟨i,u,e,m,out⟩ := someLink
  have turn : (w.get i).switchWalls = false := by
    cases k : (w.get i).switchWalls
    · rfl
    · exact (ray ⟨i,m,k,u,e⟩).elim
  have ug := (e.turn_inner turn s).resolve_left out
  exact ⟨i,u,e,m,turn,ug⟩

theorem chain_of_tight (free : ForkFree s) (tight : ¬ Loose s g p)
    (ih : ∀ c, Inner s c g → ∀ q, ChainAt s c q) : ChainAt s g p := by
  by_cases ray : IncidentRay g p
  · exact free.chain ray
  obtain ⟨i,u,e,m,_,ug⟩ := inward_of_tight tight ray
  exact (ih u ug p).lift ug fun _ o => o.under_turn e m ug

/-- At each column some incident step goes to a disjoint tunnel
or strictly inwards. The only interior exception is an EW pair. -/
def Supported (s : TunnelWallOrder first w.get) :=
  ∀ g, ∃ (i : Fin w.length), ∃ u, Ends i g u ∧ ¬ Inner s g u

theorem Supported.tight (supp : Supported s) (l : Loose s g p) (hp : p < 2) : ¬ Loose s g (1-p) := by
  obtain ⟨i,u,e,out⟩ := supp g
  have ne : i.val % 2 ≠ p := fun eq => out (l e eq)
  exact fun h => out (h e (by omega))

theorem ReducedNesting.chains (minim : ReducedNesting s) (free : ForkFree s) (supp : Supported s)
    (g : Column w) (p : Nat) : ChainAt s g p := by
  have ih : ∀ c, Inner s c g → ∀ q, ChainAt s c q :=
    fun c _ q => minim.chains free supp c q
  by_cases l : Loose s g p
  · intro x y ox oy
    have hp : p < 2 := by
      obtain ⟨i,b,m,_⟩ := ox.link
      omega
    have tight := supp.tight l hp
    have chain := chain_of_tight free tight ih
    obtain ⟨a,o⟩ := l.opposite hp minim ox.inner
    obtain ⟨c,cg,ac⟩ := child_above o.inner
    have unique {u : Column w} := l.only_child (u := u) hp minim chain (ih c cg.1 _) cg o ac
    exact (ih c cg.1 p).lift cg.1 (fun _ t => unique t.inner) ox oy
  · exact chain_of_tight free l ih
termination_by radius w - depth s g
decreasing_by
  have := bounded s c
  have := depth_lt ‹Inner s c g›
  omega

theorem Shallow.chains (minim : Shallow s) (free : ForkFree s) (supp : Supported s)
    (g : Column w) (p : Nat) : ChainAt s g p :=
  minim.reduced.chains free supp g p

theorem spans_iff_supported {s : TunnelWallOrder false w.get}
    (minim : Shallow s) (supp : Supported s) :
    Spans s (walk s) ↔ ForkFree s ∧ BoundaryLevels s := by
  refine ⟨fun h => ⟨fun _ _ _ => h.no_fork,h.boundaryLevels⟩,?_⟩
  rintro ⟨free,lev⟩
  exact (spans_iff_ports s).mpr ⟨ChainAt.linear lev (minim.chains free supp),lev⟩

end MapFolding.RayDiagram.Sweep.Packed
