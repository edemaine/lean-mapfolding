import MapFolding.PackedBridges
import MapFolding.SweepPacking

/-! Build the adjacency and boundary constraints on the maximal
branches inside a tunnel, or on the outermost branches of the stack. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g : Column w} {i j : Fin w.length} {d f : Bool}
    {D : Column w → Prop} {x y z : Column w} {S : Finset (Column w)}

theorem Ends.ray_apart (e : Ends i a b) (ray : (w.get i).switchWalls = true)
    (s : TunnelWallOrder first w.get) : Separate s a b := by
  have sep := s.disjoint_ray_columns i ray
  have l := s.ordered a
  have r := s.ordered b
  have ne := e.different
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have k := h.resolve_left ne
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases dir : goingRight w i.val <;>
      simp only [leftTunnelColumn,rightTunnelColumn,dir,↓reduceIte,Bool.false_eq_true,
        BelowTunnel,Inner,InsideTunnel,wallInterval,Fin.lt_def] at l r k sep <;> omega
  · have k := h.resolve_left ne.symm
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases dir : goingRight w i.val <;>
      simp only [leftTunnelColumn,rightTunnelColumn,dir,↓reduceIte,Bool.false_eq_true,
        BelowTunnel,Inner,InsideTunnel,wallInterval,Fin.lt_def] at l r k sep <;> omega

theorem Ends.is_ray (e : Ends i a b) (h : Separate s a b) : (w.get i).switchWalls = true := by
  cases k : (w.get i).switchWalls
  · exact ((e.turn_inner k s).elim (fun l => h.1 (.inr l)) (fun l => h.2 (.inr l))).elim
  · rfl

structure Region (s : TunnelWallOrder first w.get) (D : Column w → Prop) : Prop where
  down : ∀ ⦃a b⦄, D b → Under s a b → D a
  above : ∀ ⦃a b v⦄, D a → D b → ¬ D v → Under s a v → Inner s b v
  ports : ∀ ⦃i j a b u v d⦄, Ends i a b → Ends j u v →
    edge d a = markerPoint i → edge d u = markerPoint j →
    D a → ¬ D b → D u → ¬ D v → a ≠ u → Inner s a u ∨ Inner s u a

theorem Region.all (s : TunnelWallOrder first w.get) : Region s (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ no => (no trivial).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ no => (no trivial).elim⟩

theorem Region.inside (lin : LinearPorts s) (g : Column w) : Region s (fun a => Inner s a g) := by
  refine ⟨fun _ _ bg ab => ab.inner bg,?_,?_⟩
  · intro a b v ag bg out av
    rcases Under.compare (.inr ag) av with gv | vg
    · exact gv.outer bg
    · exact (vg.resolve_right out).symm ▸ bg
  · intro i j a b u v d e k m n l r q t ne
    exact lin (g := g) (d := d) ⟨l,i,b,e,m,r⟩ ⟨q,j,v,k,n,t⟩ ne

structure Roots (s : TunnelWallOrder first w.get) (D : Column w → Prop)
    (S : Finset (Column w)) : Prop where
  ind : Independent s S
  mem : ∀ ⦃x⦄, x ∈ S → D x
  cover : ∀ ⦃a⦄, D a → ∃ x ∈ S, Under s a x

theorem roots_exist (s : TunnelWallOrder first w.get) (D : Column w → Prop) :
    ∃ S, Roots s D S := by
  classical
  let S := Finset.univ.filter fun x => D x ∧ ∀ y, D y → ¬ Inner s x y
  have mem {x} : x ∈ S ↔ D x ∧ ∀ y, D y → ¬ Inner s x y := by simp [S]
  refine ⟨S,?_,fun _ m => (mem.mp m).1,?_⟩
  · intro x y hx hy ne
    obtain ⟨mx,kx⟩ := mem.mp hx
    obtain ⟨my,ky⟩ := mem.mp hy
    exact ⟨fun h => kx y my (h.resolve_left ne),fun h => ky x mx (h.resolve_left ne.symm)⟩
  · intro a ma
    let T := Finset.univ.filter fun x => D x ∧ Under s a x
    have mt {x} : x ∈ T ↔ D x ∧ Under s a x := by simp [T]
    obtain ⟨x,hx,minimal⟩ := Finset.exists_min_image T (depth s) ⟨a,mt.mpr ⟨ma,.inl rfl⟩⟩
    obtain ⟨mx,l⟩ := mt.mp hx
    exact ⟨x,mem.mpr ⟨mx,fun y my xy =>
      (depth_lt xy).not_ge (minimal y (mt.mpr ⟨my,.inr (l.inner xy)⟩))⟩,l⟩

def Join (s : TunnelWallOrder first w.get) (d : Bool) (x y : Column w) :=
  Separate s x y ∧ ∃ i a b, Ends i a b ∧ edge d a = markerPoint i ∧ Under s a x ∧ Under s b y

def Pin (s : TunnelWallOrder first w.get) (D : Column w → Prop) (d : Bool) (x : Column w) :=
  ∃ i a b, Ends i a b ∧ edge d a = markerPoint i ∧ Under s a x ∧ ¬ D b

theorem Join.rev (h : Join s d x y) : Join s (!d) y x := by
  obtain ⟨sep,i,a,b,e,m,l,r⟩ := h
  exact ⟨sep.symm,i,b,a,e.reverse,e.ray_edges (e.is_ray (sep.sub l r)) m,r,l⟩

def pageAt (x : Column w) (d : Bool) : Nat :=
  if level w x % 2 = (if d then 0 else 1 : Int) then 0 else 1

theorem Departure.page (h : Departure s x i a b) (lev : BoundaryLevels s)
    (m : edge d a = markerPoint i) : i.val % 2 = pageAt x d := by
  have eq := edge_page m
  rw [h.level_eq lev] at eq
  unfold pageAt
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at eq ⊢ <;> split <;> omega

theorem Join.bridge (h : Join s d x y) (lev : BoundaryLevels s) :
    Bridge s (pageAt x d) x y := by
  obtain ⟨sep,i,a,b,e,m,l,r⟩ := h
  have dep : Departure s x i a b := ⟨e,l,sep.symm.out r⟩
  exact ⟨sep,i,dep.page lev m,e.is_ray (sep.sub l r),a,b,e,l,r⟩

/-- A ray starting inside the smaller tunnel of a turn cannot end
in either of the two bands between its walls and the larger tunnel. -/
private theorem turn_band (e : Ends i a b) (k : Ends j u v)
    (page : i.val % 2 = j.val % 2) (ray : (w.get i).switchWalls = true)
    (turn : (w.get j).switchWalls = false) (au : Under s a u) (uv : Inner s u v)
    (bv : Inner s b v) (sep : Separate s u b) : False := by
  have ne : j ≠ i := by rintro rfl; simp_all
  have diff : a ≠ u := by
    intro eq
    exact ne (e.reverse.unique page (eq.symm ▸ k.imp And.left And.left))
  have link (d : Bool) :
      BetweenWalls (wallAt s d u) (wallAt s d v) (wallAt s false a) ↔
      BetweenWalls (wallAt s d u) (wallAt s d v) (wallAt s true b) := by
    have l := s.link_between_iff ne page.symm d false
    have r := s.link_between_iff ne page.symm d true
    simp only [turn,ray,Bool.xor_false,Bool.false_xor,Bool.xor_self] at l r
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact l
    · exact r.symm
    · simpa only [BetweenWalls,wallAt,or_comm] using l
    · simpa only [BetweenWalls,wallAt,or_comm] using r.symm
  have l := link false
  have h := link true
  have sub := au.resolve_left diff
  have oa := s.ordered a
  have ob := s.ordered b
  have dis := s.laminar sep.ne
  rcases dis with dis | dis | dis | dis
  · simp only [BetweenWalls,wallAt,Inner,InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def]
      at sub uv bv oa ob dis h
    omega
  · simp only [BetweenWalls,wallAt,Inner,InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def]
      at sub uv bv oa ob dis l
    omega
  · exact sep.1 (.inr dis)
  · exact sep.2 (.inr dis)

theorem Region.blocked (r : Region s D) (lev : BoundaryLevels s) (lin : LinearPorts s)
    (mx : D x) (my : D y) (pin : Pin s D d x) (h : Join s d x y) : False := by
  obtain ⟨sep,i,a,b,e,m,ax,by'⟩ := h
  obtain ⟨j,u,v,k,n,ux,out⟩ := pin
  have l : Departure s x i a b := ⟨e,ax,sep.symm.out by'⟩
  have t : Departure s x j u v := ⟨k,ux,fun h => out (r.down mx h)⟩
  have page := (l.page lev m).trans (t.page lev n).symm
  have ray := e.is_ray (sep.sub ax by')
  have mb := r.down my by'
  have mu := r.down mx ux
  rcases l.chain t lev lin page with au | ua
  · cases kj : (w.get j).switchWalls
    · have uv := (k.turn_inner kj s).resolve_right fun h => out (r.down mu (.inr h))
      exact turn_band e k page ray kj au uv (r.above mu mb out (.inr uv)) (sep.sub ux by')
    · have bv := t.follows l kj page.symm au
      exact (k.ray_apart kj s).1 (.inr (r.above mb mu out bv))
  · exact out (r.down mb (l.follows t ray page ua))

private theorem crossing_step (A : Column w → Prop) (ax : A x) (ny : ¬ A y) :
    ∃ i a b, Ends i a b ∧ A a ∧ ¬ A b := by
  by_contra none
  have all (a : Column w) : A a ↔ A 0 := by
    induction a using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      exact ⟨fun m => by_contra fun n => none ⟨i,_,_,.inr ⟨rfl,rfl⟩,m,n⟩,
        fun m => by_contra fun n => none ⟨i,_,_,.inl ⟨rfl,rfl⟩,m,n⟩⟩
  exact ny ((all y).mpr ((all x).mp ax))

theorem Roots.rules {s : TunnelWallOrder false w.get} (R : Roots s D S) (r : Region s D)
    (lev : BoundaryLevels s) (lin : LinearPorts s) :
    Packing.Rules S (Join s) (Pin s D) := by
  refine ⟨fun _ _ _ _ _ h => h.rev,fun _ _ _ _ _ h => h.1.ne,?_,?_,
    fun _ _ _ mx my => r.blocked lev lin (R.mem mx) (R.mem my),?_,?_⟩
  · intro d x y z _ my mz l k
    exact by_contra fun ne => (l.bridge lev).unique lev lin (k.bridge lev) (R.ind my mz ne)
  · intro d x y mx my l k
    obtain ⟨i,a,b,e,m,ax,out⟩ := l
    obtain ⟨j,u,v,h,n,uy,out'⟩ := k
    by_contra ne
    have sep := (R.ind mx my ne).sub ax uy
    exact (r.ports e h m n (r.down (R.mem mx) ax) out (r.down (R.mem my) uy) out' sep.ne).elim
      (fun l => sep.1 (.inr l)) (fun l => sep.2 (.inr l))
  · intro T sub ne
    have ind : Independent s T := fun _ _ a b => R.ind (sub a) (sub b)
    obtain ⟨x,mx,p,hp,free⟩ := free_side ind lev lin ne
    have someSide : ∃ d, pageAt x d = p := by
      by_cases eq : pageAt x true = p
      · exact ⟨true,eq⟩
      refine ⟨false,?_⟩
      simp [pageAt] at eq ⊢
      split_ifs at eq ⊢ <;> omega
    obtain ⟨d,rfl⟩ := someSide
    exact ⟨x,mx,d,fun _ my h => free _ my (h.bridge lev)⟩
  · intro T sub ne diff
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,out⟩ := Finset.exists_of_ssubset (show T ⊂ S from ⟨sub,fun h =>
      diff (Finset.Subset.antisymm sub h)⟩)
    let A := fun a => ∃ u ∈ T, Under s a u
    have ny : ¬ A y := by
      rintro ⟨u,mu,k⟩
      exact (R.ind hy (sub mu) (fun eq => out (eq.symm ▸ mu))).1 k
    obtain ⟨i,a,b,e,⟨u,mu,au⟩,nb⟩ := crossing_step A (show A x from ⟨x,hx,.inl rfl⟩) ny
    obtain ⟨d,m⟩ := e.side
    refine ⟨u,mu,d,?_⟩
    by_cases mb : D b
    · obtain ⟨v,mv,bv⟩ := R.cover mb
      have nv : v ∉ T := fun k => nb ⟨v,k,bv⟩
      exact .inr ⟨v,mv,nv,R.ind (sub mu) mv (fun eq => nv (eq ▸ mu)),i,a,b,e,m,au,bv⟩
    · exact .inl ⟨i,a,b,e,m,au,mb⟩

end MapFolding.RayDiagram.Sweep.Packed
