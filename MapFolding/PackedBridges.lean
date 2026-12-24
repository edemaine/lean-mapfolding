import MapFolding.PackedPorts
import MapFolding.SweepMeander

/-! Project ray links onto disjoint branches of the tunnel forest.
On each page these form a partial noncrossing matching. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g : Column w} {i j : Fin w.length} {d f : Bool}
    {y : WordPoint w → Nat}

variable {S : Finset (Column w)} {p : Nat} {x y z t : Column w}

def Separate (s : TunnelWallOrder first w.get) (x y : Column w) :=
  ¬ Under s x y ∧ ¬ Under s y x

def Independent (s : TunnelWallOrder first w.get) (S : Finset (Column w)) :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → Separate s x y

theorem Separate.symm (h : Separate s x y) : Separate s y x := ⟨h.2,h.1⟩

theorem Separate.ne (h : Separate s x y) : x ≠ y := fun eq => h.1 (.inl eq)

theorem Separate.out (h : Separate s x y) (a : Under s u x) : ¬ Under s u y :=
  fun b => (a.compare b).elim h.1 h.2

theorem Separate.sub (h : Separate s x y) (a : Under s u x) (b : Under s v y) :
    Separate s u v := ⟨fun l => h.out a (l.trans b),fun l => h.symm.out b (l.trans a)⟩

def wallAt (s : TunnelWallOrder first w.get) (d : Bool) (x : Column w) :=
  (s.wallRank (d,x)).val

theorem Under.bounds (h : Under s a u) (d : Bool) :
    depth s u ≤ wallAt s d a ∧ wallAt s d a ≤ wallAt s true u := by
  have ord := s.ordered a
  rcases h with rfl | h <;> cases d <;>
    simp only [wallAt,depth,Inner,InsideTunnel,wallInterval,Fin.lt_def] at * <;> omega

theorem Separate.order (h : Separate s x y) (l : Under s a x) (r : Under s b y)
    (d f : Bool) (lt : depth s x < depth s y) : wallAt s d a < wallAt s f b := by
  have sep := s.laminar h.ne
  have ord := s.ordered y
  rcases sep with k | k | k | k
  · exact (l.bounds d).2.trans_lt (Nat.lt_of_lt_of_le k (r.bounds f).1)
  · simp only [depth,BelowTunnel,wallInterval,Fin.lt_def] at ord k lt
    omega
  · exact (h.1 (.inr k)).elim
  · exact (h.2 (.inr k)).elim

structure Bridge (s : TunnelWallOrder first w.get) (p : Nat) (x y : Column w) : Prop where
  apart : Separate s x y
  link : ∃ i : Fin w.length, i.val % 2 = p ∧ (w.get i).switchWalls = true ∧
    ∃ a b, Ends i a b ∧ Under s a x ∧ Under s b y

theorem Bridge.symm (h : Bridge s p x y) : Bridge s p y x := by
  obtain ⟨i,m,r,a,b,ends,l,k⟩ := h.link
  exact ⟨h.apart.symm,i,m,r,b,a,ends.reverse,k,l⟩

theorem Bridge.unique (lev : BoundaryLevels s) (linear : LinearPorts s)
    (h : Bridge s p x y) (k : Bridge s p x z) (sep : Separate s y z) : False := by
  obtain ⟨i,m,r,a,b,ends,l,t⟩ := h.link
  obtain ⟨j,n,r',u,v,other,q,f⟩ := k.link
  have left : Departure s x i a b := ⟨ends,l,h.apart.symm.out t⟩
  have right : Departure s x j u v := ⟨other,q,k.apart.symm.out f⟩
  exact (left.targets right lev linear (m.trans n.symm) r r').elim
    (sep.sub t f).1 (sep.sub t f).2

open RayFaceAccounting in
private theorem ray_step (s : TunnelWallOrder false w.get)
    (ray : (w.get i).switchWalls = true) :
    Meander.Step (depth s) (if i.val % 2 = 0 then level w else -level w)
      (leftTunnelColumn w i) (rightTunnelColumn w i) := by
  have eq := level_step i
  have side := s.ray_columns_below_iff i ray
  have sep := s.disjoint_ray_columns i ray
  have l := s.ordered (leftTunnelColumn w i)
  have r := s.ordered (rightTunnelColumn w i)
  generalize w.get i = k at eq side ray
  cases k <;> simp only [Junction.switchWalls,Bool.false_eq_true] at ray
  all_goals by_cases p : i.val % 2 = 0 <;>
    simp [Meander.Step,depth,p,BelowTunnel,wallInterval,signedRay,toRay,RayMatching.Ray.turn,
      -Fin.val_fin_lt,Fin.lt_def] at eq side sep l r ⊢ <;> omega

theorem Bridge.step {s : TunnelWallOrder false w.get} (h : Bridge s p x y)
    (lev : BoundaryLevels s) :
    Meander.Step (depth s) (if p = 0 then level w else -level w) x y := by
  obtain ⟨i,rfl,ray,a,b,ends,l,r⟩ := h.link
  have alev := Departure.level_eq (s := s) ⟨ends,l,h.apart.symm.out r⟩ lev
  have blev := Departure.level_eq (s := s) ⟨ends.reverse,r,h.apart.out l⟩ lev
  have ab : Meander.Step (depth s) (if i.val % 2 = 0 then level w else -level w) a b := by
    have step := ray_step s ray
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases dir : goingRight w i.val <;>
      simp only [leftTunnelColumn,rightTunnelColumn,dir,Bool.false_eq_true,↓reduceIte] at step <;>
      first | exact step | exact step.symm
  have lt : depth s x < depth s y ↔ depth s a < depth s b := by
    rcases lt_or_gt_of_ne ((depth_inj s).ne h.apart.ne) with k | k
    · exact iff_of_true k (h.apart.order l r false false k)
    · exact iff_of_false k.not_gt (h.apart.symm.order r l false false k).not_gt
  have gt : depth s y < depth s x ↔ depth s b < depth s a := by
    rcases lt_or_gt_of_ne ((depth_inj s).ne h.apart.ne) with k | k
    · exact iff_of_false k.not_gt (h.apart.order l r false false k).not_gt
    · exact iff_of_true k (h.apart.symm.order r l false false k)
  split_ifs at ab ⊢ <;> simpa only [Meander.Step,Pi.neg_apply,alev,blev,lt,gt] using ab

theorem Independent.order (ind : Independent s S) (mx : x ∈ S) (my : y ∈ S)
    (l : Under s a x) (r : Under s b y) (d f : Bool) (lt : depth s x < depth s y) :
    wallAt s d a < wallAt s f b :=
  (ind mx my (fun eq => lt.ne (congrArg _ eq))).order l r d f lt

private theorem Bridge.no_interleave (ind : Independent s S) (mx : x ∈ S) (my : y ∈ S)
    (mz : z ∈ S) (mt : t ∈ S) (h : Bridge s p x y) (k : Bridge s p z t)
    (xz : depth s x < depth s z) (zy : depth s z < depth s y)
    (yt : depth s y < depth s t) : False := by
  obtain ⟨i,m,ri,a,b,ei,l,r⟩ := h.link
  obtain ⟨j,n,rj,u,v,ej,q,f⟩ := k.link
  have ne : i ≠ j := by
    intro eq
    subst j
    have au := (ind mx mz (fun e => xz.ne (congrArg _ e))).sub l q
    have av := (ind mx mt (fun e => (xz.trans (zy.trans yt)).ne (congrArg _ e))).sub l f
    rcases ei with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases ej with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact au.ne rfl | exact av.ne rfl
  have cross : Alternates (wallAt s false a) (wallAt s true b)
      (wallAt s false u) (wallAt s true v) := by
    have one := ind.order mx mz l q false false xz
    have two := ind.order mz my q r false true zy
    have three := ind.order my mt r f true true yt
    unfold Alternates
    rw [min_eq_left (one.trans two).le,max_eq_right (one.trans two).le,
      min_eq_left (two.trans three).le,max_eq_right (two.trans three).le]
    exact .inl ⟨one,two,three⟩
  have links := s.links i j ne (m.trans n.symm)
  rcases ei with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases ej with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply links false false
    simpa only [ri,rj,Bool.false_xor,wallAt] using cross
  · apply links false true
    simpa only [ri,rj,Bool.false_xor,Bool.xor_self,wallAt,Alternates,min_comm,max_comm] using cross
  · apply links true false
    simpa only [ri,rj,Bool.false_xor,Bool.xor_self,wallAt,Alternates,min_comm,max_comm] using cross
  · apply links true true
    simpa only [ri,rj,Bool.xor_self,wallAt,Alternates,min_comm,max_comm] using cross

theorem Bridge.planar (ind : Independent s S) (mx : x ∈ S) (my : y ∈ S)
    (mz : z ∈ S) (mt : t ∈ S) (h : Bridge s p x y) (k : Bridge s p z t) :
    ¬ Alternates (depth s x) (depth s y) (depth s z) (depth s t) := by
  intro alt
  unfold Alternates at alt
  by_cases xy : depth s x ≤ depth s y <;> by_cases zt : depth s z ≤ depth s t
  all_goals
    first | rw [min_eq_left xy,max_eq_right xy] at alt
          | rw [min_eq_right (le_of_not_ge xy),max_eq_left (le_of_not_ge xy)] at alt
    first | rw [min_eq_left zt,max_eq_right zt] at alt
          | rw [min_eq_right (le_of_not_ge zt),max_eq_left (le_of_not_ge zt)] at alt
    rcases alt with ⟨l,m,r⟩ | ⟨l,m,r⟩
  all_goals apply Bridge.no_interleave ind _ _ _ _ _ _ l m r <;> first
    | assumption | exact h.symm | exact k.symm

def Restricted (s : TunnelWallOrder first w.get) (S : Finset (Column w)) (p : Nat)
    (x y : Column w) := x ∈ S ∧ y ∈ S ∧ Bridge s p x y

theorem matching {s : TunnelWallOrder false w.get} (ind : Independent s S)
    (lev : BoundaryLevels s) (linear : LinearPorts s)
    (full : ∀ x ∈ S, ∃ y ∈ S, Bridge s p x y) :
    Meander.Page S (depth s) (if p = 0 then level w else -level w) (Restricted s S p) := by
  refine ⟨fun _ _ h => h.1,fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩,?_,?_,
    fun _ _ h => h.2.2.step lev,fun _ _ _ _ h k =>
      Bridge.planar ind h.1 h.2.1 k.1 k.2.1 h.2.2 k.2.2⟩
  · intro x hx
    obtain ⟨y,hy,link⟩ := full x hx
    exact ⟨y,hx,hy,link⟩
  · intro x y z h k
    exact by_contra fun ne => h.2.2.unique lev linear k.2.2 (ind h.2.1 k.2.1 ne)

/-- Some branch has a free side in every nonempty family of disjoint
tunnels. Consequently the projected links cannot form a cycle. -/
theorem free_side {s : TunnelWallOrder false w.get} (ind : Independent s S)
    (lev : BoundaryLevels s) (linear : LinearPorts s) (ne : S.Nonempty) :
    ∃ x ∈ S, ∃ p : Nat, p < 2 ∧ ∀ y ∈ S, ¬ Bridge s p x y := by
  by_contra no
  push Not at no
  have red := matching ind lev linear (fun x hx => no x hx 0 (by decide))
  have blue := matching ind lev linear (fun x hx => no x hx 1 (by decide))
  exact Meander.impossible (z := level w) (depth_inj s) red blue ne

end MapFolding.RayDiagram.Sweep.Packed
