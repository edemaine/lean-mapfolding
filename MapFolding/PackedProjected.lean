import MapFolding.PackedUnroll
import MapFolding.SweepPotential

/-! Project one generation of the forest to a pair of matchings.
The exterior of a parent is represented by a single point at rank zero. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j : Fin w.length} {d f : Bool}
    {S : Finset (Column w)} {p : Nat}

variable {z t : Column w} {D : Column w → Prop} {q : Bool}

def Chains (s : TunnelWallOrder first w.get) := ∀ x p, ChainAt s x p

def OpenSides (s : TunnelWallOrder first w.get) (S : Finset (Column w)) :=
  ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, ∃ q : Bool, ∀ y ∈ T, ¬ Bridge s q.toNat x y

theorem Chains.unique (chain : Chains s) (h : Bridge s p x y) (k : Bridge s p x z)
    (sep : Separate s y z) : False := by
  obtain ⟨i,m,ri,a,b,l,ax,by'⟩ := h.link
  obtain ⟨j,n,rj,u,v,r,ux,vz⟩ := k.link
  have L : Departure s x i a b := ⟨l,ax,h.apart.symm.out by'⟩
  have R : Departure s x j u v := ⟨r,ux,k.apart.symm.out vz⟩
  rcases (chain _ _).mate L m R n with au | ua
  · exact (sep.sub by' vz).1 (R.follows L rj (n.trans m.symm) au)
  · exact (sep.sub by' vz).2 (L.follows R ri (m.trans n.symm) ua)

theorem Roots.fixed (roots : Roots s (fun _ => True) S) {r} (F : Forest s r)
    (mx : x ∈ S) (ax : Under s a x) : r a = x := by
  obtain ⟨u,mu,ru⟩ := roots.cover (a := r x) trivial
  have xu := (F.under x).trans ru
  have same : x = u := by_contra fun ne => (roots.ind mx mu ne).1 xu
  subst u
  exact (F.same ax).trans (depth_inj s (le_antisymm (F.under x).low ru.low))

theorem Roots.top_open (roots : Roots s (fun _ => True) S) (chain : Chains s)
    (minim : ReducedNesting s) : OpenSides s S := by
  obtain ⟨r,F⟩ := forest_exists s
  have reflect {x y p} (mx : x ∈ S) (my : y ∈ S) (b : Bridge s p x y) :
      tag r x + tag r y = (p : Int) := by
    obtain ⟨i,rfl,_,a,c,e,l,k⟩ := b.link
    have left := roots.fixed F mx l
    have right := roots.fixed F my k
    have ne : r a ≠ r c := by rw [left,right]; exact b.apart.ne
    rw [← left,← right]
    exact F.reflect chain minim e ne
  intro T sub ne
  by_contra full
  push Not at full
  obtain ⟨x,mx,maximum⟩ := Finset.exists_max_image T (tag r) ne
  obtain ⟨y,my,h⟩ := full x mx false
  obtain ⟨z,mz,k⟩ := full y my true
  have l := reflect (sub mx) (sub my) h
  have n := reflect (sub my) (sub mz) k
  have := maximum z mz
  simp at l n
  omega

theorem Roots.child (roots : Roots s (fun x => Inner s x g) S) (mx : x ∈ S) :
    ChildOf s x g := by
  refine ⟨roots.mem mx,?_⟩
  intro u xu ug
  obtain ⟨v,mv,uv⟩ := roots.cover ug
  have xv := uv.outer xu
  exact (roots.ind mx mv (fun eq => (depth_lt xv).ne (congrArg _ eq.symm))).1 (.inr xv)

def ExitAt (s : TunnelWallOrder first w.get) (D : Column w → Prop)
    (p : Nat) (x : Column w) :=
  ∃ (i : Fin w.length), ∃ a b, i.val % 2 = p ∧ Ends i a b ∧ Under s a x ∧ ¬ D b

theorem Roots.no_both (roots : Roots s (fun x => Inner s x g) S) (chain : Chains s)
    (mx : x ∈ S) (my : y ∈ S) (h : ExitAt s (fun x => Inner s x g) p x)
    (k : Bridge s p x y) : False := by
  obtain ⟨i,a,b,m,l,ax,out⟩ := h
  obtain ⟨j,n,_,u,v,r,ux,vy⟩ := k.link
  exact one_target (chain _ _) (roots.child mx) l r.reverse m n ax out
    (vy.inner (roots.mem my)) (k.apart.symm.out vy) ux

theorem Roots.inner_open (roots : Roots s (fun x => Inner s x g) S) (chain : Chains s) :
    OpenSides s S := by
  intro T sub ne
  by_contra full
  push Not at full
  obtain ⟨x,mx⟩ := ne
  let A := fun a => ∃ u ∈ T, Under s a u
  have ng : ¬ A g := by
    rintro ⟨u,m,k⟩
    have l := k.inner (roots.mem (sub m))
    exact l.asymm l
  obtain ⟨i,a,b,e,⟨u,mu,au⟩,nb⟩ := crossing_step A (show A x from ⟨x,mx,.inl rfl⟩) ng
  obtain ⟨q,hq⟩ : ∃ q : Bool, q.toNat = i.val % 2 := by
    by_cases z : i.val % 2 = 0
    · exact ⟨false,z.symm⟩
    · exact ⟨true,by simp; omega⟩
  obtain ⟨y,my,k⟩ := full u mu q
  rw [hq] at k
  by_cases bg : Inner s b g
  · obtain ⟨v,mv,bv⟩ := roots.cover bg
    have nv : v ∉ T := fun t => nb ⟨v,t,bv⟩
    have sep := roots.ind (sub mu) mv (fun eq => nv (eq ▸ mu))
    exact chain.unique k ⟨sep,i,rfl,e.is_ray (sep.sub au bv),a,b,e,au,bv⟩
      (roots.ind (sub my) mv (fun eq => nv (eq ▸ my)))
  · exact roots.no_both chain (sub mu) (sub my) ⟨i,a,b,rfl,e,au,bg⟩ k

def Domain (s : TunnelWallOrder first w.get) (D : Column w → Prop) :=
  D = (fun _ => True) ∨ ∃ g, D = (fun x => Inner s x g)

theorem Roots.unique_exit (roots : Roots s D S) (chain : Chains s) (dom : Domain s D)
    (mx : x ∈ S) (my : y ∈ S) (l : ExitAt s D p x) (k : ExitAt s D p y) : x = y := by
  obtain ⟨i,a,b,m,e,ax,out⟩ := l
  obtain ⟨j,u,v,n,f,uy,nv⟩ := k
  rcases dom with rfl | ⟨g,rfl⟩
  · exact (out trivial).elim
  by_contra ne
  have sep := (roots.ind mx my ne).sub ax uy
  exact (chain g p ⟨ax.inner (roots.mem mx),i,b,m,e,out⟩
    ⟨uy.inner (roots.mem my),j,v,n,f,nv⟩).elim sep.1 sep.2

theorem Roots.blocked (roots : Roots s D S) (chain : Chains s) (dom : Domain s D)
    (mx : x ∈ S) (my : y ∈ S) (l : ExitAt s D p x) (k : Bridge s p x y) : False := by
  rcases dom with rfl | ⟨g,rfl⟩
  · obtain ⟨_,_,_,_,_,_,h⟩ := l; exact h trivial
  exact roots.no_both chain mx my l k

theorem Roots.clear (roots : Roots s D S) (dom : Domain s D) (mx : x ∈ S)
    (my : y ∈ S) (mz : z ∈ S) (l : ExitAt s D p x) (k : Bridge s p y z) :
    ¬ Alternates 0 (depth s x + 1) (depth s y + 1) (depth s z + 1) := by
  obtain ⟨i,a,b,m,e,ax,out⟩ := l
  rcases dom with rfl | ⟨g,rfl⟩
  · exact (out trivial).elim
  by_cases yx : y = x
  · subst y; unfold Alternates; omega
  by_cases zx : z = x
  · subst z; unfold Alternates; omega
  obtain ⟨j,n,_,u,v,h,uy,vz⟩ := k.link
  have eq := across_child e h (m.trans n.symm) ax (roots.child mx) out
    (uy.inner (roots.mem my)) (vz.inner (roots.mem mz))
    ((roots.ind my mx yx).sub uy (.inl rfl)) ((roots.ind mz mx zx).sub vz (.inl rfl))
  have cmp {c d} (mc : c ∈ S) (ne : c ≠ x) (dc : Under s d c) :
      depth s d < depth s x ↔ depth s c < depth s x := by
    rcases lt_or_gt_of_ne ((depth_inj s).ne ne) with lt | lt
    · exact iff_of_true ((roots.ind mc mx ne).order dc (.inl rfl) false false lt) lt
    · exact iff_of_false (lt.trans_le dc.low).not_gt lt.not_gt
  rw [cmp my yx uy,cmp mz zx vz] at eq
  unfold Alternates
  omega

def heightKey (s : TunnelWallOrder first w.get) : Option (Column w) → Nat
  | none => 0
  | some x => depth s x + 1

inductive Arc (s : TunnelWallOrder first w.get) (D : Column w → Prop) (S : Finset (Column w))
    (q : Bool) : Option (Column w) → Option (Column w) → Prop where
  | bridge {x y : Column w} : x ∈ S → y ∈ S → Bridge s q.toNat x y → Arc s D S q (some x) (some y)
  | enter {x : Column w} : x ∈ S → ExitAt s D q.toNat x → Arc s D S q none (some x)
  | leave {x : Column w} : x ∈ S → ExitAt s D q.toNat x → Arc s D S q (some x) none

theorem OpenSides.free (h : OpenSides s S) (D : Column w → Prop) :
    Potential.Free Finset.univ (heightKey s) (Arc s D S) := by
  classical
  intro T _ pos ne
  by_contra full
  push Not at full
  let U := Finset.univ.filter fun x => some x ∈ T
  have mem {x} : x ∈ U ↔ some x ∈ T := by simp [U]
  have ext : none ∉ T := fun m => (Nat.lt_irrefl 0) (pos _ m)
  have sub : U ⊆ S := by
    intro x m
    obtain ⟨y,my,e⟩ := full _ (mem.mp m) false
    cases e with
    | bridge mx => exact mx
    | leave mx => exact mx
  have someU : U.Nonempty := by
    obtain ⟨_|x,m⟩ := ne
    · exact (ext m).elim
    exact ⟨x,mem.mpr m⟩
  obtain ⟨x,mx,q,miss⟩ := h _ sub someU
  obtain ⟨y,my,e⟩ := full _ (mem.mp mx) q
  cases e with
  | bridge _ _ k => exact miss _ (mem.mpr my) k
  | leave => exact ext my

theorem Roots.graph (roots : Roots s D S) (dom : Domain s D) (chain : Chains s)
    (free : OpenSides s S) : Potential.Graph Finset.univ (heightKey s) (Arc s D S) := by
  refine ⟨fun _ _ _ _ => Finset.mem_univ _,?_,?_,?_,?_,free.free D⟩
  · rintro q _ _ (⟨mx,my,h⟩ | ⟨mx,h⟩ | ⟨mx,h⟩)
    · exact .bridge my mx h.symm
    · exact .leave mx h
    · exact .enter mx h
  · intro q a b e
    cases e with
    | bridge _ _ h => exact fun l => h.apart.ne (Option.some.inj l)
    | _ => simp
  · intro q a b c e f
    cases e with
    | bridge mx my h =>
      cases f with
      | bridge _ mz k => exact congrArg some (by_contra fun ne => chain.unique h k (roots.ind my mz ne))
      | leave _ l => exact (roots.blocked chain dom mx my l h).elim
    | enter mx h =>
      cases f with
      | enter my k => exact congrArg some (roots.unique_exit chain dom mx my h k)
    | leave mx h =>
      cases f with
      | bridge _ my k => exact (roots.blocked chain dom mx my h k).elim
      | leave => rfl
  · intro q a b u v e f
    cases e <;> cases f
    case bridge.bridge x y mx my h z t mz mt k =>
      have pl := h.planar roots.ind mx my mz mt k
      simp only [heightKey,Alternates] at pl ⊢
      omega
    all_goals
      first
      | rename_i x y mx my h z mz l
        simpa only [heightKey,Alternates,min_comm,max_comm,or_comm] using roots.clear dom mz mx my l h
      | rename_i z mz l x y mx my h
        simpa only [heightKey,Alternates,min_comm,max_comm,or_comm] using roots.clear dom mz mx my l h
      | simp [heightKey,Alternates]

end MapFolding.RayDiagram.Sweep.Packed
