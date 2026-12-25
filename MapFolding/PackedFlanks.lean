import MapFolding.PackedStrand

/-! At an innermost tunnel with incomparable exits, a passage
between the pages separates the other exits into two flanks. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {e : Swap w} {t : Nat} {A : Column w → Prop}

variable {p q : Nat} {S : Finset (Column w)}

def Flank (s : TunnelWallOrder first w.get) (d : Bool) (x a : Column w) :=
  if d then wallAt s true x < wallAt s false a else wallAt s true a < wallAt s false x

theorem Flank.apart (h : Flank s d x a) : Separate s x a := by
  have ox := s.ordered x
  have oa := s.ordered a
  have ne : x ≠ a := by rintro rfl; cases d <;> simp [Flank,wallAt] at h <;> omega
  refine ⟨fun sub => ?_,fun sub => ?_⟩
  · have := sub.resolve_left ne
    cases d <;> simp only [Flank,wallAt,Bool.false_eq_true,↓reduceIte,
      Inner,InsideTunnel,wallInterval,Fin.lt_def] at h ox oa this <;> omega
  · have := sub.resolve_left ne.symm
    cases d <;> simp only [Flank,wallAt,Bool.false_eq_true,↓reduceIte,
      Inner,InsideTunnel,wallInterval,Fin.lt_def] at h ox oa this <;> omega

theorem Separate.flank (h : Separate s x a) : ∃ d, Flank s d x a := by
  rcases lt_or_gt_of_ne ((depth_inj s).ne h.ne) with l | r
  · exact ⟨true,h.order (.inl rfl) (.inl rfl) true false l⟩
  · exact ⟨false,h.symm.order (.inl rfl) (.inl rfl) true false r⟩

def SideGroup (s : TunnelWallOrder first w.get) (g : Column w) (S : Finset (Column w))
    (d : Bool) (a : Column w) :=
  Inner s a g ∧ a ∉ S ∧ ∀ k f, shade s S k (wallAt s f a) = if d then 1 else 0

private theorem StrandEnd.at_side (h : StrandEnd s g S p x) (o : Outlet s g p a) :
    SideGroup s g S d a ↔ Flank s d x a := by
  have oa := s.ordered a
  have ox := s.ordered x
  constructor
  · rintro ⟨_,na,all⟩
    obtain ⟨k,eq⟩ := strand_both s x d
    have step := all k (!d)
    rw [h.at_outlet o na,eq] at step
    have ne : wallAt s d x ≠ wallAt s (!d) a := by
      intro same
      have diff : x = a := congrArg Prod.snd (s.distinct (Fin.ext same))
      exact na (diff ▸ h.mem)
    unfold Flank
    cases d <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at step ne ⊢
    · split at step
      · contradiction
      · omega
    · split at step
      · assumption
      · contradiction
  · intro flank
    have na : a ∉ S := by
      intro ma
      obtain ⟨i,b,m,r,out⟩ := o.link
      exact flank.apart.ne (h.unique ma r m (mt (h.inside b) out)).symm
    refine ⟨o.inner,na,?_⟩
    intro k f
    rw [h.at_outlet o na]
    have lo (c : Column w) (b : Bool) : wallAt s false c ≤ wallAt s b c ∧
        wallAt s b c ≤ wallAt s true c := by
      have lt : wallAt s false c < wallAt s true c := s.ordered c
      cases b <;> omega
    have := lo a f
    have bd := lo x (tunnelPhase k w.get x)
    unfold strandWall
    cases d
    · change wallAt s true a < wallAt s false x at flank
      rw [ite_eq_right (by omega)]; rfl
    · change wallAt s true x < wallAt s false a at flank
      rw [ite_eq_left (by omega)]; rfl

private theorem SideGroup.step (l : StrandEnd s g S p x) (r : StrandEnd s g S q y)
    (ne : p ≠ q) (e : Ends i a b) (ma : SideGroup s g S d a) (bg : Inner s b g) :
    SideGroup s g S d b := by
  have which : i.val % 2 = p ∨ i.val % 2 = q := by
    obtain ⟨j,_,_,_⟩ := l.exit.link
    obtain ⟨k,_,_,_⟩ := r.exit.link
    omega
  refine ⟨bg,?_,?_⟩
  · intro mb
    apply ma.2.1
    exact which.elim (fun m => l.closed mb e.reverse m ma.1) (fun m => r.closed mb e.reverse m ma.1)
  · intro k f
    let c := f ^^ (w.get i).switchWalls
    have step : shade s S k (wallAt s c a) =
        shade s S k (wallAt s (c ^^ (w.get i).switchWalls) b) :=
      which.elim (fun m => l.constant e m ma.2.1 ma.1 bg k c)
        (fun m => r.constant e m ma.2.1 ma.1 bg k c)
    rw [ma.2.2 k c] at step
    simpa only [c,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using step.symm

/-- Any two exits lying under the same exit are nested. -/
def LocalChains (s : TunnelWallOrder first w.get) (g : Column w) (p : Nat) :=
  ∀ ⦃a b c⦄, Outlet s g p a → Outlet s g p b → Outlet s g p c → Under s a c →
    Under s b c → Under s a b ∨ Under s b a

theorem localChains_of_inner (ih : ∀ c, Inner s c g → ChainAt s c p) :
    LocalChains s g p := by
  intro a b c l r o ac bc
  have cg := o.inner
  rcases ac with rfl | ac
  · exact .inr bc
  rcases bc with rfl | bc
  · exact .inl (.inr ac)
  exact ih c cg (l.descend ac cg) (r.descend bc cg)

private theorem LocalChains.side_order (h : LocalChains s g p)
    (ox : Outlet s g p x) (oa : Outlet s g p a) (ob : Outlet s g p b)
    (ax : Flank s d x a) (bx : ¬ Flank s d x b) : Flank s d b a := by
  have no : ¬ (Inner s x b ∧ Inner s a b) := fun k =>
    (h ox oa ob (.inr k.1) (.inr k.2)).elim ax.apart.1 ax.apart.2
  by_cases eq : b = x
  · exact eq.symm ▸ ax
  have ne : a ≠ b := fun e => bx (e ▸ ax)
  have one := s.laminar ne
  have two := s.laminar (Ne.symm eq)
  have oa' := s.ordered a
  have ob' := s.ordered b
  have ox' := s.ordered x
  cases d <;> simp only [Flank,wallAt,Inner,InsideTunnel,BelowTunnel,wallInterval,
    Bool.false_eq_true,↓reduceIte,Fin.lt_def] at one two no ax bx oa' ob' ox' ⊢ <;> omega

private theorem InteriorSegment.extend {b : Column w} {S : Finset (Column w)}
    (l : StrandEnd s g S p x) (r : StrandEnd s g S q y) (ne : p ≠ q)
    (ma : SideGroup s g S d a) (seg : InteriorSegment s g a b) : SideGroup s g S d b := by
  by_cases eq : a = b
  · exact eq ▸ ma
  have bg := seg b (by omega) (by omega)
  rcases lt_or_gt_of_ne ((Fin.val_injective).ne eq) with lt | lt
  · let i : Fin w.length := ⟨b.val-1,by omega⟩
    have h : InteriorSegment s g a i.castSucc := by
      intro c m n
      simp only [i,Fin.val_castSucc] at m n
      exact seg c (by omega) (by omega)
    have e : Ends i i.castSucc b := .inl ⟨rfl,Fin.ext (by simp [i]; omega)⟩
    exact SideGroup.step l r ne e (h.extend l r ne ma) bg
  · let i : Fin w.length := ⟨b.val,by omega⟩
    have h : InteriorSegment s g a i.succ := by
      intro c m n
      simp only [i,Fin.val_succ] at m n
      exact seg c (by omega) (by omega)
    have e : Ends i i.succ b := .inr ⟨rfl,Fin.ext rfl⟩
    exact SideGroup.step l r ne e (h.extend l r ne ma) bg
termination_by (b.val - a.val) + (a.val - b.val)
decreasing_by all_goals simp; omega

/-- With local chains on both pages the entire flank can be
gathered, including pieces with exits only on the opposite page. -/
theorem StrandEnd.gather (l : StrandEnd s g S p x) (r : StrandEnd s g S q y)
    (ne : p ≠ q) (loc : ∀ k, LocalChains s g k) (d : Bool) :
    Gather s g d (SideGroup s g S d) := by
  refine ⟨fun _ m => m.1,fun _ _ _ => SideGroup.step l r ne,?_⟩
  intro k a b oa ob ma nb
  have order {k x} (e : StrandEnd s g S k x) (oa : Outlet s g k a) (ob : Outlet s g k b) :
      Flank s d b a :=
    (loc _).side_order e.exit oa ob ((e.at_side oa).mp ma) (mt (e.at_side ob).mpr nb)
  obtain ⟨i,_,_,_⟩ := oa.link
  obtain ⟨j,_,_,_⟩ := l.exit.link
  obtain ⟨u,_,_,_⟩ := r.exit.link
  rcases show k = p ∨ k = q by omega with rfl | rfl
  · exact order l oa ob
  · exact order r oa ob

theorem StrandEnd.side_iff (h : StrandEnd s g S p x) (o : Outlet s g p a) :
    SideGroup s g S d a ↔ Flank s d x a := h.at_side o

/-- On either flank of a passage, the presence of an outlet on
the ray page forces a second passage on that same flank. -/
theorem FewestSplits.flank (minim : FewestSplits s)
    (ends : Ends j g v) (ray : (w.get j).switchWalls = true)
    (loc : LocalChains s g (j.val % 2))
    (l : StrandEnd s g S (j.val % 2) x) (r : StrandEnd s g S (1 - j.val % 2) y)
    (oa : Outlet s g (j.val % 2) a) (side : Flank s d x a) :
    ∃ u b, Outlet s g (j.val % 2) u ∧ Outlet s g (1 - j.val % 2) b ∧
      InteriorSegment s g u b ∧ Flank s d x u ∧ Flank s d y b := by
  let A := fun b => ∃ u, Outlet s g (j.val % 2) u ∧ Flank s d x u ∧ InteriorSegment s g u b
  have mem {u} (o : Outlet s g (j.val % 2) u) (f : Flank s d x u) : A u := by
    refine ⟨u,o,f,?_⟩
    intro b lo hi
    have eq : u = b := Fin.ext (by simp only [min_self,max_self] at lo hi; omega)
    exact eq ▸ o.inner
  have ne : j.val % 2 ≠ 1 - j.val % 2 := by omega
  have group ⦃b⦄ (m : A b) : SideGroup s g S d b := by
    obtain ⟨u,o,f,seg⟩ := m
    exact seg.extend l r ne ((l.at_side o).mpr f)
  by_contra no
  have stop {b} (m : A b) (o : Outlet s g (1 - j.val % 2) b) : False := by
    have f := (r.at_side o).mp (group m)
    obtain ⟨u,k,side,seg⟩ := m
    exact no ⟨u,b,k,o,seg,side,f⟩
  have gather : Gather s g d A := by
    refine ⟨fun _ m => (group m).1,?_,?_⟩
    · rintro i b c e ⟨u,k,f,seg⟩ cg
      exact ⟨u,k,f,seg.step e cg⟩
    · intro p b c ob oc mb nc
      by_cases eq : p = j.val % 2
      · subst p
        exact loc.side_order l.exit ob oc ((l.at_side ob).mp (group mb)) (fun h => nc (mem oc h))
      obtain ⟨i,_,m,_⟩ := ob.link
      have diff : p = 1 - j.val % 2 := by omega
      exact (stop mb (diff ▸ ob)).elim
  obtain ⟨i,b,c,e,mb,out,diff⟩ := gather.escape minim ends ray (mem oa side)
  exact stop mb ⟨(group mb).1,i,c,by omega,e,out⟩

theorem FewestSplits.second_passage (minim : FewestSplits s)
    (ends : Ends j g v) (ray : (w.get j).switchWalls = true)
    (loc : LocalChains s g (j.val % 2)) (bad : ¬ ChainAt s g (j.val % 2)) :
    ∃ x y u b, Outlet s g (j.val % 2) x ∧ Outlet s g (1 - j.val % 2) y ∧
      InteriorSegment s g x y ∧ Outlet s g (j.val % 2) u ∧ Outlet s g (1 - j.val % 2) b ∧
      InteriorSegment s g u b ∧ Separate s x u ∧ Separate s y b := by
  unfold ChainAt at bad
  push Not at bad
  obtain ⟨a,c,oa,oc,nac,nca⟩ := bad
  obtain ⟨x,y,ox,oy,seg⟩ := minim.through ends ray oa
  obtain ⟨S,l,r⟩ := strand_ends ox oy (by omega) seg
  have diff : ∃ a, Outlet s g (j.val % 2) a ∧ Separate s x a := by
    by_contra none
    have comp {z} (o : Outlet s g (j.val % 2) z) : Under s x z ∨ Under s z x :=
      or_iff_not_imp_left.mpr fun nx => by_contra fun nz => none ⟨z,o,nx,nz⟩
    have apart : Separate s a c := ⟨nac,nca⟩
    rcases comp oa with xa | ax <;> rcases comp oc with xc | cx
    · exact apart.out xa xc
    · exact nca (cx.trans xa)
    · exact nac (ax.trans xc)
    · exact (loc oa oc ox ax cx).elim nac nca
  obtain ⟨t,o,sep⟩ := diff
  obtain ⟨d,f⟩ := sep.flank
  obtain ⟨u,b,ou,ob,s',fu,fb⟩ := minim.flank ends ray loc l r o f
  exact ⟨x,y,u,b,ox,oy,seg,ou,ob,s',fu.apart,fb.apart⟩

end MapFolding.RayDiagram.Sweep.Packed
