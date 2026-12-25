import MapFolding.PackedFlanks
import MapFolding.PackedTerminalFork

/-! Each side of a deepest split fork carries disjoint passages.
Consequently a fork forces incomparable exits at both ends of
both tunnels, including on the other page. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {e : Swap w} {t : Nat} {A : Column w → Prop}

variable {p : Nat}

theorem ChainAt.linearBelow (h : ChainAt s g (j.val % 2)) (e : Ends j g v) :
    LinearBelow s j := by
  have get {i} (sp : Split s i j) :
      ∃ a b, Ends i a b ∧ Outlet s g (j.val % 2) a := by
    have no := sp.not_both (e.imp And.left And.left)
    rcases sp.one_in e with l | r
    · exact ⟨_,_,.inl ⟨rfl,rfl⟩,l,i,i.succ,sp.2.2.1,.inl ⟨rfl,rfl⟩,no l⟩
    · exact ⟨_,_,.inr ⟨rfl,rfl⟩,r,i,i.castSucc,sp.2.2.1,.inr ⟨rfl,rfl⟩,fun m => no m r⟩
  intro i k ij kj ne
  obtain ⟨a,b,l,oa⟩ := get ij
  obtain ⟨x,y,r,ox⟩ := get kj
  have diff : a ≠ x := by
    rintro rfl
    exact ne (r.reverse.unique (kj.2.2.1.trans ij.2.2.1.symm) (l.imp And.left And.left))
  rcases h oa ox with ax | xa
  · left
    by_contra no
    apply ij.separate kj no r
    rcases l with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl (ax.resolve_left diff)
    · exact .inr (ax.resolve_left diff)
  · right
    by_contra no
    apply kj.separate ij no l
    rcases r with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl (xa.resolve_left diff.symm)
    · exact .inr (xa.resolve_left diff.symm)

structure DeepFork (s : TunnelWallOrder first w.get) (j : Fin w.length) : Prop where
  fork : ¬ LinearBelow s j
  below : ∀ ⦃i⦄, Split s i j → LinearBelow s i

theorem deepFork_exists (bad : ¬ ForkFree s) : ∃ j, DeepFork s j := by
  classical
  let F := Finset.univ.filter fun j => ¬ LinearBelow s j
  have ne : F.Nonempty := by
    by_contra empty
    apply bad
    intro i k j ij kj diff
    have lin : LinearBelow s j := by_contra fun n =>
      empty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
    exact lin ij kj diff
  let score (i : Fin w.length) := depth s i.castSucc + depth s i.succ
  obtain ⟨j,m,best⟩ := Finset.exists_max_image F score ne
  refine ⟨j,(Finset.mem_filter.mp m).2,?_⟩
  intro i ij
  by_contra no
  apply (best i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)).not_gt
  unfold score
  rcases ij.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩
  · exact Nat.add_lt_add (depth_lt l) (depth_lt r)
  · rw [Nat.add_comm (depth s j.castSucc)]
    exact Nat.add_lt_add (depth_lt l) (depth_lt r)

theorem DeepFork.ray (h : DeepFork s j) : (w.get j).switchWalls = true := by
  by_contra no
  exact h.fork fun _ _ a => (no a.2.1).elim

theorem DeepFork.localChains (h : DeepFork s j) (e : Ends j g v) :
    LocalChains s g (j.val % 2) := by
  intro a b c l r o ac bc
  obtain ⟨i,u,k,ij,_⟩ := o.split rfl h.ray e
  have chain := (h.below ij).chain ij.2.2.1 ij.1 k
  rcases ac with rfl | ac
  · exact .inr bc
  rcases bc with rfl | bc
  · exact .inl (.inr ac)
  exact chain (l.descend ac o.inner) (r.descend bc o.inner)

def TwoPassages (s : TunnelWallOrder first w.get) (g : Column w) (p : Nat) :=
  ∃ x y u b, Outlet s g p x ∧ Outlet s g (1 - p) y ∧
    InteriorSegment s g x y ∧ Outlet s g p u ∧ Outlet s g (1 - p) b ∧
    InteriorSegment s g u b ∧ Separate s x u ∧ Separate s y b

theorem DeepFork.passages (h : DeepFork s j) (minim : FewestSplits s) (e : Ends j g v) :
    TwoPassages s g (j.val % 2) :=
  minim.second_passage e h.ray (h.localChains e) fun chain => h.fork (chain.linearBelow e)

theorem TwoPassages.opposite (h : TwoPassages s g p) : ¬ ChainAt s g (1-p) := by
  obtain ⟨_,_,_,_,_,a,_,_,b,_,_,sep⟩ := h
  exact fun chain => (chain a b).elim sep.1 sep.2

/-- A neighbouring ray must itself have a fork. -/
theorem DeepFork.next (h : DeepFork s j) (minim : FewestSplits s)
    (e : Ends j g v) (l : Ends i g u) (ne : j ≠ i) (ray : (w.get i).switchWalls = true) :
    ¬ LinearBelow s i := by
  intro lin
  have diff : j.val % 2 ≠ i.val % 2 :=
    fun eq => ne (e.reverse.unique eq (l.imp And.left And.left)).symm
  exact (h.passages minim e).opposite (lin.chain (by omega) ray l)

/-- Two passages with distinct starting outlets on the same page
are disjoint even as intervals of column indices. -/
theorem passage_disjoint (l : Outlet s g p x) (r : Outlet s g (1-p) y)
    (seg : InteriorSegment s g x y)
    (l' : Outlet s g p u) (r' : Outlet s g (1-p) b)
    (seg' : InteriorSegment s g u b) (ne : x ≠ u) :
    max x.val y.val < min u.val b.val ∨ max u.val b.val < min x.val y.val := by
  have bounds {x y} (l : Outlet s g p x) (r : Outlet s g (1-p) y)
      (seg : InteriorSegment s g x y) :
      (∀ z : Column w, min x.val y.val ≤ z.val → z.val ≤ max x.val y.val → Inner s z g) ∧
      (∀ z : Column w, Inner s z g → z.val + 1 ≠ min x.val y.val ∧
        z.val ≠ max x.val y.val + 1) ∧
      (x.val = min x.val y.val ↔ (min x.val y.val - 1) % 2 = p ∨ x = y) := by
    obtain ⟨i,a,m,e,out⟩ := l.link
    obtain ⟨j,c,n,f,out'⟩ := r.link
    have diff : i.val ≠ j.val := by omega
    have off : a.val < min x.val y.val ∨ max x.val y.val < a.val := by
      by_contra no
      exact out (seg a (by omega) (by omega))
    have off' : c.val < min x.val y.val ∨ max x.val y.val < c.val := by
      by_contra no
      exact out' (seg c (by omega) (by omega))
    have l : (a.val = i.val ∧ x.val = i.val+1) ∨ (x.val = i.val ∧ a.val = i.val+1) := by
      rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have r : (c.val = j.val ∧ y.val = j.val+1) ∨ (y.val = j.val ∧ c.val = j.val+1) := by
      rcases f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    refine ⟨seg,?_,?_⟩
    · intro z zg
      have az : a.val ≠ z.val := fun eq => out ((Fin.ext eq : a = z).symm ▸ zg)
      have cz : c.val ≠ z.val := fun eq => out' ((Fin.ext eq : c = z).symm ▸ zg)
      omega
    · rw [Fin.ext_iff]
      omega
  obtain ⟨_,edge,eq⟩ := bounds l r seg
  obtain ⟨_,edge',eq'⟩ := bounds l' r' seg'
  have left {x y u b : Column w} (seg : InteriorSegment s g x y)
      (edge : ∀ z : Column w, Inner s z g → z.val + 1 ≠ min u.val b.val ∧
        z.val ≠ max u.val b.val + 1)
      (overlap : min u.val b.val ≤ max x.val y.val) :
      min u.val b.val ≤ min x.val y.val := by
    by_contra no
    let z : Column w := ⟨min u.val b.val - 1,by omega⟩
    exact (edge z (seg z (by dsimp [z]; omega) (by dsimp [z]; omega))).1 (by dsimp [z]; omega)
  have right {x y u b : Column w} (seg : InteriorSegment s g x y)
      (edge : ∀ z : Column w, Inner s z g → z.val + 1 ≠ min u.val b.val ∧
        z.val ≠ max u.val b.val + 1)
      (overlap : min x.val y.val ≤ max u.val b.val) :
      max x.val y.val ≤ max u.val b.val := by
    by_contra no
    let z : Column w := ⟨max u.val b.val + 1,by omega⟩
    exact (edge z (seg z (by dsimp [z]; omega) (by dsimp [z]; omega))).2 rfl
  by_contra no
  have ll := left seg edge' (by omega)
  have rr := left seg' edge (by omega)
  have lo := right seg edge' (by omega)
  have hi := right seg' edge (by omega)
  apply ne
  rw [Fin.ext_iff]
  rw [Fin.ext_iff] at eq eq'
  omega

open List in
/-- It suffices to repair stacks with a deepest fork carrying two
passages on each side. The new stack may have arbitrary nesting. -/
theorem solveAssignment_complete_of_passages
    (repair : ∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → ¬ [.east,.west] <:+: w →
      ∀ s : TunnelWallOrder false w.get, ∀ j : Fin w.length, DeepFork s j →
        TwoPassages s j.castSucc (j.val % 2) →
        TwoPassages s j.succ (j.val % 2) →
        ∃ t : TunnelWallOrder false w.get, splits t < splits s)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_no_forks ?_ mv folded
  intro w head tail noEW old
  obtain ⟨s,minim⟩ := fewestSplits_exists old
  refine ⟨s,?_⟩
  by_contra bad
  obtain ⟨j,h⟩ := deepFork_exists bad
  obtain ⟨t,lt⟩ := repair w head tail noEW s j h (h.passages minim (.inl ⟨rfl,rfl⟩))
    (h.passages minim (.inr ⟨rfl,rfl⟩))
  exact (minim t).not_gt lt

end MapFolding.RayDiagram.Sweep.Packed
