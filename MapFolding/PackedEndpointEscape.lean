import MapFolding.PackedFacingPassages

/-! Exclude terminal split rays at either end of the word. Use
the entire closed interval including the two walls of the tunnel. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {p q : Nat}

private theorem branch_interval (s : TunnelWallOrder first w.get) (x a : Column w) (d : Bool) :
    (wallAt s false x ≤ wallAt s d a ∧ wallAt s d a < wallAt s true x + 1) ↔ Under s a x := by
  constructor
  · intro h
    by_cases eq : a = x
    · exact .inl eq
    have nl : wallAt s false x ≠ wallAt s d a := fun k =>
      eq (congrArg Prod.snd (s.distinct (Fin.ext k))).symm
    have nr : wallAt s d a ≠ wallAt s true x := fun k =>
      eq (congrArg Prod.snd (s.distinct (Fin.ext k)))
    have dis := s.laminar eq
    have oa := s.ordered a
    right
    cases d <;> simp only [Inner,BelowTunnel,InsideTunnel,wallInterval,wallAt,Fin.lt_def]
      at dis oa nl nr h ⊢ <;> omega
  · intro h
    exact ⟨(h.bounds d).1,Nat.lt_succ_of_le (h.bounds d).2⟩

/-- Every outlet across a ray has a departure on the opposite
page somewhere in its subtree, possibly at the outlet itself. -/
theorem Outlet.opposite_departure (o : Outlet s g (j.val % 2) x)
    (e : Ends j g v) (ray : (w.get j).switchWalls = true) (minim : FewestSplits s) :
    ∃ k a b, Departure s x k a b ∧ k.val % 2 ≠ j.val % 2 := by
  obtain ⟨i,y,l,ij,oy⟩ := o.partner e ray
  have sep := e.ray_apart ray s
  have dep : Departure s x i x y := ⟨l,.inl rfl,(l.ray_apart ij.1 s).symm.1⟩
  by_contra no
  have packet : Packet s (fun a => Under s a x) j g v := by
    refine ⟨e,ray,fun _ ax => ax.inner o.inner,?_⟩
    intro k a b r ax nb
    have step : Departure s x k a b := ⟨r,ax,nb⟩
    have m : k.val % 2 = j.val % 2 := by_contra fun diff => no ⟨k,a,b,step,diff⟩
    have by' := dep.follows step ij.1 (ij.2.2.1.trans m.symm) ax
    exact ⟨m,fun bg => sep.out (.inr bg) (.inr (by'.inner oy.inner))⟩
  obtain ⟨z,lt⟩ := packet.improve (a := x) (.inl rfl) o.inner.1
    (Nat.succ_le_of_lt o.inner.2) (branch_interval s x)
  exact (minim z).not_gt lt

theorem TerminalRay.loose_leaf (h : TerminalRay s i) (red : ReducedNesting s)
    (l : Ends i x y) (loose : Loose s x (1 - i.val % 2)) : Leaf s x := by
  intro a ax
  obtain ⟨b,o⟩ := loose.opposite (by omega) red ax
  obtain ⟨k,_,_,sp,_⟩ := o.split (j := i) (by omega) h.1 l
  exact h.2 k sp

theorem TerminalRay.internal (h : TerminalRay s i) (minim : FewestSplits s)
    (red : ReducedNesting s) (ij : Split s i j) (l : Ends i x y) :
    0 < x.val ∧ x.val < w.length := by
  by_contra edge
  have unique {k a} (r : Ends k x a) : k = i := by
    apply Fin.ext
    rcases l with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rcases r with ⟨m,_⟩ | ⟨m,_⟩ <;>
      have eq := congrArg Fin.val m <;> simp only [Fin.val_succ,Fin.val_castSucc] at eq edge <;> omega
  have leaf := h.loose_leaf red l (fun _ _ r m => by have := unique r; exfalso; omega)
  have ex : ∃ g v, Ends j g v ∧ Inner s x g := by
    rcases l with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rcases ij.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩
    all_goals first | exact ⟨_,_,.inl ⟨rfl,rfl⟩,a⟩ | exact ⟨_,_,.inr ⟨rfl,rfl⟩,a⟩ |
      exact ⟨_,_,.inl ⟨rfl,rfl⟩,b⟩ | exact ⟨_,_,.inr ⟨rfl,rfl⟩,b⟩
  obtain ⟨g,v,e,xg⟩ := ex
  have out : ¬ Inner s y g := by
    have both := ij.not_both (e.imp And.left And.left)
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact both xg
    · exact fun yg => both yg xg
  have o : Outlet s g (j.val % 2) x := ⟨xg,i,y,ij.2.2.1,l,out⟩
  obtain ⟨k,a,b,dep,diff⟩ := o.opposite_departure e ij.2.1 minim
  have eq := dep.inside.resolve_right (leaf a)
  subst a
  exact diff ((congrArg (fun k : Fin w.length => k.val % 2) (unique dep.ends)).trans ij.2.2.1)

theorem TerminalRay.not_end (h : TerminalRay s i) (minim : FewestSplits s)
    (red : ReducedNesting s) (ij : Split s i j) : 0 < i.val ∧ i.val + 1 < w.length :=
  ⟨(h.internal minim red ij (.inl ⟨rfl,rfl⟩)).1,(h.internal minim red ij (.inr ⟨rfl,rfl⟩)).2⟩

/-- A terminal descendant cannot have a word step straight back
to either endpoint of a deepest fork. A ray would still be in the
terminal run. A turn would force all opposite exits into one leaf. -/
theorem TerminalRay.no_link (h : TerminalRay s i) (minim : FewestSplits s)
    (red : ReducedNesting s) (ij : Split s i j) (deep : DeepFork s j)
    (l : Ends i x y) (e : Ends j g v) (step : Ends k x g) : False := by
  have side : Inner s x g ∨ Inner s x v := by
    rcases l with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases ij.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩ <;> first | exact .inl a | exact .inl b | exact .inr a | exact .inr b
  have dist : x ≠ v := by
    rintro rfl
    exact side.elim (fun xg => (e.ray_apart deep.ray s).2 (.inr xg)) (fun xv => xv.asymm xv)
  have ne : k ≠ j := by
    rintro rfl
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases step with ⟨rfl,diff⟩ | ⟨rfl,diff⟩ <;>
      contradiction
  have m : k.val % 2 ≠ j.val % 2 := fun eq =>
    ne (e.reverse.unique eq.symm (step.reverse.imp And.left And.left))
  have page : k.val % 2 = 1 - i.val % 2 := by have := ij.2.2.1; omega
  by_cases r : (w.get k).switchWalls = true
  · have leaf := h.leaf minim l step (by have := ij.2.2.1; omega) r
    apply deep.next minim e step.reverse ne.symm r
    exact ChainAt.linearBelow (s := s) (g := x) (fun _ _ o => (leaf _ o.inner).elim) step
  have turn : (w.get k).switchWalls = false := Bool.eq_false_iff.mpr r
  have xg : Inner s x g := by
    rcases side with xg | xv
    · exact xg
    exact ((step.turn_inner turn s).elim
      (fun xg => (e.ray_apart deep.ray s).out (.inr xg) (.inr xv))
      (fun gx => (e.ray_apart deep.ray s).1 (.inr (gx.trans xv)))).elim
  have loose : Loose s x (1 - i.val % 2) := by
    intro a b ab eq
    have same := step.reverse.unique (page.trans eq.symm) (ab.imp And.left And.left)
    subst a
    have bg : b = g := by
      rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases ab with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;>
        first | rfl | (have := congrArg Fin.val u; simp at this)
    exact bg.symm ▸ xg
  have leaf := h.loose_leaf red l loose
  have chain : ChainAt s x (1-j.val % 2) := fun _ _ o => (leaf _ o.inner).elim
  exact (deep.passages minim e).opposite
    (chain.lift xg fun _ o => o.under_turn step.reverse (by omega) xg)

theorem TerminalRay.spacing (h : TerminalRay s i) (minim : FewestSplits s)
    (red : ReducedNesting s) (ij : Split s i j) (deep : DeepFork s j) :
    i.val + 4 ≤ j.val ∨ j.val + 4 ≤ i.val := by
  have page := ij.2.2.1
  have diff : i.val ≠ j.val := fun eq => Split.irrefl ((Fin.ext eq : i = j) ▸ ij)
  by_contra no
  rcases show i.val + 2 = j.val ∨ j.val + 2 = i.val by omega with eq | eq
  · let k : Fin w.length := ⟨i.val+1,by omega⟩
    exact h.no_link minim red ij deep (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)
      (k := k) (.inl ⟨rfl,Fin.ext (by simp [k]; omega)⟩)
  · let k : Fin w.length := ⟨j.val+1,by omega⟩
    exact h.no_link minim red ij deep (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
      (k := k) (.inr ⟨Fin.ext (by simp [k]; omega),rfl⟩)

/-- A word-only test for a possible terminal descendant of j. -/
def CandidateTerminal (w : List Junction) (j i : Fin w.length) :=
  (w.get i).switchWalls = true ∧ i.val % 2 = j.val % 2 ∧ 0 < i.val ∧
  i.val + 1 < w.length ∧ (i.val + 4 ≤ j.val ∨ j.val + 4 ≤ i.val) ∧ i ∉ rayBlock w j

def ForkPattern (w : List Junction) :=
  ∃ j i k : Fin w.length, (w.get j).switchWalls = true ∧ i ≠ k ∧
    CandidateTerminal w j i ∧ CandidateTerminal w j k

instance (w : List Junction) : Decidable (ForkPattern w) := by
  unfold ForkPattern CandidateTerminal
  infer_instance

theorem TerminalRay.candidate (h : TerminalRay s i) (minim : FewestSplits s)
    (red : ReducedNesting s) (ij : Split s i j) (deep : DeepFork s j) :
    CandidateTerminal w j i := by
  have edge := h.not_end minim red ij
  refine ⟨h.1,ij.2.2.1,edge.1,edge.2,h.spacing minim red ij deep,?_⟩
  intro m
  apply (h.along (j := j) minim ?_).2 i ij
  intro a lo hi
  exact (Finset.mem_filter.mp m).2 a (by omega) (by omega)

theorem DeepFork.pattern (h : DeepFork s j) (minim : FewestSplits s)
    (red : ReducedNesting s) : ForkPattern w := by
  by_contra no
  apply h.fork
  intro i k ij kj diff
  by_contra apart
  obtain ⟨a,ma,aj,ta⟩ := terminal_below ij
  obtain ⟨b,mb,bj,tb⟩ := terminal_below kj
  have ne : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (disjoint_subtrees diff apart) ma mb
  exact no ⟨j,a,b,h.ray,ne,ta.candidate minim red aj h,tb.candidate minim red bj h⟩

theorem ForkPattern.length (h : ForkPattern w) : 8 ≤ w.length := by
  obtain ⟨j,i,k,_,ne,⟨_,m,l,r,d,_⟩,⟨_,n,u,v,e,_⟩⟩ := h
  have diff := (Fin.val_injective).ne ne
  omega

theorem exists_free_of_no_pattern (old : TunnelWallOrder first w.get) (no : ¬ ForkPattern w) :
    ∃ s : TunnelWallOrder first w.get, ForkFree s := by
  obtain ⟨s,minim,small⟩ := minimum_exists old
  refine ⟨s,?_⟩
  by_contra bad
  obtain ⟨_,h⟩ := deepFork_exists bad
  exact no (h.pattern minim small.reduced)

open List in
theorem solveWordCached_of_no_pattern (old : TunnelWallOrder false w.get)
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [.east,.west] <:+: w) (no : ¬ ForkPattern w) :
    solveWordCached w = true := by
  obtain ⟨_,span⟩ := (exists_spans_iff_exists_forkFree head tail noEW).mpr
    (exists_free_of_no_pattern old no)
  exact span.solve

open List in
theorem solveWordCached_of_short (old : TunnelWallOrder false w.get)
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [.east,.west] <:+: w) (short : w.length < 8) :
    solveWordCached w = true :=
  solveWordCached_of_no_pattern old head tail noEW (fun h => short.not_ge h.length)

end MapFolding.RayDiagram.Sweep.Packed
