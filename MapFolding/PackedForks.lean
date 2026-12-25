import MapFolding.PackedTiles
import MapFolding.PackedForest

/-! Separate the obstruction at a ray from the tests at turns and
unmatched ends. An exit on a page where the enclosing tunnel meets
a ray must split across that very ray. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g : Column w} {i j : Fin w.length} {d f : Bool}
    {y : WordPoint w → Nat}

variable {k : Fin w.length} {p : Nat}

structure Outlet (s : TunnelWallOrder first w.get) (g : Column w)
    (p : Nat) (a : Column w) : Prop where
  inner : Inner s a g
  link : ∃ (i : Fin w.length), ∃ b, i.val % 2 = p ∧ Ends i a b ∧ ¬ Inner s b g

def IncidentRay (g : Column w) (p : Nat) :=
  ∃ j : Fin w.length, j.val % 2 = p ∧ (w.get j).switchWalls = true ∧
    ∃ v, Ends j g v

def ForkFree (s : TunnelWallOrder first w.get) :=
  ∀ ⦃i k j⦄, Split s i j → Split s k j → i ≠ k → Split s i k ∨ Split s k i

def ChainAt (s : TunnelWallOrder first w.get) (g : Column w) (p : Nat) :=
  ∀ ⦃a b⦄, Outlet s g p a → Outlet s g p b → Under s a b ∨ Under s b a

theorem Outlet.split (o : Outlet s g p a) (page : j.val % 2 = p)
    (ray : (w.get j).switchWalls = true) (e : Ends j g v) :
    ∃ i b, Ends i a b ∧ Split s i j ∧ ¬ Inner s b g := by
  obtain ⟨i,b,m,h,out⟩ := o.link
  have sep := e.ray_apart ray s
  have l : Departure s g j g v := ⟨e,.inl rfl,sep.2⟩
  have r : Departure s g i a b := by
    refine ⟨h,.inr o.inner,?_⟩
    rintro (eq | sub)
    · have ne : i ≠ j := by
        rintro rfl
        exact (h.ray_apart ray s).1 (.inr (eq.symm ▸ o.inner))
      exact ne (e.reverse.unique (page.trans m.symm) (eq ▸ h.reverse.imp And.left And.left))
    · exact out sub
  have bv := l.follows r ray (page.trans m.symm) (.inr o.inner)
  have ri := h.is_ray (sep.sub (.inr o.inner) bv)
  have hit : Inner s i.castSucc g ∨ Inner s i.succ g := by
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl o.inner
    · exact .inr o.inner
  refine ⟨i,b,h,(split_or_same e ri ray (m.trans page.symm) hit).resolve_right ?_,out⟩
  rintro ⟨x,y⟩
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact out y
  · exact out x

theorem split_compare (h : Split s i k) (l : Ends i a b) (r : Ends k u v)
    (ag : Inner s a g) (ug : Inner s u g) (out : ¬ Inner s v g) : Inner s a u := by
  have either : Inner s a u ∨ Inner s a v := by
    rcases l with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases h.2.2.2 with ⟨x,y⟩ | ⟨x,y⟩ <;>
      first | exact .inl x | exact .inl y | exact .inr x | exact .inr y
  rcases either with au | av
  · exact au
  have sep := r.ray_apart h.2.1 s
  rcases Under.compare (.inr ag) (.inr av) with gv | vg
  · exact (sep.1 (.inr (gv.outer ug))).elim
  · exact (out (vg.resolve_left (fun eq => sep.1 (.inr (eq.symm ▸ ug))))).elim

def LinearBelow (s : TunnelWallOrder first w.get) (j : Fin w.length) :=
  ∀ ⦃i k⦄, Split s i j → Split s k j → i ≠ k → Split s i k ∨ Split s k i

theorem LinearBelow.chain (h : LinearBelow s j) (page : j.val % 2 = p)
    (ray : (w.get j).switchWalls = true) (e : Ends j g v) : ChainAt s g p := by
  intro a u l r
  obtain ⟨i,b,ab,ij,out⟩ := l.split page ray e
  obtain ⟨k,c,uc,kj,out'⟩ := r.split page ray e
  by_cases ne : i = k
  · subst k
    rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases uc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact .inl (.inl rfl) | exact (out r.inner).elim
  exact (h ij kj ne).imp (fun z => .inr (split_compare z ab uc l.inner r.inner out'))
    (fun z => .inr (split_compare z uc ab r.inner l.inner out))

theorem ForkFree.chain (h : ForkFree s) (inc : IncidentRay g p) : ChainAt s g p := by
  obtain ⟨j,page,ray,v,e⟩ := inc
  exact LinearBelow.chain (j := j) (fun _ _ l r => h l r) page ray e

theorem ChainAt.linear (levels : BoundaryLevels s)
    (chain : ∀ g p, ChainAt s g p) : LinearPorts s := by
  rintro g d a u ⟨ag,i,b,h,m,out⟩ ⟨ug,j,v,k,n,out'⟩ ne
  have x := edge_page m
  have y := edge_page n
  rw [levels h ag out] at x
  rw [levels k ug out'] at y
  have page : j.val % 2 = i.val % 2 := by cases d <;> simp at x y <;> omega
  exact (chain g _ ⟨ag,i,b,rfl,h,out⟩ ⟨ug,j,v,page,k,out'⟩).imp
    (fun l => l.resolve_left ne) (fun r => r.resolve_left ne.symm)

theorem Spans.chainAt (h : Spans s y) (g : Column w) (p : Nat) : ChainAt s g p := by
  rintro a u ⟨ag,i,b,m,e,out⟩ ⟨ug,j,v,n,k,out'⟩
  obtain ⟨d,l⟩ := e.side
  obtain ⟨f,r⟩ := k.side
  have x := edge_page l
  have z := edge_page r
  rw [h.boundaryLevels e ag out] at x
  rw [h.boundaryLevels k ug out'] at z
  have eq : d = f := by
    cases d <;> cases f <;> simp only [Bool.false_eq_true,↓reduceIte] at x z <;>
      first | rfl | omega
  subst f
  by_cases same : a = u
  · exact .inl (.inl same)
  exact (h.horizontal.linear (g := g) (d := d) ⟨ag,i,b,e,l,out⟩
    ⟨ug,j,v,k,r,out'⟩ same).imp Or.inr Or.inr

/-- Local tests left over after excluding forks. On pages with a ray at g
only the fork test is needed for nesting. The level test need only consider
outlets that are comparable with all other outlets on the page. -/
structure Residual (s : TunnelWallOrder first w.get) : Prop where
  unpaired : ∀ g p, ¬ IncidentRay g p → ChainAt s g p
  levels : ∀ ⦃g p a⦄, Outlet s g p a →
    (∀ b, Outlet s g p b → Under s a b ∨ Under s b a) → level w a = level w g

theorem spans_iff_forks (s : TunnelWallOrder false w.get) :
    Spans s (walk s) ↔ ForkFree s ∧ Residual s := by
  constructor
  · intro h
    refine ⟨fun _ _ _ => h.no_fork,fun g p _ => h.chainAt g p,?_⟩
    rintro g p a ⟨ag,i,b,_,e,out⟩ _
    exact h.boundaryLevels e ag out
  · rintro ⟨free,r⟩
    have chain (g p) : ChainAt s g p := by
      by_cases inc : IncidentRay g p
      · exact free.chain inc
      · exact r.unpaired g p inc
    have lev : BoundaryLevels s := by
      intro i a b g e ag out
      have o : Outlet s g (i.val % 2) a := ⟨ag,i,b,rfl,e,out⟩
      exact r.levels o (fun _ t => chain _ _ o t)
    exact (spans_iff_ports s).mpr ⟨ChainAt.linear lev chain,lev⟩

/-- Two separate sufficient hypotheses. The first uses only minimal
nesting. The second only needs to repair a split fork. -/
theorem solveAssignment_complete_of_forks
    (ordinary : ∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      ∀ s : TunnelWallOrder false w.get, (∀ t : TunnelWallOrder false w.get, nesting s ≤ nesting t) →
        Residual s)
    (repair : ∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      ∀ s : TunnelWallOrder false w.get, (∀ t : TunnelWallOrder false w.get, nesting s ≤ nesting t) →
        ¬ ForkFree s → Improvement s)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_best ?_ mv folded
  intro w start finish east west s best
  refine (spans_iff_forks s).mpr ⟨?_,ordinary w start finish east west s best.primary⟩
  by_contra fork
  exact (repair w start finish east west s best.primary fork).not_best best

end MapFolding.RayDiagram.Sweep.Packed
