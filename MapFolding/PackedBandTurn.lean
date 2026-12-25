import MapFolding.PackedBandPropagation
import MapFolding.PackedBandRegion
import MapFolding.PackedVisitLimits

/-! A turn at the end of a visit from a deepest fork forces an
excursion outside the enclosing tunnel. At an outermost tunnel
this would contradict the separation of split intervals. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k m l : Fin w.length} {B : Column w → Prop}
    {a b c x y u v : Column w}
    {g z o : Column w} {n : Fin w.length} {r : Column w → Column w}

theorem BandChild.above_turn (h : BandChild s B l b m v) (band : WallBand s B)
    (pair : BandGate B m v) (em : Ends m v g) (vg : Inner s v g)
    (el : Ends l b o) (no : ¬ B o) : ¬ Under s o g := by
  have ne : l ≠ m := by
    rintro rfl
    obtain rfl := h.1.unique_col pair
    exact h.2.2.asymm h.2.2
  exact outer_turn_exit_not_under em vg el ne h.2.1 h.2.2
    (fun ov => no (band.under pair.mem (.inr ov)))

theorem DeepFork.band_turn_apart (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B) (h : BandPair B j m y v)
    (em : Ends m v g) (vg : Inner s v g) (xg : Under s x g) : BandApart s j y m v := by
  have nx := h.left.not_mem_other ej
  have side := h.left.onFlank band ej fork.ray
  intro pg
  have diff := h.left.distinct h.right h.ne pg
  constructor
  · intro sub
    have hy : BandChild s B j y m v := ⟨h.left,pg,sub.resolve_left diff⟩
    exact hy.above_turn band h.right em vg ej.reverse nx xg
  · exact fun sub => fork.not_band_child minim ej band nx side h
      ⟨pg.symm,sub.resolve_left diff.symm⟩

/-- Every split below the gate is reached without leaving the given
tunnel. This includes both ends of each splitting step. -/
def CoversSplits (s : TunnelWallOrder first w.get) (g : Column w) (j : Fin w.length)
    (y : Column w) : Prop :=
  ∀ ⦃k a u⦄, Split s k j → Ends k a u → InRegionSegment (fun c => Under s c g) a y

theorem Forest.coversSplits (F : Forest s r) (minim : FewestSplits s)
    (ej : Ends j x y) : CoversSplits s (r y) j y := by
  intro k a u kj ek c lo hi
  have rc : r c = r y := F.split_ends_segment minim kj ek ej c lo hi
  exact rc ▸ F.under c

theorem DeepFork.common_root (fork : DeepFork s j) (minim : FewestSplits s)
    (F : Forest s r) (ej : Ends j x y) : r x = r y := by
  obtain ⟨_,kj⟩ := fork.has_split
  by_contra ne
  have cr : RootCrossing r j := by
    rcases ej with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne
    · exact Ne.symm ne
  exact F.crossing_unspanned minim cr ⟨_,_,kj,by unfold Straddles; omega⟩

/-- If all the split contacts can be reached from the fork within
the tunnel, a visit cannot return directly to its enclosing column. -/
theorem DeepFork.no_covered_turn (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B) (h : BandPair B j m y v)
    (em : Ends m v g) (sub : ∀ ⦃c⦄, B c → Inner s c g)
    (xg : Under s x g) (cov : CoversSplits s g j y) : False := by
  have vg := sub h.right.mem
  have ap := fork.band_turn_apart minim ej band h em vg xg
  obtain ⟨k,a,l,b,i,c,n,z,ca,pair,cb,cc,other,cz,_,bz⟩ :=
    fork.band_passages minim ej band (h.left.not_mem_other ej)
      (h.left.onFlank band ej fork.ray) h ap
  have link {i n a b} (child : BandChild s B i a j y) (p : BandPair B i n a b) :
      InRegionSegment (fun c => Under s c g) b g := by
    obtain ⟨o,ei,no⟩ := child.1.exit
    have ij := (child.split_ends ej fork.ray band h.left.mem ei.reverse no).1
    exact bandPair_under_segment p h em sub (cov ij ei)
  obtain ⟨o,el,no⟩ := cb.1.exit
  obtain ⟨u,en,nu⟩ := cz.1.exit
  have ne : l ≠ n := fun eq => by
    subst n
    exact bz.ne (cb.1.unique_col cz.1)
  exact same_page_visit_not_separate el en ne (cb.2.1.trans cz.2.1.symm)
    (cb.above_turn band h.right em vg el no) (cz.above_turn band h.right em vg en nu)
    (link ca pair) (link cc other) bz

/-- At the children of an outermost tunnel a deepest fork must
continue through a second branching ray. -/
theorem DeepFork.root_child_next (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (F : Forest s r) (child : ChildOf s c (r y))
    (h : BandPair (fun a => Under s a c) j m y v) :
    (w.get m).switchWalls = true ∧ ¬ LinearBelow s m ∧ ¬ Split s m j := by
  have band := wallBand_under s c
  have nx := h.left.not_mem_other ej
  have flank := h.left.onFlank band ej fork.ray
  obtain ⟨u,em,nu⟩ := h.right.exit
  have sub : ∀ ⦃a⦄, Under s a c → Inner s a (r y) := fun _ ac => ac.inner child.1
  have ray : (w.get m).switchWalls = true := by
    cases e : (w.get m).switchWalls with
    | true => rfl
    | false =>
      have vu := h.right.turn_inner band em e
      have cu : Inner s c u := by
        have comp := (show Under s v c from h.right.mem).compare (.inr vu)
        exact (comp.resolve_right nu).resolve_left (fun eq => nu (.inl eq.symm))
      have ug := h.right.turn_under_root F (F.fixed y) sub em e
      have eq := ug.resolve_right (child.2 u cu)
      have xg : Under s x (r y) := by rw [← fork.common_root minim F ej]; exact F.under x
      exact (fork.no_covered_turn minim ej band h (eq ▸ em) sub xg (F.coversSplits minim ej)).elim
  refine ⟨ray, fork.band_next minim ej band nx flank h ray, ?_⟩
  intro mj
  have vy := mj.one_in ej.reverse
  have inner : Inner s v y := by
    have out : ¬ Inner s u y := fun uy => nu (band.under h.left.mem (.inr uy))
    rcases em with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact vy.resolve_right out
    · exact vy.resolve_left out
  exact fork.not_band_child minim ej band nx flank h ⟨mj.2.2.1,inner⟩

end MapFolding.RayDiagram.Sweep.Packed
