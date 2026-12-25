import MapFolding.PackedChildBands
import MapFolding.PackedBandBranch

/-! A step between the two sides of a cut in the strict interior of a column
has the same ancestors at either gate. These are precisely its split
ancestors, and all of them cross the cut. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {g x y u v : Column w} {B : Bool → Column w → Prop}
    {d : Bool} {i j k : Fin w.length}

def InsideStep (B : Bool → Column w → Prop) (j : Fin w.length) : Prop :=
  ∃ d, B d j.castSucc ∧ B (!d) j.succ

theorem ChildBands.inner (h : ChildBands s g B) (hx : B d x) : Inner s x g :=
  (h.cover x).mpr ⟨d, hx⟩

theorem ChildBands.outside (h : ChildBands s g B) (d : Bool) : ¬ B d g :=
  fun m => (h.inner m).asymm (h.inner m)

theorem ChildBands.other (h : ChildBands s g B) (xg : Inner s x g) (nx : ¬ B d x) :
    B (!d) x := by
  obtain ⟨e, he⟩ := (h.cover x).mp xg
  by_cases eq : e = d
  · exact (nx (eq ▸ he)).elim
  · have ee : e = !d := by cases d <;> cases e <;> simp_all
    rwa [← ee]

theorem ChildBands.ancestor (h : ChildBands s g B) (hx : B d x) (xu : Inner s x u)
    (ug : Inner s u g) : B d u := by
  by_contra nu
  exact h.disjoint d x hx ((h.band _).under (h.other ug nu) (.inr xu))

theorem InsideStep.of_ends (ej : Ends j x y) (hx : B d x) (hy : B (!d) y) : InsideStep B j := by
  rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨d, hx, hy⟩
  · exact ⟨!d, hy, by rwa [Bool.not_not]⟩

theorem InsideStep.ends (a : InsideStep B j) (ej : Ends j x y) :
    ∃ d, B d x ∧ B (!d) y := by
  obtain ⟨d, hx, hy⟩ := a
  rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨d, hx, hy⟩
  · exact ⟨!d, hy, by rwa [Bool.not_not]⟩

theorem InsideStep.mem (a : InsideStep B j) (h : ChildBands s g B) (ej : Ends j x y) :
    Inner s x g := by
  obtain ⟨_, hx, _⟩ := a.ends ej
  exact h.inner hx

theorem InsideStep.ray (a : InsideStep B j) (h : ChildBands s g B) :
    (w.get j).switchWalls = true := by
  obtain ⟨d, hx, hy⟩ := a
  apply Ends.is_ray (.inl ⟨rfl, rfl⟩) (s := s)
  constructor
  · exact fun xy => h.disjoint d _ hx ((h.band _).under hy xy)
  · intro yx
    have ny := h.disjoint _ _ hy
    rw [Bool.not_not] at ny
    exact ny ((h.band d).under hx yx)

theorem InsideStep.site (a : InsideStep B j) (h : ChildBands s g B) (d : Bool) :
    ∃ b : Site (B d), b.step = j := by
  obtain ⟨e, hx, hy⟩ := a
  by_cases eq : e = d
  · subst e
    exact ⟨⟨j, j.castSucc, hx, j.succ, .inl ⟨rfl,rfl⟩, fun m => h.disjoint d _ m hy⟩, rfl⟩
  · have ee : d = !e := by cases e <;> cases d <;> simp_all
    subst d
    exact ⟨⟨j, j.succ, hy, j.castSucc, .inr ⟨rfl,rfl⟩, h.disjoint _ _ hx⟩, rfl⟩

theorem InsideStep.descend (a : InsideStep B j) (h : ChildBands s g B)
    (sp : Split s i j) : InsideStep B i := by
  obtain ⟨d, hx, hy⟩ := a
  rcases sp.2.2.2 with ⟨l, r⟩ | ⟨l, r⟩
  · exact ⟨d, (h.band _).under hx (.inr l), (h.band _).under hy (.inr r)⟩
  · exact InsideStep.of_ends (.inr ⟨rfl, rfl⟩)
      ((h.band _).under hx (.inr r)) ((h.band _).under hy (.inr l))

theorem InsideStep.ascend (a : InsideStep B i) (h : ChildBands s g B)
    (sp : Split s i j) : InsideStep B j := by
  have lift {x y u v : Column w} {d : Bool} (hx : B d x) (hy : B (!d) y)
      (xu : Inner s x u) (yv : Inner s y v) (ap : Separate s u v) :
      B d u ∧ B (!d) v := by
    have ug : Inner s u g := by
      have ngu : ¬ Under s g u := fun gu => ap.out (.inr (gu.outer (h.inner hy))) (.inr yv)
      exact ((Under.compare (.inr xu) (.inr (h.inner hx))).resolve_right ngu).resolve_left
        (fun e => ngu (.inl e.symm))
    have vg : Inner s v g := by
      have ngv : ¬ Under s g v := fun gv => ap.1 (.inr (gv.outer ug))
      exact ((Under.compare (.inr yv) (.inr (h.inner hy))).resolve_right ngv).resolve_left
        (fun e => ngv (.inl e.symm))
    exact ⟨h.ancestor hx xu ug, h.ancestor hy yv vg⟩
  obtain ⟨d, hx, hy⟩ := a
  have sep := Ends.ray_apart (i := j) (.inl ⟨rfl,rfl⟩) sp.2.1 s
  rcases sp.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩
  · exact ⟨d, lift hx hy l r sep⟩
  · obtain ⟨hu, hv⟩ := lift hx hy l r sep.symm
    exact InsideStep.of_ends (.inr ⟨rfl,rfl⟩) hu hv

/-- A turn leaving one side has its outside end on the chain through the
enclosing column. -/
theorem ChildBands.turn_above (h : ChildBands s g B) {m : Site (B d)}
    (em : Ends m.step m.col u) (turn : (w.get m.step).switchWalls = false) :
    Under s g u := by
  have mu := m.gate.turn_inner (h.band d) em turn
  have no := m.gate.not_mem_other em.reverse
  rcases Under.compare (.inr (h.inner m.gate.mem)) (.inr mu) with gu | ug
  · exact gu
  · rcases ug with rfl | ug
    · exact .inl rfl
    · exact (no (h.ancestor m.gate.mem mu ug)).elim

/-- An internal crossing cannot lie behind a turn to the exterior. -/
theorem ChildBands.under_iff (h : ChildBands s g B) {a : Site (B d)}
    (ha : InsideStep B a.step) (b : Site (B d)) :
    (h.band d).tree.under a b ↔ a.step = b.step ∨ Split s a.step b.step := by
  constructor
  · rintro (rfl | ab)
    · exact .inl rfl
    cases ray : (w.get b.step).switchWalls
    · obtain ⟨u, em, _⟩ := b.gate.exit
      obtain ⟨x, ex, nx⟩ := a.gate.exit
      have gu := h.turn_above em ray
      have ch : BandChild s (B d) a.step a.col b.step b.col := ⟨a.gate, ab⟩
      exact (ch.above_turn (h.band d) b.gate em (b.gate.turn_inner (h.band d) em ray)
        ex nx (.inr (gu.outer (ha.mem h ex.reverse)))).elim
    · exact .inr (((h.band d).below_iff_split_of_ray a b ray).mp ab)
  · rintro (eq | sp)
    · exact .inl (Site.ext_step eq)
    · exact .inr (((h.band d).below_iff_split_of_ray a b sp.2.1).mpr sp)

theorem ChildBands.inside_of_under (h : ChildBands s g B) {a b : Site (B d)}
    (ha : InsideStep B a.step) (hab : (h.band d).tree.under a b) :
    InsideStep B b.step := by
  rcases (h.under_iff ha b).mp hab with eq | sp
  · exact eq ▸ ha
  · exact ha.ascend h sp

end MapFolding.RayDiagram.Sweep.Packed
