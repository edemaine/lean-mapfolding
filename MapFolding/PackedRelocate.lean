import MapFolding.PackedRayEscape

/-! A block can land deep inside the destination, beyond other exits.
A split created there would already have forced the moving endpoint
inside the destination before the move. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {e : Swap w} {t : Nat} {A : Column w → Prop}

structure Relocate (s z : TunnelWallOrder first w.get) (A : Column w → Prop)
    (v : Column w) : Prop where
  away : ∀ ⦃a⦄, A a → ¬ Inner s a v
  lands : Lands z A v
  gain : ∀ ⦃a b⦄, Inner z a b → Inner s a b ∨ (A a ∧ ¬ A b)
  down : ∀ ⦃a b⦄, Inner z a b → A b → A a
  together : ∀ ⦃a b c⦄, A a → A c → ¬ A b → Inner z a b → Inner z c b

private theorem Relocate.old (h : Relocate s z A v) (sp : Split z i k)
    (r : Ends k b c) (l : Ends i x y) (xb : Inner z x b) (yc : Inner z y c) :
    Inner s x b := by
  refine (h.gain xb).resolve_right ?_
  rintro ⟨mx,nb⟩
  have sep := r.ray_apart sp.2.1 z
  have ny : ¬ A y := fun my => sep.out (.inr (h.together mx my nb xb)) (.inr yc)
  have nc : ¬ A c := fun m => ny (h.down yc m)
  have old := (h.gain yc).resolve_right (fun k => ny k.1)
  have land : Inner z x v ∧ Inner z y v := by
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.lands i sp.1 (.inl mx)
    · exact (h.lands i sp.1 (.inr mx)).symm
  have cv : Inner s c v := by
    rcases Under.compare (s := z) (a := y) (b := c) (c := v) (.inr yc) (.inr land.2)
      with (eq | cv) | vc
    · exact (sep.out (.inr xb) (.inr (eq.symm ▸ land.1))).elim
    · exact (h.gain cv).resolve_right fun k => nc k.1
    · exact (sep.out (.inr xb) (.inr (vc.outer land.1))).elim
  have bv : Inner s b v := by
    rcases Under.compare (s := z) (a := x) (b := b) (c := v) (.inr xb) (.inr land.1)
      with (eq | bv) | vb
    · exact (sep.out (.inr (eq.symm ▸ land.2)) (.inr yc)).elim
    · exact (h.gain bv).resolve_right fun k => nb k.1
    · exact (sep.out (.inr (vb.outer land.2)) (.inr yc)).elim
  have hit : Inner s i.castSucc c ∨ Inner s i.succ c := by
    rcases l with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .inr old
    · exact .inl old
  apply h.away mx
  rcases split_or_same r.reverse sp.1 sp.2.1 sp.2.2.1 hit with ik | both
  · have one := ik.one_in r
    have no := (r.ray_apart sp.2.1 s).symm.out (.inr old)
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (one.resolve_right (fun m => no (.inr m))).trans bv
    · exact (one.resolve_left (fun m => no (.inr m))).trans bv
  · rcases l with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact both.1.trans cv
    · exact both.2.trans cv

theorem Relocate.before (h : Relocate s z A v) (sp : Split z i k) : Split s i k := by
  have r : Ends k k.castSucc k.succ := .inl ⟨rfl,rfl⟩
  have l : Ends i i.castSucc i.succ := .inl ⟨rfl,rfl⟩
  refine ⟨sp.1,sp.2.1,sp.2.2.1,?_⟩
  rcases sp.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨h.old sp r l a b,h.old sp r.reverse l.reverse b a⟩
  · exact .inr ⟨h.old sp r.reverse l a b,h.old sp r l.reverse b a⟩

local instance decideRelocateSplit (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

theorem Relocate.improve (h : Relocate s z A v) (sp : Split s i j) (touch : Touches A i)
    (ends : Ends j u v) : splits z < splits s := by
  unfold splits
  apply Finset.card_lt_card
  refine ⟨fun p m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    h.before (Finset.mem_filter.mp m).2⟩,?_⟩
  intro sub
  have after : Split z i j :=
    (Finset.mem_filter.mp (sub (x := (i,j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sp⟩))).2
  exact after.not_both (ends.reverse.imp And.left And.left)
    (h.lands i sp.1 touch).1 (h.lands i sp.1 touch).2

theorem relocate_of_swap (ok : e.Allowed s.toRank) (full : ∀ a, whole s e d a)
    (away : ∀ ⦃a⦄, member s e d a → ¬ Inner s a v)
    (lands : Lands (exchanged s e ok) (member s e d) v) :
    Relocate s (exchanged s e ok) (member s e d) v := by
  have down ⦃a b⦄ (ab : Inner (exchanged s e ok) a b) (mb : member s e d b) :
      member s e d a := by_contra fun ma => outside ok (full b) mb ma ab
  refine ⟨away,lands,?_,down,?_⟩
  · intro a b ab
    by_cases mb : member s e d b
    · exact .inl ((unchanged ok (full a) (full b) (iff_of_true (down ab mb) mb)).mp ab)
    exact (new_container ok full ab).imp_right fun m => ⟨m.1,mb⟩
  · intro a b c ma mc nb ab
    have l := e.separates ma mc nb
    have r := e.separates ((full a).mp ma) ((full c).mp mc) (mt (full b).mpr nb)
    simp only [Inner,InsideTunnel,wallInterval,exchanged_wall] at ab ⊢
    omega

end MapFolding.RayDiagram.Sweep.Packed
