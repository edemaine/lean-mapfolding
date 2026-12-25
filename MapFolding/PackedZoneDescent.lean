import MapFolding.PackedZones

/-! If each nonterminal crossing next to a terminal one can absorb its
whole split subtree, then no crossing is spanned. The second measure,
the number of zone crossings, falls even when the split count stays fixed. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k : Fin w.length} {r : Column w → Column w}

/-- At a crossing the only alternative to a terminal ray is a ray with
some strictly nested pair of contacts. -/
theorem Zones.crossing_cases (F : Zones s r) (cr : RootCrossing r i) :
    TerminalRay s i ∨ ∃ k, Split s k i := by
  by_cases h : ∃ k, Split s k i
  · exact .inr h
  · exact .inl ⟨F.crossing_ray cr,fun k sp => h ⟨k,sp⟩⟩

/-- A spanned terminal crossing has a nonterminal crossing on each side.
Take a closest pair of opposite kinds on the left. -/
theorem Zones.left_transition (F : Zones s r) (minim : FewestSplits s)
    (cr : RootCrossing r i) (term : TerminalRay s i) (span : Spanned s i) :
    ∃ j t k : Fin w.length, ConsecutiveCrossings r j t ∧ t.val ≤ i.val ∧
      Split s k j ∧ TerminalRay s t := by
  classical
  obtain ⟨a,b,ab,bi,sp⟩ := F.exists_prefix_return_split cr term minim span
  let L := Finset.univ.filter fun j : Fin w.length =>
    j.val < i.val ∧ RootCrossing r j ∧ ∃ k, Split s k j
  have ne : L.Nonempty := ⟨a,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,ab.1.trans_le bi,ab.2.1,b,sp⟩⟩
  obtain ⟨j,mj,maxJ⟩ := Finset.exists_max_image L Fin.val ne
  obtain ⟨ji,cj,k,kj⟩ := (Finset.mem_filter.mp mj).2
  let R := Finset.univ.filter fun t : Fin w.length => j.val < t.val ∧ RootCrossing r t
  have mi : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ji,cr⟩
  obtain ⟨t,mt,minT⟩ := Finset.exists_min_image R Fin.val ⟨i,mi⟩
  obtain ⟨jt,ct⟩ := (Finset.mem_filter.mp mt).2
  have ti := minT i mi
  refine ⟨j,t,k,⟨jt,cj,ct,?_⟩,ti,kj,F.crossing_ray ct,?_⟩
  · intro m jm mlt cm
    exact (minT m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,jm,cm⟩)).not_gt mlt
  · intro m sm
    have ti' : t.val < i.val := ti.lt_of_ne (fun eq => term.2 m (Fin.ext eq ▸ sm))
    exact (maxJ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ti',ct,m,sm⟩)).not_gt jt

/-- The closest transition on the right of the same terminal crossing. -/
theorem Zones.right_transition (F : Zones s r) (minim : FewestSplits s)
    (cr : RootCrossing r i) (term : TerminalRay s i) (span : Spanned s i) :
    ∃ j t k : Fin w.length, ConsecutiveCrossings r t j ∧ i.val ≤ t.val ∧
      Split s k j ∧ TerminalRay s t := by
  classical
  obtain ⟨a,b,ab,ia,sp⟩ := F.exists_suffix_return_split cr term minim span
  let R := Finset.univ.filter fun j : Fin w.length =>
    i.val < j.val ∧ RootCrossing r j ∧ ∃ k, Split s k j
  have ne : R.Nonempty := ⟨b,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,ia.trans_lt ab.1,ab.2.2.1,a,sp⟩⟩
  obtain ⟨j,mj,minJ⟩ := Finset.exists_min_image R Fin.val ne
  obtain ⟨ij,cj,k,kj⟩ := (Finset.mem_filter.mp mj).2
  let L := Finset.univ.filter fun t : Fin w.length => t.val < j.val ∧ RootCrossing r t
  have mi : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij,cr⟩
  obtain ⟨t,mt,maxT⟩ := Finset.exists_max_image L Fin.val ⟨i,mi⟩
  obtain ⟨tj,ct⟩ := (Finset.mem_filter.mp mt).2
  have it := maxT i mi
  refine ⟨j,t,k,⟨tj,ct,cj,?_⟩,it,kj,F.crossing_ray ct,?_⟩
  · intro m tlt mj' cm
    exact (maxT m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mj',cm⟩)).not_gt tlt
  · intro m sm
    have it' : i.val < t.val := it.lt_of_ne (fun eq => term.2 m ((Fin.ext eq).symm ▸ sm))
    exact (minJ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,it',ct,m,sm⟩)).not_gt tj

/-- Absorb the crossings below and including `j`. Other crossings and
the entire split relation survive. -/
def Absorbable (s : TunnelWallOrder first w.get) (r : Column w → Column w)
    (j : Fin w.length) : Prop :=
  ∃ (z : TunnelWallOrder first w.get) (q : Column w → Column w),
    Zones z q ∧ FewestSplits z ∧ (∀ k m, Split z k m ↔ Split s k m) ∧
      ∀ k, RootCrossing q k ↔ RootCrossing r k ∧ k ≠ j ∧ ¬ Split s k j

/-- Only transitions between the two kinds of crossings need a local move.
The terminal ray may be on either side of the nonterminal crossing. -/
def ZoneMoves (first : Bool) (w : List Junction) : Prop :=
  ∀ ⦃s : TunnelWallOrder first w.get⦄ ⦃r : Column w → Column w⦄ ⦃i j k : Fin w.length⦄,
    Zones s r → FewestSplits s → Split s k j → TerminalRay s i →
    (ConsecutiveCrossings r j i ∨ ConsecutiveCrossings r i j) → Absorbable s r j

open Classical in
private noncomputable def crossingSet (r : Column w → Column w) :=
  Finset.univ.filter (RootCrossing r)

private theorem mem_crossingSet : i ∈ crossingSet r ↔ RootCrossing r i := by
  simp only [crossingSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Removing one transition leaves a nonterminal crossing at the other
unless it belongs to the removed subtree. -/
private theorem Absorbable.descend {m : Fin w.length}
    (mv : Absorbable s r j) (cr : RootCrossing r j) (ck : RootCrossing r k)
    (ne : k ≠ j) (sp : Split s m k) (outside : ¬ Split s k j) :
    ∃ (z : TunnelWallOrder first w.get) (q : Column w → Column w),
      Zones z q ∧ FewestSplits z ∧ (crossingSet q).card < (crossingSet r).card ∧
        ∃ u v, RootCrossing q v ∧ Split z u v := by
  obtain ⟨z,q,F,minim,eq,rem⟩ := mv
  have sub : crossingSet q ⊂ crossingSet r := by
    constructor
    · intro i mi
      exact mem_crossingSet.mpr ((rem i).mp (mem_crossingSet.mp mi)).1
    · intro sup
      exact ((rem j).mp (mem_crossingSet.mp (sup (mem_crossingSet.mpr cr)))).2.1 rfl
  exact ⟨z,q,F,minim,Finset.card_lt_card sub,m,k,(rem k).mpr ⟨ck,ne,outside⟩,(eq m k).mpr sp⟩

/-- A terminal descendant of a nonterminal crossing has a transition
strictly to either side. The two outer rays are different, so at least
one absorption leaves the other ray and its split in the smaller system. -/
theorem ZoneMoves.no_split (moves : ZoneMoves first w)
    (F : Zones s r) (minim : FewestSplits s) (cr : RootCrossing r j) : ¬ Split s i j := by
  suffices ∀ n (s : TunnelWallOrder first w.get) (r : Column w → Column w),
      (crossingSet r).card = n → Zones s r → FewestSplits s →
      ∀ i j, RootCrossing r j → ¬ Split s i j from this _ s r rfl F minim i j cr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s r eq F minim i j cr ij
    obtain ⟨t,_,tj,term⟩ := terminal_below ij
    have ct := (F.split_crossing_iff tj).mpr cr
    have span : Spanned s t := ⟨t,j,tj,by unfold Straddles; omega⟩
    obtain ⟨a,u,b,au,ut,ba,tu⟩ := F.left_transition minim ct term span
    obtain ⟨c,v,d,vc,tv,dc,tv'⟩ := F.right_transition minim ct term span
    have ne : a ≠ c := Fin.ne_of_lt (au.1.trans_le (ut.trans tv) |>.trans vc.1)
    have left := moves F minim ba tu (.inl au)
    have right := moves F minim dc tv' (.inr vc)
    have step : ∃ (z : TunnelWallOrder first w.get) (q : Column w → Column w),
        Zones z q ∧ FewestSplits z ∧ (crossingSet q).card < (crossingSet r).card ∧
          ∃ m k, RootCrossing q k ∧ Split z m k := by
      by_cases ca : Split s c a
      · exact right.descend vc.2.2.1 au.2.1 ne ba (fun ac => Split.irrefl (ac.trans ca))
      · exact left.descend au.2.1 vc.2.2.1 ne.symm dc ca
    obtain ⟨z,q,G,best,lt,m,k,ck,mk⟩ := step
    exact ih _ (lt.trans_eq eq) z q rfl G best m k ck mk

theorem ZoneMoves.not_spanned (moves : ZoneMoves first w)
    (F : Zones s r) (minim : FewestSplits s) (cr : RootCrossing r j) : ¬ Spanned s j :=
  F.not_spanned_of_no_prefix_return cr
    ⟨F.crossing_ray cr,fun _ => moves.no_split F minim cr⟩ minim
    (fun _ _ cc _ => moves.no_split F minim cc.2.1)

end MapFolding.RayDiagram.Sweep.Packed
