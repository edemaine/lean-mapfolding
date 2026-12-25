import MapFolding.PackedChildSeries

/-! Inductive invariants for clearing branching turns and child-crossing forks
from the top of the tunnel forest downward:
1. `exists_crossChild_of_nonLinear`: every non-linear ray in a `FewestSplits`
   stack crosses between two distinct children of its deepest common enclosing
   column.
2. `Clear s g`: every inward turn at `g` has linear outlets on its page, and
   every child-crossing ray of `g` is linear below.
3. `exterior_chain`: if every strict ancestor of `g` is `Clear`, then every
   step exiting `Under s · g` has linear outlets at its inside endpoint on its
   page. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b g : Column w} {i k : Fin w.length}

/-- In a `FewestSplits` stack, every non-linear ray crosses between distinct
child subtrees of some enclosing column `g`. -/
theorem exists_crossChild_of_nonLinear (minim : FewestSplits s) (bad : ¬ LinearBelow s i) :
    ∃ g : Column w, CrossChild s g i := by
  classical
  obtain ⟨r, F⟩ := forest_exists s
  have same : r i.castSucc = r i.succ := common_root_of_not_linearBelow F minim bad
  obtain ⟨_, sp⟩ := not_linearBelow_has_split bad
  have sep : Separate s i.castSucc i.succ := Ends.ray_apart (.inl ⟨rfl, rfl⟩) sp.2.1 s
  let S : Finset (Column w) :=
    Finset.univ.filter fun u => Under s i.castSucc u ∧ Under s i.succ u
  have hne : S.Nonempty :=
    ⟨r i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.under i.castSucc, same ▸ F.under i.succ⟩⟩
  obtain ⟨g, hgS, hmax⟩ := Finset.exists_max_image S (depth s) hne
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hgS).2
  have ig1 : Inner s i.castSucc g := h1.resolve_left fun eq => sep.2 (eq ▸ h2)
  have ig2 : Inner s i.succ g := h2.resolve_left fun eq => sep.1 (eq ▸ h1)
  obtain ⟨c, hc, h1c⟩ := child_above ig1
  have h2nc : ¬ Under s i.succ c := by
    intro h2c
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1c, h2c⟩
    exact (hmax c hcS).not_gt (depth_lt hc.1)
  exact ⟨g, ig1, ig2, c, hc, h1c, h2nc⟩

/-- Inductive top-down clearance at column `g`: every inward turn at `g` is
linear on its page, and every child-crossing ray inside `g` is linear below. -/
def Clear (s : TunnelWallOrder first w.get) (g : Column w) : Prop :=
  (∀ ⦃m : Fin w.length⦄ ⦃v : Column w⦄, Ends m v g → Inner s v g → ChainAt s g (m.val % 2)) ∧
  (∀ ⦃i : Fin w.length⦄, CrossChild s g i → LinearBelow s i)

/-- If every strict ancestor of `g` is `Clear`, then every step exiting
`Under s · g` from `a` (`Under s a g`, `¬ Under s b g`) satisfies
`ChainAt s a (k.val % 2)`. -/
theorem exterior_chain (minim : FewestSplits s) (ih : ∀ u, Inner s g u → Clear s u)
    (e : Ends k a b) (ag : Under s a g) (out : ¬ Under s b g) :
    ChainAt s a (k.val % 2) := by
  cases hsw : (w.get k).switchWalls
  · have ab : Inner s a b :=
      (e.turn_inner hsw s).resolve_right fun ba => out (Under.trans (.inr ba) ag)
    have gb : Inner s g b := by
      rcases Under.compare ag (.inr ab) with hgb | hbg
      · exact hgb.resolve_left fun eq => out (.inl eq.symm)
      · exact (out hbg).elim
    exact (chainAt_outer_turn_iff e rfl ab).mp ((ih b gb).1 e ab)
  · have lin : LinearBelow s k := by
      by_contra bad
      obtain ⟨u, hcc⟩ := exists_crossChild_of_nonLinear minim bad
      obtain ⟨au, bu⟩ := hcc.ends_inner e
      have gu : Inner s g u := by
        rcases Under.compare ag (.inr au) with hgu | hug
        · exact hgu.resolve_left fun eq => out (.inr (eq ▸ bu))
        · exact (out (Under.trans (.inr bu) hug)).elim
      exact bad ((ih u gu).2 hcc)
    exact lin.chain rfl hsw e

end MapFolding.RayDiagram.Sweep.Packed
