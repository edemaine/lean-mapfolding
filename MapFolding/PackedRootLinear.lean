import MapFolding.PackedCutExit
import MapFolding.PackedRootTurn

/-! No fork can cross between children of an outermost column.
An exterior collision would demand an excursion beyond that root on
a split interval, contradicting the unspanned crossing theorem. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {r : Column w → Column w} {g : Column w} {B : Bool → Column w → Prop}
    {d : Bool} {i : Fin w.length}

theorem CutCollision.not_root {h : ChildBands s g B} {j m : Site (B d)}
    (col : CutCollision h j m) (F : Forest s r) (minim : FewestSplits s) : r g ≠ g := by
  intro rg
  obtain ⟨em, mg, maxm⟩ := h.root_turn F rg minim col.outside col.external_branch
  obtain ⟨a, ja, am⟩ := (h.band d).tree.root_mate_of_eq col.nz col.eq
    (fun jm => col.outside (h.inside_of_under col.inside jm)) maxm
  obtain ⟨x, ea, _⟩ := a.gate.exit
  have cov := F.coversSplits minim ea.reverse
  rw [(F.same (.inr (h.inner a.gate.mem))).trans rg] at cov
  exact col.not_covered ja (.inl rfl) am em (outer_turn_switchWalls em mg) cov

/-- Every ray joining distinct child subtrees of a root has linearly
ordered split descendants, including when forks are allowed deeper down. -/
theorem Forest.crossChild_linear (F : Forest s r) (minim : FewestSplits s)
    (rg : r g = g) (hi : CrossChild s g i) : LinearBelow s i := by
  by_contra bad
  obtain ⟨_, _, _, _, _, col⟩ := hi.collision minim bad
  exact col.not_root F minim rg

/-- All split forks lie strictly inside a single child of a root. -/
theorem Forest.fork_in_child (F : Forest s r) (minim : FewestSplits s)
    (bad : ¬ LinearBelow s i) :
    ∃ g c, r g = g ∧ ChildOf s c g ∧ Under s i.castSucc c ∧ Under s i.succ c := by
  have e : Ends i i.castSucc i.succ := .inl ⟨rfl, rfl⟩
  have same := common_root_of_not_linearBelow F minim bad
  obtain ⟨_, sp⟩ := not_linearBelow_has_split bad
  have ap := e.ray_apart sp.2.1 s
  have hx := F.under i.castSucc
  have hy := F.under i.succ
  rw [← same] at hy
  have xg := hx.resolve_left (fun eq => ap.2 (hy.trans (.inl eq.symm)))
  have yg := hy.resolve_left (fun eq => ap.1 (hx.trans (.inl eq.symm)))
  obtain ⟨c, hc, xc⟩ := child_above xg
  refine ⟨_, c, F.fixed _, hc, xc, ?_⟩
  by_contra yc
  exact bad (F.crossChild_linear minim (F.fixed _) (CrossChild.of_ends e xg yg hc xc yc))

end MapFolding.RayDiagram.Sweep.Packed
