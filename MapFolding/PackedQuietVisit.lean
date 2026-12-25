import MapFolding.PackedForkVisit

/-! Deepest-fork obstructions for `QuietVisit` (allowing the exit gate `i` to
be either a ray or a turn). -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j : Fin w.length} {x y u v : Column w} {jL jR : Fin w.length}

/-- A deepest fork in a minimum-split stack cannot admit a `QuietVisit`
(whether the quiet exit gate `i` is a ray or a turn). -/
theorem DeepFork.no_quiet_visit (fork : DeepFork s j) (minim : FewestSplits s) :
    ¬ QuietVisit s jL jR j i x y u v := by
  intro h
  obtain ⟨_, kj⟩ := fork.has_split
  obtain ⟨_, A, fan, _⟩ := h.split_and_fanCut minim kj
  exact fork.no_fan minim fan

/-- Rightward quiet-gate obstruction at a deepest fork: if `j < i`, `i.succ` has
zero `visitShade s j i`, and `i.castSucc` is quiet on `i`'s page, then some
column in `InVisit j i` must leave `j.succ`'s flank of `j.castSucc`. -/
theorem DeepFork.quiet_right_obstruction (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : j.val < i.val)
    (out : visitShade s j i (wallAt s false i.succ) = 0)
    (quiet : ∀ ⦃k : Fin w.length⦄ ⦃a b : Column w⦄, Ends k a b →
      ¬ InVisit j i a → ¬ InVisit j i b → k.val % 2 = i.val % 2 →
      Inner s a i.castSucc → Inner s b i.castSucc) :
    ∃ a, InVisit j i a ∧ ¬ OnFlank s j.castSucc j.succ a := by
  by_contra no
  exact fork.no_quiet_visit minim (QuietVisit.of_left lt fork.ray
    (fun _ ha => by_contra fun na => no ⟨_, ha, na⟩) out quiet)

/-- Leftward quiet-gate obstruction at a deepest fork: mirror of
`DeepFork.quiet_right_obstruction` for `i < j`. -/
theorem DeepFork.quiet_left_obstruction (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : i.val < j.val)
    (out : visitShade s i j (wallAt s false i.castSucc) = 0)
    (quiet : ∀ ⦃k : Fin w.length⦄ ⦃a b : Column w⦄, Ends k a b →
      ¬ InVisit i j a → ¬ InVisit i j b → k.val % 2 = i.val % 2 →
      Inner s a i.succ → Inner s b i.succ) :
    ∃ a, InVisit i j a ∧ ¬ OnFlank s j.succ j.castSucc a := by
  by_contra no
  exact fork.no_quiet_visit minim (QuietVisit.of_right lt fork.ray
    (fun _ ha => by_contra fun na => no ⟨_, ha, na⟩) out quiet)

end MapFolding.RayDiagram.Sweep.Packed
