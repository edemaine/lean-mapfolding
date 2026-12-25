import MapFolding.PackedInsideStep
import MapFolding.PackedSplitBranch

/-! An external branching site of a `ChildBands` partition inside a forest root
`g` must be a root-level turn directly exiting to `g`, with no strict ancestor
in its band tree. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {r : Column w → Column w} {g : Column w} {B : Bool → Column w → Prop} {d : Bool}

private theorem under_eq_of_both {a b : Column w}
    (h1 : Under s a b) (h2 : Under s b a) : a = b := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact (h1.asymm h2).elim

/-- Any branching site `m` in band `B d` that is not an `InsideStep` (i.e. does
not cross to the opposite band `B (!d)`) must be a turn directly incident to the
enclosing forest root `g`, and must be maximal in `(h.band d).tree`. -/
theorem ChildBands.root_turn (h : ChildBands s g B) (F : Forest s r) (rg : r g = g)
    (minim : FewestSplits s) {m : Site (B d)}
    (nm : ¬ InsideStep B m.step) (br : (h.band d).tree.branch m) :
    Ends m.step m.col g ∧ Inner s m.col g ∧ ∀ a, ¬ (h.band d).tree.below m a := by
  have hmg : Inner s m.col g := h.inner m.gate.mem
  obtain ⟨u, em, hnu⟩ := m.gate.exit
  have hturn : (w.get m.step).switchWalls = false := by
    cases hray : (w.get m.step).switchWalls with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨c, _, hc, _, _⟩ := br
      have sp : Split s c.step m.step :=
        ((h.band d).below_iff_split_of_ray c m hray).mp hc.1
      have hroot : r m.col = r u := by
        by_contra hne
        have cr : RootCrossing r m.step := by
          unfold RootCrossing
          rcases em with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hne
          · rw [← h1, ← h2]; exact Ne.symm hne
        exact F.crossing_unspanned minim cr ⟨c.step, m.step, sp, by unfold Straddles; omega⟩
      have hru : r u = g := hroot.symm.trans ((F.same (.inr hmg)).trans rg)
      have hug_under : Under s u g := hru ▸ F.under u
      have hsep : Separate s m.col u := em.ray_apart hray s
      have hug : Inner s u g :=
        hug_under.resolve_left fun eq => hsep.1 (.inr (eq ▸ hmg))
      exact nm (InsideStep.of_ends em m.gate.mem (h.other hug hnu))
  have hug : u = g :=
    under_eq_of_both
      (m.gate.turn_under_root F rg (fun _ ha => h.inner ha) em hturn)
      (h.turn_above em hturn)
  have emg : Ends m.step m.col g := hug ▸ em
  refine ⟨emg, hmg, ?_⟩
  intro a hma
  cases hrayA : (w.get a.step).switchWalls with
  | true =>
    have sp : Split s m.step a.step :=
      ((h.band d).below_iff_split_of_ray m a hrayA).mp hma
    exact Bool.false_ne_true (hturn.symm.trans sp.1)
  | false =>
    obtain ⟨v, ea, _⟩ := a.gate.exit
    have hvg : v = g :=
      under_eq_of_both
        (a.gate.turn_under_root F rg (fun _ hb => h.inner hb) ea hrayA)
        (h.turn_above ea hrayA)
    have eag : Ends a.step a.col g := hvg ▸ ea
    have hstep : m.step = a.step :=
      (emg.unique hma.1 (eag.reverse.imp And.left And.left)).symm
    exact (h.band d).tree.irr m ((Site.ext_step hstep) ▸ hma)

end MapFolding.RayDiagram.Sweep.Packed
