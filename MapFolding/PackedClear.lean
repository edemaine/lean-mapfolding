import MapFolding.PackedBranchChains
import MapFolding.PackedContactTwoRoots
import MapFolding.PackedCutCollision
import MapFolding.PackedInnerPeaks
import MapFolding.PackedOuterChain
import MapFolding.PackedPeakLabels
import MapFolding.PackedTurnEvent
import MapFolding.PackedTurnMove

/-! Clear the columns from the outside in. First rule out branching
at the inward turns of the current column. A fork across two of its
children would then force a branch at a gate already known to be linear. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {u v : Column w} {k : Fin w.length}

/-- Apply the parity identity to the entire strict interior of `u`.
If the gate of a turn branches, parity forces a second branching gate
with the same label. The only possible second gate also meets `u`, and
the two such visits have distinct labels. -/
theorem clear_turn (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (minim : FewestSplits s) (small : MinimalContainments s)
    (ih : ∀ t, Inner s u t → Clear s t)
    (e : Ends k v u) (vu : Inner s v u) : ChainAt s u (k.val % 2) := by
  let m : Site (fun c => Inner s c u) := ⟨k, v, vu, u, e, fun h => h.asymm h⟩
  have em : Ends m.step m.col u := e
  by_contra bad
  have br := peak_branch_of_not_chain em
    (fun _ _ _ ex ax out => exterior_chain minim ih ex (.inr ax) out) bad
  have two := peak_two_roots head tail em
    (fun _ _ ex out => exterior_chain minim ih ex (.inl rfl) out)
  obtain ⟨P, Q, p, q, ev⟩ := turn_branch_event u m em br
    (fun _ _ h ⟨_, ma⟩ => h.impossible small ma)
  obtain ⟨n, diff, eq, evn⟩ :=
    (wallBand_inner s u).tree.event_collision_two_roots two p q ev
  obtain ⟨b, en, out⟩ := n.gate.exit
  by_cases bu : b = u
  · subst b
    exact peak_labels_ne em en diff.symm (peak_maximal em) (peak_maximal en) br eq.symm
  · have ch := exterior_chain minim ih en (.inr n.gate.mem) (fun bu' => out (bu'.resolve_left bu))
    exact (wallBand_inner s u).not_branch_of_chain n ch
      ((wallBand_inner s u).tree.event_branch evn)

/-- After clearing the turns at `u`, a branch forced out of either side
of a child cut has nowhere to go. -/
theorem clear_step (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (minim : FewestSplits s) (small : MinimalContainments s)
    (ih : ∀ t, Inner s u t → Clear s t) : Clear s u := by
  refine ⟨fun _ _ => clear_turn head tail minim small ih, ?_⟩
  intro i hi
  by_contra bad
  obtain ⟨B, h, d, j, m, col⟩ := hi.collision minim bad
  apply (h.band d).not_branch_of_chain m _ col.external_branch
  obtain ⟨b, e, out⟩ := m.gate.exit
  have mu := h.inner m.gate.mem
  by_cases bu : b = u
  · subst b
    exact (chainAt_outer_turn_iff e rfl mu).mp (clear_turn head tail minim small ih e mu)
  · apply exterior_chain minim ih e (.inr mu)
    intro bg
    exact col.outside (.of_ends e m.gate.mem (h.other (bg.resolve_left bu) out))

/-- Every stack minimizing splits, then minimizing containments under
inclusion, is fork-free when the first and last junctions are rays. -/
theorem forkFree_of_minimum (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (minim : FewestSplits s) (small : MinimalContainments s) : ForkFree s := by
  have all (u : Column w) : Clear s u := by
    induction u using (measure (depth s)).wf.induction with
    | h u ih => exact clear_step head tail minim small fun t ut => ih t (depth_lt ut)
  have lin (j : Fin w.length) : LinearBelow s j := by
    by_contra bad
    obtain ⟨u, h⟩ := exists_crossChild_of_nonLinear minim bad
    exact bad ((all u).2 h)
  exact fun _ _ j ij kj => lin j ij kj

end MapFolding.RayDiagram.Sweep.Packed
