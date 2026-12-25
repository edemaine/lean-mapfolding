import MapFolding.SweepEvents

/-! Visibility of ray batches to active gaps above them during the sweep.

At a ray event replacing the lowest suffix `J` of the active list
`P ++ J.map (leftTunnelColumn w)`:
1. `batch_hit`: the last gap `g` of `P` (immediately above the moving suffix)
   sees a ray `j` at column `t` with label `r`.
2. `batch_miss`: no strictly higher gap `g ∈ P` (`P.getLast? ≠ some g`) sees
   any ray at column `t`. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {L R : List (Column w)}

private theorem mem_prefix_in_span {P : List (Column w)} {J : List (Fin w.length)}
    (l : Slab x h t (P ++ J.map (leftTunnelColumn w)))
    (m : Slab x h (t + 1) (P ++ J.map (rightTunnelColumn w)))
    {g : Column w} (hg : g ∈ P) :
    x (gapLeft w g) < t ∧ t < x (gapRight w g) := by
  have hl : Active x t g := (l.mem g).mp (List.mem_append_left _ hg)
  have hm : Active x (t + 1) g := (m.mem g).mp (List.mem_append_left _ hg)
  unfold Active at hl hm
  omega

private theorem mem_prefix_of_span {P : List (Column w)} {r : Ray} {J : List (Fin w.length)}
    (l : Slab x h t (P ++ J.map (leftTunnelColumn w)))
    (batch : RayBatch x t r J)
    {g : Column w} (hlo : x (gapLeft w g) < t) (hhi : t < x (gapRight w g)) :
    g ∈ P := by
  have hmem : g ∈ P ++ J.map (leftTunnelColumn w) :=
    (l.mem g).mpr ⟨hlo, Nat.le_of_lt hhi⟩
  rcases List.mem_append.mp hmem with hp | hj
  · exact hp
  · exfalso
    obtain ⟨j, hjJ, rfl⟩ := List.mem_map.mp hj
    have hright : gapRight w (leftTunnelColumn w j) = markerPoint j :=
      (adjacent_ray_gaps j (batch.ray hjJ)).1
    have hat : x (markerPoint j) = t := (batch.mem j).mp hjJ
    rw [hright, hat] at hhi
    exact Nat.lt_irrefl t hhi

private theorem altitude_le_of_getLast {P : List (Column w)}
    (hsorted : P.Pairwise (fun a b => altitude h b < altitude h a))
    {g c : Column w} (last : P.getLast? = some g) (hc : c ∈ P) :
    altitude h g ≤ altitude h c := by
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp last
  rcases List.mem_append.mp hc with hinit | hlast
  · have hlt := (List.pairwise_append.mp hsorted).2.2 c hinit g List.mem_cons_self
    exact Nat.le_of_lt hlt
  · simp only [List.mem_singleton] at hlast
    rw [hlast]

/-- At a ray batch event, the last unaffected gap `g` in `P` sees a ray at
column `t` carrying the batch label `r`. -/
theorem batch_hit {P : List (Column w)} {r : Ray} {J : List (Fin w.length)}
    (D : Scene x h) (l : Slab x h t (P ++ J.map (leftTunnelColumn w)))
    (m : Slab x h (t + 1) (P ++ J.map (rightTunnelColumn w)))
    (batch : RayBatch x t r J) {g : Column w} (last : P.getLast? = some g) :
    ∃ j, VisibleToGap x h j g ∧ AtColumn x t j ∧ toRay (w.get j) = some r := by
  obtain ⟨i, hiJ⟩ := List.exists_mem_of_ne_nil J batch.nonempty
  have hi_at : x (markerPoint i) = t := (batch.mem i).mp hiJ
  have hi_ray : (w.get i).switchWalls = true := batch.ray hiJ
  have hgP : g ∈ P := List.mem_of_getLast? last
  have hg_span := mem_prefix_in_span l m hgP
  have hg_in : InGap x (markerPoint i) g := by
    unfold InGap
    rw [hi_at]
    exact hg_span
  obtain ⟨j, k, atJ, sees, _, lowest⟩ := RayStationStack.exists_visible_at_ray_of_through
    D.order D.inj D.stations D.geo.2 hi_ray ⟨g, hg_in⟩
  have hj_at : AtColumn x t j := atJ.trans hi_at
  have hk_span : x (gapLeft w k) < t ∧ t < x (gapRight w k) := by
    have hin := sees.2.1
    unfold InGap at hin
    rwa [hj_at] at hin
  have hkP : k ∈ P := mem_prefix_of_span l batch hk_span.1 hk_span.2
  have hPsorted : P.Pairwise (fun a b => altitude h b < altitude h a) :=
    (List.pairwise_append.mp l.sorted).1
  have hgk : altitude h g ≤ altitude h k := altitude_le_of_getLast hPsorted last hkP
  have hkg : altitude h k ≤ altitude h g := lowest g hg_in
  have hlive_k : Live x t k := active_succ.mp ((m.mem k).mp (List.mem_append_left _ hkP))
  have hlive_g : Live x t g := active_succ.mp ((m.mem g).mp (List.mem_append_left _ hgP))
  have heq : k = g := hlive_k.eq_of_altitude D.order D.inj hlive_g (le_antisymm hkg hgk)
  exact ⟨j, heq ▸ sees, hj_at, batch.label j ((batch.mem j).mpr hj_at)⟩

/-- At a ray batch event, no strictly higher unaffected gap `g ∈ P`
(`P.getLast? ≠ some g`) sees any ray at column `t`. -/
theorem batch_miss {P : List (Column w)} {r : Ray} {J : List (Fin w.length)}
    (D : Scene x h) (l : Slab x h t (P ++ J.map (leftTunnelColumn w)))
    (m : Slab x h (t + 1) (P ++ J.map (rightTunnelColumn w)))
    (batch : RayBatch x t r J) {g : Column w} (mem : g ∈ P)
    (notlast : P.getLast? ≠ some g) :
    ∀ j, VisibleToGap x h j g → ¬ AtColumn x t j := by
  have hPne : P ≠ [] := List.ne_nil_of_mem mem
  let g' : Column w := P.getLast hPne
  have hlast : P.getLast? = some g' := List.getLast?_eq_some_getLast hPne
  have hne : g ≠ g' := fun eq => notlast (eq ▸ hlast)
  obtain ⟨init, hP⟩ := List.getLast?_eq_some_iff.mp hlast
  have hPsorted : P.Pairwise (fun a b => altitude h b < altitude h a) :=
    (List.pairwise_append.mp l.sorted).1
  have hg_init : g ∈ init := by
    rw [hP] at mem
    rcases List.mem_append.mp mem with h1 | h2
    · exact h1
    · simp only [List.mem_singleton] at h2
      exact (hne h2).elim
  have hlt_gg' : altitude h g' < altitude h g := by
    rw [hP] at hPsorted
    exact (List.pairwise_append.mp hPsorted).2.2 g hg_init g' List.mem_cons_self
  have hg'P : g' ∈ P := List.mem_of_getLast? hlast
  have hg'_span := mem_prefix_in_span l m hg'P
  obtain ⟨hrunL, hrunR⟩ := Horizontal.gap_in_run_span_of_gaps D.order.gaps g'
  intro j vis hat
  have hjJ : j ∈ J := (batch.mem j).mpr hat
  have hj_lt : altitude h (leftTunnelColumn w j) < altitude h g' :=
    (List.pairwise_append.mp l.sorted).2.2 g' hg'P (leftTunnelColumn w j)
      (List.mem_map.mpr ⟨j, hjJ, rfl⟩)
  have hj_run : altitude h (leftTunnelColumn w j) = altitude h j.castSucc :=
    congrArg h (adjacent_ray_runs j (batch.ray hjJ)).1
  rw [hj_run] at hj_lt
  exact vis.2.2.2 ⟨g', hj_lt, hlt_gg',
    hat.symm ▸ hrunL.trans (Nat.le_of_lt hg'_span.1),
    hat.symm ▸ (Nat.le_of_lt hg'_span.2).trans hrunR⟩

end MapFolding.RayDiagram.Sweep
