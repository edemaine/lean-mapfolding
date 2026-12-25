import MapFolding.SweepHistory
import MapFolding.SweepCharges

/-! Counter-update rules for `Chain` across station and ray-batch events:
since the counter of the bottom-most active frame is unconstrained by `Chain`,
updating the counters of all non-last active frames via `counter_start`,
`counter_same`, and `counter_hit` turns the predicted next-slab counters
(`nextStation` / `nextRay`) into `counter x h (t + 1)`. -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {F G : Column w → Frame} {k : Column w → Int}
    {L R P S : List (Column w)} {B C : Pages} {f : Frame} {n : Int}

noncomputable def nextStation (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (t : Nat) (L : List (Column w)) (g : Column w) : Int :=
  if g ∈ L then counter x h t g else 0

noncomputable def nextRay (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (t : Nat) (P : List (Column w)) (r : Ray) (g : Column w) : Int :=
  if g ∈ P then
    if P.getLast? = some g then counter x h t g + r.turn else counter x h t g
  else 0

/-- Replacing the counter function on a duplicate-free list `R` preserves `Chain`
whenever the two functions agree on every non-last element of `R`. -/
theorem Chain.recount {k₁ k₂ : Column w → Int} (nodup : R.Nodup)
    (eq : ∀ g ∈ R, R.getLast? ≠ some g → k₁ g = k₂ g)
    (ch : Chain B f n (nodes F k₁ R)) : Chain B f n (nodes F k₂ R) := by
  induction R generalizing f n with
  | nil => exact .nil
  | cons a L ih =>
    cases ch with
    | cons credit child ready tail =>
      cases L with
      | nil => exact .cons credit child ready .nil
      | cons b L' =>
        obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp nodup
        have hnotlast : (a :: b :: L').getLast? ≠ some a := by
          intro hlast
          rw [List.getLast?_cons_cons] at hlast
          exact ha_not (List.mem_of_getLast? hlast)
        have hka : k₁ a = k₂ a := eq a List.mem_cons_self hnotlast
        refine .cons credit child ready (ih hnd' ?_ (hka ▸ tail))
        intro g hg hnl
        refine eq g (List.mem_cons_of_mem _ hg) ?_
        rwa [List.getLast?_cons_cons]

theorem Chain.station_update (D : Scene x h) (l : Slab x h t L) (m : Slab x h (t + 1) R)
    (miss : ∀ j, AtColumn x t j → (w.get j).switchWalls = false)
    (ch : Chain B f n (nodes F (nextStation x h t L) R)) :
    Chain B f n (nodes F (counter x h (t + 1)) R) := by
  refine ch.recount m.nodup fun g hg hnl => ?_
  have occ : Occupied x h (t + 1) g := m.occupied hg hnl
  unfold nextStation
  split
  · rename_i hgL
    have hmiss : ∀ j, VisibleToGap x h j g → ¬ AtColumn x t j := fun j vis atj => by
      have h1 := vis.1
      have h2 := miss j atj
      rw [h2] at h1
      exact Bool.false_ne_true h1
    exact (counter_same D occ hmiss).symm
  · rename_i hgL
    exact (counter_start D (l.start_eq m hgL hg) occ).symm

theorem Chain.ray_update {P : List (Column w)} {r : Ray} {J : List (Fin w.length)}
    (D : Scene x h)
    (l : Slab x h t (P ++ J.map (leftTunnelColumn w)))
    (m : Slab x h (t + 1) (P ++ J.map (rightTunnelColumn w)))
    (batch : RayBatch x t r J)
    (ch : Chain B f n (nodes F (nextRay x h t P r) (P ++ J.map (rightTunnelColumn w)))) :
    Chain B f n (nodes F (counter x h (t + 1)) (P ++ J.map (rightTunnelColumn w))) := by
  refine ch.recount m.nodup fun g hg hnl => ?_
  have occ : Occupied x h (t + 1) g := m.occupied hg hnl
  unfold nextRay
  split
  · rename_i hgP
    split
    · rename_i hlast
      obtain ⟨j, vis, atj, hlab⟩ := batch_hit D l m batch hlast
      have hsr : signedRay (w.get j) = r.turn := by
        unfold signedRay
        rw [hlab]
        rfl
      rw [counter_hit D occ vis atj, hsr]
    · rename_i hnotlast
      exact (counter_same D occ (batch_miss D l m batch hgP hnotlast)).symm
  · rename_i hgP
    have hgJ : g ∈ J.map (rightTunnelColumn w) :=
      (List.mem_append.mp hg).resolve_left hgP
    obtain ⟨j, hjJ, rfl⟩ := List.mem_map.mp hgJ
    have hleft : x (gapLeft w (rightTunnelColumn w j)) = t := by
      rw [(adjacent_ray_gaps j (batch.ray hjJ)).2]
      exact (batch.mem j).mp hjJ
    exact (counter_start D hleft occ).symm

end MapFolding.RayDiagram.Sweep.Book
