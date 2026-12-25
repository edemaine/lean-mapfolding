import MapFolding.SweepUpdate
import MapFolding.SweepMirror
import MapFolding.SweepProgress

/-! Book-history bookkeeping before and after a ray-batch event:
1. `ray_before` splits the incoming active chain into the unchanged prefix `P`
   and the zero-counter `plain` moving suffix, and extracts existing seams for
   every moving frame.
2. `ray_after` extends the frame map `F` across the newly started right-side
   tunnels via `M`, updates counters with `Chain.ray_update`, and advances
   `History` to produce `Built` at `t + 1`. -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {P : List (Column w)} {r : Ray} {J : List (Fin w.length)}
    {B C : Pages} {F : Column w → Frame} {f : Frame} {n : Int}
    {M : Frame → Frame}

theorem ray_before (D : Scene x h)
    (l : Slab x h t (P ++ J.map (leftTunnelColumn w)))
    (batch : RayBatch x t r J) (prev : History x h t B F) :
    nodes F (counter x h t) (P ++ J.map (leftTunnelColumn w)) =
      nodes F (counter x h t) P ++ plain ((J.map (leftTunnelColumn w)).map F) ∧
    ∀ a ∈ (J.map (leftTunnelColumn w)).map F, B.seam a.lo a.hi := by
  constructor
  · rw [nodes_append]
    congr 1
    unfold nodes plain
    simp only [List.map_map]
    refine List.map_congr_left fun j hjJ => ?_
    have hright : x (gapRight w (leftTunnelColumn w j)) = t := by
      rw [(adjacent_ray_gaps j (batch.ray hjJ)).1]
      exact (batch.mem j).mp hjJ
    simp [counter_end D hright]
  · intro a ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    have hact : Active x t g := (l.mem g).mp (List.mem_append_right P hg)
    exact prev.seam hact.1

theorem ray_after (D : Scene x h)
    (l : Slab x h t (P ++ J.map (leftTunnelColumn w)))
    (m : Slab x h (t + 1) (P ++ J.map (rightTunnelColumn w)))
    (batch : RayBatch x t r J) (prev : History x h t B F)
    (grow : Grows B C) (root : Ready C f)
    (move : ∀ a ∈ (J.map (leftTunnelColumn w)).map F, Fresh B C (M a) ∧ Shifted C r a (M a))
    (ch : Chain C f n (nodes F (nextRay x h t P r) P ++
      plain (((J.map (leftTunnelColumn w)).map F).map M))) :
    Built x h (t + 1) (P ++ J.map (rightTunnelColumn w)) := by
  classical
  have hinj_right : ∀ j₁ ∈ J, ∀ j₂ ∈ J,
      rightTunnelColumn w j₁ = rightTunnelColumn w j₂ → j₁ = j₂ :=
    (List.nodup_map_iff_inj_on batch.nodup).mp (List.nodup_append.mp m.nodup).2.1
  let G : Column w → Frame := fun g =>
    if h : ∃ j ∈ J, rightTunnelColumn w j = g then
      M (F (leftTunnelColumn w (Classical.choose h)))
    else F g
  have hG_right : ∀ {j}, j ∈ J → G (rightTunnelColumn w j) = M (F (leftTunnelColumn w j)) := by
    intro j hjJ
    have hex : ∃ i ∈ J, rightTunnelColumn w i = rightTunnelColumn w j := ⟨j, hjJ, rfl⟩
    dsimp only [G]
    rw [dite_eq_left hex]
    obtain ⟨hiJ, hi_eq⟩ := Classical.choose_spec hex
    rw [hinj_right _ hiJ j hjJ hi_eq]
  have hG_same : ∀ g, x (gapLeft w g) < t → G g = F g := by
    intro g hlt
    dsimp only [G]
    refine dite_eq_right ?_
    rintro ⟨j, hjJ, rfl⟩
    have hleft : x (gapLeft w (rightTunnelColumn w j)) = t := by
      rw [(adjacent_ray_gaps j (batch.ray hjJ)).2]
      exact (batch.mem j).mp hjJ
    omega
  have hG_prefix : ∀ g ∈ P, G g = F g := fun g hgP =>
    hG_same g ((l.mem g).mp (List.mem_append_left _ hgP)).1
  have hnodes_eq :
      nodes G (nextRay x h t P r) (P ++ J.map (rightTunnelColumn w)) =
      nodes F (nextRay x h t P r) P ++
        plain (((J.map (leftTunnelColumn w)).map F).map M) := by
    rw [nodes_append, nodes_congr hG_prefix (fun _ _ => rfl)]
    congr 1
    unfold nodes plain
    simp only [List.map_map]
    refine List.map_congr_left fun j hjJ => ?_
    have hnotP : rightTunnelColumn w j ∉ P := by
      intro hmemP
      have hlt : x (gapLeft w (rightTunnelColumn w j)) < t :=
        ((l.mem _).mp (List.mem_append_left _ hmemP)).1
      have hleft : x (gapLeft w (rightTunnelColumn w j)) = t := by
        rw [(adjacent_ray_gaps j (batch.ray hjJ)).2]
        exact (batch.mem j).mp hjJ
      omega
    simp only [Function.comp_apply, nextRay, ite_eq_right hnotP, hG_right hjJ]
  have chG : Chain C f n (nodes G (nextRay x h t P r) (P ++ J.map (rightTunnelColumn w))) :=
    hnodes_eq.symm ▸ ch
  have chNext : Chain C f n (nodes G (counter x h (t + 1)) (P ++ J.map (rightTunnelColumn w))) :=
    chG.ray_update D l m batch
  have hMake : ∀ g, x (gapLeft w g) = t → Fresh B C (G g) := by
    intro g hgt
    have hgAct : Active x (t + 1) g := ⟨by omega, by have := D.order.gaps g; omega⟩
    have hgMem : g ∈ P ++ J.map (rightTunnelColumn w) := (m.mem g).mpr hgAct
    have hnotP : g ∉ P := fun hmemP => by
      have hlt := ((l.mem g).mp (List.mem_append_left _ hmemP)).1
      omega
    have hgJ : g ∈ J.map (rightTunnelColumn w) := (List.mem_append.mp hgMem).resolve_left hnotP
    obtain ⟨j, hjJ, rfl⟩ := List.mem_map.mp hgJ
    rw [hG_right hjJ]
    exact (move _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨j, hjJ, rfl⟩, rfl⟩)).1
  have hDone : ∀ i, AtColumn x t i → Recorded C G i := by
    intro i ati
    have hiJ : i ∈ J := (batch.mem i).mpr ati
    have hleft_lt : x (gapLeft w (leftTunnelColumn w i)) < t :=
      ((l.mem _).mp (List.mem_append_right P (List.mem_map.mpr ⟨i, hiJ, rfl⟩))).1
    refine Or.inl ⟨r, batch.label i hiJ, ?_⟩
    rw [hG_same _ hleft_lt, hG_right hiJ]
    exact (move _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, hiJ, rfl⟩, rfl⟩)).2
  exact ⟨C, G, f, n, prev.advance D m grow hG_same hMake hDone chNext, root, chNext⟩

end MapFolding.RayDiagram.Sweep.Book
