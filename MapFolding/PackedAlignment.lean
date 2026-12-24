import MapFolding.PackedChoice

/-! In nested spans the split pairs are exactly the aligned pairs
of distinct rays, oriented by which incident tunnels are inside. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {p q : WordPoint w} {a b g : Column w} {j : Fin w.length} {d : Bool}
    {y : WordPoint w → Nat}

variable {i k : Fin w.length}

private theorem split_sides (ri : (w.get i).switchWalls = true)
    (rj : (w.get j).switchWalls = true) (page : i.val % 2 = j.val % 2) :
    Split s i j ↔
    ((Inner s (leftTunnelColumn w i) (leftTunnelColumn w j) ∧
      Inner s (rightTunnelColumn w i) (rightTunnelColumn w j)) ∨
     (Inner s (leftTunnelColumn w i) (rightTunnelColumn w j) ∧
      Inner s (rightTunnelColumn w i) (leftTunnelColumn w j))) := by
  unfold Split leftTunnelColumn rightTunnelColumn
  rw [ri,rj]
  simp only [page, true_and]
  split_ifs <;> tauto

theorem Split.aligned (split : Split s i j) (h : Spans s y) :
    y (markerPoint i) = y (markerPoint j) := by
  obtain ⟨li,rii⟩ := adjacent_ray_gaps i split.1
  obtain ⟨lj,rjj⟩ := adjacent_ray_gaps j split.2.1
  have l := h.gaps (leftTunnelColumn w i)
  rw [li] at l
  rcases (split_sides split.1 split.2.1 split.2.2.1).mp split with ⟨a,b⟩ | ⟨a,b⟩
  · have x := (h.nested a).2
    have z := (h.nested b).1
    rw [li,lj] at x
    rw [rii,rjj] at z
    exact le_antisymm x z
  · have x := (h.nested a).1
    have z := (h.nested b).2
    have r := h.gaps (rightTunnelColumn w i)
    rw [rjj] at x
    rw [lj] at z
    rw [rii] at r
    omega

theorem at_ray (ri : (w.get i).switchWalls = true) (s : TunnelWallOrder first w.get)
    (y : WordPoint w → Nat) :
    refineX s y (markerPoint i) = (2*radius w+1) * y (markerPoint i) + radius w := by
  have no := markerPoint_not_station ((switchWalls_eq_isRay i).symm.trans ri)
  simp only [refineX,offset,ite_eq_right no]

theorem split_of_aligned_inner {x : WordPoint w → Nat} (p : Placement s x)
    (ri : (w.get i).switchWalls = true) (rj : (w.get j).switchWalls = true)
    (eq : x (markerPoint i) = x (markerPoint j))
    (inside : Inner s (leftTunnelColumn w i) (leftTunnelColumn w j)) : Split s i j := by
  refine (split_sides ri rj (p.page i j ri rj eq)).mpr (.inl ⟨inside,?_⟩)
  obtain ⟨li,rii⟩ := adjacent_ray_gaps i ri
  obtain ⟨lj,rjj⟩ := adjacent_ray_gaps j rj
  have a := p.gaps (leftTunnelColumn w i)
  have b := p.gaps (leftTunnelColumn w j)
  have c := p.gaps (rightTunnelColumn w i)
  have d := p.gaps (rightTunnelColumn w j)
  obtain ⟨u,v⟩ := adjacent_ray_runs i ri
  obtain ⟨m,n⟩ := adjacent_ray_runs j rj
  refine p.preserve (t := x (markerPoint i) - 1) ?_ ?_ ?_ ?_ (u.trans v.symm) (m.trans n.symm) inside
  all_goals
    unfold Live
    simp only [li,rii,lj,rjj,eq] at a b c d ⊢
    omega

theorem Spans.aligned_iff (h : Spans s y) (ri : (w.get i).switchWalls = true)
    (rj : (w.get j).switchWalls = true) (ne : i ≠ j) :
    y (markerPoint i) = y (markerPoint j) ↔ Split s i j ∨ Split s j i := by
  refine ⟨fun eq => ?_,fun split => split.elim (fun a => a.aligned h) (fun b => (b.aligned h).symm)⟩
  have e : refineX s y (markerPoint i) = refineX s y (markerPoint j) := by
    rw [at_ray ri,at_ray rj,eq]
  have l := (adjacent_ray_gaps i ri).1
  have r := (adjacent_ray_gaps j rj).1
  have diff : leftTunnelColumn w i ≠ leftTunnelColumn w j := by
    intro same
    rw [same,r] at l
    exact ne (markerPoint_injective l.symm)
  have a := h.gaps (leftTunnelColumn w i)
  have b := h.gaps (leftTunnelColumn w j)
  have ov : GapOverlap y (leftTunnelColumn w i) (leftTunnelColumn w j) := by
    unfold GapOverlap
    simp only [l,r,eq] at a b ⊢
    exact ⟨a,b⟩
  exact (h.chain diff ov).imp (split_of_aligned_inner h.placement ri rj e)
    (split_of_aligned_inner h.placement rj ri e.symm)

/-- Two distinct inner rays of the same outer ray must also form
a split pair. An incomparable pair rules out all nested spans. -/
theorem Spans.no_fork (h : Spans s y) (ij : Split s i j) (kj : Split s k j) (ne : i ≠ k) :
    Split s i k ∨ Split s k i :=
  (h.aligned_iff ij.1 kj.1 ne).mp ((ij.aligned h).trans (kj.aligned h).symm)

end MapFolding.RayDiagram.Sweep.Packed
