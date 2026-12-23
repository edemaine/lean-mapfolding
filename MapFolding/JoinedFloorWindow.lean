import MapFolding.NestedFloorDescent

/-! Join a terminal floor window to the portion of the floor beyond a departure. -/

namespace MapFolding.RayDiagram

open RayMatching

theorem check_with_departing_terminal_window
    {floor foot entry far stop : Nat}
    (floorPos : 0 < floor) (floorFoot : floor < foot) (footEntry : foot < entry)
    (entryStop : entry < stop) (stopFar : stop < far)
    {upper bottom rising descending inner extra : List Mark}
    (upperBefore : ∀ m ∈ upper, m.1 < floor)
    (old : check [⟨0,far,6,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,4,rising⟩,
      ⟨entry,foot,2,descending⟩] = true)
    (innerSorted : inner.Pairwise (fun m n => m.1 < n.1))
    (extraSorted : extra.Pairwise (fun m n => m.1 < n.1))
    (innerBounds : ∀ m ∈ inner, foot < m.1 ∧ m.1 < entry)
    (extraBounds : ∀ m ∈ extra, entry < m.1 ∧ m.1 < stop)
    (entryClear : ∀ m ∈ bottom, m.1 ≠ entry)
    (stopClear : ∀ m ∈ bottom, m.1 ≠ stop)
    (copies : ∀ m ∈ descending, m ∈ inner)
    (innerMatched : ∀ m ∈ inner, m ∈ bottom)
    (extraMatched : ∀ m ∈ extra, m ∈ bottom)
    (preserves : ∀ l h, (l,h) ∈ (Run.mk entry foot 2 descending).segments →
      gapBalance l h inner = gapBalance l h bottom)
    (innerGaps : ∀ p ∈ (foot :: inner.map Prod.fst ++ [entry]).zip (inner.map Prod.fst ++ [entry]),
      gapBalance p.1 p.2 bottom = 0)
    (extraGaps : ∀ p ∈ (entry :: extra.map Prod.fst ++ [stop]).zip (extra.map Prod.fst ++ [stop]),
      gapBalance p.1 p.2 bottom = 0) :
    check [⟨0,far,6,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,4,rising⟩,
      ⟨entry,foot,2,descending⟩,⟨foot,stop,1,inner ++ extra⟩] = true := by
  let d : Run := ⟨entry,foot,2,descending⟩
  let e : Run := ⟨foot,stop,1,inner ++ extra⟩
  have footStop := footEntry.trans entryStop
  have ordered : e.wellOrdered = true := by
    apply ordered_forward_run footStop
    · exact List.pairwise_append.mpr ⟨innerSorted,extraSorted,
        fun m mm n nn => (innerBounds m mm).2.trans (extraBounds n nn).1⟩
    · intro m mem
      rcases List.mem_append.mp mem with h | h
      · exact ⟨(innerBounds m h).1,(innerBounds m h).2.trans entryStop⟩
      · exact ⟨footEntry.trans (extraBounds m h).1,(extraBounds m h).2⟩
  have dOrder : d.wellOrdered = true := List.all_eq_true.mp (ordered_of_check old) d (by simp [d])
  refine check_nested_floor_descent floorPos floorFoot footEntry (entryStop.trans stopFar)
    footStop stopFar entryStop.ne.symm upperBefore old ordered stopClear
    (fun m mm _ => List.mem_append_left _ (copies m mm)) ?_ ?_ ?_
  · intro m mem
    exact (List.mem_append.mp mem).elim (innerMatched m) (extraMatched m)
  · intro l h seg
    have bound := (d.point_between_edges dOrder (Run.segment_endpoints_mem seg).2).2
    have hEntry : h ≤ entry := by
      simpa only [d,Run.right,Nat.max_eq_left footEntry.le] using bound
    have noExtra : extra.filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr fun m mem => by
        have outside : ¬ m.1 < h := (hEntry.trans_lt (extraBounds m mem).1).not_gt
        simp [outside]
    rw [min_eq_left (hEntry.trans entryStop.le), ← preserves l h seg]
    simp only [gapBalance,balanceWhere,List.filter_append,noExtra,List.append_nil]
  · intro l h seg
    let xs := foot :: inner.map Prod.fst
    let ys := extra.map Prod.fst ++ [stop]
    have low (x : Nat) (mem : x ∈ xs) : x ≤ entry := by
      rcases List.mem_cons.mp mem with rfl | mark
      · exact footEntry.le
      · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mark
        exact (innerBounds m mm).2.le
    have high (y : Nat) (mem : y ∈ ys) : entry ≤ y := by
      rcases List.mem_append.mp mem with mark | endpoint
      · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mark
        exact (extraBounds m mm).1.le
      · obtain rfl := List.mem_singleton.mp endpoint
        exact entryStop.le
    have points : e.pointsLeftToRight = xs ++ ys := by
      rw [Run.pointsLeftToRight_eq,Run.marksLeftToRight,show e.forward = true from decide_eq_true footStop]
      simp [e,xs,ys,Run.left,Run.right,Nat.min_eq_left footStop.le,Nat.max_eq_right footStop.le,List.append_assoc]
    change (l,h) ∈ e.pointsLeftToRight.zip e.pointsLeftToRight.tail at seg
    rw [points] at seg
    apply balanced_joined_segments xs ys entry bottom low high entryClear ?_ extraGaps (l,h) seg
    simpa only [xs,List.cons_append,List.tail_cons] using innerGaps

end MapFolding.RayDiagram
