import MapFolding.SliceOverlap

/-! Excursions outside a horizontal window can be shortened in the
overlap graph because the intervals crossing a boundary overlap. -/

namespace MapFolding.RayDiagram.Segment

variable {runs : List Run} {lo hi : Nat}

private theorem segment_width (valid : RunConditions runs) (s : Segment runs) : s.left < s.right :=
  s.run.segment_lt (List.all_eq_true.mp valid.ordered s.run s.runMem) s.segmentMem

/-- A path between retained intervals can stay in an arbitrary window.
A detour outside one end may be replaced by the edge between the
intervals through which it leaves and reenters the window. -/
theorem connectedBelow_clip_iff_of_window (valid : RunConditions runs)
    (a b : InWindow runs lo hi) (h : Nat) :
    (clip valid a).ConnectedBelow h (clip valid b) ↔ a.val.ConnectedBelow h b.val := by
  rw [connectedBelow_clip_iff, ConnectedBelow]
  apply and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro path
    exact Relation.ReflTransGen.lift Subtype.val (fun _ _ edge => edge) a b path
  · intro path
    let reaches (t : InWindow runs lo hi) :=
      Relation.ReflTransGen (fun p q : InWindow runs lo hi => p.val.OverlapsBelow h q.val) a t
    have window : lo < hi := by have width := a.property; omega
    have maintain {s : Segment runs} (walk : Relation.ReflTransGen (OverlapsBelow h) a.val s) :
        (∀ mem : max lo s.left < min hi s.right, reaches ⟨s, mem⟩) ∧
        (s.right ≤ lo → ∃ t : InWindow runs lo hi,
          reaches t ∧ t.val.height ≤ h ∧ t.val.left < lo) ∧
        (hi ≤ s.left → ∃ t : InWindow runs lo hi,
          reaches t ∧ t.val.height ≤ h ∧ hi < t.val.right) := by
      induction walk with
      | refl =>
        have mem := a.property
        exact ⟨fun _ => .refl, fun left => (by omega : False).elim, fun right => (by omega : False).elim⟩
      | @tail p q _ edge ih =>
        have pWidth := segment_width valid p
        have overlap := edge.2.2
        unfold Overlaps at overlap
        refine ⟨?_, ?_, ?_⟩
        · intro qMem
          by_cases pMem : max lo p.left < min hi p.right
          · exact (ih.1 pMem).tail edge
          have side : p.right ≤ lo ∨ hi ≤ p.left := by omega
          rcases side with left | right
          · obtain ⟨t, atT, height, cross⟩ := ih.2.1 left
            have tMem := t.property
            exact atT.tail ⟨height, edge.2.1, by
              change t.val.left < q.right ∧ q.left < t.val.right
              omega⟩
          · obtain ⟨t, atT, height, cross⟩ := ih.2.2 right
            have tMem := t.property
            exact atT.tail ⟨height, edge.2.1, by
              change t.val.left < q.right ∧ q.left < t.val.right
              omega⟩
        · intro qLeft
          by_cases pMem : max lo p.left < min hi p.right
          · exact ⟨⟨p, pMem⟩, ih.1 pMem, edge.1, by change p.left < lo; omega⟩
          · exact ih.2.1 (by omega)
        · intro qRight
          by_cases pMem : max lo p.left < min hi p.right
          · exact ⟨⟨p, pMem⟩, ih.1 pMem, edge.1, by change hi < p.right; omega⟩
          · exact ih.2.2 (by omega)
    exact (maintain path).1 b.property

/-- The clipped intervals preserve the original components at every
height, including the height used by the within relation. -/
theorem within_clip_iff_of_window (valid : RunConditions runs) (a b : InWindow runs lo hi) :
    (clip valid a).Within (clip valid b) ↔ a.val.Within b.val := by
  rw [Within, clip_height]
  exact connectedBelow_clip_iff_of_window valid a b b.val.height

end MapFolding.RayDiagram.Segment
