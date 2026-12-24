import MapFolding.PackedStations

/-! A sufficient condition using only spans that nest in the same way as
the tunnels. Stations may coincide with one another and with rays. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {p q : WordPoint w} {a b g : Column w} {j : Fin w.length} {d : Bool}
    {y : WordPoint w → Nat}

def Between (s : TunnelWallOrder first w.get) (j : Fin w.length) (g : Column w) : Prop :=
  BetweenTunnels (wallInterval s.wallRank g) (wallInterval s.wallRank j.castSucc)
    (wallInterval s.wallRank j.succ)

structure Spans (s : TunnelWallOrder first w.get) (y : WordPoint w → Nat) : Prop where
  gaps : ∀ g, y (gapLeft w g) < y (gapRight w g)
  chain : ∀ {a b}, a ≠ b → GapOverlap y a b → Inner s a b ∨ Inner s b a
  nested : ∀ {a b}, Inner s a b →
    y (gapLeft w b) ≤ y (gapLeft w a) ∧ y (gapRight w a) ≤ y (gapRight w b)
  turns : ∀ {j : Fin w.length}, (w.get j).switchWalls = false →
    ∀ {g}, Between s j g → level w g = level w j.castSucc
  rays : ∀ {d a b}, Inner s a b → ¬ IsStation w (edge d a) →
    y (edge d a) = y (edge d b) → level w a = level w b

theorem turn_station (turn : (w.get j).switchWalls = false) :
    IsStation w (markerPoint j) := by
  by_contra no
  obtain ⟨k, eq, ray⟩ := exists_ray_of_not_station no
  have := markerPoint_injective eq
  subst k
  exact Bool.false_ne_true (turn.symm.trans ray)

theorem edge_page (mark : edge d a = markerPoint j) :
    level w a % 2 = ((j.val : Int) + if d then 0 else 1) % 2 := by
  rw [level_mod_two]
  have e := congrArg Fin.val mark
  cases d <;> cases f : goingRight w a.val <;>
    simp [edge,gapLeft,gapRight,f,markerPoint] at e ⊢ <;> omega

theorem turn_level (turn : (w.get j).switchWalls = false) :
    level w j.succ = level w j.castSucc := by
  have next : level w j.succ = if goingRight w j.val then
      level w j.castSucc + RayFaceAccounting.signedRay (w.get j)
      else level w j.castSucc - RayFaceAccounting.signedRay (w.get j) := Fin.induction_succ ..
  have zero : RayFaceAccounting.signedRay (w.get j) = 0 := by
    generalize w.get j = c at turn ⊢
    cases c <;> first | rfl | contradiction
  simpa only [zero, add_zero, sub_zero, ite_self] using next

theorem Spans.intermediate (h : Spans s y) (turn : (w.get j).switchWalls = false)
    (mid : Between s j g) (left : edge d j.castSucc = markerPoint j)
    (right : edge d j.succ = markerPoint j) :
    y (edge d g) = y (markerPoint j) ∧ IsStation w (edge d g) ∧
      Between s j (anchor s (edge d g)) := by
  have same : y (edge d g) = y (markerPoint j) := by
    have l := congrArg y left
    have r := congrArg y right
    rcases mid with ⟨a,b⟩ | ⟨a,b⟩ <;>
      have lo := h.nested a <;> have hi := h.nested b <;>
      cases d <;> simp only [edge,Bool.false_eq_true,↓reduceIte] at l r ⊢ <;> omega
  have partner {k : Fin w.length} (mk : edge d g = markerPoint k) :
      Between s j k.castSucc ∧ Between s j k.succ ∧ (w.get k).switchWalls = false := by
    have ne : j ≠ k := by
      rintro rfl
      rcases at_marker mk with rfl | rfl <;>
        simp [Between,BetweenTunnels,InsideTunnel] at mid
    have page : j.val % 2 = k.val % 2 := by
      have hj := edge_page left
      have hk := edge_page mk
      rw [h.turns turn mid] at hk
      omega
    have cross := s.between_turn_tunnels_iff ne page turn
    rcases at_marker mk with rfl | rfl
    · exact ⟨mid,cross.1 mid⟩
    · exact ⟨(cross.2 mid).1,mid,(cross.2 mid).2⟩
  have st : IsStation w (edge d g) := by
    by_contra no
    obtain ⟨k,mk,ray⟩ := exists_ray_of_not_station no
    exact Bool.false_ne_true ((partner mk.symm).2.2.symm.trans ray)
  refine ⟨same,st,?_⟩
  by_cases eq : g = anchor s (edge d g)
  · exact eq ▸ mid
  obtain ⟨k,mk⟩ := marker_of_distinct eq (anchor_edge s st).symm
  rcases at_marker ((anchor_edge s st).trans mk) with e | e
  · rw [e]; exact (partner mk).1
  · rw [e]; exact (partner mk).2.1

theorem Spans.clear (h : Spans s y) : AvoidsIntermediateTunnels s (refineX s y) := by
  intro j turn g
  change Between s j g → ¬ InGap (refineX s y) (markerPoint j) g
  intro mid inside
  let d := goingRight w j.val
  obtain ⟨l,r⟩ := turn_edges turn
  obtain ⟨same,st,block⟩ := h.intermediate turn mid l r
  have bound : depth s (anchor s (markerPoint j)) < depth s (anchor s (edge d g)) := by
    have left := anchor_min s d j.castSucc
    have right := anchor_min s d j.succ
    rw [l] at left
    rw [r] at right
    rcases block with ⟨_,b⟩ | ⟨_,b⟩
    · exact right.trans_lt (depth_lt b)
    · exact left.trans_lt (depth_lt b)
  have off := offset_station s (d := d) (a := j.castSucc) (l.symm ▸ turn_station turn)
  rw [l] at off
  have off' := offset_station s st
  have ba := bounded s (anchor s (edge d g))
  have order : if d then refineX s y (edge d g) < refineX s y (markerPoint j)
      else refineX s y (markerPoint j) < refineX s y (edge d g) := by
    unfold refineX
    rw [same,off,off']
    dsimp only [d] at *
    split_ifs <;> omega
  cases dir : d
  · simp only [dir,Bool.false_eq_true,↓reduceIte,edge] at order
    exact inside.1.not_ge order.le
  · simp only [dir,↓reduceIte,edge] at order
    exact inside.2.not_ge order.le

theorem overlap_coarse (ov : GapOverlap (refineX s y) a b) : GapOverlap y a b := by
  have left (a b : Column w) (lt : refineX s y (edge false a) < refineX s y (edge true b)) :
      y (edge false a) < y (edge true b) := by
    refine lt_of_le_of_ne (reflect_le lt.le) fun eq => ?_
    have lo : radius w ≤ offset s (edge false a) := by
      by_cases st : IsStation w (edge false a)
      · rw [offset_station s st]; simp; omega
      · simp [offset,st]
    have hi : offset s (edge true b) ≤ radius w := by
      by_cases st : IsStation w (edge true b)
      · rw [offset_station s st]; simp; omega
      · simp [offset,st]
    unfold refineX at lt
    rw [eq] at lt
    omega
  exact ⟨left a b ov.1,left b a ov.2⟩

/-- A station closer to the edge of its block has a shallower
outer wall. A ray stays at the middle of its block. -/
theorem anchor_le (st : IsStation w (edge d a))
    (same : y (edge d a) = y (edge d g))
    (reaches : if d then refineX s y (edge d g) ≤ refineX s y (edge d a)
                else refineX s y (edge d a) ≤ refineX s y (edge d g)) :
    depth s (anchor s (edge d a)) ≤ depth s g := by
  have ba := bounded s (anchor s (edge d a))
  have bg := bounded s (anchor s (edge d g))
  have min := anchor_min s d g
  unfold refineX at reaches
  rw [same,offset_station s st] at reaches
  by_cases station : IsStation w (edge d g)
  · rw [offset_station s station] at reaches
    split_ifs at reaches <;> omega
  · rw [show offset s (edge d g) = radius w by simp [offset,station]] at reaches
    split_ifs at reaches <;> omega

theorem Spans.station_level (h : Spans s y) (ag : Inner s a g)
    (st : IsStation w (edge d a)) (ab : edge d a = edge d b)
    (outer : depth s b ≤ depth s g) : level w a = level w g := by
  have ne : a ≠ b := by have := depth_lt ag; intro e; rw [e] at this; omega
  obtain ⟨j,m⟩ := marker_of_distinct ne ab
  have turn := turn_of_station (m ▸ st)
  have levelA : level w a = level w j.castSucc := by
    rcases at_marker m with rfl | rfl
    · rfl
    · exact turn_level turn
  have mb := ab.symm.trans m
  by_cases gb : g = b
  · subst g
    rcases at_marker mb with rfl | rfl
    · exact levelA
    · exact levelA.trans (turn_level turn).symm
  have both : GapOverlap y g b := by
    have eg := h.nested ag
    have ea := h.gaps a
    have eb := h.gaps b
    have eq := congrArg y ab
    cases d <;> simp only [edge,Bool.false_eq_true,↓reduceIte] at eq <;>
      exact ⟨by omega,by omega⟩
  have inside := (h.chain gb both).resolve_right (fun bg => (depth_lt bg).not_ge outer)
  refine levelA.trans (h.turns turn (g := g) ?_).symm
  rcases at_marker m with rfl | rfl <;> rcases at_marker mb with rfl | rfl
  · contradiction
  · exact .inl ⟨ag,inside⟩
  · exact .inr ⟨ag,inside⟩
  · contradiction

/-- In fact the endpoint level test holds for every live descendant,
not only the nearest one. -/
theorem Spans.endpoint (h : Spans s y) (ag : Inner s a g) (d : Bool)
    (reaches : if d then refineX s y (edge d g) ≤ refineX s y (edge d a)
                else refineX s y (edge d a) ≤ refineX s y (edge d g)) :
    level w a = level w g := by
  have same : y (edge d a) = y (edge d g) := by
    have bounds := h.nested ag
    cases d
    · exact le_antisymm (reflect_le reaches) bounds.1
    · exact le_antisymm bounds.2 (reflect_le reaches)
  by_cases st : IsStation w (edge d a)
  · exact h.station_level ag st (anchor_edge s st).symm (anchor_le st same reaches)
  · exact h.rays ag st same

theorem Spans.placement (h : Spans s y) : Placement s (refineX s y) := by
  refine ⟨fun g => strict s (h.gaps g),separate,
    fun ne ov => h.chain ne (overlap_coarse ov),h.clear,?_⟩
  intro g t a _ live ag _ e
  rcases e with l | r
  · exact h.endpoint ag false (live.1.trans_eq l.symm)
  · exact h.endpoint ag true (r.trans_le live.2)

theorem Spans.solve (h : Spans s y) : solveWordCached w = true :=
  h.placement.solve

end MapFolding.RayDiagram.Sweep.Packed
