import MapFolding.SweepRunOrder

/-! Separate coincident stations of a coarse horizontal assignment.
Order the stations by the lower wall of the outer incident tunnel. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {p q : WordPoint w} {a b g : Column w} {j : Fin w.length} {d : Bool}

def edge (d : Bool) (g : Column w) : WordPoint w :=
  if d then gapRight w g else gapLeft w g

theorem incident (g : Column w) (d : Bool) :
    edge d g = g.castSucc ∨ edge d g = g.succ := by
  cases d <;> cases h : goingRight w g.val <;> simp [edge, gapLeft, gapRight, h]

theorem end_exists (p : WordPoint w) : ∃ (d : Bool) (g : Column w), edge d g = p := by
  have aux (g : Column w) (e : p = g.castSucc ∨ p = g.succ) : ∃ d, edge d g = p := by
    cases h : goingRight w g.val <;> rcases e with rfl | rfl
    · exact ⟨true, by simp [edge, gapRight, h]⟩
    · exact ⟨false, by simp [edge, gapLeft, h]⟩
    · exact ⟨false, by simp [edge, gapLeft, h]⟩
    · exact ⟨true, by simp [edge, gapRight, h]⟩
  have : ∃ g : Column w, p = g.castSucc ∨ p = g.succ := by
    by_cases e : p.val = 0
    · exact ⟨0, .inl (Fin.ext e)⟩
    · exact ⟨⟨p.val-1, by omega⟩, .inr (Fin.ext (by simp; omega))⟩
  obtain ⟨g, hg⟩ := this
  obtain ⟨d, hd⟩ := aux g hg
  exact ⟨d,g,hd⟩

theorem edge_injective (a : Column w) : Function.Injective (fun d => edge d a) := by
  intro d e h
  have ne : a.castSucc ≠ a.succ := fun h => by
    have := congrArg Fin.val h
    simp at this
  cases d <;> cases e <;> cases dir : goingRight w a.val <;>
    simp_all [edge,gapLeft,gapRight,Ne.symm ne]

theorem at_marker (h : edge d g = markerPoint j) : g = j.castSucc ∨ g = j.succ := by
  have e := congrArg Fin.val h
  rcases incident g d with f | f <;> rw [f] at e <;>
    simp only [markerPoint, Fin.val_castSucc, Fin.val_succ] at e
  · exact .inr (Fin.ext e)
  · exact .inl (Fin.ext (Nat.succ.inj e))

theorem marker_of_distinct {e : Bool} (ne : a ≠ b) (eq : edge d a = edge e b) :
    ∃ j : Fin w.length, edge d a = markerPoint j := by
  have same := congrArg Fin.val eq
  have h : 0 < (edge d a).val ∧ (edge d a).val ≤ w.length := by
    have dif : a.val ≠ b.val := fun h => ne (Fin.ext h)
    rcases incident a d with u | u <;> rcases incident b e with v | v <;>
      rw [u,v] at same <;> rw [u] <;>
      simp only [Fin.val_succ, Fin.val_castSucc] at same ⊢ <;> omega
  exact ⟨⟨(edge d a).val-1,by omega⟩, Fin.ext (by simp [markerPoint]; omega)⟩

theorem turn_edges (turn : (w.get j).switchWalls = false) :
    edge (goingRight w j.val) j.castSucc = markerPoint j ∧
    edge (goingRight w j.val) j.succ = markerPoint j := by
  have dir := directions_step j
  rw [show (toRay w[j.val]).isSome = false from (switchWalls_eq_isRay j).symm.trans turn] at dir
  simp only [Fin.val_succ] at dir
  cases h : goingRight w j.val <;> simp [edge,gapRight,gapLeft,dir,h,markerPoint]

theorem turn_of_station (st : IsStation w (markerPoint j)) : (w.get j).switchWalls = false := by
  cases h : (w.get j).switchWalls
  · rfl
  · exact (markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans h) st).elim

theorem station_side {e : Bool} (st : IsStation w (edge d a)) (eq : edge d a = edge e b) : d = e := by
  by_cases same : a = b
  · subst b; exact edge_injective a eq
  obtain ⟨j,mark⟩ := marker_of_distinct same eq
  obtain ⟨l,r⟩ := turn_edges (turn_of_station (mark ▸ st))
  have side {f : Bool} {g : Column w} (h : edge f g = markerPoint j) : f = goingRight w j.val := by
    rcases at_marker h with rfl | rfl
    · exact edge_injective _ (h.trans l.symm)
    · exact edge_injective _ (h.trans r.symm)
  exact (side mark).trans (side (eq.symm.trans mark)).symm

def depth (s : TunnelWallOrder first w.get) (g : Column w) := (s.wallRank (false,g)).val

theorem depth_inj (s : TunnelWallOrder first w.get) : Function.Injective (depth s) :=
  fun _ _ eq => congrArg Prod.snd (s.distinct (Fin.ext eq))

theorem depth_lt (ab : Inner s a b) : depth s b < depth s a := ab.1

private theorem exists_anchor (s : TunnelWallOrder first w.get) (p : WordPoint w) :
    ∃ g : Column w, (∃ d, edge d g = p) ∧ ∀ d a, edge d a = p → depth s g ≤ depth s a := by
  classical
  let set := Finset.univ.filter fun a : Column w => ∃ d, edge d a = p
  obtain ⟨d,a,h⟩ := end_exists p
  obtain ⟨g,mem,best⟩ := Finset.exists_min_image set (depth s)
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,h⟩⟩
  exact ⟨g,(Finset.mem_filter.mp mem).2,fun e b he =>
    best b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,he⟩)⟩

noncomputable def anchor (s : TunnelWallOrder first w.get) (p : WordPoint w) :=
  (exists_anchor s p).choose

theorem anchor_min (s : TunnelWallOrder first w.get) (d : Bool) (g : Column w) :
    depth s (anchor s (edge d g)) ≤ depth s g :=
  (exists_anchor s _).choose_spec.2 d g rfl

theorem anchor_edge (s : TunnelWallOrder first w.get) (st : IsStation w (edge d a)) :
    edge d (anchor s (edge d a)) = edge d a := by
  obtain ⟨e,h⟩ := (exists_anchor s (edge d a)).choose_spec.1
  have same := station_side st h.symm
  exact same.symm ▸ h

abbrev radius (w : List Junction) := 2*(w.length+1)

theorem bounded (s : TunnelWallOrder first w.get) (a : Column w) : depth s a < radius w :=
  (s.wallRank (false,a)).isLt

noncomputable def offset (s : TunnelWallOrder first w.get) (p : WordPoint w) : Nat := by
  classical
  exact if IsStation w p then
    if edge true (anchor s p) = p then radius w - 1 - depth s (anchor s p)
    else radius w + 1 + depth s (anchor s p)
  else radius w

noncomputable def refineX (s : TunnelWallOrder first w.get) (y : WordPoint w → Nat)
    (p : WordPoint w) := (2*radius w+1)*y p + offset s p

variable {y : WordPoint w → Nat}

theorem offset_le (s : TunnelWallOrder first w.get) (p : WordPoint w) : offset s p ≤ 2*radius w := by
  have := bounded s (anchor s p)
  unfold offset
  split_ifs <;> omega

theorem strict (s : TunnelWallOrder first w.get) (lt : y p < y q) :
    refineX s y p < refineX s y q := by
  have step := Nat.mul_le_mul_left (2*radius w+1) (show y p + 1 ≤ y q from lt)
  rw [Nat.mul_add, Nat.mul_one] at step
  have := offset_le s p
  unfold refineX
  omega

theorem reflect_le (h : refineX s y p ≤ refineX s y q) : y p ≤ y q :=
  le_of_not_gt fun lt => (strict s lt).not_ge h

theorem offset_station (s : TunnelWallOrder first w.get) (st : IsStation w (edge d a)) :
    offset s (edge d a) = if d then radius w - 1 - depth s (anchor s (edge d a))
      else radius w + 1 + depth s (anchor s (edge d a)) := by
  have iff : edge true (anchor s (edge d a)) = edge d a ↔ d = true :=
    ⟨fun eq => station_side st eq.symm, fun eq => by subst d; exact anchor_edge s st⟩
  simp [offset,st,iff]

theorem separate (st : IsStation w p) (eq : refineX s y p = refineX s y q) : p = q := by
  have e := le_antisymm (reflect_le eq.le) (reflect_le eq.ge)
  unfold refineX at eq
  rw [e] at eq
  have same := Nat.add_left_cancel eq
  obtain ⟨d,a,rfl⟩ := end_exists p
  obtain ⟨f,b,rfl⟩ := end_exists q
  rw [offset_station s st] at same
  have ba := bounded s (anchor s (edge d a))
  have bb := bounded s (anchor s (edge f b))
  by_cases other : IsStation w (edge f b)
  · rw [offset_station s other] at same
    have df : d = f := by cases d <;> cases f <;> simp at same ⊢ <;> omega
    subst f
    have keys : depth s (anchor s (edge d a)) = depth s (anchor s (edge d b)) := by
      split at same <;> omega
    exact (anchor_edge s st).symm.trans ((congrArg (edge d) (depth_inj s keys)).trans
      (anchor_edge s other))
  · rw [show offset s (edge f b) = radius w by simp [offset,other]] at same
    split at same <;> omega

end MapFolding.RayDiagram.Sweep.Packed
