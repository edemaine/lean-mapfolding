import MapFolding.PackedBoundary

/-! The two level tests for nested spans can be checked on the word
and the containment relation alone. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool} {s t : TunnelWallOrder first w.get}
    {u v a b : Column w} {i j : Fin w.length}

open RayParity

variable {g : Column w} {y : WordPoint w → Nat} {d : Bool}

structure Horizontal (s : TunnelWallOrder first w.get) (y : WordPoint w → Nat) : Prop where
  gaps : ∀ g, y (gapLeft w g) < y (gapRight w g)
  chain : ∀ {a b}, a ≠ b → GapOverlap y a b → Inner s a b ∨ Inner s b a
  nested : ∀ {a b}, Inner s a b →
    y (gapLeft w b) ≤ y (gapLeft w a) ∧ y (gapRight w a) ≤ y (gapRight w b)

/-- At either boundary of any consecutive stretch strictly inside g,
the column on the inside has the level of g. -/
def BoundaryLevels (s : TunnelWallOrder first w.get) :=
  ∀ ⦃j : Fin w.length⦄ ⦃a b g : Column w⦄, Ends j a b →
    Inner s a g → ¬ Inner s b g → level w a = level w g

theorem Spans.horizontal (h : Spans s y) : Horizontal s y :=
  ⟨h.gaps,h.chain,h.nested⟩

/-- An adjacent gap across a ray leaves a containing span exactly
when the ray is at the corresponding end of that span. -/
theorem Horizontal.contact (h : Horizontal s y) (inside : Inner s a g)
    (adj : edge d a = edge (!d) b) :
    ¬ Inner s b g ↔ y (edge d a) = y (edge d g) := by
  have l := h.gaps a
  have r := h.gaps b
  have bounds := h.nested inside
  have eq := congrArg y adj
  constructor
  · intro out
    by_contra ne
    have diff : b ≠ g := by
      rintro rfl
      cases d <;> simp only [edge,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
        at eq ⊢ <;> omega
    have overlap : GapOverlap y b g := by
      cases d <;> simp only [GapOverlap,edge,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ↓reduceIte] at ne eq ⊢ <;> omega
    have := h.nested ((h.chain diff overlap).resolve_left out)
    cases d <;> simp only [edge,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
      at eq ⊢ <;> omega
  · intro same other
    have := h.nested other
    cases d <;> simp only [edge,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
      at same eq ⊢ <;> omega

private theorem ray_edges (ends : Ends j a b) (ray : (w.get j).switchWalls = true) :
    ∃ d, edge d a = markerPoint j ∧ edge (!d) b = markerPoint j := by
  obtain ⟨l,r⟩ := adjacent_ray_gaps j ray
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases dir : goingRight w j.val <;>
    simp only [leftTunnelColumn,rightTunnelColumn,dir,Bool.false_eq_true,↓reduceIte] at l r
  all_goals first | exact ⟨true,l,r⟩ | exact ⟨false,r,l⟩

private theorem turn_nested (s : TunnelWallOrder first w.get) (ends : Ends j a b)
    (turn : (w.get j).switchWalls = false) : Inner s a b ∨ Inner s b a := by
  have step := s.step j
  generalize w.get j = c at turn step
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases c <;>
    simp [Junction.switchWalls,TunnelStep] at turn step
  all_goals first | exact .inl step | exact .inr step

theorem Spans.boundaryLevels (h : Spans s y) : BoundaryLevels s := by
  intro j a b g ends ag out
  cases ray : (w.get j).switchWalls
  · have equal : level w a = level w j.castSucc ∧ level w b = level w j.castSucc := by
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨rfl,turn_level ray⟩
      · exact ⟨turn_level ray,rfl⟩
    by_cases same : g = b
    · exact same.symm ▸ equal.1.trans equal.2.symm
    have ab := (turn_nested s ends ray).resolve_right fun ba => out (ba.trans ag)
    have gb : Inner s g b :=
      (LaminarTunnels.containers_comparable (s.laminar same)
        (show (wallInterval s.wallRank a).1 ≤ (wallInterval s.wallRank a).2
          from Nat.le_of_lt (s.ordered a)) ag ab).resolve_right out
    refine equal.1.trans (h.turns ray ?_).symm
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨ag,gb⟩
    · exact .inr ⟨ag,gb⟩
  · obtain ⟨d,l,r⟩ := ray_edges ends ray
    apply h.rays ag (d := d) _ ((h.horizontal.contact ag (l.trans r.symm)).mp out)
    rw [l]
    exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)

theorem Horizontal.spans (h : Horizontal s y) (levels : BoundaryLevels s) : Spans s y := by
  refine ⟨h.gaps,h.chain,h.nested,?_,?_⟩
  · intro j turn g mid
    rcases mid with ⟨l,r⟩ | ⟨l,r⟩
    · exact (levels (j := j) (.inl ⟨rfl,rfl⟩) l (Inner.asymm r)).symm
    · exact (levels (j := j) (.inr ⟨rfl,rfl⟩) l (Inner.asymm r)).symm.trans (turn_level turn)
  · intro d a b ab no eq
    obtain ⟨j,m,ray⟩ := exists_ray_of_not_station no
    obtain ⟨g,ends⟩ : ∃ g, Ends j a g := by
      rcases at_marker m.symm with rfl | rfl
      · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨e,l,r⟩ := ray_edges ends ray
    have same : d = e := edge_injective a (m.symm.trans l.symm)
    subst e
    exact levels ends ab ((h.contact ab (l.trans r.symm)).mpr eq)

theorem spans_iff_horizontal_levels : Spans s y ↔ Horizontal s y ∧ BoundaryLevels s :=
  ⟨fun h => ⟨h.horizontal,h.boundaryLevels⟩,fun h => h.1.spans h.2⟩

end MapFolding.RayDiagram.Sweep.Packed
