import MapFolding.DiagramTunnels
import MapFolding.SlabOrder
import MapFolding.TunnelForest
import Mathlib.Data.Fintype.OfMap

/-! Orders of the component forest that accommodate a prescribed
direction whenever two separate components touch. -/

namespace MapFolding.RayDiagram.Segment

variable {runs : List Run}

/-- Two segments are siblings if their strict containers coincide. -/
def Siblings (a b : Segment runs) : Prop :=
  ∀ c, (a.Within c ∧ a ≠ c) ↔ (b.Within c ∧ b ≠ c)

private def containmentForest (valid : check runs = true) : TunnelForest (Segment runs) where
  inside a b := a.Within b ∧ a ≠ b
  irrefl a h := h.2 rfl
  trans ab bc := ⟨ab.1.trans bc.1, fun eq => ab.2 (ab.1.antisymm valid (eq.symm ▸ bc.1))⟩
  chain := by
    intro a b c ab ac
    by_cases same : b = c
    · exact Or.inl same
    exact (ab.1.containers_chain ac.1).elim (fun bc => Or.inr (Or.inl ⟨bc, same⟩))
      (fun cb => Or.inr (Or.inr ⟨cb, fun eq => same eq.symm⟩))

private theorem containmentForest_within (valid : check runs = true) (a b : Segment runs) :
    (containmentForest valid).Within a b ↔ a.Within b := by
  refine ⟨fun h => h.elim (fun eq => eq.symm ▸ Within.refl b) And.left, fun h => ?_⟩
  by_cases same : a = b
  · exact Or.inl same
  · exact Or.inr ⟨h, same⟩

/-- Incomparable segments lie in distinct branches with the same strict
ancestors. -/
theorem exists_sibling_ancestors (valid : check runs = true) {a b : Segment runs}
    (ab : ¬ a.Within b) (ba : ¬ b.Within a) :
    ∃ A B, a.Within A ∧ b.Within B ∧ ¬ A.Within B ∧ ¬ B.Within A ∧ Siblings A B := by
  let _ : Fintype (Segment runs) := Fintype.ofList (all runs) mem_all
  obtain ⟨A, B, aA, bB, siblings, ne⟩ := (containmentForest valid).exists_sibling_ancestors
    (fun h => ab ((containmentForest_within valid a b).mp h))
    (fun h => ba ((containmentForest_within valid b a).mp h))
  have ⟨AB, BA⟩ := (containmentForest valid).siblings_incomparable siblings ne
  exact ⟨A, B, (containmentForest_within valid a A).mp aA, (containmentForest_within valid b B).mp bB,
    fun h => AB ((containmentForest_within valid A B).mpr h),
    fun h => BA ((containmentForest_within valid B A).mpr h), siblings⟩

/-- At a touching point the two sibling branches can be ordered in either
direction. The direction at a point is shared by every touching pair. -/
def TouchBefore (direction : Nat → Bool) (x : Nat) (a b : Segment runs) : Prop :=
  Siblings a b ∧
    if direction x then a.spanRight = x ∧ b.spanLeft = x
    else b.spanRight = x ∧ a.spanLeft = x

/-- The union of the prescribed sibling orders is acyclic. -/
theorem touchBefore_acyclic (valid : check runs = true) (direction : Nat → Bool) :
    Relation.Acyclic (fun a b : Segment runs => ∃ x, TouchBefore direction x a b) := by
  have localAcyclic := SlabOrder.acyclic_of_slab_orders spanLeft spanRight (TouchBefore direction)
    (fun a : Segment runs => (a.span_nonempty valid).le)
    (by
      rintro x a ⟨_, h⟩
      have span := a.span_nonempty valid
      split at h <;> omega)
    (by
      rintro x a b c ⟨_, ab⟩ ⟨_, bc⟩
      have span := b.span_nonempty valid
      cases d : direction x <;> simp only [d, Bool.false_eq_true, ↓reduceIte] at ab bc <;> omega)
    (by
      rintro x y a b al ar bl br ay ya by' yb ⟨sib, h⟩
      have eq : x = y := by split at h <;> omega
      subst y
      exact ⟨sib, h⟩)
  obtain ⟨rank, _, asc⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_rank localAcyclic (all runs).toFinset
    (by simp [mem_all])
  apply Cslib.ForMathlib.Relation.acyclic_of_rank (f := rank)
  rintro a b ⟨x, sib, h⟩
  have pa := a.span_nonempty valid
  have pb := b.span_nonempty valid
  apply asc a b
  refine ⟨x, ?_, ?_, ?_, ?_, sib, h⟩ <;> split at h <;> omega

/-- A wall order that nests every strict descendant and separates
incomparable tunnels, in the prescribed order when the segments touch. -/
theorem exists_ordered_component_walls (valid : check runs = true) (direction : Nat → Bool) :
    ∃ coord : Bool × Segment runs → Nat,
      Function.Injective coord ∧
      (∀ a, coord (false, a) < coord (true, a)) ∧
      (∀ {a b}, a.Within b → a ≠ b →
        InsideTunnel (coord (false, a), coord (true, a)) (coord (false, b), coord (true, b))) ∧
      (∀ {a b}, ¬ a.Within b → ¬ b.Within a →
        coord (true, a) < coord (false, b) ∨ coord (true, b) < coord (false, a)) ∧
      (∀ {a b x}, ¬ a.Within b → ¬ b.Within a → a.right = x → b.left = x →
        if direction x then coord (true, a) < coord (false, b)
        else coord (true, b) < coord (false, a)) := by
  let _ : Fintype (Segment runs) := Fintype.ofList (all runs) mem_all
  let forest := containmentForest valid
  let prefer (a b : Segment runs) : Prop :=
    ¬ a.Within b ∧ ¬ b.Within a ∧
      ∃ x, if direction x then a.right = x ∧ b.left = x else b.right = x ∧ a.left = x
  have lifts (A B) (h : forest.BranchConstraint prefer A B) : ∃ x, TouchBefore direction x A B := by
    obtain ⟨ne, siblings, a, b, aA, bB, _, _, x, touch⟩ := h
    have ⟨AB, BA⟩ := forest.siblings_incomparable siblings ne
    have aWithin := (containmentForest_within valid a A).mp aA
    have bWithin := (containmentForest_within valid b B).mp bB
    have notAB : ¬ A.Within B := fun h => AB ((containmentForest_within valid A B).mpr h)
    have notBA : ¬ B.Within A := fun h => BA ((containmentForest_within valid B A).mpr h)
    refine ⟨x, siblings, ?_⟩
    cases dir : direction x
    · have endpoints : b.right = x ∧ a.left = x := by simpa [dir] using touch
      simpa [dir] using spans_touch valid bWithin aWithin x endpoints.1 endpoints.2 notBA notAB
    · have endpoints : a.right = x ∧ b.left = x := by simpa [dir] using touch
      simpa [dir] using spans_touch valid aWithin bWithin x endpoints.1 endpoints.2 notAB notBA
  have acyclic : Relation.Acyclic (forest.BranchConstraint prefer) :=
    ⟨fun a h => (touchBefore_acyclic valid direction).irrefl a (Relation.TransGen.mono lifts a a h)⟩
  have disjoint (a b) (h : prefer a b) : ¬ forest.Within a b ∧ ¬ forest.Within b a :=
    ⟨fun p => h.1 ((containmentForest_within valid a b).mp p),
      fun p => h.2.1 ((containmentForest_within valid b a).mp p)⟩
  obtain ⟨coord, realizes⟩ := (TunnelForest.exists_coordinates_iff forest prefer).mpr ⟨disjoint, acyclic⟩
  refine ⟨coord.wall, coord.distinct, coord.ordered, ?_, ?_, ?_⟩
  · intro a b inside ne
    exact (coord.inside_iff a b).mpr ⟨inside, ne⟩
  · intro a b notAB notBA
    have ne : a ≠ b := fun eq => notAB (eq ▸ Within.refl a)
    rcases coord.laminar ne with ab | ba | ab | ba
    · exact Or.inl ab
    · exact Or.inr ba
    · exact (notAB ((coord.inside_iff a b).mp ab).1).elim
    · exact (notBA ((coord.inside_iff b a).mp ba).1).elim
  · intro a b x ab ba ax bx
    by_cases dir : direction x
    · have h := realizes a b ⟨ab, ba, x, by simp [dir, ax, bx]⟩
      simpa [dir, BelowTunnel, TunnelForest.interval] using h
    · have h := realizes b a ⟨ba, ab, x, by simp [dir, ax, bx]⟩
      simpa [dir, BelowTunnel, TunnelForest.interval] using h

end MapFolding.RayDiagram.Segment
