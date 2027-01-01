import Mathlib.Algebra.Group.Nat.Even
import MapFolding.Classification

/-! Relate the geometric definition in the abstract to the rectangular grid.
The input types and encodings are identical, so equality of the sets of yes
instances suffices to reuse the machine bounds and reductions unchanged. -/

namespace MapFolding.AbstractBridge

open MapFolding.Common Cslib.Complexity

/-- Renaming the creases and sides preserves foldability. It suffices to
exclude one of the two possible interleavings for every ordered pair. -/
theorem folds_iff {m n : ℕ} (bits : List Bool) {Crease Side : Type}
    (ends : Crease → Common.Cell m n × Common.Cell m n) (side : Crease → Side)
    (crease : Segment m n → Crease) (edge : Common.Side → Side)
    (covers : Function.Surjective crease) (distinct : Function.Injective edge)
    (sides : ∀ s, side (crease s) = edge s.side)
    (order : ∀ s, ends (crease s) = if firstBelow (readGrid m (n, bits)) s
      then (s.first, s.second) else (s.second, s.first)) :
    (0 < m ∧ 0 < n ∧ bits.length = (m - 1) * n + m * (n - 1) ∧
      ∃ r : Common.Ranking m n, Function.Injective r ∧
        (∀ s, r (ends s).1 < r (ends s).2) ∧
        ∀ s t, side s = side t →
          ¬ (r (ends s).1 < r (ends t).1 ∧ r (ends t).1 < r (ends s).2 ∧
             r (ends s).2 < r (ends t).2)) ↔ language m (n, bits) := by
  have endpoints (s) : ends (crease s) =
      (lower (readGrid m (n, bits)) s, upper (readGrid m (n, bits)) s) := by
    rw [order, lower, upper]
    split <;> rfl
  unfold language
  rw [flatFoldable_iff_ranking]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun r => ?_)))
  rw [validRanking_iff]
  constructor
  · rintro ⟨inj, dir, clear⟩
    refine ⟨fun _ _ h => inj h, fun s => ?_, fun s t h => ?_⟩
    · simpa only [endpoints] using dir (crease s)
    · have eq : side (crease s) = side (crease t) := by rw [sides, sides, h]
      exact not_or_intro (by simpa only [endpoints] using clear _ _ eq)
        (by simpa only [endpoints] using clear _ _ eq.symm)
  · rintro ⟨inj, dir, clear⟩
    refine ⟨fun {_ _} => inj _ _, fun s => ?_, fun s t h => ?_⟩
    · obtain ⟨s, rfl⟩ := covers s
      rw [endpoints]
      exact dir s
    · obtain ⟨s, rfl⟩ := covers s
      obtain ⟨t, rfl⟩ := covers t
      rw [sides, sides] at h
      rw [endpoints, endpoints]
      exact fun cross => clear s t (distinct h) (.inl cross)

/-- Lean infers `folds` from the expected statement. The default proof of
`agree` runs at the point of use, where the abstract's inductive types
and definitions are available. Both problems use identical encodings. -/
theorem mapFolding {folds : ℕ → ℕ → List Bool → Prop}
    (agree : ∀ m n bits, folds m n bits ↔ language m (n, bits) := by
      intro m n bits
      refine MapFolding.AbstractBridge.folds_iff (m := m) (n := n) bits
        (MapFolding.Abstract.lowerUpper bits) MapFolding.Abstract.side
        (fun | .horizontal i j => .horizontal i j | .vertical i j => .vertical i j)
        (fun | .top => .top | .bottom => .bottom | .left => .left | .right => .right)
        ?_ ?_ ?_ ?_
      · rintro (⟨i, j⟩ | ⟨i, j⟩)
        · exact ⟨.horizontal i j, rfl⟩
        · exact ⟨.vertical i j, rfl⟩
      · intro a b
        cases a <;> cases b <;> simp
      · intro s
        cases s <;>
          simp only [MapFolding.Abstract.side, MapFolding.Common.Segment.side, Nat.even_iff] <;>
          split <;> rfl
      · intro s
        cases s with
        | horizontal i j =>
          cases m with
          | zero => exact Fin.elim0 i
          | succ _ =>
            simp only [MapFolding.Abstract.lowerUpper, decide_eq_decide, Nat.even_iff]
            rfl
        | vertical i j =>
          cases n with
          | zero => exact Fin.elim0 j
          | succ _ =>
            simp only [MapFolding.Abstract.lowerUpper, decide_eq_decide, Nat.even_iff]
            rfl) :
    (∀ n, 0 < n → ∀ bits, List.length bits = n - 1 → folds 1 n bits) ∧
    (∀ m, 1 ≤ m → m ≤ 2 → {x : Input | folds m x.1 x.2} ∈ P encInput) ∧
    (∀ m, 3 ≤ m → NPComplete encInput {x : Input | folds m x.1 x.2}) ∧
    NPComplete encRectangle {x : Rectangle | folds x.1 x.2.1 x.2.2} := by
  have eq : folds = fun m n bits => language m (n, bits) :=
    funext fun m => funext fun n => funext fun bits => propext (agree m n bits)
  rw [eq]
  exact ⟨fun n hn bits len => (language_one_iff (n, bits)).mpr ⟨hn, len⟩,
    fixed_height_classification.1, fixed_height_classification.2, rectangle_npComplete⟩

end MapFolding.AbstractBridge
