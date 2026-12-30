import MapFolding.Classification

/-! Relate the geometric definition in the abstract to the rectangular grid.
The input types and encodings are identical, so equality of the sets of yes
instances suffices to reuse the machine bounds and reductions unchanged. -/

namespace MapFolding.AbstractBridge

open MapFolding.Common Cslib.Complexity

/-- Renaming the creases and sides preserves foldability. It suffices to
exclude one of the two possible interleavings for every ordered pair. -/
private theorem folds_iff {m n : ℕ} (bits : List Bool) {Crease Side : Type}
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

/- The abstract imports this file. These private definitions give Lean the
same expressions to compare by definitional equality in the public theorem. -/
private abbrev Cut (m n : ℕ) := (Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1))

variable {m n : ℕ}

private def side : Cut m n → Fin 4
  | .inl (i, _) => if (i : ℕ) % 2 = 0 then 1 else 0
  | .inr (_, j) => if (j : ℕ) % 2 = 0 then 3 else 2

private def adjacent : {k : ℕ} → Fin (k - 1) → Fin k × Fin k
  | 0, i => Fin.elim0 i
  | _ + 1, i => (i.castSucc, i.succ)

private def cells : Cut m n → Common.Cell m n × Common.Cell m n
  | .inl (i, j) => let (a, b) := adjacent i; ((a, j), (b, j))
  | .inr (i, j) => let (a, b) := adjacent j; ((i, a), (i, b))

private def mountain (labels : List Bool) : Cut m n → Bool
  | .inl (i, j) => labels[i * n + j]?.getD false
  | .inr (i, j) => labels[(m - 1) * n + i * (n - 1) + j]?.getD false

private def ends (labels : List Bool) (s : Cut m n) :=
  let (a, b) := cells s
  if mountain labels s == decide ((a.1 + a.2 : ℕ) % 2 = 0) then (a, b) else (b, a)

private def folds (m n : ℕ) (bits : List Bool) : Prop :=
  0 < m ∧ 0 < n ∧ bits.length = labelCount m n ∧
  ∃ r : Common.Ranking m n, Function.Injective r ∧
    (∀ s : Cut m n, r (ends bits s).1 < r (ends bits s).2) ∧
    ∀ s t : Cut m n, side s = side t →
      ¬ (r (ends bits s).1 < r (ends bits t).1 ∧ r (ends bits t).1 < r (ends bits s).2 ∧
         r (ends bits s).2 < r (ends bits t).2)

private theorem agree (m n : ℕ) (bits : List Bool) : folds m n bits ↔ language m (n, bits) := by
  refine folds_iff (m := m) (n := n) bits (ends bits) side
    (fun | .horizontal i j => .inl (i, j) | .vertical i j => .inr (i, j))
    (fun | .top => 0 | .bottom => 1 | .left => 2 | .right => 3) ?_ ?_ ?_ ?_
  · rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact ⟨.horizontal i j, rfl⟩
    · exact ⟨.vertical i j, rfl⟩
  · intro a b
    cases a <;> cases b <;> decide
  · intro s
    cases s <;> simp only [side, Segment.side] <;> split <;> rfl
  · intro s
    cases s with
    | horizontal i j => cases m <;> first | rfl | exact Fin.elim0 i
    | vertical i j => cases n <;> first | rfl | exact Fin.elim0 j

/-- The public and internal problems take the very same encoded inputs. -/
theorem mapFolding :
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
