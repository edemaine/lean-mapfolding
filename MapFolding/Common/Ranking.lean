import MapFolding.Common.Grid

/-! Rank certificates for arbitrary rectangular maps. Count predecessors
in the given stack order, following the three-row construction in
Nazeeh Abdul-Hadi's open-mathematics (problem 09, MapFolding.lean). -/

namespace MapFolding.Common

variable {m n : Nat}

theorem validRanking_iff (a : Assignment m n) (r : Ranking m n) :
    ValidRanking a r ↔
      (∀ x y, r x = r y → x = y) ∧
      (∀ s, r (lower a s) < r (upper a s)) ∧
      (∀ s t : Segment m n, s.side = t.side →
        ¬ Alternates (fun x y => r x < r y) (lower a s) (upper a s) (lower a t) (upper a t)) := by
  constructor
  · rintro ⟨_, _, total, orient, clear⟩
    refine ⟨?_, orient, clear⟩
    intro x y eq
    by_cases h : x = y
    · exact h
    have h' := total x y h
    simp [eq] at h'
  · rintro ⟨inj, orient, clear⟩
    refine ⟨fun x => Nat.lt_irrefl _, fun {_ _ _} => Nat.lt_trans, ?_, orient, clear⟩
    intro x y different
    have ne : (r x).val ≠ (r y).val := fun eq => different (inj x y (Fin.ext eq))
    exact Nat.lt_or_gt_of_ne ne

/-- Embedding a strict total order into the exact number of ranks. -/
theorem ValidStack.ranking {a : Assignment m n} {lt : Cell m n → Cell m n → Prop}
    (h : ValidStack a lt) : ∃ r : Ranking m n, ∀ x y, r x < r y ↔ lt x y := by
  classical
  let pred (y x : Cell m n) := decide (lt x y)
  let r : Ranking m n := fun x => ⟨((cells m n).filter (pred x)).length, by
    rw [← length_cells]
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨x, mem_cells x, by simp [pred, h.1 x]⟩⟩
  have mono (x y) (xy : lt x y) : r x < r y := by
    have eq : ((cells m n).filter (pred y)).filter (pred x) = (cells m n).filter (pred x) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro z _
      by_cases zx : lt z x
      · simp [pred, zx, h.2.1 zx xy]
      · simp [pred, zx]
    change ((cells m n).filter (pred x)).length < ((cells m n).filter (pred y)).length
    rw [← eq]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨x, by simp [pred, xy], by simp [pred, h.1 x]⟩
  refine ⟨r, fun x y => ⟨?_, mono x y⟩⟩
  intro xy
  have ne : x ≠ y := by rintro rfl; exact Nat.lt_irrefl _ xy
  exact (h.2.2.1 x y ne).resolve_right fun yx => Nat.lt_asymm xy (mono y x yx)

theorem flatFoldable_iff_ranking (a : Assignment m n) :
    FlatFoldable a ↔ ∃ r, ValidRanking a r := by
  constructor
  · rintro ⟨lt, h⟩
    obtain ⟨r, hr⟩ := h.ranking
    have eq : (fun x y => r x < r y) = lt := funext fun x => funext fun y => propext (hr x y)
    exact ⟨r, by unfold ValidRanking; rw [eq]; exact h⟩
  · rintro ⟨r, h⟩
    exact ⟨_, h⟩

/-- A certificate can be checked by scanning pairs of cells and segments. -/
def checkRanking (a : Assignment m n) (r : Ranking m n) : Bool :=
  (cells m n).all (fun x => (cells m n).all fun y => decide (r x = r y → x = y)) &&
  (segments m n).all (fun s => decide (r (lower a s) < r (upper a s))) &&
  (segments m n).all (fun s => (segments m n).all fun t =>
    decide (s.side = t.side →
      ¬ Alternates (fun x y => r x < r y) (lower a s) (upper a s) (lower a t) (upper a t)))

@[simp] theorem checkRanking_iff (a : Assignment m n) (r : Ranking m n) :
    checkRanking a r = true ↔ ValidRanking a r := by
  simp only [checkRanking, validRanking_iff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    mem_cells, mem_segments, true_implies, and_assoc]

end MapFolding.Common
