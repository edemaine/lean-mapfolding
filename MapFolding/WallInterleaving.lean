import MapFolding.WallAmalgamation

/-! An interleaving within one common-wall interval can be specified by
the comparisons between the two pieces. These comparisons are monotone
along each piece's order. -/

namespace MapFolding.WallAmalgamation

variable {α : Type*} [DecidableEq α] {bound : Nat} (a : WallAmalgamation α bound)

/-- A comparison records whether a wall of the first piece precedes a wall
of the second in their common interval. Each row and column obeys the
corresponding piece's rank order. -/
structure CrossComparisons where
  leftBefore : α → α → Bool
  left_mono : ∀ {p q r}, a.owner p = false → a.owner q = false → a.owner r = true →
    a.slot p = a.slot q → a.slot q = a.slot r →
    a.rank false p < a.rank false q → leftBefore q r = true → leftBefore p r = true
  right_mono : ∀ {p q r}, a.owner p = false → a.owner q = true → a.owner r = true →
    a.slot p = a.slot q → a.slot q = a.slot r →
    a.rank true q < a.rank true r → leftBefore p q = true → leftBefore p r = true

namespace CrossComparisons

variable {a} (choices : a.CrossComparisons)

private def within (p q : α) : Prop :=
  match a.owner p, a.owner q with
  | false, false => a.rank false p < a.rank false q
  | false, true => choices.leftBefore p q = true
  | true, false => choices.leftBefore q p = false
  | true, true => a.rank true p < a.rank true q

private instance (p q : α) : Decidable (choices.within p q) := by
  unfold within
  split <;> infer_instance

/-- The induced global comparison uses the common-wall positions first. -/
def Precedes (p q : α) : Prop :=
  a.slot p < a.slot q ∨ (a.slot p = a.slot q ∧ choices.within p q)

private instance (p q : α) : Decidable (choices.Precedes p q) := by
  unfold Precedes
  infer_instance

private theorem within_irrefl (p : α) : ¬ choices.within p p := by
  cases h : a.owner p <;> simp [within, h]

private theorem within_or_reverse {p q : α} (different : p ≠ q) :
    choices.within p q ∨ choices.within q p := by
  cases hp : a.owner p <;> cases hq : a.owner q <;> simp only [within, hp, hq]
  · exact lt_or_gt_of_ne fun eq => different (a.distinct false (Or.inr hp) (Or.inr hq) eq)
  · cases choices.leftBefore p q <;> simp
  · cases choices.leftBefore q p <;> simp
  · exact lt_or_gt_of_ne fun eq => different (a.distinct true (Or.inr hp) (Or.inr hq) eq)

private theorem within_trans {p q r : α} (slotPQ : a.slot p = a.slot q) (slotQR : a.slot q = a.slot r)
    (pq : choices.within p q) (qr : choices.within q r) : choices.within p r := by
  cases hp : a.owner p <;> cases hq : a.owner q <;> cases hr : a.owner r <;>
    simp only [within, hp, hq, hr] at pq qr ⊢
  · exact pq.trans qr
  · exact choices.left_mono hp hq hr slotPQ slotQR pq qr
  · rcases lt_trichotomy (a.rank false p) (a.rank false r) with lt | eq | gt
    · exact lt
    · have same := a.distinct false (Or.inr hp) (Or.inr hr) eq
      exact (by simpa [← same, pq] using qr : False).elim
    · have before := choices.left_mono hr hp hq (slotPQ.trans slotQR).symm slotPQ gt pq
      simp [before] at qr
  · exact choices.right_mono hp hq hr slotPQ slotQR qr pq
  · apply Bool.eq_false_iff.mpr
    intro before
    have incompatible := choices.left_mono hq hr hp slotQR (slotPQ.trans slotQR).symm qr before
    simp [incompatible] at pq
  · rcases lt_trichotomy (a.rank true p) (a.rank true r) with lt | eq | gt
    · exact lt
    · have same := a.distinct true (Or.inr hp) (Or.inr hr) eq
      exact (by simpa [same, qr] using pq : False).elim
    · have before := choices.right_mono hq hr hp slotQR (slotPQ.trans slotQR).symm gt qr
      simp [before] at pq
  · apply Bool.eq_false_iff.mpr
    intro before
    have incompatible := choices.right_mono hr hp hq (slotPQ.trans slotQR).symm slotPQ pq before
    simp [incompatible] at qr
  · exact pq.trans qr

theorem precedes_irrefl (p : α) : ¬ choices.Precedes p p := by
  simp [Precedes, choices.within_irrefl]

theorem precedes_trans {p q r : α} (pq : choices.Precedes p q) (qr : choices.Precedes q r) :
    choices.Precedes p r := by
  rcases pq with earlier | ⟨samePQ, inPQ⟩ <;> rcases qr with later | ⟨sameQR, inQR⟩
  · exact Or.inl (earlier.trans later)
  · exact Or.inl (earlier.trans_eq sameQR)
  · exact Or.inl (samePQ.trans_lt later)
  · exact Or.inr ⟨samePQ.trans sameQR, choices.within_trans samePQ sameQR inPQ inQR⟩

private theorem precedes_or_reverse {p q : α} (different : p ≠ q) :
    choices.Precedes p q ∨ choices.Precedes q p := by
  rcases lt_trichotomy (a.slot p) (a.slot q) with before | same | after
  · exact Or.inl (Or.inl before)
  · rcases choices.within_or_reverse different with forward | backward
    · exact Or.inl (Or.inr ⟨same, forward⟩)
    · exact Or.inr (Or.inr ⟨same.symm, backward⟩)
  · exact Or.inr (Or.inl after)

private theorem precedes_of_piece_lt {s : Bool} {p q : α} (hp : a.InPiece s p) (hq : a.InPiece s q)
    (lt : a.rank s p < a.rank s q) : choices.Precedes p q := by
  rcases lt_or_eq_of_le (a.slot_le_of_piece_lt hp hq lt) with before | same
  · exact Or.inl before
  · obtain ⟨ownP, ownQ⟩ := a.owner_eq_of_same_slot hp hq lt same
    refine Or.inr ⟨same, ?_⟩
    cases s <;> simpa only [within, ownP, ownQ] using lt

theorem precedes_iff_piece_lt {s : Bool} {p q : α} (hp : a.InPiece s p) (hq : a.InPiece s q) :
    choices.Precedes p q ↔ a.rank s p < a.rank s q := by
  refine ⟨fun before => ?_, choices.precedes_of_piece_lt hp hq⟩
  rcases lt_trichotomy (a.rank s p) (a.rank s q) with lt | eq | gt
  · exact lt
  · have same := a.distinct s hp hq eq
    exact (choices.precedes_irrefl p (same ▸ before)).elim
  · exact (choices.precedes_irrefl p (choices.precedes_trans before (choices.precedes_of_piece_lt hq hp gt))).elim

/-- With a common position and opposite owners, the induced order gives
back the specified cross comparison. -/
theorem precedes_iff_leftBefore {p q : α} (hp : a.owner p = false) (hq : a.owner q = true)
    (same : a.slot p = a.slot q) : choices.Precedes p q ↔ choices.leftBefore p q = true := by
  simp [Precedes, same, within, hp, hq]

theorem precedes_iff_not_leftBefore {p q : α} (hp : a.owner p = true) (hq : a.owner q = false)
    (same : a.slot p = a.slot q) : choices.Precedes p q ↔ choices.leftBefore q p = false := by
  simp [Precedes, same, within, hp, hq]

section Finite

variable [Fintype α]

private def predecessors (p : α) : Finset α := Finset.univ.filter (fun q => choices.Precedes q p)

private theorem predecessors_ssubset {p q : α} (before : choices.Precedes p q) :
    choices.predecessors p ⊂ choices.predecessors q := by
  have mem {v w : α} : v ∈ choices.predecessors w ↔ choices.Precedes v w := by simp [predecessors]
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro v hv
    exact mem.mpr (choices.precedes_trans (mem.mp hv) before)
  · intro eq
    exact choices.precedes_irrefl p (mem.mp (eq ▸ mem.mpr before))

/-- Counting predecessors yields consecutive finite ranks for the merge. -/
def rank (p : α) : Fin (Fintype.card α) :=
  ⟨(choices.predecessors p).card, by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro eq
    have self : p ∈ choices.predecessors p := eq ▸ Finset.mem_univ p
    exact choices.precedes_irrefl p (by simpa [predecessors] using self)⟩

theorem rank_lt_iff {p q : α} : choices.rank p < choices.rank q ↔ choices.Precedes p q := by
  have increasing {u v : α} (h : choices.Precedes u v) : choices.rank u < choices.rank v :=
    Finset.card_lt_card (choices.predecessors_ssubset h)
  refine ⟨fun lt => ?_, increasing⟩
  have ne : p ≠ q := fun eq => lt.ne (congrArg choices.rank eq)
  exact (choices.precedes_or_reverse ne).resolve_right (fun h => lt_asymm lt (increasing h))

private theorem rank_injective : Function.Injective choices.rank := by
  intro p q eq
  by_contra distinct
  rcases choices.precedes_or_reverse distinct with before | after
  · exact (choices.rank_lt_iff.mpr before).ne eq
  · exact (choices.rank_lt_iff.mpr after).ne eq.symm

/-- Monotone cross comparisons always give an interleaving. -/
def interleaving : a.Interleaving (Fintype.card α) :=
  a.interleavingOfExtension choices.rank choices.rank_injective (by
    intro s p q hp hq
    exact choices.rank_lt_iff.trans (choices.precedes_iff_piece_lt hp hq))

/-- The interleaving preserves the entire comparison relation. -/
theorem interleaving_coordinate_lt_iff (p q : α) :
    choices.interleaving.coordinate p < choices.interleaving.coordinate q ↔ choices.Precedes p q :=
  (a.interleavingOfExtension_lt_iff choices.rank choices.rank_injective _ p q).trans choices.rank_lt_iff

end Finite

end CrossComparisons

namespace Interleaving

variable {a} {width : Nat} (merge : a.Interleaving width)

/-- Every interleaving induces monotone comparisons between the pieces. -/
def crossComparisons : a.CrossComparisons where
  leftBefore p q := decide (merge.coordinate p < merge.coordinate q)
  left_mono := by
    intro p q r hp hq hr _ _ localLt before
    have pq := (merge.extends_order false (Or.inr hp) (Or.inr hq)).mpr localLt
    exact decide_eq_true (pq.trans (of_decide_eq_true before))
  right_mono := by
    intro p q r hp hq hr _ _ localLt before
    have qr := (merge.extends_order true (Or.inr hq) (Or.inr hr)).mpr localLt
    exact decide_eq_true ((of_decide_eq_true before).trans qr)

/-- The monotone comparisons taken from an interleaving recover its entire
order, on and between the common-wall positions. -/
theorem crossComparisons_precedes_iff (p q : α) :
    merge.crossComparisons.Precedes p q ↔ merge.coordinate p < merge.coordinate q := by
  rcases lt_trichotomy (a.slot p) (a.slot q) with before | same | after
  · simp [CrossComparisons.Precedes, before, merge.coordinate_lt_of_slot_lt before]
  · simp only [CrossComparisons.Precedes, same, lt_irrefl, false_or, true_and]
    cases hp : a.owner p <;> cases hq : a.owner q <;> simp only [CrossComparisons.within, hp, hq]
    · exact (merge.extends_order false (Or.inr hp) (Or.inr hq)).symm
    · simp [crossComparisons]
    · change decide (merge.coordinate q < merge.coordinate p) = false ↔ merge.coordinate p < merge.coordinate q
      rw [decide_eq_false_iff_not]
      have different : p ≠ q := by
        rintro rfl
        rw [hp] at hq
        contradiction
      have ne : merge.coordinate p ≠ merge.coordinate q := fun eq => different (merge.coordinate_injective eq)
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) ne, fun h => lt_asymm h⟩
    · exact (merge.extends_order true (Or.inr hp) (Or.inr hq)).symm
  · have reverse := merge.coordinate_lt_of_slot_lt after
    simp [CrossComparisons.Precedes, after.not_gt, after.ne', reverse.not_gt]

end Interleaving

end MapFolding.WallAmalgamation
