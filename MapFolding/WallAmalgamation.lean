import MapFolding.StackAssembly

/-! Combine two orders that agree on their common walls. The common walls
divide the stack into intervals. Each interval admits a merge of the two
orders restricted to that interval. -/

namespace MapFolding

/-- Each wall is in its assigned piece, and a common wall is in both pieces.
The rank functions describe the two orders on their respective domains. -/
structure WallAmalgamation (α : Type*) [DecidableEq α] (bound : Nat) where
  common : Finset α
  owner : α → Bool
  rank : Bool → α → Fin bound
  distinct : ∀ s, ∀ {p q}, (p ∈ common ∨ owner p = s) → (q ∈ common ∨ owner q = s) →
    rank s p = rank s q → p = q
  agree : ∀ p ∈ common, ∀ q ∈ common, rank false p < rank false q ↔ rank true p < rank true q

namespace WallAmalgamation

variable {α : Type*} [DecidableEq α] {bound : Nat} (a : WallAmalgamation α bound)

def InPiece (s : Bool) (p : α) : Prop := p ∈ a.common ∨ a.owner p = s

private def below (s : Bool) (p : α) : Finset α :=
  a.common.filter (fun q => a.rank s q < a.rank s p)

private def localSlot (s : Bool) (p : α) : Nat :=
  2 * (a.below s p).card + if p ∈ a.common then 1 else 0

/-- Even positions are open intervals between common walls, including
the two unbounded intervals. Odd positions are the common walls. -/
def slot (p : α) : Nat := a.localSlot (a.owner p) p

private theorem slot_eq_local {s : Bool} {p : α} (hp : a.InPiece s p) :
    a.slot p = a.localSlot s p := by
  rcases hp with common | owned
  · have same : a.below false p = a.below true p := by
      ext q
      simp only [below, Finset.mem_filter]
      exact and_congr_right fun hq => a.agree q hq p common
    unfold slot localSlot
    cases a.owner p <;> cases s <;> simp [same]
  · simp [slot, owned]

/-- A global coordinate order extends the two partial orders. -/
def Extends (coord : α → Nat) : Prop :=
  ∀ s {p q}, a.InPiece s p → a.InPiece s q → (coord p < coord q ↔ a.rank s p < a.rank s q)

private theorem mem_below_of_extension {coord : α → Nat} (extendsOrder : a.Extends coord) {p w : α} :
    w ∈ a.below (a.owner p) p ↔ w ∈ a.common ∧ coord w < coord p := by
  rw [below, Finset.mem_filter]
  exact and_congr_right fun hw => (extendsOrder (a.owner p) (Or.inl hw) (Or.inr rfl)).symm

/-- Every extension preserves the order of the positions relative to the
common walls. -/
theorem slot_le_of_extension_lt {coord : α → Nat} (extendsOrder : a.Extends coord)
    {p q : α} (lt : coord p < coord q) : a.slot p ≤ a.slot q := by
  have subset : a.below (a.owner p) p ⊆ a.below (a.owner q) q := by
    intro w mem
    obtain ⟨common, before⟩ := (a.mem_below_of_extension extendsOrder).mp mem
    exact (a.mem_below_of_extension extendsOrder).mpr ⟨common, before.trans lt⟩
  have le := Finset.card_le_card subset
  by_cases common : p ∈ a.common
  · have before : p ∈ a.below (a.owner q) q := (a.mem_below_of_extension extendsOrder).mpr ⟨common, lt⟩
    have fresh : p ∉ a.below (a.owner p) p := by simp [below]
    have ltCount := Finset.card_lt_card <|
      Finset.ssubset_iff_subset_ne.mpr ⟨subset, fun eq => fresh (eq ▸ before)⟩
    simp only [slot, localSlot, common, ite_true]
    split <;> omega
  · simp only [slot, localSlot, common, ite_false]
    omega

private theorem below_subset {s : Bool} {p q : α} (h : a.rank s p < a.rank s q) :
    a.below s p ⊆ a.below s q := by
  intro w mem
  obtain ⟨common, before⟩ := Finset.mem_filter.mp mem
  exact Finset.mem_filter.mpr ⟨common, before.trans h⟩

private theorem common_strict_slot {s : Bool} {p q : α}
    (h : a.rank s p < a.rank s q) (hp : p ∈ a.common) :
    a.localSlot s p < a.localSlot s q := by
  have fresh : p ∉ a.below s p := by simp [below]
  have into : p ∈ a.below s q := Finset.mem_filter.mpr ⟨hp, h⟩
  have smaller : a.below s p ⊂ a.below s q :=
    Finset.ssubset_iff_subset_ne.mpr ⟨a.below_subset h, fun eq => fresh (eq ▸ into)⟩
  have size := Finset.card_lt_card smaller
  simp only [localSlot, hp, ite_true]
  split <;> omega

/-- Ordering within a piece preserves the order of common-wall positions. -/
theorem slot_le_of_piece_lt {s : Bool} {p q : α} (hp : a.InPiece s p) (hq : a.InPiece s q)
    (h : a.rank s p < a.rank s q) : a.slot p ≤ a.slot q := by
  rw [a.slot_eq_local hp, a.slot_eq_local hq]
  by_cases pc : p ∈ a.common
  · exact (a.common_strict_slot h pc).le
  · have size := Finset.card_le_card (a.below_subset h)
    simp only [localSlot, pc, ite_false]
    omega

/-- Distinct walls in the same piece and slot belong exclusively to that piece. -/
theorem owner_eq_of_same_slot {s : Bool} {p q : α} (hp : a.InPiece s p) (hq : a.InPiece s q)
    (h : a.rank s p < a.rank s q) (equal : a.slot p = a.slot q) :
    a.owner p = s ∧ a.owner q = s := by
  rw [a.slot_eq_local hp, a.slot_eq_local hq] at equal
  have pc : p ∉ a.common := fun mem => (a.common_strict_slot h mem).ne equal
  have qc : q ∉ a.common := by
    intro mem
    simp [localSlot, pc, mem] at equal
    omega
  exact ⟨hp.resolve_left pc, hq.resolve_left qc⟩

/-- An interleaving orders walls within each common-wall position. No
comparisons between the offsets at different positions are needed. -/
structure Interleaving (width : Nat) where
  offset : α → Fin width
  distinct : ∀ {p q}, a.slot p = a.slot q → offset p = offset q → p = q
  preserves : ∀ s {p q}, a.InPiece s p → a.InPiece s q → a.slot p = a.slot q →
    (offset p < offset q ↔ a.rank s p < a.rank s q)

namespace Interleaving

variable {a} {width : Nat} (merge : a.Interleaving width)

/-- First order by the common-wall position, then by the local offset. -/
def coordinate (p : α) : Nat :=
  a.slot p * width + (merge.offset p).val

theorem coordinate_lt_of_slot_lt {p q : α} (lt : a.slot p < a.slot q) :
    merge.coordinate p < merge.coordinate q := by
  have advance := Nat.mul_le_mul_right width (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at advance
  have within := (merge.offset p).isLt
  unfold coordinate
  omega

theorem coordinate_lt_iff {p q : α} :
    merge.coordinate p < merge.coordinate q ↔
      a.slot p < a.slot q ∨ (a.slot p = a.slot q ∧ merge.offset p < merge.offset q) := by
  rcases lt_trichotomy (a.slot p) (a.slot q) with before | same | after
  · simp [before, merge.coordinate_lt_of_slot_lt before]
  · simp [coordinate, same]
  · have reverse := merge.coordinate_lt_of_slot_lt after
    simp [after.not_gt, after.ne', reverse.not_gt]

theorem coordinate_injective : Function.Injective merge.coordinate := by
  intro p q eq
  have same : a.slot p = a.slot q := by
    rcases lt_trichotomy (a.slot p) (a.slot q) with before | same | after
    · exact ((merge.coordinate_lt_of_slot_lt before).ne eq).elim
    · exact same
    · exact ((merge.coordinate_lt_of_slot_lt after).ne eq.symm).elim
  apply merge.distinct same
  apply Fin.ext
  simpa only [coordinate, same, Nat.add_right_inj] using eq

theorem extends_order : a.Extends merge.coordinate := by
  have increases (s : Bool) {p q : α} (hp : a.InPiece s p) (hq : a.InPiece s q)
      (lt : a.rank s p < a.rank s q) : merge.coordinate p < merge.coordinate q := by
    rcases lt_or_eq_of_le (a.slot_le_of_piece_lt hp hq lt) with before | same
    · exact merge.coordinate_lt_of_slot_lt before
    · exact merge.coordinate_lt_iff.mpr (Or.inr ⟨same, (merge.preserves s hp hq same).mpr lt⟩)
  intro s p q hp hq
  refine ⟨fun lt => ?_, increases s hp hq⟩
  rcases lt_trichotomy (a.rank s p) (a.rank s q) with before | eq | after
  · exact before
  · exact (lt.ne (congrArg merge.coordinate (a.distinct s hp hq eq))).elim
  · exact (lt_asymm lt (increases s hq hp after)).elim

end Interleaving

/-- Restrict an extending order to each common-wall position. -/
def interleavingOfExtension {width : Nat} (r : α → Fin width) (injective : Function.Injective r)
    (extendsOrder : a.Extends (fun p => (r p).val)) : a.Interleaving width where
  offset := r
  distinct := by
    intro p q _ eq
    exact injective eq
  preserves := by
    intro s p q hp hq _
    exact extendsOrder s hp hq

/-- The interleaving obtained from an extension recovers every comparison
in that extension, including comparisons between the two pieces. -/
theorem interleavingOfExtension_lt_iff {width : Nat} (r : α → Fin width) (injective : Function.Injective r)
    (extendsOrder : a.Extends (fun p => (r p).val)) (p q : α) :
    (a.interleavingOfExtension r injective extendsOrder).coordinate p <
      (a.interleavingOfExtension r injective extendsOrder).coordinate q ↔ r p < r q := by
  rw [Interleaving.coordinate_lt_iff]
  change a.slot p < a.slot q ∨ (a.slot p = a.slot q ∧ r p < r q) ↔ r p < r q
  constructor
  · rintro (slots | ⟨_, lt⟩)
    · rcases lt_trichotomy (r p) (r q) with before | same | after
      · exact before
      · exact (slots.ne (congrArg a.slot (injective same))).elim
      · exact (slots.not_ge (a.slot_le_of_extension_lt extendsOrder after)).elim
    · exact lt
  · intro lt
    rcases lt_or_eq_of_le (a.slot_le_of_extension_lt extendsOrder lt) with before | same
    · exact Or.inl before
    · exact Or.inr ⟨same, lt⟩

/-- The preferred piece comes first in each open interval.
The original ranks order the walls within the same interval and piece. -/
def coordinate (priority : Nat → Bool) (p : α) : Nat :=
  a.slot p * (bound + bound) + StackAssembly.coordinate
    (fun q => a.owner q != priority (a.slot q)) (fun q => a.rank (a.owner q) q) p

private theorem offset_lt (priority : Nat → Bool) (p : α) :
    StackAssembly.coordinate (fun q => a.owner q != priority (a.slot q))
      (fun q => a.rank (a.owner q) q) p < bound + bound := by
  have lt := (a.rank (a.owner p) p).isLt
  unfold StackAssembly.coordinate
  split <;> omega

theorem coordinate_lt_of_slot_lt {p q : α} (priority : Nat → Bool) (lt : a.slot p < a.slot q) :
    a.coordinate priority p < a.coordinate priority q := by
  have advance := Nat.mul_le_mul_right (bound + bound) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at advance
  have offset := a.offset_lt priority p
  unfold coordinate
  omega

theorem slot_le_of_coordinate_lt {p q : α} {priority : Nat → Bool}
    (lt : a.coordinate priority p < a.coordinate priority q) : a.slot p ≤ a.slot q :=
  le_of_not_gt (fun before => lt_asymm lt (a.coordinate_lt_of_slot_lt priority before))

private theorem coordinate_lt_of_piece_lt {p q : α} {s : Bool} (priority : Nat → Bool)
    (hp : a.InPiece s p) (hq : a.InPiece s q) (lt : a.rank s p < a.rank s q) :
    a.coordinate priority p < a.coordinate priority q := by
  rcases lt_or_eq_of_le (a.slot_le_of_piece_lt hp hq lt) with before | same
  · exact a.coordinate_lt_of_slot_lt priority before
  · obtain ⟨ownP, ownQ⟩ := a.owner_eq_of_same_slot hp hq lt same
    simp only [coordinate, StackAssembly.coordinate, ownP, ownQ, same, Nat.add_lt_add_iff_left]
    split <;> simpa using lt

/-- Combining orders preserves every comparison within either piece. -/
theorem coordinate_lt_in_piece {p q : α} {s : Bool} (priority : Nat → Bool)
    (hp : a.InPiece s p) (hq : a.InPiece s q) :
    a.coordinate priority p < a.coordinate priority q ↔ a.rank s p < a.rank s q := by
  refine ⟨fun before => ?_, a.coordinate_lt_of_piece_lt priority hp hq⟩
  rcases lt_trichotomy (a.rank s p) (a.rank s q) with lt | eq | gt
  · exact lt
  · exact (before.ne (congrArg (a.coordinate priority) (a.distinct s hp hq eq))).elim
  · exact (lt_asymm before (a.coordinate_lt_of_piece_lt priority hq hp gt)).elim

/-- Comparisons between opposite owners depend only on the common-wall
positions and, in one open interval, its priority. -/
theorem coordinate_lt_of_opposite_owners {p q : α} (priority : Nat → Bool)
    (different : a.owner p ≠ a.owner q) :
    a.coordinate priority p < a.coordinate priority q ↔
      a.slot p < a.slot q ∨ (a.slot p = a.slot q ∧ a.owner p = priority (a.slot p)) := by
  rcases lt_trichotomy (a.slot p) (a.slot q) with before | same | after
  · simp [before, a.coordinate_lt_of_slot_lt priority before]
  · have hp := (a.rank (a.owner p) p).isLt
    have hq := (a.rank (a.owner q) q).isLt
    simp only [coordinate, StackAssembly.coordinate, same, Nat.add_lt_add_iff_left, lt_irrefl, false_or, true_and]
    cases hP : a.owner p <;> cases hQ : a.owner q <;> cases priority (a.slot q) <;>
      simp [hP, hQ] at different ⊢ <;> omega
  · have reverse := a.coordinate_lt_of_slot_lt priority after
    simp [after.not_gt, after.ne', reverse.not_gt]

/-- No two walls are identified by combining the orders. -/
theorem coordinate_injective (priority : Nat → Bool) : Function.Injective (a.coordinate priority) := by
  intro p q equal
  by_cases own : a.owner p = a.owner q
  · have hp : a.InPiece (a.owner p) p := Or.inr rfl
    have hq : a.InPiece (a.owner p) q := Or.inr own.symm
    have left := a.coordinate_lt_in_piece priority hp hq
    have right := a.coordinate_lt_in_piece priority hq hp
    rw [equal] at left right
    exact a.distinct _ hp hq (le_antisymm (le_of_not_gt (fun h => (lt_irrefl _ (right.mpr h))))
      (le_of_not_gt (fun h => lt_irrefl _ (left.mpr h))))
  · have ps := a.coordinate_lt_of_opposite_owners priority own
    have qs := a.coordinate_lt_of_opposite_owners priority (Ne.symm own)
    have same : a.slot p = a.slot q := by
      rcases lt_trichotomy (a.slot p) (a.slot q) with lt | eq | gt
      · exact ((ps.mpr (Or.inl lt)).ne equal).elim
      · exact eq
      · exact ((qs.mpr (Or.inl gt)).ne equal.symm).elim
    have before : a.owner p = priority (a.slot p) ∨ a.owner q = priority (a.slot q) := by
      rw [same]
      cases hp : a.owner p <;> cases hq : a.owner q <;> cases priority (a.slot q) <;>
        simp_all
    rcases before with hp | hq
    · exact ((ps.mpr (Or.inr ⟨same, hp⟩)).ne equal).elim
    · exact ((qs.mpr (Or.inr ⟨same.symm, hq⟩)).ne equal.symm).elim

/-- Block priorities are a particular interleaving of the two pieces. -/
def priorityInterleaving (priority : Nat → Bool) : a.Interleaving (bound + bound) where
  offset p := ⟨StackAssembly.coordinate (fun q => a.owner q != priority (a.slot q))
    (fun q => a.rank (a.owner q) q) p, a.offset_lt priority p⟩
  distinct := by
    intro p q same eq
    apply a.coordinate_injective priority
    unfold coordinate
    rw [same]
    exact congrArg (fun v : Fin (bound + bound) => a.slot q * (bound + bound) + v.val) eq
  preserves := by
    intro s p q hp hq same
    have before := a.coordinate_lt_in_piece priority hp hq
    unfold coordinate at before
    rw [same, Nat.add_lt_add_iff_left] at before
    exact before

@[simp] theorem priorityInterleaving_coordinate (priority : Nat → Bool) (p : α) :
    (a.priorityInterleaving priority).coordinate p = a.coordinate priority p := rfl

private theorem mem_below_iff (priority : Nat → Bool) {p w : α} :
    w ∈ a.below (a.owner p) p ↔ w ∈ a.common ∧ a.coordinate priority w < a.coordinate priority p := by
  rw [below, Finset.mem_filter]
  exact and_congr_right fun hw => (a.coordinate_lt_in_piece priority (Or.inl hw) (Or.inr rfl)).symm

/-- Two private walls in order occupy different slots exactly when a common
wall lies strictly between them. -/
theorem slot_lt_iff_common_between (priority : Nat → Bool) {p q : α}
    (hp : p ∉ a.common) (hq : q ∉ a.common) (order : a.coordinate priority p < a.coordinate priority q) :
    a.slot p < a.slot q ↔
      ∃ w ∈ a.common, a.coordinate priority p < a.coordinate priority w ∧
        a.coordinate priority w < a.coordinate priority q := by
  let left := a.below (a.owner p) p
  let right := a.below (a.owner q) q
  have included : left ⊆ right := by
    intro w mem
    obtain ⟨common, before⟩ := (a.mem_below_iff priority).mp mem
    exact (a.mem_below_iff priority).mpr ⟨common, before.trans order⟩
  have leftSlot : a.slot p = 2 * left.card := by simp [slot, localSlot, hp, left]
  have rightSlot : a.slot q = 2 * right.card := by simp [slot, localSlot, hq, right]
  constructor
  · intro lt
    have strict : left ⊂ right := Finset.ssubset_iff_subset_ne.mpr ⟨included, fun eq => by
      rw [leftSlot, rightSlot, eq] at lt
      exact (Nat.lt_irrefl _) lt⟩
    obtain ⟨w, inRight, absent⟩ := Finset.exists_of_ssubset strict
    obtain ⟨common, atRight⟩ := (a.mem_below_iff priority).mp inRight
    have different : a.coordinate priority w ≠ a.coordinate priority p := fun same =>
      hp (a.coordinate_injective priority same ▸ common)
    have atLeft : a.coordinate priority p < a.coordinate priority w :=
      lt_of_le_of_ne (le_of_not_gt (fun h => absent ((a.mem_below_iff priority).mpr ⟨common, h⟩))) different.symm
    exact ⟨w, common, atLeft, atRight⟩
  · rintro ⟨w, common, atLeft, atRight⟩
    have mem : w ∈ right := (a.mem_below_iff priority).mpr ⟨common, atRight⟩
    have notMem : w ∉ left := fun hw => (lt_asymm atLeft ((a.mem_below_iff priority).mp hw).2)
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨included, fun eq => notMem (eq ▸ mem)⟩)
    omega

/-- Changing an interval's priority affects comparisons only between
opposite owners in that interval. -/
theorem coordinate_lt_congr {p q : α} {left right : Nat → Bool}
    (agree : a.slot p = a.slot q → left (a.slot p) = right (a.slot p)) :
    a.coordinate left p < a.coordinate left q ↔ a.coordinate right p < a.coordinate right q := by
  by_cases same : a.owner p = a.owner q
  · exact (a.coordinate_lt_in_piece left (Or.inr rfl) (Or.inr same.symm)).trans
      (a.coordinate_lt_in_piece right (Or.inr rfl) (Or.inr same.symm)).symm
  · rw [a.coordinate_lt_of_opposite_owners left same, a.coordinate_lt_of_opposite_owners right same]
    exact or_congr_right (and_congr_right fun eq => by rw [agree eq])

/-- A private wall and a common wall in order always occupy distinct slots. -/
theorem slot_lt_of_coordinate_lt_of_private_common {p q : α} {priority : Nat → Bool}
    (lt : a.coordinate priority p < a.coordinate priority q)
    (mixed : (p ∈ a.common ∧ q ∉ a.common) ∨ (p ∉ a.common ∧ q ∈ a.common)) :
    a.slot p < a.slot q := by
  have le := a.slot_le_of_coordinate_lt lt
  rcases mixed with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    simp only [slot, localSlot, hp, hq, ite_true, ite_false, Nat.add_zero] at le ⊢ <;> omega

/-- A wall from the other piece cannot lie between two walls in one slot
when both of those walls have the same owner. -/
theorem not_between_of_same_slot {l r w : α} (priority : Nat → Bool)
    (sameSlot : a.slot l = a.slot r) (sameOwner : a.owner l = a.owner r)
    (different : a.owner l ≠ a.owner w) :
    ¬ (a.coordinate priority l < a.coordinate priority w ∧
      a.coordinate priority w < a.coordinate priority r) := by
  rintro ⟨low, high⟩
  have lo := a.slot_le_of_coordinate_lt low
  have hi := a.slot_le_of_coordinate_lt high
  have sw : a.slot l = a.slot w := by omega
  have sr : a.slot w = a.slot r := by omega
  have dr : a.owner w ≠ a.owner r := fun eq => different (sameOwner.trans eq.symm)
  have left := (a.coordinate_lt_of_opposite_owners priority different).mp low
  have right := (a.coordinate_lt_of_opposite_owners priority dr).mp high
  rw [sw] at left
  rw [sr] at right
  simp only [lt_irrefl, false_or, true_and] at left right
  exact different (left.trans ((congrArg priority sr).trans right.symm))

/-- Only a slot occupied by both pairs of endpoints can affect whether
the two links cross. -/
def commonSlots (p q : α × α) : Finset Nat :=
  {a.slot p.1, a.slot p.2} ∩ {a.slot q.1, a.slot q.2}

theorem commonSlots_card_le_two (p q : α × α) : (a.commonSlots p q).card ≤ 2 := by
  have le := Finset.card_le_card (Finset.inter_subset_left :
    a.commonSlots p q ⊆ {a.slot p.1, a.slot p.2})
  exact le.trans Finset.card_le_two

private theorem alternates_of_cross_comparisons {p q r s P Q R S : Nat}
    (pr : p < r ↔ P < R) (ps : p < s ↔ P < S) (qr : q < r ↔ Q < R) (qs : q < s ↔ Q < S)
    (rp : r < p ↔ R < P) (rq : r < q ↔ R < Q) (sp : s < p ↔ S < P) (sq : s < q ↔ S < Q) :
    Alternates p q r s ↔ Alternates P Q R S := by
  by_cases le₁ : p ≤ q <;> by_cases le₂ : r ≤ s <;> by_cases le₃ : P ≤ Q <;> by_cases le₄ : R ≤ S <;>
    simp only [Alternates, Nat.min_def, Nat.max_def, le₁, le₂, le₃, le₄, ↓reduceIte] <;> omega

/-- A crossing test depends on at most two interval priorities. -/
theorem linkCrosses_congr (p q : α × α) {left right : Nat → Bool}
    (agree : ∀ k ∈ a.commonSlots p q, left k = right k) :
    Alternates (a.coordinate left p.1) (a.coordinate left p.2) (a.coordinate left q.1) (a.coordinate left q.2) ↔
      Alternates (a.coordinate right p.1) (a.coordinate right p.2) (a.coordinate right q.1) (a.coordinate right q.2) := by
  have compare {l r : α} (hl : l = p.1 ∨ l = p.2) (hr : r = q.1 ∨ r = q.2) :
      (a.coordinate left l < a.coordinate left r ↔ a.coordinate right l < a.coordinate right r) ∧
        (a.coordinate left r < a.coordinate left l ↔ a.coordinate right r < a.coordinate right l) := by
    have atSlot (eq : a.slot l = a.slot r) : left (a.slot l) = right (a.slot l) := by
      apply agree
      have ml : a.slot l ∈ ({a.slot p.1, a.slot p.2} : Finset Nat) := by
        rcases hl with rfl | rfl <;> simp
      have mr : a.slot r ∈ ({a.slot q.1, a.slot q.2} : Finset Nat) := by
        rcases hr with rfl | rfl <;> simp
      exact Finset.mem_inter.mpr ⟨ml, eq ▸ mr⟩
    exact ⟨a.coordinate_lt_congr atSlot, a.coordinate_lt_congr fun eq => by
      rw [eq]
      exact atSlot eq.symm⟩
  have pr := compare (Or.inl rfl) (Or.inl rfl)
  have ps := compare (Or.inl rfl) (Or.inr rfl)
  have qr := compare (Or.inr rfl) (Or.inl rfl)
  have qs := compare (Or.inr rfl) (Or.inr rfl)
  exact alternates_of_cross_comparisons pr.1 ps.1 qr.1 qs.1 pr.2 qr.2 ps.2 qs.2

end WallAmalgamation

end MapFolding
