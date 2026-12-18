import MapFolding.SlabSweep

/-! A gap interval starts at a right-facing slot and ends at its paired
left-facing slot. Counting the slots separately preserves multiplicity when
different gaps have the same wall labels. -/

namespace MapFolding.SlabSweep

variable {α β : Type*}

/-- One end of a gap, facing into the gap from its sweep position. -/
structure GapEnd (α : Type*) where
  position : Nat
  rightward : Bool
  walls : α × α

/-- Pairing the two ends of every gap specifies the interval inventory. -/
structure GapEnd.Pairing (slot : β → GapEnd α) where
  mate : {b // (slot b).rightward = true} ≃ {b // (slot b).rightward = false}
  ordered : ∀ b, (slot b.val).position < (slot (mate b).val).position
  sameWalls : ∀ b, (slot b.val).walls = (slot (mate b).val).walls

namespace GapEnd.Pairing

variable {slot : β → GapEnd α}

/-- A symmetric relation with a unique partner for each slot gives a
pairing once it preserves the walls and orders the two ends. -/
noncomputable def ofRelation (linked : β → β → Prop) (symmetric : ∀ ⦃a b⦄, linked a b → linked b a)
    (unique : ∀ a, ∃! b, linked a b)
    (facing : ∀ {a b}, linked a b → (slot a).rightward = !(slot b).rightward)
    (ordered : ∀ {a b}, linked a b → (slot a).rightward = true → (slot a).position < (slot b).position)
    (walls : ∀ {a b}, linked a b → (slot a).walls = (slot b).walls) : Pairing slot := by
  classical
  let partner (a : β) := Classical.choose (unique a).exists
  have link (a : β) : linked a (partner a) := Classical.choose_spec (unique a).exists
  have cancel (a : β) : partner (partner a) = a := (unique (partner a)).unique (link (partner a)) (symmetric (link a))
  have faces (a : β) (d : Bool) (h : (slot a).rightward = d) :
      (slot (partner a)).rightward = !d := by
    rw [← h, facing (link a), Bool.not_not]
  exact ⟨{
    toFun := fun a => ⟨partner a.val, faces _ true a.property⟩
    invFun := fun b => ⟨partner b.val, faces _ false b.property⟩
    left_inv := fun a => Subtype.ext (cancel a.val)
    right_inv := fun b => Subtype.ext (cancel b.val)
  }, fun a => ordered (link a.val) a.property, fun a => walls (link a.val)⟩

/-- A specific checked link supplies the chosen mate of its right-facing end. -/
theorem ofRelation_link (linked : β → β → Prop) (symmetric : ∀ ⦃a b⦄, linked a b → linked b a)
    (unique : ∀ a, ∃! b, linked a b)
    (facing : ∀ {a b}, linked a b → (slot a).rightward = !(slot b).rightward)
    (ordered : ∀ {a b}, linked a b → (slot a).rightward = true → (slot a).position < (slot b).position)
    (walls : ∀ {a b}, linked a b → (slot a).walls = (slot b).walls)
    (a : {a // (slot a).rightward = true}) :
    linked a.val ((ofRelation linked symmetric unique facing ordered walls).mate a).val :=
  Classical.choose_spec (unique a.val).exists

/-- The partner of a slot is uniquely determined by a checked link. -/
theorem ofRelation_mate (linked : β → β → Prop) (symmetric : ∀ ⦃a b⦄, linked a b → linked b a)
    (unique : ∀ a, ∃! b, linked a b)
    (facing : ∀ {a b}, linked a b → (slot a).rightward = !(slot b).rightward)
    (ordered : ∀ {a b}, linked a b → (slot a).rightward = true → (slot a).position < (slot b).position)
    (walls : ∀ {a b}, linked a b → (slot a).walls = (slot b).walls)
    (a : {a // (slot a).rightward = true}) {b : β} (h : linked a.val b) :
    ((ofRelation linked symmetric unique facing ordered walls).mate a).val = b := by
  exact (unique a.val).unique (ofRelation_link linked symmetric unique facing ordered walls a) h

/-- The interval corresponding to the right-facing end of a pair. -/
def interval (pairs : Pairing slot) (b : {b // (slot b).rightward = true}) : GapInterval α :=
  ⟨(slot b.val).position, (slot (pairs.mate b).val).position, pairs.ordered b, (slot b.val).walls⟩

/-- Listing every right-facing slot once lists the intervals with the
correct multiplicity. -/
noncomputable def intervals [Fintype β] (pairs : Pairing slot) : List (GapInterval α) :=
  Finset.univ.toList.map pairs.interval

theorem interval_mem [Fintype β] (pairs : Pairing slot) (b : {b // (slot b).rightward = true}) :
    pairs.interval b ∈ pairs.intervals :=
  List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

/-- The wall pairs of the slots facing in the given direction at a sweep position. -/
noncomputable def facingAt [Fintype β] (slot : β → GapEnd α) (side : Bool) (i : Nat) : List (α × α) :=
  (Finset.univ.toList.filter fun b : {b // (slot b).rightward = side} =>
    decide ((slot b.val).position = i)).map fun b => (slot b.val).walls

/-- The wall pairs of the right-facing slots at a sweep position. -/
noncomputable abbrev rightFacing [Fintype β] (slot : β → GapEnd α) (i : Nat) : List (α × α) :=
  facingAt slot true i

/-- The wall pairs of the left-facing slots at a sweep position. -/
noncomputable abbrev leftFacing [Fintype β] (slot : β → GapEnd α) (i : Nat) : List (α × α) :=
  facingAt slot false i

/-- A list specifying the slots at a position determines the wall-pair list
up to permutation, including multiplicities. -/
theorem facingAt_perm_map [Fintype β] (slot : β → GapEnd α) (side : Bool) (i : Nat)
    (ends : List β) (nodup : ends.Nodup)
    (accounts : ∀ b, b ∈ ends ↔ (slot b).rightward = side ∧ (slot b).position = i) :
    (facingAt slot side i).Perm (ends.map fun b => (slot b).walls) := by
  let present : List {b // (slot b).rightward = side} :=
    Finset.univ.toList.filter fun b => decide ((slot b.val).position = i)
  have unique : (present.map Subtype.val).Nodup :=
    ((Finset.nodup_toList _).filter _).map Subtype.val_injective
  have perm : (present.map Subtype.val).Perm ends := by
    apply (List.perm_ext_iff_of_nodup unique nodup).mpr
    intro b
    rw [accounts, List.mem_map]
    constructor
    · rintro ⟨entry, h, rfl⟩
      exact ⟨entry.property, by simpa [present] using h⟩
    · rintro ⟨face, atI⟩
      exact ⟨⟨b, face⟩, by simp [present, atI], rfl⟩
  simpa [facingAt, present, List.map_map, Function.comp_def] using perm.map (fun b => (slot b).walls)

theorem startsAt_intervals [Fintype β] (pairs : Pairing slot) (i : Nat) :
    GapInterval.startsAt pairs.intervals i = rightFacing slot i := by
  simp only [intervals, facingAt, GapInterval.startsAt, List.filter_map, List.map_map]
  rfl

theorem endsAt_intervals [Fintype β] (pairs : Pairing slot) (i : Nat) :
    (GapInterval.endsAt pairs.intervals i).Perm (leftFacing slot i) := by
  let rightSlots : List {b // (slot b).rightward = true} := Finset.univ.toList
  let leftSlots : List {b // (slot b).rightward = false} := Finset.univ.toList
  have enumerate : (rightSlots.map pairs.mate).Perm leftSlots := by
    apply (List.perm_ext_iff_of_nodup
      (Finset.nodup_toList _ |>.map pairs.mate.injective) (Finset.nodup_toList _)).mpr
    intro b
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
    exact pairs.mate.surjective b
  let atPosition := fun b : {b // (slot b).rightward = false} => decide ((slot b.val).position = i)
  have perm := (enumerate.filter atPosition).map (fun b => (slot b.val).walls)
  simpa only [intervals, GapInterval.endsAt, List.filter_map, List.map_map, Function.comp_def,
    interval, pairs.sameWalls, rightSlots, leftSlots, facingAt, atPosition] using perm

/-- At slab zero the live intervals are exactly the gaps whose right-facing
slot is at position zero. -/
theorem atSlab_zero_intervals [Fintype β] (pairs : Pairing slot) :
    GapInterval.atSlab pairs.intervals 0 = rightFacing slot 0 := by
  rw [GapInterval.atSlab_zero, startsAt_intervals]

end GapEnd.Pairing
end MapFolding.SlabSweep
