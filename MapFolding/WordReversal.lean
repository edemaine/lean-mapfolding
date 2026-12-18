import MapFolding.TunnelWalls

/-! Traversing the centerline backwards exchanges east and west.
Reversing the column indices realizes this symmetry in a static stack. -/

namespace MapFolding

/-- Read the same junction when traversing the map in the other direction. -/
def Junction.reverseTurn : Junction → Junction
  | .north => .north
  | .south => .south
  | .east => .west
  | .west => .east

@[simp] theorem Junction.reverseTurn_reverseTurn (j : Junction) :
    j.reverseTurn.reverseTurn = j := by cases j <;> rfl

@[simp] theorem Junction.switchWalls_reverseTurn (j : Junction) :
    j.reverseTurn.switchWalls = j.switchWalls := by cases j <;> rfl

/-- The compass word read from the other endpoint. -/
def reverseWord (w : List Junction) : List Junction :=
  w.reverse.map Junction.reverseTurn

@[simp] theorem reverseWord_length (w : List Junction) : (reverseWord w).length = w.length := by
  simp [reverseWord]

@[simp] theorem reverseWord_reverseWord (w : List Junction) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, ← List.map_reverse, List.map_map, Function.comp_def]

theorem reverseWord_append (u v : List Junction) : reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by
  simp [reverseWord]

/-- Reversing the traversal preserves the wall orientation in each column. -/
theorem phase_reverse {n : Nat} (first : Bool) (word : Fin n → Junction)
    (i : Fin (n + 1)) :
    tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn) i =
      tunnelPhase first word i.rev := by
  induction i using Fin.induction with
  | zero => simp [Fin.rev_zero]
  | succ j ih =>
    rw [tunnelPhase_succ, ih, Fin.rev_castSucc, Fin.rev_succ, tunnelPhase_succ]
    simp only [Junction.switchWalls_reverseTurn, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Reversing the column indices gives a wall order for the reversed word.
The starting phase is the old phase at the other end of the map. -/
def TunnelWallOrder.reverse {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) :
    TunnelWallOrder (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn) where
  wallRank p := layout.wallRank (p.1, p.2.rev)
  distinct := by
    intro p q eq
    have same : (p.1, p.2.rev) = (q.1, q.2.rev) := layout.distinct eq
    simp only [Prod.mk.injEq] at same
    exact Prod.ext same.1 (Fin.rev_injective same.2)
  ordered i := layout.ordered i.rev
  laminar ne := layout.laminar (fun eq => ne (Fin.rev_injective eq))
  step := by
    intro j
    change TunnelStep (word j.rev).reverseTurn
      (tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn) j.castSucc)
      (wallInterval layout.wallRank j.castSucc.rev) (wallInterval layout.wallRank j.succ.rev)
    rw [phase_reverse, Fin.rev_castSucc, Fin.rev_succ, tunnelPhase_succ]
    cases kind : word j.rev <;> cases phase : tunnelPhase first word j.rev.castSucc <;>
      simpa [kind, phase, Junction.reverseTurn, Junction.switchWalls, TunnelStep] using layout.step j.rev
  links := by
    intro j k different parity a b
    have reversedParity : j.rev.val % 2 = k.rev.val % 2 := by
      have hj := j.isLt
      have hk := k.isLt
      simp only [Fin.val_rev]
      omega
    have old := layout.links j.rev k.rev (fun eq => different (Fin.rev_injective eq)) reversedParity
      (a ^^ (word j.rev).switchWalls) (b ^^ (word k.rev).switchWalls)
    simp only [Junction.switchWalls_reverseTurn, Fin.rev_castSucc, Fin.rev_succ]
    simpa only [Alternates, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, min_comm, max_comm] using old

private theorem flatFoldable_first {n : Nat} (first : Bool) (word : Fin n → Junction) :
    FlatFoldable (Assignment.fromJunctions first word) ↔
      FlatFoldable (Assignment.fromJunctions false word) :=
  flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first word)

private theorem flatFoldable_reverse_fin {n : Nat} (first : Bool) (word : Fin n → Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first word)) :
    FlatFoldable (Assignment.fromJunctions first (fun j => (word j.rev).reverseTurn)) := by
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
  have reversed := (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨layout.reverse⟩
  exact (flatFoldable_first _ _).mpr ((flatFoldable_first _ _).mp reversed)

/-- Reading a compass word from the other endpoint preserves and
reflects static flat foldability for either initial seam label. -/
theorem flatFoldable_iff_reverseWord (first : Bool) (w : List Junction) :
    FlatFoldable (Assignment.fromJunctions first w.get) ↔
      FlatFoldable (Assignment.fromJunctions first (reverseWord w).get) := by
  have forward (v : List Junction) (folded : FlatFoldable (Assignment.fromJunctions first v.get)) :
      FlatFoldable (Assignment.fromJunctions first (reverseWord v).get) := by
    let rev := reverseWord v
    have length : rev.length = v.length := reverseWord_length v
    have castLength (m : Nat) (eq : rev.length = m) :
        FlatFoldable (Assignment.fromJunctions first rev.get) ↔
          FlatFoldable (Assignment.fromJunctions first (fun j : Fin m => rev.get (j.cast eq.symm))) := by
      subst m
      rfl
    have read : (fun j : Fin v.length => rev.get (j.cast length.symm)) =
        fun j => (v.get j.rev).reverseTurn := by
      funext j
      simp only [rev, reverseWord, List.get_eq_getElem, List.getElem_map, List.getElem_reverse, Fin.val_rev]
      congr 2
      change v.length - 1 - j.val = v.length - (j.val + 1)
      omega
    apply (castLength _ length).mpr
    rw [read]
    exact flatFoldable_reverse_fin first v.get folded
  have same : FlatFoldable (Assignment.fromJunctions first (reverseWord (reverseWord w)).get) =
      FlatFoldable (Assignment.fromJunctions first w.get) :=
    congrArg (fun v : List Junction => FlatFoldable (Assignment.fromJunctions first v.get))
      (reverseWord_reverseWord w)
  exact ⟨forward w, fun folded => same ▸ forward (reverseWord w) folded⟩

end MapFolding
