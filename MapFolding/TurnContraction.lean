import MapFolding.EastContraction
import MapFolding.WordIntervalOrders
import MapFolding.TerminalTurn

/-! Contract consecutive equal turns, including pairs at an endpoint.
Reversal transports the east-turn contraction to west turns. -/

namespace MapFolding.TurnContraction

open StackAssembly TunnelWallOrder TurnSubdivision

variable {n : Nat}

private def endColumn (n : Nat) (right : Bool) : Fin (n + 1) :=
  if right then Fin.last n else 0

/-- Some static order encloses every other tunnel in the chosen end column. -/
def HasEnclosingEnd {n : Nat} (word : Fin n → Junction) (right : Bool) : Prop :=
  ∃ (first : Bool) (layout : TunnelWallOrder first word), ∀ q ≠ endColumn n right,
    InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank (endColumn n right))

private theorem enclosingEnd_cast {m k : Nat} (len : m = k) (labels : Fin k → Junction) (right : Bool) :
    HasEnclosingEnd (fun i : Fin m => labels (i.cast len)) right ↔ HasEnclosingEnd labels right := by
  subst k
  rfl

private theorem HasEnclosingEnd.reverse {w : List Junction} {right : Bool}
    (enclosing : HasEnclosingEnd w.get right) : HasEnclosingEnd (reverseWord w).get (!right) := by
  obtain ⟨first, layout, outer⟩ := enclosing
  obtain ⟨reversed, compare⟩ := exists_reverseWord_with_ranks layout (v := reverseWord w) rfl
  let v := reverseWord w
  let len : w.length + 1 = v.length + 1 := congrArg (· + 1) (reverseWord_length w).symm
  have atEnd : (endColumn w.length right).rev.cast len = endColumn v.length (!right) := by
    cases right <;> apply Fin.ext <;> simp [endColumn,v]
  refine ⟨_,reversed,fun q ne => ?_⟩
  let old := (q.cast len.symm).rev
  have moved : old.rev.cast len = q := by simp [old]
  have different : old ≠ endColumn w.length right := by
    intro same
    exact ne (moved.symm.trans (same ▸ atEnd))
  have wall (a : Bool) (p : Fin (w.length + 1)) :
      (reversed.wallRank (a,p.rev.cast len)).val = (layout.wallRank (a,p)).val := compare a p
  have inOld := outer old different
  unfold InsideTunnel wallInterval at inOld ⊢
  rw [← atEnd, ← moved, wall, wall, wall, wall]
  exact inOld

private theorem HasEnclosingEnd.prefix_left {u v : List Junction}
    (enclosing : HasEnclosingEnd (u ++ v).get false) : HasEnclosingEnd u.get false := by
  obtain ⟨first, layout, outer⟩ := enclosing
  let interval : JunctionInterval (u ++ v).length u.length := ⟨0, by simp⟩
  have letters : interval.letters (u ++ v).get = u.get := by
    funext j
    simpa only [JunctionInterval.letters, Function.comp_apply, JunctionInterval.junction, interval,
      List.get_eq_getElem, Nat.zero_add] using (List.getElem_append_left (as := u) (bs := v) j.isLt)
  let old := (interval.restrictPartialWallOrder (TunnelInsertion.PartialWallOrder.restrict layout interval.columns))
  obtain ⟨result, compare⟩ := old.complete (fun _ => Finset.mem_univ _)
  have converted : HasEnclosingEnd (interval.letters (u ++ v).get) false := by
    refine ⟨_,result,fun q ne => ?_⟩
    have zero : interval.gap 0 = 0 := rfl
    have before : interval.gap q ≠ 0 := fun eq => ne (interval.gapEmbedding.injective (eq.trans zero.symm))
    have oldInside := outer (interval.gap q) before
    unfold InsideTunnel wallInterval at oldInside ⊢
    refine ⟨(compare (Finset.mem_univ _) (Finset.mem_univ _)).mpr ?_,
      (compare (Finset.mem_univ _) (Finset.mem_univ _)).mpr ?_⟩
    · simpa only [old, JunctionInterval.restrictPartialWallOrder, JunctionInterval.wall,
        TunnelInsertion.PartialWallOrder.restrict, endColumn, Bool.false_eq_true, ↓reduceIte, zero] using oldInside.1
    · simpa only [old, JunctionInterval.restrictPartialWallOrder, JunctionInterval.wall,
        TunnelInsertion.PartialWallOrder.restrict, endColumn, Bool.false_eq_true, ↓reduceIte, zero] using oldInside.2
  rwa [letters] at converted

private theorem keep_endColumn (pivot : Fin n) (right : Bool) :
    keepColumn pivot (endColumn n right) = endColumn (n + 2) right := by
  cases right <;> apply Fin.ext <;> simp [endColumn,keepColumn,pivot.isLt.not_ge]

/-- The two copies of the same turn used in a pair insertion. -/
def turnPair (east : Bool) : List Junction :=
  let j : Junction := if east then .east else .west
  [j,j]

theorem reverse_turnPair (east : Bool) : reverseWord (turnPair east) = turnPair (!east) := by
  cases east <;> rfl

private theorem HasEnclosingEnd.insert_after {leading trailing : List Junction} {j : Junction}
    {right : Bool} (east : Bool) (away : right = true → trailing ≠ [])
    (enclosing : HasEnclosingEnd (leading ++ j :: trailing).get right) :
    HasEnclosingEnd (leading ++ j :: (turnPair east ++ trailing)).get right := by
  let short := leading ++ j :: trailing
  let long := leading ++ j :: (turnPair east ++ trailing)
  let pivot : Fin short.length := ⟨leading.length, by simp [short]⟩
  have size : long.length = short.length + 2 := by simp [long,short,turnPair]; omega
  have letters := TurnSubdivision.insertPair_list_get leading trailing j east pivot rfl size
  obtain ⟨first, layout, outer⟩ := enclosing
  have noDup : endColumn short.length right ≠ pivot.succ := by
    cases dir : right
    · intro same
      have eq := congrArg Fin.val same
      simp [endColumn] at eq
    · intro same
      have n := List.length_pos_of_ne_nil (away dir)
      have eq := congrArg Fin.val same
      simp only [endColumn, ↓reduceIte, Fin.val_last, Fin.val_succ, pivot, short,
        List.length_append,List.length_cons] at eq
      omega
  obtain ⟨result, bounds⟩ := TurnSubdivision.exists_enclosing_insertPair layout pivot east
    (endColumn short.length right) noDup outer
  rw [keep_endColumn] at bounds
  have extended : HasEnclosingEnd (TurnSubdivision.insertPair short.get pivot east) right := ⟨_,result,bounds⟩
  rw [letters] at extended
  exact (enclosingEnd_cast size.symm long.get right).mp extended

private theorem HasEnclosingEnd.contract_east_after {leading trailing : List Junction}
    {j : Junction} {right : Bool}
    (enclosing : HasEnclosingEnd (leading ++ j :: (turnPair true ++ trailing)).get right) :
    HasEnclosingEnd (leading ++ j :: trailing).get right := by
  let short := leading ++ j :: trailing
  let long := leading ++ j :: (turnPair true ++ trailing)
  let pivot : Fin short.length := ⟨leading.length, by simp [short]⟩
  have size : long.length = short.length + 2 := by simp [long,short,turnPair]; omega
  have letters := TurnSubdivision.insertPair_list_get leading trailing j true pivot rfl size
  have aligned : TurnSubdivision.insertPair short.get pivot true =
      fun i => long.get (i.cast size.symm) := letters
  have cast : HasEnclosingEnd (TurnSubdivision.insertPair short.get pivot true) right := by
    rw [aligned]
    exact (enclosingEnd_cast size.symm long.get right).mpr enclosing
  obtain ⟨first, layout, outer⟩ := cast
  have enclosed : ∀ q ≠ keepColumn pivot (endColumn short.length right),
      InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank (keepColumn pivot (endColumn short.length right))) := by
    simpa only [keep_endColumn] using outer
  obtain ⟨result, bounds⟩ := exists_enclosing_contract_insert_east pivot layout _ enclosed
  exact ⟨_,result,bounds⟩

private theorem HasEnclosingEnd.contract_east_of_nonempty_leading {leading trailing : List Junction}
    {right : Bool} (nonempty : leading ≠ [])
    (enclosing : HasEnclosingEnd (leading ++ (turnPair true ++ trailing)).get right) :
    HasEnclosingEnd (leading ++ trailing).get right := by
  rw [← List.dropLast_append_getLast nonempty, List.append_assoc, List.singleton_append] at enclosing ⊢
  exact enclosing.contract_east_after

private theorem HasEnclosingEnd.insert_of_nonempty_leading {leading trailing : List Junction}
    {right : Bool} (east : Bool) (nonempty : leading ≠ []) (away : right = true → trailing ≠ [])
    (enclosing : HasEnclosingEnd (leading ++ trailing).get right) :
    HasEnclosingEnd (leading ++ (turnPair east ++ trailing)).get right := by
  rw [← List.dropLast_append_getLast nonempty, List.append_assoc, List.singleton_append] at enclosing ⊢
  exact enclosing.insert_after east away

/-- Equal-turn pairs before the last junction preserve the existence of an
order with a terminal tunnel enclosing all the others. -/
theorem enclosingEnd_turn_pair_iff {leading trailing : List Junction} (nonempty : trailing ≠ [])
    (east : Bool) :
    HasEnclosingEnd (leading ++ (turnPair east ++ trailing)).get true ↔
      HasEnclosingEnd (leading ++ trailing).get true := by
  constructor
  · intro enclosing
    cases east
    · have back := enclosing.reverse
      rw [reverseWord_append, reverseWord_append,reverse_turnPair, Bool.not_false, List.append_assoc] at back
      change HasEnclosingEnd (reverseWord trailing ++ (turnPair true ++ reverseWord leading)).get false at back
      have short := back.contract_east_of_nonempty_leading (by simpa [reverseWord] using nonempty)
      have result := short.reverse
      change HasEnclosingEnd (reverseWord (reverseWord trailing ++ reverseWord leading)).get true at result
      rwa [reverseWord_append, reverseWord_reverseWord, reverseWord_reverseWord] at result
    · by_cases empty : leading = []
      · subst leading
        simp only [List.nil_append] at enclosing ⊢
        have back := enclosing.reverse
        rw [reverseWord_append, reverse_turnPair] at back
        have short := back.prefix_left
        have result := short.reverse
        change HasEnclosingEnd (reverseWord (reverseWord trailing)).get true at result
        rwa [reverseWord_reverseWord] at result
      · exact enclosing.contract_east_of_nonempty_leading empty
  · intro enclosing
    by_cases empty : leading = []
    · subst leading
      simp only [List.nil_append] at enclosing ⊢
      have back := enclosing.reverse
      have before : HasEnclosingEnd (reverseWord trailing ++ []).get false := by
        rw [List.append_nil]
        exact back
      have inserted := before.insert_of_nonempty_leading (leading := reverseWord trailing) (trailing := [])
        (right := false) (!east) (by simpa [reverseWord] using nonempty) (by simp)
      have result := inserted.reverse
      rw [List.append_nil, reverseWord_append, reverse_turnPair, Bool.not_not, reverseWord_reverseWord] at result
      exact result
    · exact enclosing.insert_of_nonempty_leading east empty (fun _ => nonempty)

/-- Contracting three consecutive east turns to one preserves foldability. -/
theorem flatFoldable_contract_east {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
    (east : word pivot = .east)
    (folded : FlatFoldable (Assignment.fromJunctions first (TurnSubdivision.expand word pivot))) :
    FlatFoldable (Assignment.fromJunctions first word) := by
  apply flatFoldable_contract_insert_east pivot
  rw [TurnSubdivision.insertPair_eq_expand pivot true east]
  exact folded

private theorem flatFoldable_contract_insert_east_list (first : Bool) (leading trailing : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ .east :: .east :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ trailing).get) := by
  by_cases empty : leading = []
  · subst leading
    exact (flatFoldable_iff_prepend_terminal_turns first [.east,.east] trailing (by simp)).mp folded
  let pre := leading.dropLast
  let last := leading.getLast empty
  have split : pre ++ [last] = leading := List.dropLast_append_getLast empty
  let short := pre ++ last :: trailing
  let long := pre ++ last :: .east :: .east :: trailing
  have shortEq : short = leading ++ trailing := by
    rw [← split]
    simp [short,List.append_assoc]
  have longEq : long = leading ++ .east :: .east :: trailing := by
    rw [← split]
    simp [long,List.append_assoc]
  let pivot : Fin short.length := ⟨pre.length, by simp [short]⟩
  have size : long.length = short.length+2 := by simp [long,short]; omega
  have letters := TurnSubdivision.insertPair_list_get pre trailing last true pivot rfl size
  rw [← shortEq]
  apply flatFoldable_contract_insert_east pivot
  rw [letters]
  have transfer {m k : Nat} (eq : m = k) (word : Fin k → Junction) :
      FlatFoldable (Assignment.fromJunctions first word) →
        FlatFoldable (Assignment.fromJunctions first (fun j => word (j.cast eq))) := by
    subst k
    exact id
  exact transfer _ long.get (by rw [longEq]; exact folded)

/-- Deleting two consecutive equal turns preserves static flat foldability. -/
theorem flatFoldable_contract_turn_pair (first : Bool) (leading trailing : List Junction) (east : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first
      (leading ++ (if east then .east else .west) :: (if east then .east else .west) :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ trailing).get) := by
  cases east
  · have rev : reverseWord (leading ++ .west :: .west :: trailing) =
        reverseWord trailing ++ .east :: .east :: reverseWord leading := by
      change reverseWord (leading ++ ([.west,.west] ++ trailing)) = _
      simp only [reverseWord_append,List.append_assoc]
      rfl
    change FlatFoldable (Assignment.fromJunctions first (leading ++ .west :: .west :: trailing).get) at folded
    have fold := (flatFoldable_iff_reverseWord first _).mp folded
    rw [rev] at fold
    apply (flatFoldable_iff_reverseWord first _).mpr
    rw [reverseWord_append]
    exact flatFoldable_contract_insert_east_list first _ _ fold
  · exact flatFoldable_contract_insert_east_list first leading trailing folded

/-- A pair of consecutive equal turns can be inserted or removed
at any gap without changing static flat foldability. -/
theorem flatFoldable_turn_pair_iff (first : Bool) (leading trailing : List Junction) (east : Bool) :
    FlatFoldable (Assignment.fromJunctions first
      (leading ++ (if east then .east else .west) :: (if east then .east else .west) :: trailing).get) ↔
    FlatFoldable (Assignment.fromJunctions first (leading ++ trailing).get) := by
  refine ⟨flatFoldable_contract_turn_pair first leading trailing east,?_⟩
  intro fold
  by_cases empty : leading = []
  · subst leading
    exact (flatFoldable_iff_prepend_terminal_turns first
      [if east then .east else .west, if east then .east else .west] trailing
      (by cases east <;> simp)).mpr fold
  let pre := leading.dropLast
  let last := leading.getLast empty
  have split : pre ++ [last] = leading := List.dropLast_append_getLast empty
  rw [← split, List.append_assoc, List.singleton_append] at fold ⊢
  exact TurnSubdivision.flatFoldable_insert_pair first pre trailing last east fold

/-- A triple east or west turn in any context can be contracted to one
turn of the same kind. -/
theorem flatFoldable_contract (first : Bool) (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: turn :: turn :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: trailing).get) := by
  cases turn with
  | north => simp [Junction.switchWalls] at isTurn
  | south => simp [Junction.switchWalls] at isTurn
  | east => exact flatFoldable_contract_turn_pair first leading (.east :: trailing) true folded
  | west => exact flatFoldable_contract_turn_pair first leading (.west :: trailing) false folded

theorem flatFoldable_triple_turn_iff (first : Bool) (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: turn :: turn :: trailing).get) ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: trailing).get) :=
  ⟨flatFoldable_contract first leading trailing turn isTurn,
    TurnSubdivision.flatFoldable_triple_turn first leading trailing turn isTurn⟩

/-- The word contains neither two consecutive east turns nor two
consecutive west turns. -/
def NoEqualTurnPair (w : List Junction) : Prop :=
  ¬ ∃ (leading trailing : List Junction) (east : Bool),
    w = leading ++ (if east then .east else .west) :: (if east then .east else .west) :: trailing

/-- Every maximal run of equal east or west turns has length at most two. -/
def IsReduced (w : List Junction) : Prop :=
  ¬ ∃ (leading trailing : List Junction) (turn : Junction),
    turn.switchWalls = false ∧ w = leading ++ turn :: turn :: turn :: trailing

theorem NoEqualTurnPair.isReduced {w : List Junction} (reduced : NoEqualTurnPair w) : IsReduced w := by
  rintro ⟨leading,trailing,turn,kind,rfl⟩
  cases turn with
  | north | south => simp [Junction.switchWalls] at kind
  | east => exact reduced ⟨leading,.east :: trailing,true,rfl⟩
  | west => exact reduced ⟨leading,.west :: trailing,false,rfl⟩

end MapFolding.TurnContraction
