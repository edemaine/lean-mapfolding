import MapFolding.TwoCeilingSlices
import MapFolding.DiagramWordGap
import MapFolding.TunnelBlockContraction

/-! Read the two unchanged pieces of an exterior shortcut and record
their page and phase invariants. -/

namespace MapFolding.RayDiagram

open RayMatching IsolatedRayPair

/-- A turn replaces an odd block with an even number of ray letters.
Both exterior words retain their letters and folded pages. -/
structure TurnShortcutWords (original short : List Junction) where
  before : List Junction
  excursion : List Junction
  after : List Junction
  turn : Junction
  originalRead : original = before ++ excursion ++ after
  shortRead : short = before ++ turn :: after
  turnOnly : turn.switchWalls = false
  oddLength : excursion.length % 2 = 1
  evenRays : excursion.countP Junction.switchWalls % 2 = 0

private theorem last_unmarked_word {a b : Run} (before : List Run)
    (blankA : a.marks = []) (blankB : b.marks = []) (level : a.height = b.height) :
    word (before ++ [a]) = word (before ++ [b]) := by
  by_cases empty : before = []
  · simp [empty, word, blankA, blankB]
  · rw [← List.dropLast_append_getLast empty, word_snoc_unmarked _ _ _ blankA,
      word_snoc_unmarked _ _ _ blankB, level]

/-- Clipping the inside of an excursion through two unmarked runs
keeps all of its junction letters. -/
theorem word_inside_of_unmarked_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (aBlank : a.marks = []) (bBlank : b.marks = []) :
    let lo := if a.forward then line else 0
    let hi := if a.forward then bound else line
    word (slice (pre ++ a :: (middle ++ b :: post)) lo hi) = word (a :: (middle ++ [b])) := by
  let lo := if a.forward then line else 0
  let hi := if a.forward then bound else line
  change word (slice (pre ++ a :: (middle ++ b :: post)) lo hi) = _
  rw [slice_inside_excursion checked bounded aCross bCross apart]
  have aBlank' : (a.clipped lo hi).marks = [] := by simp [aBlank]
  have bBlank' : (b.clipped lo hi).marks = [] := by simp [bBlank]
  have tail := last_unmarked_word middle bBlank' bBlank (Run.clipped_height b lo hi)
  change markWord (a.clipped lo hi).marks ++
      nextTurn (a.clipped lo hi) (middle ++ [b.clipped lo hi]) ++
        word (middle ++ [b.clipped lo hi]) =
    markWord a.marks ++ nextTurn a (middle ++ [b]) ++ word (middle ++ [b])
  rw [aBlank', aBlank, tail]
  cases middle <;> simp [nextTurn]

theorem word_inside_of_unmarked_crossings
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (goRight : a.forward = true) (aBlank : a.marks = []) (bBlank : b.marks = []) :
    word (slice (pre ++ a :: (middle ++ b :: post)) line bound) = word (a :: (middle ++ [b])) := by
  simpa only [goRight, ite_true] using word_inside_of_unmarked_excursion checked bounded aCross bCross apart aBlank bBlank

private theorem direction_across_runs (middle : List Run) (a b : Run)
    (joins : ∀ u v, (u, v) ∈ (a :: (middle ++ [b])).zip (middle ++ [b]) → u.forward ≠ v.forward) :
    a.forward ≠ b.forward ↔ middle.length % 2 = 0 := by
  induction middle generalizing a with
  | nil => exact ⟨fun _ => rfl, fun _ => joins a b List.mem_cons_self⟩
  | cons r rest ih =>
    have first : a.forward ≠ r.forward := joins a r List.mem_cons_self
    have step := ih r (fun u v mem => joins u v (List.mem_cons_of_mem _ mem))
    have toggle : a.forward ≠ b.forward ↔ ¬ (r.forward ≠ b.forward) := by
      cases af : a.forward <;> cases rf : r.forward <;> cases bf : b.forward <;>
        simp [af, rf] at first ⊢
    rw [toggle, step]
    simp only [List.length_cons]
    omega

/-- When a shortcut joins the two unmarked crossing runs, the geometry
and the excursion parity force the replacement to preserve folded pages. -/
theorem turnShortcutWords_of_unmarked_crossings
    {pre middle post : List Run} {a b a' b' : Run} {line : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (aBlank : a.marks = []) (bBlank : b.marks = [])
    (aBlank' : a'.marks = []) (bBlank' : b'.marks = [])
    (aLevel : a'.height = a.height) (bLevel : b'.height = b.height)
    (even : (middle.map (fun r => r.marks.length + 1)).sum % 2 = 0) :
    ∃ shape : TurnShortcutWords (word (pre ++ a :: (middle ++ b :: post)))
        (word (pre ++ a' :: b' :: post)),
      shape.before.length = (pre.map (fun r => r.marks.length + 1)).sum ∧
      shape.excursion.length = (middle.map (fun r => r.marks.length + 1)).sum + 1 ∧
      shape.excursion = word (a :: (middle ++ [b])) := by
  let before := word (pre ++ [a])
  let excursion := word (a :: (middle ++ [b]))
  let after := nextTurn b post ++ word post
  let turn := if b.height < a.height then Junction.east else Junction.west
  have aClean : {a with marks := []} = a := by cases a; simp_all
  have bClean : {b with marks := []} = b := by cases b; simp_all
  have aClean' : {a' with marks := []} = a' := by cases a'; simp_all
  have bClean' : {b' with marks := []} = b' := by cases b'; simp_all
  have readA : word (pre ++ a :: (middle ++ b :: post)) = before ++ word (a :: (middle ++ b :: post)) := by
    rw [word_through_run pre]
    simp only [before, aClean, List.append_assoc]
    exact congrArg (word (pre ++ [a]) ++ ·) (List.append_assoc _ _ _).symm
  have readB : word (a :: (middle ++ b :: post)) = excursion ++ after := by
    change word ((a :: middle) ++ b :: post) = _
    rw [word_through_run]
    simp [excursion, after, bClean, bBlank, markWord, List.append_assoc]
  have shortA : word (pre ++ a' :: b' :: post) = before ++ turn :: after := by
    rw [word_through_run pre]
    rw [aClean', last_unmarked_word pre aBlank' aBlank aLevel]
    change before ++ markWord a'.marks ++ nextTurn a' (b' :: post) ++
      (markWord b'.marks ++ nextTurn b' post ++ word post) = before ++ turn :: after
    simp [aBlank', bBlank', aLevel, bLevel, nextTurn, markWord, turn, after, List.append_assoc]
  have count := word_length_from_run_sizes (runs := a :: (middle ++ [b])) (by simp)
  simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append,
    List.sum_nil, List.length_nil, aBlank, bBlank, Nat.zero_add, Nat.add_zero] at count
  have coreLength : excursion.length = (middle.map (fun r => r.marks.length + 1)).sum + 1 := by
    change (word (a :: (middle ++ [b]))).length = _
    omega
  have odd : excursion.length % 2 = 1 := by rw [coreLength]; omega
  have dir := (runs_on_sides_of_two_crossings checked aCross bCross apart).1
  have internal (u v : Run) (mem : (u, v) ∈ (a :: (middle ++ [b])).zip (middle ++ [b])) :
      u.forward ≠ v.forward := by
    have fullMem : (u,v) ∈ (pre ++ a :: (middle ++ b :: post)).zip
        (pre ++ a :: (middle ++ b :: post)).tail := by
      rw [zip_tail_at_crossing pre]
      apply List.mem_append_right
      change (u, v) ∈ ((a :: middle) ++ b :: post).zip ((a :: middle) ++ b :: post).tail
      rw [zip_tail_at_crossing (a :: middle)]
      exact List.mem_append_left _ mem
    have next := joins_of_check checked fullMem
    simp only [RayDiagram.joins, Bool.and_eq_true, bne_iff_ne] at next
    exact next.1.2
  have evenRuns := (direction_across_runs middle a b internal).mp dir
  have coreRays : excursion.countP Junction.switchWalls = (middle.map (fun r => r.marks.length)).sum := by
    change (word (a :: (middle ++ [b]))).countP Junction.switchWalls = _
    simp [word_ray_count, aBlank, bBlank]
  have weight (rs : List Run) :
      (rs.map (fun r => r.marks.length + 1)).sum = (rs.map (fun r => r.marks.length)).sum + rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  have evenRays : excursion.countP Junction.switchWalls % 2 = 0 := by
    rw [coreRays]
    rw [weight] at even
    omega
  have prefixSize := word_length_from_run_sizes (runs := pre ++ [a]) (by simp)
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil,
    aBlank, List.length_nil, Nat.zero_add, Nat.add_zero] at prefixSize
  exact ⟨⟨before, excursion, after, turn, by rw [readA, readB, List.append_assoc], shortA,
    by unfold turn; split <;> rfl, odd, evenRays⟩, Nat.add_right_cancel prefixSize, coreLength, rfl⟩

namespace TurnShortcutWords

open GluingCandidate ComponentAssembly TunnelInsertion StackAssembly

variable {original short : List Junction} (shape : TurnShortcutWords original short)

/-- Read the same shortcut after identifying its original word. -/
def reindexOriginal {w : List Junction} (eq : original = w) : TurnShortcutWords w short where
  before := shape.before
  excursion := shape.excursion
  after := shape.after
  turn := shape.turn
  originalRead := eq.symm.trans shape.originalRead
  shortRead := shape.shortRead
  turnOnly := shape.turnOnly
  oddLength := shape.oddLength
  evenRays := shape.evenRays

/-- The shift of the retained suffix is the length of the replaced
excursion minus its single replacement turn. -/
def shift : Nat := shape.excursion.length - 1

theorem shift_even : shape.shift % 2 = 0 := by
  have odd := shape.oddLength
  unfold shift
  omega

/-- An original exterior column has a retained piece in the shortcut.
Interior columns need not have distinct images. -/
def exteriorColumn (p : Gap original) : Gap short :=
  ⟨if p.val ≤ shape.before.length then p.val else p.val - shape.shift, by
    have bound := p.isLt
    have oldLength := congrArg List.length shape.originalRead
    have newLength := congrArg List.length shape.shortRead
    simp only [List.length_append, List.length_cons] at oldLength newLength
    have odd := shape.oddLength
    unfold shift
    split <;> omega⟩

/-- The exterior consists of all columns of the unchanged prefix
and suffix, including their two ports at the shortcut. -/
def IsExteriorColumn (p : Gap original) : Prop :=
  p.val ≤ shape.before.length ∨ shape.before.length + shape.excursion.length ≤ p.val

theorem exteriorColumn_injective {a b : Gap original} (ha : shape.IsExteriorColumn a)
    (hb : shape.IsExteriorColumn b) (eq : shape.exteriorColumn a = shape.exteriorColumn b) : a = b := by
  have same := congrArg Fin.val eq
  have odd := shape.oddLength
  unfold IsExteriorColumn at ha hb
  simp only [exteriorColumn, shift] at same
  split at same <;> split at same <;> exact Fin.ext (by omega)

theorem exteriorColumn_page (p : Gap original) (exterior : shape.IsExteriorColumn p) :
    (shape.exteriorColumn p).val % 2 = p.val % 2 := by
  have even := shape.shift_even
  have odd := shape.oddLength
  unfold IsExteriorColumn at exterior
  simp only [exteriorColumn]
  split
  · rfl
  · unfold shift at even ⊢
    omega

/-- The wall phase agrees on each retained column. A shortcut turn
contributes zero rays, and the removed excursion contributes an even count. -/
theorem exteriorColumn_phase (first : Bool) (p : Gap original) (exterior : shape.IsExteriorColumn p) :
    tunnelPhase first original.get p = tunnelPhase first short.get (shape.exteriorColumn p) := by
  apply TunnelWallOrder.phase_eq_of_prefix_ray_parity
  have odd := shape.oddLength
  rcases exterior with left | right
  · have same : (shape.exteriorColumn p).val = p.val := by simp [exteriorColumn, left]
    rw [same]
    have old := congrArg (List.take p.val) shape.originalRead
    have new := congrArg (List.take p.val) shape.shortRead
    rw [List.append_assoc, List.take_append_of_le_length left] at old
    rw [List.take_append_of_le_length left] at new
    rw [old, new]
  · have notLeft : ¬ p.val ≤ shape.before.length := by omega
    have after : (shape.exteriorColumn p).val =
        shape.before.length + 1 + (p.val - (shape.before.length + shape.excursion.length)) := by
      simp only [exteriorColumn, notLeft, ite_false, shift]
      omega
    have origPrefix : original.take p.val = shape.before ++ shape.excursion ++
        shape.after.take (p.val - (shape.before.length + shape.excursion.length)) := by
      calc
        _ = (shape.before ++ shape.excursion ++ shape.after).take p.val :=
          congrArg (List.take p.val) shape.originalRead
        _ = _ := by
          rw [List.take_append, List.take_of_length_le (by simpa only [List.length_append] using right)]
          simp only [List.length_append]
    have shortPrefix : short.take (shape.exteriorColumn p).val = shape.before ++ [shape.turn] ++
        shape.after.take (p.val - (shape.before.length + shape.excursion.length)) := by
      calc
        _ = (shape.before ++ [shape.turn] ++ shape.after).take (shape.exteriorColumn p).val :=
          congrArg (List.take (shape.exteriorColumn p).val) (by simpa [List.append_assoc] using shape.shortRead)
        _ = _ := by
          rw [after, List.take_append]
          have size : (shape.before ++ [shape.turn]).length = shape.before.length + 1 := by simp
          rw [List.take_of_length_le (by rw [size]; omega), size]
          congr 2
          omega
    rw [origPrefix, shortPrefix]
    have rays := shape.evenRays
    simp only [List.countP_append, List.countP_singleton, shape.turnOnly, Bool.false_eq_true, ite_false, Nat.add_zero]
    omega

/-- Every old junction outside the excursion keeps its label and its
page in the shortened wall order. -/
theorem exteriorCut (j : Fin original.length)
    (outside : j.val < shape.before.length ∨ shape.before.length + shape.excursion.length ≤ j.val) :
    ∃ k : Fin short.length,
      shape.exteriorColumn j.castSucc = k.castSucc ∧
      shape.exteriorColumn j.succ = k.succ ∧
      original.get j = short.get k ∧ j.val % 2 = k.val % 2 := by
  have odd := shape.oddLength
  have bound := j.isLt
  have oldLength := congrArg List.length shape.originalRead
  simp only [List.length_append] at oldLength
  have lengthShort : short.length = shape.before.length + shape.after.length + 1 := by
    simpa only [List.length_append, List.length_cons, Nat.add_assoc] using congrArg List.length shape.shortRead
  rcases outside with early | late
  · let k : Fin short.length := ⟨j.val, by omega⟩
    have before : j.val + 1 ≤ shape.before.length := early
    refine ⟨k, Fin.ext (by simp [k, exteriorColumn, early.le]),
      Fin.ext (by simp [k, exteriorColumn, before]), ?_, rfl⟩
    have leftJ : j.val < (shape.before ++ shape.excursion).length := by
      simpa only [List.length_append] using early.trans_le (Nat.le_add_right _ _)
    have old := congrArg (fun ws : List Junction => ws[j.val]?) shape.originalRead
    have new := congrArg (fun ws : List Junction => ws[j.val]?) shape.shortRead
    rw [List.getElem?_append_left leftJ, List.getElem?_append_left early] at old
    rw [List.getElem?_append_left early] at new
    have equal := old.trans new.symm
    rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem k.isLt, Option.some.injEq] at equal
    exact equal
  · have notLeft : ¬ j.val ≤ shape.before.length := by omega
    have page := shape.shift_even
    let k : Fin short.length := ⟨j.val - shape.shift, by unfold shift; omega⟩
    have right : ¬ j.val + 1 ≤ shape.before.length := by omega
    have lateShort : (shape.before ++ [shape.turn]).length ≤ k.val := by
      simp only [k, List.length_append, List.length_singleton, shift]
      omega
    have sameOffset : k.val - (shape.before ++ [shape.turn]).length =
        j.val - (shape.before ++ shape.excursion).length := by
      simp only [k, List.length_append, List.length_singleton, shift]
      omega
    refine ⟨k, Fin.ext (by simp [k, exteriorColumn, notLeft]),
      Fin.ext (by simp only [exteriorColumn, Fin.val_succ, right, ite_false, k, shift]; omega),
      ?_, by change _ = (j.val - shape.shift) % 2; unfold shift at page ⊢; omega⟩
    have readShort : short = (shape.before ++ [shape.turn]) ++ shape.after := by
      simp [shape.shortRead, List.append_assoc]
    have lateOrig : (shape.before ++ shape.excursion).length ≤ j.val := by
      simpa only [List.length_append] using late
    have old := congrArg (fun ws : List Junction => ws[j.val]?) shape.originalRead
    have new := congrArg (fun ws : List Junction => ws[k.val]?) readShort
    rw [List.getElem?_append_right lateOrig] at old
    rw [List.getElem?_append_right lateShort, sameOffset] at new
    have equal := old.trans new.symm
    rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem k.isLt, Option.some.injEq] at equal
    exact equal

/-- The original columns which have copies in the shortcut. -/
def exteriorColumns : Finset (Gap original) :=
  Finset.univ.filter (fun p => p.val ≤ shape.before.length ∨
    shape.before.length + shape.excursion.length ≤ p.val)

@[simp] theorem mem_exteriorColumns {p : Gap original} :
    p ∈ shape.exteriorColumns ↔ shape.IsExteriorColumn p := by
  simp [exteriorColumns, IsExteriorColumn]

/-- The junction interval of the original excursion, including the
two ports among its columns. -/
def interiorInterval : JunctionInterval original.length shape.excursion.length :=
  ⟨shape.before.length, by
    have size := congrArg List.length shape.originalRead
    simp only [List.length_append] at size
    omega⟩

@[simp] theorem mem_interiorColumns {p : Gap original} :
    p ∈ shape.interiorInterval.columns ↔
      shape.before.length ≤ p.val ∧ p.val ≤ shape.before.length + shape.excursion.length := by
  rw [JunctionInterval.mem_columns]
  constructor
  · rintro ⟨q, rfl⟩
    change shape.before.length ≤ shape.before.length + q.val ∧
      shape.before.length + q.val ≤ shape.before.length + shape.excursion.length
    have bound := q.isLt
    omega
  · rintro ⟨low, high⟩
    refine ⟨⟨p.val - shape.before.length, by omega⟩, Fin.ext ?_⟩
    change shape.before.length + (p.val - shape.before.length) = p.val
    omega

theorem interiorInterval_letters : shape.interiorInterval.letters original.get = shape.excursion.get := by
  funext j
  let k := shape.interiorInterval.junction j
  have index : k.val = shape.before.length + j.val := rfl
  have read := congrArg (fun ws : List Junction => ws[k.val]?) shape.originalRead
  rw [List.append_assoc, List.getElem?_append_right (by omega : shape.before.length ≤ k.val),
    show k.val - shape.before.length = j.val by omega, List.getElem?_append_left j.isLt,
    List.getElem?_eq_getElem k.isLt, List.getElem?_eq_getElem j.isLt, Option.some.injEq] at read
  exact read

/-- A retained cut lies in the prefix or suffix when the excursion has an interior column. -/
theorem retainedCut_outside (long : 1 < shape.excursion.length) {j : Fin original.length}
    (kept : RetainedCut shape.exteriorColumns j) :
    j.val < shape.before.length ∨ shape.before.length + shape.excursion.length ≤ j.val := by
  have left := shape.mem_exteriorColumns.mp kept.1
  have right := shape.mem_exteriorColumns.mp kept.2
  unfold IsExteriorColumn at left right
  change j.val ≤ shape.before.length ∨ shape.before.length + shape.excursion.length ≤ j.val at left
  change j.val + 1 ≤ shape.before.length ∨ shape.before.length + shape.excursion.length ≤ j.val + 1 at right
  omega

/-- A wall order of the shortcut gives a partial wall order on the
unchanged original columns, preserving every retained crease. -/
def exteriorOrder {first : Bool} (long : 1 < shape.excursion.length)
    (layout : TunnelWallOrder first short.get) : PartialWallOrder first original.get shape.exteriorColumns := by
  apply DiagramSeparator.pullbackPartialWallOrder (PartialWallOrder.restrict layout Finset.univ)
    0 shape.exteriorColumn (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro a ha b hb equal
    exact shape.exteriorColumn_injective (shape.mem_exteriorColumns.mp ha) (shape.mem_exteriorColumns.mp hb) equal
  · intro j kept
    have left := shape.mem_exteriorColumns.mp kept.1
    have outside := shape.retainedCut_outside long kept
    obtain ⟨k, atLeft, atRight, label, page⟩ := shape.exteriorCut j outside
    refine ⟨k, atLeft, atRight, label, by simpa only [Nat.add_zero] using page, ?_⟩
    exact (shape.exteriorColumn_phase first j.castSucc left).trans
      (congrArg (tunnelPhase first short.get) atLeft)

@[simp] theorem exteriorOrder_coord {first : Bool} (long : 1 < shape.excursion.length)
    (layout : TunnelWallOrder first short.get) (p : Wall original.length) :
    (shape.exteriorOrder long layout).coord p = (layout.wallRank (p.1, shape.exteriorColumn p.2)).val := rfl

end TurnShortcutWords
end MapFolding.RayDiagram
