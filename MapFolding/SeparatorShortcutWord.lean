import MapFolding.SeparatorShortcutSlice

/-! Crossing-marker word splits and excursion slicing along a two-ray separator. -/

namespace MapFolding.RayDiagram

open RayMatching SeparatorShortcutInternal

namespace SeparatorShortcutInternal

def lettersOfMarks (markers : List Mark) : List Junction :=
  markers.map fun (_, c) => if c = .north then .north else .south

theorem word_in_same_prefix (pre : List Run) {r s : Run} {tail rest : List Run}
    (level : r.height = s.height) :
    ∃ prefixWord : List Junction, word (pre ++ r :: tail) = prefixWord ++ word (r :: tail) ∧
      word (pre ++ s :: rest) = prefixWord ++ word (s :: rest) := by
  induction pre with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons top more ih =>
    obtain ⟨p, old, new⟩ := ih
    cases more with
    | nil =>
      exact ⟨lettersOfMarks top.marks ++ [if top.height > r.height then .east else .west],
        by simp [word, lettersOfMarks, List.append_assoc],
        by simp [word, lettersOfMarks, List.append_assoc, level]⟩
    | cons next more =>
      let start := lettersOfMarks top.marks ++ [if top.height > next.height then Junction.east else Junction.west]
      refine ⟨start ++ p, ?_, ?_⟩
      · change start ++ word ((next :: more) ++ r :: tail) = (start ++ p) ++ word (r :: tail)
        rw [old]
        exact (List.append_assoc _ _ _).symm
      · change start ++ word ((next :: more) ++ s :: rest) = (start ++ p) ++ word (s :: rest)
        rw [new]
        exact (List.append_assoc _ _ _).symm

private theorem equal_mark_labels {r : Run} (ordered : r.wellOrdered = true)
    {x : Nat} {a b : Ray} (am : (x,a) ∈ r.marks) (bm : (x,b) ∈ r.marks) : a = b := by
  have distinct : (r.marksLeftToRight.map Prod.fst).Nodup :=
    List.pairwise_map.mpr ((r.marks_increasing ordered).imp (fun h => h.ne))
  have retained {m : Mark} (mem : m ∈ r.marks) : m ∈ r.marksLeftToRight := by
    cases dir : r.forward <;> simp [Run.marksLeftToRight, dir, mem]
  exact congrArg Prod.snd (List.inj_on_of_nodup_map distinct (retained am) (retained bm) rfl)

theorem ordered_marks_at_crossing {r : Run} (order : r.wellOrdered = true)
    {line : Nat} {label : Ray} {before after : List Mark}
    (divides : r.marks = before ++ (line, label) :: after) :
    (∀ m ∈ before, if r.forward then m.1 < line else line < m.1) ∧
    (∀ m ∈ after, if r.forward then line < m.1 else m.1 < line) := by
  have marks := r.marks_increasing order
  cases direction : r.forward
  · have sorted : r.marks.Pairwise (fun a b => b.1 < a.1) := by
      simpa [Run.marksLeftToRight, direction, List.pairwise_reverse] using marks
    rw [divides, List.pairwise_append, List.pairwise_cons] at sorted
    exact ⟨fun m mem => sorted.2.2 _ mem _ List.mem_cons_self, sorted.2.1.1⟩
  · have sorted : r.marks.Pairwise (fun a b => a.1 < b.1) := by
      simpa [Run.marksLeftToRight, direction] using marks
    rw [divides, List.pairwise_append, List.pairwise_cons] at sorted
    exact ⟨fun m mem => sorted.2.2 _ mem _ List.mem_cons_self, sorted.2.1.1⟩

/-- At an aligned ray, the start-side clip keeps exactly the earlier
marks and the finish-side clip keeps exactly the later marks. -/
theorem clipped_marks_at_crossing {r : Run} (order : r.wellOrdered = true)
    {line bound : Nat} (bounded : r.right ≤ bound)
    {label : Ray} {before after : List Mark} (divides : r.marks = before ++ (line, label) :: after) :
    let lo := if r.forward then 0 else line
    let hi := if r.forward then line else bound
    let postLo := if r.forward then line else 0
    let postHi := if r.forward then bound else line
    (r.clipped lo hi).marks = before ∧ (r.clipped postLo postHi).marks = after := by
  obtain ⟨earlier, later⟩ := ordered_marks_at_crossing order divides
  have interior (m : Mark) (mem : m ∈ r.marks) : 0 < m.1 ∧ m.1 < bound := by
    obtain ⟨l, h⟩ := r.mark_inside order mem
    exact ⟨l.pos, h.trans_le bounded⟩
  constructor
  · rw [Run.clipped_marks, divides, List.filter_append, List.filter_cons]
    have kept : before.filter (fun m => (if r.forward then 0 else line) < m.1 &&
        m.1 < (if r.forward then line else bound)) = before := by
      apply List.filter_eq_self.mpr
      intro m mem
      have edge := earlier m mem
      have inner := interior m (divides.symm ▸ List.mem_append_left _ mem)
      cases dir : r.forward <;> simp [dir] at edge ⊢ <;> omega
    have removed : after.filter (fun m => (if r.forward then 0 else line) < m.1 &&
        m.1 < (if r.forward then line else bound)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m mem h
      have edge := later m mem
      cases dir : r.forward <;> simp [dir] at edge h <;> omega
    rw [kept, removed]
    cases r.forward <;> simp
  · rw [Run.clipped_marks, divides, List.filter_append, List.filter_cons]
    have kept : after.filter (fun m => (if r.forward then line else 0) < m.1 &&
        m.1 < (if r.forward then bound else line)) = after := by
      apply List.filter_eq_self.mpr
      intro m mem
      have edge := later m mem
      have inner := interior m (divides.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem))
      cases dir : r.forward <;> simp [dir] at edge ⊢ <;> omega
    have removed : before.filter (fun m => (if r.forward then line else 0) < m.1 &&
        m.1 < (if r.forward then bound else line)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m mem h
      have edge := earlier m mem
      cases dir : r.forward <;> simp [dir] at edge h <;> omega
    rw [kept, removed]
    cases r.forward <;> simp


end SeparatorShortcutInternal

open SeparatorShortcutInternal

/-- Reading across a separator marker splits both the compass word
and the sequence of column coordinates at the boundary. -/
theorem read_of_crossing_marker {pre post : List Run} {r : Run} {line bound : Nat} {color : Ray}
    (ordered : r.wellOrdered = true)
    (within : r.right ≤ bound)
    (crosses : r.left < line ∧ line < r.right)
    (marked : (line,color) ∈ r.marks) :
    let before := r.clipped (if r.forward then 0 else line) (if r.forward then line else bound)
    let after := r.clipped (if r.forward then line else 0) (if r.forward then bound else line)
    let letter := if color = .north then Junction.north else .south
    let data (rs : List Run) : List (Nat × Nat × Nat) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
    word (pre ++ r :: post) = word (pre ++ [before]) ++ letter :: word (after :: post) ∧
      data (pre ++ r :: post) = data (pre ++ [before]) ++ data (after :: post) := by
  let before := r.clipped (if r.forward then 0 else line) (if r.forward then line else bound)
  let after := r.clipped (if r.forward then line else 0) (if r.forward then bound else line)
  let letter := if color = .north then Junction.north else .south
  let columns (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
  obtain ⟨early, late, split⟩ := List.append_of_mem marked
  obtain ⟨readBefore, readAfter⟩ := clipped_marks_at_crossing ordered within split
  change before.marks = early at readBefore
  change after.marks = late at readAfter
  have beforeHeight : before.height = r.height := by cases dir : r.forward <;> simp [before, dir]
  have afterHeight : after.height = r.height := by cases dir : r.forward <;> simp [after, dir]
  have beforeStart : before.start = r.start := by
    cases dir : r.forward
    · have lt : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      have limit : r.start ≤ bound := (le_max_left _ _).trans within
      simp [before, dir, Run.clipped, Run.right, max_eq_left lt, limit]
    · have lt := of_decide_eq_true dir
      simp [before, dir, Run.clipped, Run.left, min_eq_left lt.le]
  have beforeFinish : before.finish = line := by
    cases dir : r.forward <;> simp [before, dir, Run.clipped, min_eq_left crosses.2.le, max_eq_left crosses.1.le]
  have afterStart : after.start = line := by
    cases dir : r.forward <;> simp [after, dir, Run.clipped, min_eq_left crosses.2.le, max_eq_left crosses.1.le]
  have afterFinish : after.finish = r.finish := by
    cases dir : r.forward
    · have lt : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      simp [after, dir, Run.clipped, Run.left, min_eq_right lt]
    · have lt := of_decide_eq_true dir
      have limit : r.finish ≤ bound := (le_max_right _ _).trans within
      simp [after, dir, Run.clipped, Run.right, max_eq_right lt.le, limit]
  constructor
  · have read : word (r :: post) = word [before] ++ letter :: word (after :: post) := by
      cases post <;> simp [word, split, readBefore, readAfter, afterHeight, letter, List.append_assoc]
    obtain ⟨prior, whole, beforeRead⟩ := word_in_same_prefix pre (tail := post) (rest := []) beforeHeight.symm
    rw [whole, beforeRead, read, List.append_assoc]
  · let prior := r.start :: early.map Prod.fst
    let suffix := late.map Prod.fst ++ [r.finish]
    have all : r.points = prior ++ line :: suffix := by simp [Run.points, prior, suffix, split, List.append_assoc]
    have left : before.points = prior ++ [line] := by simp [Run.points, prior, beforeStart, beforeFinish, readBefore]
    have right : after.points = line :: suffix := by simp [Run.points, suffix, afterStart, afterFinish, readAfter]
    let data (s : Run) := (s.points.zip s.points.tail).map (s.height, ·)
    have splitData : data r = data before ++ data after := by
      unfold data
      rw [all, left, right, beforeHeight, afterHeight, zip_tail_at_crossing, List.map_append]
    have eq : columns (pre ++ r :: post) = columns (pre ++ [before]) ++ columns (after :: post) := by
      change ((Segment.all (pre ++ r :: post)).map (fun s => (s.run.height, s.traversalEndpoints))) =
        ((Segment.all (pre ++ [before])).map (fun s => (s.run.height, s.traversalEndpoints))) ++
          ((Segment.all (after :: post)).map (fun s => (s.run.height, s.traversalEndpoints)))
      simp only [Segment.all_traversalData, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      change pre.flatMap data ++ (data r ++ post.flatMap data) =
        pre.flatMap data ++ (data before ++ (data after ++ post.flatMap data))
      rw [splitData, List.append_assoc]
    exact eq

/-- The compass word of the shortcut replaces the intermediate
factor and its two matching boundary rays by the new turn. -/
theorem word_of_separator_shortcut {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ s ∈ pre ++ a :: (middle ++ b :: post), s.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (separator : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post))) :
    let full := pre ++ a :: (middle ++ b :: post)
    let lo := if a.forward then 0 else line
    let hi := if a.forward then line else bound
    ∃ before excursion after ray, ray.switchWalls = true ∧
      word full = before ++ ray :: (excursion ++ ray :: after) ∧
      word (slice full lo hi) = before ++ (if a.height > b.height then .east else .west) :: after := by
  let full := pre ++ a :: (middle ++ b :: post)
  let lo := if a.forward then 0 else line
  let hi := if a.forward then line else bound
  let a' := a.clipped lo hi
  let b' := b.clipped lo hi
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bIn : b ∈ middle ++ b :: post := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := List.mem_append_right _ (List.mem_cons_of_mem _ bIn)
  have ord := ordered_of_check checked
  have ⟨opposite, _, _⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have loSep : IsSeparator full lo := by
    intro s sm l r piece split
    cases dir : a.forward
    · exact separator s sm l r piece (by simpa [lo, dir] using split)
    · have : l < 0 := by simpa [lo, dir] using split.1
      omega
  have hiSep : IsSeparator full hi := by
    intro s sm l r piece split
    cases dir : a.forward
    · have farther : bound < r := by simpa [hi, dir] using split.2
      have last := (s.point_between_edges (List.all_eq_true.mp ord s sm) (s.segment_endpoints_mem piece).2).2
      exact farther.not_ge (last.trans (bounded s sm))
    · exact separator s sm l r piece (by simpa [hi, dir] using split)
  obtain ⟨_, shape⟩ := check_slice_outside_excursion_of_conditions checked bounded
    aCross bCross apart fresh ((RunConditions.of_check checked).slice loSep hiSep)
  change slice full lo hi = pre ++ a' :: b' :: post at shape
  obtain ⟨ac, am⟩ := markAt_of_separator_crossing separator aMem aCross
  obtain ⟨bc, bm⟩ := markAt_of_separator_crossing separator bMem bCross
  have different : a.height ≠ b.height := by
    have nd := heights_nodup_of_check checked
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at nd
    exact fun eq => nd.2.1.1 (List.mem_append_right _ (List.mem_cons.mpr (Or.inl eq)))
  have sameLabel : ac = bc := by
    have matched := (RunConditions.of_check checked).matched
    have aHere : a.covers line = true := by simp [Run.covers, aCross.1.le, aCross.2.le]
    have bHere : b.covers line = true := by simp [Run.covers, bCross.1.le, bCross.2.le]
    rcases lt_or_gt_of_ne different with low | high
    · have matchA := match_of_matchingRays matched bMem aMem bm low aHere
      have insideA := List.all_eq_true.mp ord a aMem
      exact equal_mark_labels insideA am matchA
    · have matchB := match_of_matchingRays matched aMem bMem am high bHere
      have insideB := List.all_eq_true.mp ord b bMem
      exact equal_mark_labels insideB matchB bm
  subst bc
  obtain ⟨aBefore, aAfter, readA⟩ := List.append_of_mem am
  obtain ⟨bBefore, bAfter, readB⟩ := List.append_of_mem bm
  have aKeep : a'.marks = aBefore :=
    (clipped_marks_at_crossing (List.all_eq_true.mp ord a aMem) (bounded a aMem) readA).1
  have bKeep : b'.marks = bAfter := by
    have keep := (clipped_marks_at_crossing (List.all_eq_true.mp ord b bMem) (bounded b bMem) readB).2
    cases dir : a.forward <;> cases back : b.forward <;> simp_all [b', lo, hi]
  let boundary : Junction := if ac = .north then .north else .south
  have isRay : boundary.switchWalls = true := by cases ac <;> rfl
  obtain ⟨pref, fullPre, outPre⟩ := word_in_same_prefix pre
    (r := a) (s := a') (tail := middle ++ b :: post) (rest := b' :: post) (Run.clipped_height a lo hi).symm
  obtain ⟨mid, midRead, _⟩ := word_in_same_prefix middle (r := b) (s := b) (tail := post) (rest := post) rfl
  have aLevel : a'.height = a.height := Run.clipped_height a lo hi
  have bLevel : b'.height = b.height := Run.clipped_height b lo hi
  have bRead : word (b :: post) = lettersOfMarks bBefore ++ [boundary] ++ word (b' :: post) := by
    cases post <;>
      simp only [word, readB, bKeep, bLevel, boundary, lettersOfMarks, List.map_append, List.map_cons,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  let nextTurn := if a.height > ((middle ++ b :: post).head?.map Run.height).getD 0 then Junction.east else .west
  have firstRead : word (a :: (middle ++ b :: post)) =
      lettersOfMarks aBefore ++ [boundary] ++ lettersOfMarks aAfter ++ [nextTurn] ++
        word (middle ++ b :: post) := by
    cases middle <;> simp [word, lettersOfMarks, boundary, readA, nextTurn, List.append_assoc]
  let before := pref ++ lettersOfMarks aBefore
  let inside := lettersOfMarks aAfter ++ [nextTurn] ++ mid ++ lettersOfMarks bBefore
  let after := word (b' :: post)
  refine ⟨before, inside, after, boundary, isRay, ?_, ?_⟩
  · rw [fullPre, firstRead, midRead, bRead]
    simp [before, inside, after, List.append_assoc]
  · change word (slice full lo hi) = before ++ _ :: after
    rw [shape, outPre]
    simp only [before, after, word, lettersOfMarks, aKeep, aLevel, bLevel, List.append_assoc,
      List.cons_append, List.nil_append]

/-- Clipping to the side of a two-crossing excursion keeps its full
intermediate runs and clips the two crossing runs at the cut. -/
theorem slice_inside_excursion {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left) :
    let lo := if a.forward then line else 0
    let hi := if a.forward then bound else line
    slice (pre ++ a :: (middle ++ b :: post)) lo hi =
      a.clipped lo hi :: (middle ++ [b.clipped lo hi]) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let lo := if a.forward then line else 0
  let hi := if a.forward then bound else line
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := by simp [full]
  have midMem (r : Run) (mem : r ∈ middle) : r ∈ full := by simp [full, mem]
  obtain ⟨_, outside, inside⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have keep (r : Run) (member : r ∈ full) (crossing : r.left < line ∧ line < r.right) :
      max lo r.left < min hi r.right := by
    have bound := bounded r member
    cases dir : a.forward <;> simp [dir, lo, hi] <;> omega
  have excluded (r : Run) (mem : r ∈ pre ++ post) : r.right ≤ lo ∨ hi ≤ r.left := by
    have side := outside r mem
    cases dir : a.forward <;> simp [dir, lo, hi] at side ⊢ <;> omega
  have preGone : slice pre lo hi = [] :=
    slice_eq_nil_of_outside (fun r mem => excluded r (List.mem_append_left _ mem))
  have postGone : slice post lo hi = [] :=
    slice_eq_nil_of_outside (fun r mem => excluded r (List.mem_append_right _ mem))
  have ordered : middle.all Run.wellOrdered = true := List.all_eq_true.mpr (fun r mem =>
    List.all_eq_true.mp (ordered_of_check checked) r (midMem r mem))
  have midKept : slice middle lo hi = middle := slice_eq_of_contained ordered (fun r mem => by
    have side := inside r mem
    have bound := bounded r (midMem r mem)
    cases dir : a.forward <;> simp [dir, lo, hi] at side ⊢ <;> omega)
  change slice (pre ++ a :: (middle ++ b :: post)) lo hi = _
  rw [slice_append_runs, preGone, List.nil_append]
  have take (r : Run) (rest : List Run) (positive : max lo r.left < min hi r.right) :
      slice (r :: rest) lo hi = r.clipped lo hi :: slice rest lo hi := by
    simp only [slice, List.filter_cons, decide_eq_true positive, ↓reduceIte, List.map_cons]
  rw [take a _ (keep a aMem aCross), slice_append_runs, midKept,
    take b _ (keep b bMem bCross), postGone]

/-- The right side of a two-crossing separator consists of the two
clipped crossing runs and the complete runs traversed between them. -/
theorem slice_inside_right_excursion {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (goRight : a.forward = true) :
    slice (pre ++ a :: (middle ++ b :: post)) line bound =
      a.clipped line bound :: (middle ++ [b.clipped line bound]) := by
  simpa only [goRight, ite_true] using slice_inside_excursion checked bounded aCross bCross apart


end MapFolding.RayDiagram
