import MapFolding.RayDiagram
import MapFolding.DiagramStrip
import MapFolding.TunnelLinkOrder
import MapFolding.ConeStack
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Relation

/-! Connected components of overlapping segments below a given height.
An upper marker separates every segment at or below it. This yields a
nesting order on the components as the height increases. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem balance_mod_two (rays : List Ray) : balance rays % 2 = (rays.length : Int) % 2 := by
  induction rays with
  | nil => rfl
  | cons ray tail ih =>
    cases ray <;> simp only [balance, Ray.turn, List.length_cons, Int.natCast_succ] <;> omega

/-- Visible marker occurrences strictly between the ends of an upper segment,
listed by their lower runs. -/
def visibleMarks (runs : List Run) (upper : Run) (a b : Nat) : List Mark :=
  runs.flatMap fun lower =>
    lower.marks.filter fun m => a < m.1 && m.1 < b && visible runs lower upper m.1

theorem balance_visibleMarks (runs : List Run) (upper : Run) (a b : Nat) :
    balance ((visibleMarks runs upper a b).map Prod.snd) = visibleBalance runs upper a b := by
  let marks (lower : Run) := lower.marks.filter fun m => a < m.1 && m.1 < b && visible runs lower upper m.1
  have combine (ls : List Run) :
      balance ((ls.flatMap marks).map Prod.snd) = (ls.map fun lower => balance ((marks lower).map Prod.snd)).sum := by
    induction ls with
    | nil => rfl
    | cons run rest ih =>
      simp only [List.flatMap_cons, List.map_append, balance_append, List.map_cons, List.sum_cons, ih]
  calc
    balance ((visibleMarks runs upper a b).map Prod.snd) =
        (runs.map fun lower => balance ((marks lower).map Prod.snd)).sum := combine runs
    _ = visibleBalance runs upper a b := by
      unfold visibleBalance
      congr 1

/-- Balance gives even visible marker count on every constrained segment,
including segments covered by several different lower runs. -/
theorem even_visibleMarks_of_check {runs : List Run} (valid : check runs = true)
    {upper : Run} (mem : upper ∈ runs) {a b : Nat} (seg : (a, b) ∈ upper.segments)
    (covered : constrained runs upper a b = true) : Even (visibleMarks runs upper a b).length := by
  have folded := balance_of_check valid mem seg covered
  have parity := balance_mod_two ((visibleMarks runs upper a b).map Prod.snd)
  rw [balance_visibleMarks, folded, List.length_map] at parity
  refine ⟨(visibleMarks runs upper a b).length / 2, ?_⟩
  omega

/-- If every marker of the bottom run is visible in one covered top
segment, the bottom run has an even number of markers. -/
theorem Facing.even_bottom_marks {runs : List Run} {top bottom : Run} {a b : Nat}
    (face : Facing runs top bottom a b) (valid : check runs = true) (segment : (a, b) ∈ top.segments)
    (allInside : ∀ m ∈ bottom.marks, a < m.1 ∧ m.1 < b) :
    Even bottom.marks.length := by
  have coverage : constrained runs top a b = true :=
    (constrained_iff runs top a b).mpr fun x lo hi =>
      ⟨bottom, face.bottom_mem, face.below, Nat.le_trans face.bottom_left lo, Nat.lt_of_lt_of_le hi face.bottom_right⟩
  have zero := balance_of_check valid face.top_mem segment coverage
  rw [face.visibleBalance_eq valid le_rfl le_rfl] at zero
  have marks : bottom.marks.filter (fun m => a < m.1 && m.1 < b) = bottom.marks :=
    List.filter_eq_self.mpr (fun m mem => by simpa using allInside m mem)
  simp only [gapBalance, balanceWhere, marks] at zero
  have parity := balance_mod_two (bottom.marks.map Prod.snd)
  simp only [zero, Int.zero_emod, List.length_map] at parity
  exact ⟨bottom.marks.length / 2, by omega⟩

private theorem word_suffix (past : List Run) (r : Run) (rest : List Run) :
    ∃ before : List Junction, word (past ++ r :: rest) = before ++ word (r :: rest) := by
  induction past with
  | nil => exact ⟨[], rfl⟩
  | cons head tail ih =>
    obtain ⟨before, words⟩ := ih
    let remainder := tail ++ r :: rest
    let connector : List Junction :=
      match remainder with
      | [] => []
      | next :: _ => [if head.height > next.height then .east else .west]
    let markers := head.marks.map fun m => if m.2 = .north then Junction.north else .south
    refine ⟨markers ++ connector ++ before, ?_⟩
    change markers ++ connector ++ word remainder = (markers ++ connector ++ before) ++ word (r :: rest)
    simp only [show word remainder = before ++ word (r :: rest) from words, List.append_assoc]

/-- A run whose complete marker list is visible from one covered
segment has its two bounding turns on opposite folded sides. -/
theorem Facing.bounding_turns_opposite_sides {runs : List Run} {top bottom : Run} {a b : Nat}
    (face : Facing runs top bottom a b) (valid : check runs = true) (segment : (a, b) ∈ top.segments)
    (allInside : ∀ m ∈ bottom.marks, a < m.1 ∧ m.1 < b)
    {past rest : List Run} {prev next : Run} (along : runs = past ++ prev :: bottom :: next :: rest) :
    ∃ j k : Fin (word runs).length,
      (word runs).get j = (if prev.height > bottom.height then .east else .west) ∧
      (word runs).get k = (if bottom.height > next.height then .east else .west) ∧
      k.val = j.val + bottom.marks.length + 1 ∧ j.val % 2 ≠ k.val % 2 := by
  let rayLetters (r : Run) := r.marks.map fun m => if m.2 = .north then Junction.north else .south
  let c : Junction := if prev.height > bottom.height then .east else .west
  let d : Junction := if bottom.height > next.height then .east else .west
  obtain ⟨before, words⟩ := word_suffix past prev (bottom :: next :: rest)
  let head := before ++ rayLetters prev
  have decompose : word runs = head ++ c :: (rayLetters bottom ++ d :: word (next :: rest)) := by
    rw [along, words]
    change before ++ (rayLetters prev ++ [c] ++ (rayLetters bottom ++ [d] ++ word (next :: rest))) = _
    simp [head, List.append_assoc]
  let j : Fin (word runs).length := ⟨head.length, by rw [decompose]; simp⟩
  let k : Fin (word runs).length := ⟨head.length + (rayLetters bottom).length + 1, by rw [decompose]; simp; omega⟩
  have distance : k.val = j.val + bottom.marks.length + 1 := by simp [j, k, rayLetters]
  refine ⟨j, k, ?_, ?_, distance, ?_⟩
  · change (word runs)[head.length]'j.isLt = c
    simp [decompose, List.getElem_append_right]
  · change (word runs)[head.length + (rayLetters bottom).length + 1]'k.isLt = d
    simp only [decompose]
    rw [List.getElem_append_right (by omega)]
    have index : head.length + (rayLetters bottom).length + 1 - head.length =
        (rayLetters bottom).length + 1 := by omega
    simp only [index, List.getElem_cons_succ]
    rw [List.getElem_append_right le_rfl]
    simp
  · obtain ⟨half, twoHalves⟩ := face.even_bottom_marks valid segment allInside
    omega

/-- A segment of a run, with its endpoints in horizontal order. -/
structure Segment (runs : List Run) where
  run : Run
  left : Nat
  right : Nat
  runMem : run ∈ runs
  segmentMem : (left, right) ∈ run.segments
  deriving DecidableEq

namespace Segment

variable {runs : List Run}

def height (s : Segment runs) : Nat := s.run.height

def Overlaps (a b : Segment runs) : Prop :=
  a.left < b.right ∧ b.left < a.right

theorem Overlaps.symm {a b : Segment runs} (h : a.Overlaps b) : b.Overlaps a :=
  ⟨h.2, h.1⟩

private theorem ordered (valid : check runs = true) (s : Segment runs) : s.run.wellOrdered = true :=
  List.all_eq_true.mp (ordered_of_check valid) s.run s.runMem

theorem nonempty (valid : check runs = true) (s : Segment runs) : s.left < s.right :=
  s.run.segment_lt (ordered valid s) s.segmentMem

theorem bounds (valid : check runs = true) (s : Segment runs) :
    s.run.left ≤ s.left ∧ s.right ≤ s.run.right := by
  obtain ⟨l, r⟩ := Run.segment_endpoints_mem s.segmentMem
  exact ⟨(s.run.point_between_edges (ordered valid s) l).1,
    (s.run.point_between_edges (ordered valid s) r).2⟩

/-- An upper marker cannot lie in the interior of a lower segment. -/
theorem no_cross_marker (valid : check runs = true) (s : Segment runs)
    {r : Run} (hr : r ∈ runs) {m : Mark} (hm : m ∈ r.marks) (height : s.height ≤ r.height) :
    ¬ (s.left < m.1 ∧ m.1 < s.right) := by
  intro inside
  have onRun : m ∈ s.run.marks := by
    rcases lt_or_eq_of_le height with lower | same
    · have edge := s.bounds valid
      have covers : s.run.covers m.1 = true := by
        simp [Run.covers, Nat.le_trans edge.1 (Nat.le_of_lt inside.1),
          Nat.le_trans (Nat.le_of_lt inside.2) edge.2]
      exact match_of_check valid hr s.runMem hm lower covers
    · have eq := List.inj_on_of_nodup_map (heights_nodup_of_check valid) s.runMem hr same
      exact eq.symm ▸ hm
  have point : m.1 ∈ s.run.points :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem onRun))
  exact s.run.no_point_inside_segment (ordered valid s) s.segmentMem point inside

/-- An overlap edge in the graph restricted to runs at most this high. -/
def OverlapsBelow (h : Nat) (a b : Segment runs) : Prop :=
  a.height ≤ h ∧ b.height ≤ h ∧ a.Overlaps b

/-- The two segments are in the same overlap component at height `h`. -/
def ConnectedBelow (h : Nat) (a b : Segment runs) : Prop :=
  a.height ≤ h ∧ b.height ≤ h ∧ Relation.ReflTransGen (OverlapsBelow h) a b

namespace ConnectedBelow

variable {h k : Nat} {a b c : Segment runs}

theorem refl (ha : a.height ≤ h) : ConnectedBelow h a a :=
  ⟨ha, ha, .refl⟩

theorem of_overlap (ha : a.height ≤ h) (hb : b.height ≤ h) (overlap : a.Overlaps b) :
    ConnectedBelow h a b :=
  ⟨ha, hb, Relation.ReflTransGen.single ⟨ha, hb, overlap⟩⟩

theorem symm (p : ConnectedBelow h a b) : ConnectedBelow h b a := by
  refine ⟨p.2.1, p.1, ?_⟩
  have path := p.2.2
  clear p
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact Relation.ReflTransGen.head ⟨edge.2.1, edge.1, edge.2.2.symm⟩ ih

theorem trans (p : ConnectedBelow h a b) (q : ConnectedBelow h b c) : ConnectedBelow h a c :=
  ⟨p.1, q.2.1, p.2.2.trans q.2.2⟩

theorem mono (p : ConnectedBelow h a b) (le : h ≤ k) : ConnectedBelow k a b :=
  ⟨Nat.le_trans p.1 le, Nat.le_trans p.2.1 le,
    Relation.ReflTransGen.mono (r := OverlapsBelow h) (p := OverlapsBelow k)
      (fun _ _ e => ⟨Nat.le_trans e.1 le, Nat.le_trans e.2.1 le, e.2.2⟩) a b p.2.2⟩

/-- A line that crosses no segment interior at this height separates
all the components on its two sides. -/
theorem stays_left_of (p : ConnectedBelow h a b) {x : Nat} (left : a.right ≤ x)
    (separates : ∀ s : Segment runs, s.height ≤ h → ¬ (s.left < x ∧ x < s.right)) :
    b.right ≤ x := by
  have path := p.2.2
  clear p
  induction path with
  | refl => exact left
  | tail _ edge ih =>
    exact le_of_not_gt (fun crosses => separates _ edge.2.1 ⟨Nat.lt_of_lt_of_le edge.2.2.2 ih, crosses⟩)

/-- Every unit interval between the outer endpoints of two connected
segments is covered by a segment in their component. -/
theorem covers_between (p : ConnectedBelow h a b) {x : Nat} (lo : a.left ≤ x) (hi : x < b.right) :
    ∃ s, ConnectedBelow h a s ∧ s.left ≤ x ∧ x < s.right := by
  have start := p.1
  have path := p.2.2
  clear p
  induction path with
  | refl => exact ⟨a, refl start, lo, hi⟩
  | @tail t u pathToT edge ih =>
    by_cases before : x < t.right
    · exact ih before
    · exact ⟨u, ⟨start, edge.2.1, pathToT.tail edge⟩,
        Nat.le_trans (Nat.le_of_lt edge.2.2.2) (Nat.le_of_not_gt before), hi⟩

/-- An overlap component has at most one segment at its maximum height. -/
theorem top_unique (valid : check runs = true) (p : ConnectedBelow h a b)
    (ha : a.height = h) (hb : b.height = h) : a = b := by
  have sameRun : a.run = b.run :=
    List.inj_on_of_nodup_map (heights_nodup_of_check valid) a.runMem b.runMem (ha.trans hb.symm)
  by_contra distinct
  have different : (a.left, a.right) ≠ (b.left, b.right) := by
    intro eq
    obtain ⟨sameLeft, sameRight⟩ := Prod.mk.inj eq
    exact distinct (by cases a; cases b; simp_all)
  have sep := a.run.segments_separated (ordered valid a)
    a.segmentMem (sameRun.symm ▸ b.segmentMem) different
  have impossible {s t : Segment runs} (path : ConnectedBelow h s t)
      (eq : s.run = t.run) (atH : s.height = h) (before : s.right ≤ t.left) : False := by
    have lo := Nat.lt_of_le_of_lt (s.bounds valid).1 (s.nonempty valid)
    have endBound : t.right ≤ s.run.right := eq ▸ (t.bounds valid).2
    have next := Nat.lt_of_le_of_lt before (t.nonempty valid)
    have hi := Nat.lt_of_lt_of_le next endBound
    obtain ⟨mark, marked, atX⟩ :=
      Run.marker_of_interior_point (Run.segment_endpoints_mem s.segmentMem).2 lo hi
    have barrier (q : Segment runs) (qBelow : q.height ≤ h) : ¬ (q.left < s.right ∧ s.right < q.right) := by
      rw [← atX]
      exact q.no_cross_marker valid s.runMem marked (by rw [← atH] at qBelow; exact qBelow)
    have stays := path.stays_left_of (le_refl _) barrier
    exact Nat.not_le_of_lt next stays
  exact sep.elim (impossible p sameRun ha) (impossible p.symm sameRun.symm hb)

end ConnectedBelow

/-- The component of `b` when its run is reached also contains `a`. -/
def Within (a b : Segment runs) : Prop := ConnectedBelow b.height a b

namespace Within

variable {a b c : Segment runs}

theorem refl (a : Segment runs) : a.Within a := ConnectedBelow.refl le_rfl

theorem height_le (p : a.Within b) : a.height ≤ b.height := p.1

theorem of_overlap (le : a.height ≤ b.height) (overlap : a.Overlaps b) : a.Within b :=
  ConnectedBelow.of_overlap le le_rfl overlap

/-- The incident segments of a turn extend to the same side of the
station, placing the lower one in the upper component. -/
theorem of_turn (valid : check runs = true) (le : a.height ≤ b.height)
    (endpoints : a.left = b.left ∨ a.right = b.right) : a.Within b := by
  apply of_overlap le
  have an := a.nonempty valid
  have bn := b.nonempty valid
  unfold Overlaps
  omega

theorem trans (p : a.Within b) (q : b.Within c) : a.Within c :=
  (p.mono q.height_le).trans q

theorem eq_of_height_eq (valid : check runs = true) (p : a.Within b) (same : a.height = b.height) :
    a = b :=
  p.top_unique valid same rfl

theorem antisymm (valid : check runs = true) (p : a.Within b) (q : b.Within a) : a = b :=
  p.eq_of_height_eq valid (le_antisymm p.height_le q.height_le)

/-- All containers of a segment form a chain. -/
theorem containers_chain (p : a.Within b) (q : a.Within c) : b.Within c ∨ c.Within b := by
  rcases le_total b.height c.height with le | ge
  · exact Or.inl ((p.symm.mono le).trans q)
  · exact Or.inr ((q.symm.mono ge).trans p)

end Within

private def runSegments (r : Run) : List (Nat × Nat) :=
  if r.forward then r.segments else r.segments.reverse

private theorem mem_runSegments {r : Run} {p : Nat × Nat} : p ∈ runSegments r ↔ p ∈ r.segments := by
  cases heading : r.forward <;> simp [runSegments, heading]

/-- Every segment of the diagram in centerline traversal order. -/
def all (runs : List Run) : List (Segment runs) :=
  runs.attach.flatMap fun r =>
    (runSegments r.val).attach.map fun p => ⟨r.val, p.val.1, p.val.2, r.property, mem_runSegments.mp p.property⟩

theorem mem_all (s : Segment runs) : s ∈ all runs := by
  apply List.mem_flatMap.mpr
  refine ⟨⟨s.run, s.runMem⟩, List.mem_attach _ _, List.mem_map.mpr ?_⟩
  exact ⟨⟨(s.left, s.right), mem_runSegments.mpr s.segmentMem⟩, List.mem_attach _ _, by cases s; rfl⟩

private theorem zip_tail_join {α : Type*} (pre : List α) (mid : α) (post : List α) :
    (pre ++ mid :: post).zip (pre ++ mid :: post).tail =
      (pre ++ [mid]).zip (pre ++ [mid]).tail ++ (mid :: post).zip post := by
  induction pre with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
      exact congrArg (List.cons (a, b)) ih

private theorem zip_tail_reverse {α : Type*} (xs : List α) :
    xs.reverse.zip xs.reverse.tail = ((xs.zip xs.tail).map Prod.swap).reverse := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b ys =>
      have shape : (a :: b :: ys).reverse = ys.reverse ++ b :: [a] := by
        simp [List.reverse_cons, List.append_assoc]
      rw [shape, zip_tail_join]
      have first : (ys.reverse ++ [b]).zip (ys.reverse ++ [b]).tail =
          (((b :: ys).zip ys).map Prod.swap).reverse := by
        simpa only [List.reverse_cons, List.tail_cons] using ih
      rw [first]
      simp [List.reverse_cons]

private theorem oriented_runSegments (r : Run) :
    (runSegments r).map (fun p => if r.forward then p else p.swap) =
      r.points.zip r.points.tail := by
  cases dir : r.forward
  · simp only [runSegments, Run.segments, dir, Bool.false_eq_true, ite_false, zip_tail_reverse,
      List.reverse_reverse, List.map_map]
    simp [Function.comp_def]
  · simp [runSegments, Run.segments, dir]

/-- Endpoints of this segment in centerline traversal order. -/
def traversalEndpoints (s : Segment runs) : Nat × Nat :=
  if s.run.forward then (s.left, s.right) else (s.right, s.left)

theorem all_traversalData (runs : List Run) :
    (all runs).map (fun s => (s.run.height, s.traversalEndpoints)) =
      runs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·)) := by
  have flatten :
      runs.attach.flatMap (fun r => (r.val.points.zip r.val.points.tail).map (r.val.height, ·)) =
        runs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·)) := by
    rw [← List.flatMap_map Subtype.val (fun r : Run => (r.points.zip r.points.tail).map (r.height, ·))]
    have valMap : runs.attach.map Subtype.val = runs := by
      exact (List.attach_map_val (l := runs) (f := id)).trans (List.map_id runs)
    rw [valMap]
  rw [← flatten]
  unfold all
  rw [List.map_flatMap]
  congr 1
  funext r
  rw [List.map_map]
  change ((runSegments r.val).attach.map (fun p =>
    (fun bounds : Nat × Nat => (r.val.height, if r.val.forward then bounds else bounds.swap)) p.val)) = _
  refine (List.attach_map_val (l := runSegments r.val)
    (f := fun p => (r.val.height, if r.val.forward then p else p.swap))).trans ?_
  calc
    _ = ((runSegments r.val).map (fun p => if r.val.forward then p else p.swap)).map (r.val.height, ·) :=
      List.map_map.symm
    _ = _ := congrArg (List.map (r.val.height, ·)) (oriented_runSegments r.val)

private theorem runSegments_length (r : Run) : (runSegments r).length = r.marks.length + 1 := by
  cases heading : r.forward <;>
    simp [runSegments, Run.segments, heading, Run.points, List.length_zip]

private theorem sum_lengths_word {runs : List Run} (ne : runs ≠ []) :
    (runs.map fun r => r.marks.length + 1).sum = (word runs).length + 1 := by
  induction runs with
  | nil => contradiction
  | cons r rest ih =>
    cases rest with
    | nil => simp [word]
    | cons s rest =>
      have tail := ih (by simp)
      simp [word] at tail ⊢
      omega

theorem all_length {runs : List Run} (ne : runs ≠ []) :
    (all runs).length = (word runs).length + 1 := by
  simp only [all, List.length_flatMap, List.length_map, List.length_attach, runSegments_length]
  rw [List.attach_map_val (f := fun r : Run => r.marks.length + 1)]
  exact sum_lengths_word ne

private theorem runSegments_nodup {r : Run} (valid : r.wellOrdered = true) :
    (runSegments r).Nodup := by
  have ordered := (r.pointsLeftToRight_increasing valid).imp (fun h => Nat.ne_of_lt h)
  have distinct : r.pointsLeftToRight.Nodup := ordered
  have segs : r.segments.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b eq
    let pts := r.pointsLeftToRight
    have below (i : Fin r.segments.length) : i.val < pts.length := by
      have h := i.isLt
      change i.val < (pts.zip pts.tail).length at h
      simp [List.length_zip] at h
      omega
    have getLeft (i : Fin r.segments.length) : (r.segments.get i).1 = pts.get ⟨i.val, below i⟩ := by
      have bound : i.val < (pts.zip pts.tail).length := i.isLt
      calc
        (r.segments.get i).1 = ((pts.zip pts.tail)[i.val]'bound).1 := rfl
        _ = _ := congrArg Prod.fst List.getElem_zip
    have same : pts.get ⟨a.val, below a⟩ = pts.get ⟨b.val, below b⟩ :=
      (getLeft a).symm.trans ((congrArg Prod.fst eq).trans (getLeft b))
    have indices : (⟨a.val, below a⟩ : Fin pts.length) = ⟨b.val, below b⟩ := distinct.injective_get same
    have eqVal := congrArg (fun i : Fin pts.length => i.val) indices
    exact Fin.ext eqVal
  cases heading : r.forward <;> simpa [runSegments, heading] using segs

theorem all_nodup (valid : check runs = true) : (all runs).Nodup := by
  unfold all
  rw [List.nodup_flatMap]
  constructor
  · intro r _
    apply List.Nodup.map _ (List.nodup_attach.mpr ?_)
    · intro a b eq
      exact Subtype.ext (Prod.ext (congrArg Segment.left eq) (congrArg Segment.right eq))
    · exact runSegments_nodup (List.all_eq_true.mp (ordered_of_check valid) r.val r.property)
  · have distinct := List.nodup_attach.mpr ((heights_nodup_of_check valid).of_map Run.height)
    apply distinct.imp
    intro r s ne t htR htS
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp htR
    obtain ⟨_, _, eq⟩ := List.mem_map.mp htS
    exact ne (Subtype.ext (congrArg Segment.run eq.symm))

/-- The tunnel segment belonging to a column of the diagram's word. -/
def ofColumn (valid : check runs = true) (i : Fin ((word runs).length + 1)) : Segment runs :=
  let nonempty : runs ≠ [] := fun eq => by simp [eq, check, simpleCenterline] at valid
  (all runs).get (Fin.cast (all_length nonempty).symm i)

theorem ofColumn_injective (valid : check runs = true) : Function.Injective (ofColumn valid) := by
  unfold ofColumn
  exact (all_nodup valid).injective_get.comp (Fin.cast_injective _)

/-- The components collected inside the given segment at its height. -/
noncomputable def descendants (s : Segment runs) : Finset (Segment runs) := by
  classical
  exact (all runs).toFinset.filter (·.Within s)

@[simp] theorem mem_descendants {s t : Segment runs} : t ∈ s.descendants ↔ t.Within s := by
  classical
  simp [descendants, mem_all]

theorem descendants_nonempty (s : Segment runs) : s.descendants.Nonempty :=
  ⟨s, mem_descendants.mpr (Within.refl s)⟩

/-- The horizontal extent of a segment's component at its height. -/
noncomputable def spanLeft (s : Segment runs) : Nat :=
  (s.descendants.image Segment.left).min' (s.descendants_nonempty.image _)

noncomputable def spanRight (s : Segment runs) : Nat :=
  (s.descendants.image Segment.right).max' (s.descendants_nonempty.image _)

theorem span_bounds {s t : Segment runs} (p : t.Within s) :
    s.spanLeft ≤ t.left ∧ t.right ≤ s.spanRight :=
  ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_descendants.mpr p)),
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (mem_descendants.mpr p))⟩

theorem span_nonempty (valid : check runs = true) (s : Segment runs) : s.spanLeft < s.spanRight := by
  have ends := span_bounds (Within.refl s)
  exact Nat.lt_of_le_of_lt ends.1 (Nat.lt_of_lt_of_le (s.nonempty valid) ends.2)

theorem spanLeft_attained (s : Segment runs) : ∃ t : Segment runs, t.Within s ∧ t.left = s.spanLeft := by
  obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (s.descendants_nonempty.image Segment.left))
  exact ⟨t, mem_descendants.mp ht, eq⟩

theorem spanRight_attained (s : Segment runs) : ∃ t : Segment runs, t.Within s ∧ t.right = s.spanRight := by
  obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (s.descendants_nonempty.image Segment.right))
  exact ⟨t, mem_descendants.mp ht, eq⟩

theorem Within.span_nested {a b : Segment runs} (p : a.Within b) :
    b.spanLeft ≤ a.spanLeft ∧ a.spanRight ≤ b.spanRight := by
  obtain ⟨l, hl, atL⟩ := a.spanLeft_attained
  obtain ⟨r, hr, atR⟩ := a.spanRight_attained
  rw [← atL, ← atR]
  exact ⟨(span_bounds (hl.trans p)).1, (span_bounds (hr.trans p)).2⟩

/-- The component covers every unit interval of its span. -/
theorem spans_are_covered (s : Segment runs) {x : Nat} (lo : s.spanLeft ≤ x) (hi : x < s.spanRight) :
    ∃ t : Segment runs, t.Within s ∧ t.left ≤ x ∧ x < t.right := by
  obtain ⟨l, hl, atL⟩ := s.spanLeft_attained
  obtain ⟨r, hr, atR⟩ := s.spanRight_attained
  obtain ⟨t, ht, loT, hiT⟩ := (ConnectedBelow.trans hl hr.symm).covers_between (x := x)
    (by rw [atL]; exact lo) (by rw [atR]; exact hi)
  exact ⟨t, ht.symm.trans hl, loT, hiT⟩

/-- If component spans overlap, the component at the higher level
contains both segments. -/
theorem within_of_span_overlap {a b : Segment runs} (le : a.height ≤ b.height)
    (ab : a.spanLeft < b.spanRight) (ba : b.spanLeft < a.spanRight)
    (valid : check runs = true) : a.Within b := by
  let x := max a.spanLeft b.spanLeft
  have aHi : x < a.spanRight := max_lt (a.span_nonempty valid) ba
  have bHi : x < b.spanRight := max_lt ab (b.span_nonempty valid)
  obtain ⟨a', aa, aLo, aHi⟩ := a.spans_are_covered (le_max_left ..) aHi
  obtain ⟨b', bb, bLo, bHi⟩ := b.spans_are_covered (le_max_right ..) bHi
  have edge := ConnectedBelow.of_overlap (Nat.le_trans aa.height_le le) bb.height_le
    (show a'.Overlaps b' from ⟨Nat.lt_of_le_of_lt aLo bHi, Nat.lt_of_le_of_lt bLo aHi⟩)
  exact (aa.symm.mono le).trans (edge.trans bb)

theorem spans_separated {a b : Segment runs} (valid : check runs = true)
    (outsideB : ¬ a.Within b) (outsideA : ¬ b.Within a) :
    a.spanRight ≤ b.spanLeft ∨ b.spanRight ≤ a.spanLeft := by
  by_contra overlapping
  have ab : a.spanLeft < b.spanRight := by omega
  have ba : b.spanLeft < a.spanRight := by omega
  rcases le_total a.height b.height with order | order
  · exact outsideB (within_of_span_overlap order ab ba valid)
  · exact outsideA (within_of_span_overlap order ba ab valid)

private def heightCap (runs : List Run) : Nat := (runs.map Run.height).max?.getD 0

private theorem height_le_cap (s : Segment runs) : s.height ≤ heightCap runs := by
  have mem : s.height ∈ runs.map Run.height := List.mem_map_of_mem s.runMem
  have nonempty := List.ne_nil_of_mem mem
  have maxEq := List.max?_eq_some_max nonempty
  rw [heightCap, maxEq, Option.getD_some]
  exact (List.max?_eq_some_iff.mp maxEq).2 _ mem

/-- Refine the component span by height. At a common abscissa all
right walls precede all left walls. Nested spans are widened by height
and disjoint spans remain disjoint. -/
noncomputable def walls (s : Segment runs) : Nat × Nat :=
  let h := heightCap runs
  let stride := 2 * h + 2
  (stride * s.spanLeft + (2 * h + 1 - s.height), stride * s.spanRight + s.height)

private theorem coordinate_lt_of_lt {x y a b stride : Nat} (before : x < y) (offset : a < stride) :
    stride * x + a < stride * y + b := by
  calc
    stride * x + a < stride * x + stride := Nat.add_lt_add_left offset _
    _ = stride * (x + 1) := (Nat.mul_succ ..).symm
    _ ≤ stride * y := Nat.mul_le_mul_left _ before
    _ ≤ stride * y + b := Nat.le_add_right ..

theorem walls_ordered (valid : check runs = true) (s : Segment runs) : s.walls.1 < s.walls.2 := by
  unfold walls
  exact coordinate_lt_of_lt (s.span_nonempty valid) (by omega)

theorem walls_below_of_span {a b : Segment runs} (before : a.spanRight ≤ b.spanLeft) :
    BelowTunnel a.walls b.walls := by
  rcases lt_or_eq_of_le before with lt | eq
  · exact coordinate_lt_of_lt lt (by have := a.height_le_cap; omega)
  · have ha := a.height_le_cap
    have hb := b.height_le_cap
    simp only [BelowTunnel, walls]
    rw [eq]
    omega

theorem Within.walls_inside (valid : check runs = true) {a b : Segment runs} (p : a.Within b)
    (ne : a ≠ b) : InsideTunnel a.walls b.walls := by
  have upper : a.height < b.height :=
    lt_of_le_of_ne p.height_le (fun eq => ne (p.eq_of_height_eq valid eq))
  have bCap := b.height_le_cap
  have ⟨left, right⟩ := p.span_nested
  simp only [InsideTunnel, walls]
  constructor
  · rcases lt_or_eq_of_le left with before | same
    · exact coordinate_lt_of_lt before (by omega)
    · rw [same]
      omega
  · rcases lt_or_eq_of_le right with before | same
    · exact coordinate_lt_of_lt before (by omega)
    · rw [same]
      omega

/-- Component walls give a laminar interval family. -/
theorem walls_laminar (valid : check runs = true) {a b : Segment runs} (ne : a ≠ b) :
    BelowTunnel a.walls b.walls ∨ BelowTunnel b.walls a.walls ∨
      InsideTunnel a.walls b.walls ∨ InsideTunnel b.walls a.walls := by
  by_cases ab : a.Within b
  · exact Or.inr (Or.inr (Or.inl (ab.walls_inside valid ne)))
  by_cases ba : b.Within a
  · exact Or.inr (Or.inr (Or.inr (ba.walls_inside valid ne.symm)))
  exact (spans_separated valid ab ba).elim
    (fun before => Or.inl (walls_below_of_span before)) (fun before => Or.inr (Or.inl (walls_below_of_span before)))

theorem within_iff_inside_walls (valid : check runs = true) {a b : Segment runs} :
    a.Within b ↔ a = b ∨ InsideTunnel a.walls b.walls := by
  constructor
  · intro p
    by_cases eq : a = b
    · exact Or.inl eq
    · exact Or.inr (p.walls_inside valid eq)
  · rintro (rfl | nested)
    · exact Within.refl a
    by_contra ab
    have ne : a ≠ b := fun eq => ab (eq ▸ Within.refl b)
    have aWalls := a.walls_ordered valid
    have bWalls := b.walls_ordered valid
    by_cases ba : b.Within a
    · have wrong := ba.walls_inside valid ne.symm
      exact Nat.lt_asymm wrong.1 nested.1
    · rcases spans_separated valid ab ba with before | after
      · exact Nat.lt_asymm (walls_below_of_span before) (Nat.lt_trans nested.1 aWalls)
      · exact Nat.lt_asymm (walls_below_of_span after) (Nat.lt_trans aWalls nested.2)

/-- Distinct walls, including the two walls of the same segment,
have distinct coordinates. -/
theorem wall_coordinates_injective (valid : check runs = true) :
    Function.Injective (fun (p : Bool × Segment runs) => if p.1 then p.2.walls.2 else p.2.walls.1) := by
  rintro ⟨u, a⟩ ⟨v, b⟩ same
  have ao := a.walls_ordered valid
  have bo := b.walls_ordered valid
  by_cases eq : a = b
  · subst b
    cases u <;> cases v <;> simp_all
  · have laminar := walls_laminar valid eq
    unfold BelowTunnel InsideTunnel at laminar
    cases u <;> cases v <;> simp at same <;> omega

/-- Compress the component walls to distinct layer ranks indexed by
column, preserving precisely the component nesting relation. -/
theorem exists_laminar_wall_ranking (valid : check runs = true) :
    let n := (word runs).length + 1
    ∃ rank : Bool × Fin n → Fin (2 * n),
      Function.Injective rank ∧ (∀ i, rank (false, i) < rank (true, i)) ∧
      (∀ i j, i ≠ j →
        BelowTunnel (wallInterval rank i) (wallInterval rank j) ∨
        BelowTunnel (wallInterval rank j) (wallInterval rank i) ∨
        InsideTunnel (wallInterval rank i) (wallInterval rank j) ∨
        InsideTunnel (wallInterval rank j) (wallInterval rank i)) ∧
      (∀ i j, InsideTunnel (wallInterval rank i) (wallInterval rank j) ↔
        i ≠ j ∧ (ofColumn valid i).Within (ofColumn valid j)) := by
  let n := (word runs).length + 1
  let coordinate (p : Bool × Segment runs) : Nat := if p.1 then p.2.walls.2 else p.2.walls.1
  let atCell (c : Cell n) := (c.1 == 1, ofColumn valid c.2)
  let toCell (p : Bool × Fin n) : Cell n := (if p.1 then 1 else 0, p.2)
  have rows : ∀ a b : Fin 2, (a == 1) = (b == 1) → a = b := by decide
  have cells : Function.Injective atCell := by
    intro a b eq
    exact Prod.ext (rows _ _ (congrArg Prod.fst eq)) (ofColumn_injective valid (congrArg Prod.snd eq))
  let key (c : Cell n) : Int := (coordinate (atCell c) : Int)
  have keyInjective : Function.Injective key := fun _ _ eq =>
    cells (wall_coordinates_injective valid (Int.ofNat_inj.mp eq))
  obtain ⟨layer, injective, compare⟩ := exists_ranking_of_coordinates keyInjective
  let rank := layer ∘ toCell
  have ports : Function.Injective toCell := by
    rintro ⟨a, i⟩ ⟨b, j⟩ eq
    have same : i = j := congrArg Prod.snd eq
    have row := congrArg Prod.fst eq
    subst j
    cases a <;> cases b <;> simp_all [toCell]
  have comparisons (a b : Bool) (i j : Fin n) :
      (rank (a, i)).val < (rank (b, j)).val ↔
        coordinate (a, ofColumn valid i) < coordinate (b, ofColumn valid j) := by
    have h := compare (toCell (a, i)) (toCell (b, j))
    cases a <;> cases b <;>
      simpa [rank, toCell, key, coordinate, atCell] using h
  have inside (i j : Fin n) : InsideTunnel (wallInterval rank i) (wallInterval rank j) ↔
      InsideTunnel (ofColumn valid i).walls (ofColumn valid j).walls := by
    simp only [InsideTunnel, wallInterval, comparisons, coordinate, Bool.false_eq_true, ↓reduceIte]
  have below (i j : Fin n) : BelowTunnel (wallInterval rank i) (wallInterval rank j) ↔
      BelowTunnel (ofColumn valid i).walls (ofColumn valid j).walls := by
    simp only [BelowTunnel, wallInterval, comparisons, coordinate, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rank, injective.comp ports, ?_, ?_, ?_⟩
  · intro i
    exact (comparisons false true i i).mpr ((ofColumn valid i).walls_ordered valid)
  · intro i j ne
    simpa only [below, inside] using walls_laminar valid (fun eq => ne (ofColumn_injective valid eq))
  · intro i j
    rw [inside]
    constructor
    · intro nested
      refine ⟨?_, (within_iff_inside_walls valid).mpr (Or.inr nested)⟩
      rintro rfl
      exact Nat.lt_irrefl _ nested.1
    · exact fun ⟨ne, p⟩ => p.walls_inside valid (fun eq => ne (ofColumn_injective valid eq))

/-- Incomparable components that contain two touching segments also
touch at that same abscissa. -/
theorem spans_touch {a b l r : Segment runs} (valid : check runs = true)
    (la : l.Within a) (rb : r.Within b) (x : Nat) (hl : l.right = x) (hr : r.left = x)
    (ab : ¬ a.Within b) (ba : ¬ b.Within a) :
    a.spanRight = x ∧ b.spanLeft = x := by
  have left := span_bounds la
  have right := span_bounds rb
  have ln := l.nonempty valid
  have rn := r.nonempty valid
  rcases spans_separated valid ab ba with before | after <;> omega

/-- In any laminar realization of the overlaps, a component fits inside
one of its own tunnels. The choice of outer tunnel can depend on the
realization. -/
theorem ConnectedBelow.existsUnique_outer_tunnel (valid : check runs = true)
    (wall : Segment runs → Nat × Nat)
    (ordered : ∀ s, (wall s).1 < (wall s).2)
    (laminar : ∀ {a b}, a ≠ b → BelowTunnel (wall a) (wall b) ∨ BelowTunnel (wall b) (wall a) ∨
      InsideTunnel (wall a) (wall b) ∨ InsideTunnel (wall b) (wall a))
    (respects : ∀ {a b}, a.height < b.height → a.Overlaps b → InsideTunnel (wall a) (wall b))
    {a : Segment runs} {h : Nat} (low : a.height ≤ h) :
    ∃! outer, ConnectedBelow h a outer ∧
      ∀ s, ConnectedBelow h a s → s = outer ∨ InsideTunnel (wall s) (wall outer) := by
  classical
  let component := (all runs).toFinset.filter (ConnectedBelow h a)
  have mem {s : Segment runs} : s ∈ component ↔ ConnectedBelow h a s := by simp [component, mem_all]
  let width (s : Segment runs) := (wall s).2 - (wall s).1
  obtain ⟨outer, member, maximum⟩ := Finset.exists_max_image component width ⟨a, mem.mpr (refl low)⟩
  have reaches := mem.mp member
  have cannot_contain {u : Segment runs} (p : ConnectedBelow h a u) :
      ¬ InsideTunnel (wall outer) (wall u) := by
    have big := maximum u (mem.mpr p)
    have outerWidth := ordered outer
    intro inside
    simp only [width] at big
    unfold InsideTunnel at inside
    omega
  have step {t u : Segment runs} (edge : OverlapsBelow h t u) :
      t = u ∨ InsideTunnel (wall t) (wall u) ∨ InsideTunnel (wall u) (wall t) := by
    rcases lt_trichotomy t.height u.height with lt | eq | gt
    · exact Or.inr (Or.inl (respects lt edge.2.2))
    · exact Or.inl ((of_overlap eq.le le_rfl edge.2.2).top_unique valid eq rfl)
    · exact Or.inr (Or.inr (respects gt edge.2.2.symm))
  have outermost (s : Segment runs) (p : ConnectedBelow h a s) :
      s = outer ∨ InsideTunnel (wall s) (wall outer) := by
    have path := (reaches.symm.trans p).2.2
    clear p
    induction path with
    | refl => exact Or.inl rfl
    | @tail t u pathToT edge ih =>
      have toU : ConnectedBelow h a u := reaches.trans ⟨reaches.2.1, edge.2.1, pathToT.tail edge⟩
      rcases step edge with rfl | up | down
      · exact ih
      · by_cases eq : u = outer
        · exact Or.inl eq
        · refine Or.inr ?_
          rcases ih with rfl | current
          · exact (cannot_contain toU up).elim
          · rcases laminar eq with below | above | inside | outside
            · exact (Nat.lt_asymm (Nat.lt_trans current.1 (Nat.lt_trans (ordered t) up.2)) below).elim
            · exact (Nat.lt_asymm (Nat.lt_trans up.1 (Nat.lt_trans (ordered t) current.2)) above).elim
            · exact inside
            · exact (cannot_contain toU outside).elim
      · rcases ih with rfl | current
        · exact Or.inr down
        · exact Or.inr ⟨Nat.lt_trans current.1 down.1, Nat.lt_trans down.2 current.2⟩
  refine ⟨outer, ⟨reaches, outermost⟩, ?_⟩
  intro other hOther
  rcases outermost other hOther.1 with eq | inside
  · exact eq
  · rcases hOther.2 outer reaches with eq | back
    · exact eq.symm
    · exact (Nat.lt_asymm inside.1 back.1).elim

end Segment

private def eewRuns : List Run := [⟨0, 2, 3, []⟩, ⟨2, 1, 1, []⟩, ⟨1, 4, 0, []⟩, ⟨4, 3, 2, []⟩]

private def eewSegments : Fin 4 → Segment eewRuns :=
  ([⟨⟨0, 2, 3, []⟩, 0, 2, by decide, by decide⟩,
    ⟨⟨2, 1, 1, []⟩, 1, 2, by decide, by decide⟩,
    ⟨⟨1, 4, 0, []⟩, 1, 4, by decide, by decide⟩,
    ⟨⟨4, 3, 2, []⟩, 3, 4, by decide, by decide⟩] : List (Segment eewRuns)).get

private def eewRank : Ranking 4 := fun (row, col) =>
  if row = 0 then ([7, 6, 4, 5] : List (Fin 8)).get col
  else ([0, 1, 3, 2] : List (Fin 8)).get col

private def eewWord : List Junction := [.east, .east, .west]

private theorem eew_required_cycle :
    TunnelWallOrder.RequiredInside eewWord.get
      (fun i j => i ≠ j ∧ (eewSegments i).Within (eewSegments j)) 2 2 := by
  let initial (i j : Fin 4) := i ≠ j ∧ (eewSegments i).Within (eewSegments j)
  have at1 : (eewSegments 2).Within (eewSegments 1) :=
    Segment.Within.of_overlap (by decide) (by unfold Segment.Overlaps; decide)
  have belowLate : (eewSegments 2).Within (eewSegments 3) :=
    Segment.Within.of_overlap (by decide) (by unfold Segment.Overlaps; decide)
  have at3 : (eewSegments 1).Within (eewSegments 3) :=
    (at1.symm.mono (by decide)).trans belowLate
  have at0 : (eewSegments 3).Within (eewSegments 0) := by
    have outer : (eewSegments 2).Within (eewSegments 0) :=
      Segment.Within.of_overlap (by decide) (by unfold Segment.Overlaps; decide)
    exact (belowLate.symm.mono (by decide)).trans outer
  have outside : TunnelWallOrder.RequiredInside eewWord.get initial 3 0 :=
    .initial (show initial 3 0 from ⟨by decide, at0⟩)
  have inside : TunnelWallOrder.RequiredInside eewWord.get initial 1 3 :=
    .initial (show initial 1 3 from ⟨by decide, at3⟩)
  have back : TunnelWallOrder.RequiredInside eewWord.get initial 1 2 :=
    TunnelWallOrder.RequiredInside.sameSide (word := eewWord.get) (initial := initial)
      (j := (0 : Fin 3)) (k := (2 : Fin 3)) (show (0 : Fin 3) ≠ 2 from by decide)
      (by decide) (by decide) (by decide) outside inside
  exact .trans (.initial (show initial 2 1 from ⟨by decide, at1⟩)) back

/-- Component containment can force same-side links to cross. In this
diagram of EEW the canonical components put segments 2, 1, 3, 0 in
successive containers, so the lower-wall links at cuts 0 and 2 alternate. -/
theorem eew_components_force_crossing :
    let w : List Junction := [.east, .east, .west]
    ∃ (runs : List Run) (seg : Fin (w.length + 1) → Segment runs),
      word runs = w ∧ check runs = true ∧ List.ofFn seg = Segment.all runs ∧
      (∃ layout : TunnelWallOrder false w.get,
        ∀ i j, (seg i).height < (seg j).height → (seg i).Overlaps (seg j) →
          InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j)) ∧
      (∀ layout : TunnelWallOrder false w.get,
        ¬ (∀ i j, i ≠ j → (seg i).Within (seg j) →
          InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j))) := by
  refine ⟨eewRuns, eewSegments, by decide, by decide, by decide, ?_, ?_⟩
  · let layout := TunnelWallOrder.ofStack ((checkStack_iff
      (Assignment.fromJunctions false eewWord.get) eewRank).mp (by decide))
    refine ⟨layout, ?_⟩
    unfold Segment.Overlaps InsideTunnel
    decide
  · intro layout realize
    exact TunnelWallOrder.RequiredInside.no_cycle layout
      (fun {a b} h => realize a b h.1 h.2) 2 eew_required_cycle

private def enwRuns : List Run :=
  [⟨0, 4, 2, []⟩, ⟨4, 1, 0, [(2, .north)]⟩, ⟨1, 3, 1, []⟩]

private def enwSegments (i : Fin 4) : Segment enwRuns :=
  (Segment.all enwRuns).get (Fin.cast (by decide) i)

/-- Centerline clearance and ray matching alone permit an ENW drawing
whose overlaps cannot be realized by a stack. The unbalanced top
segment sees the single north marker between two same-side turns.
Their link constraints force nesting at that marker, where the
local junction requires disjoint tunnels. -/
theorem enw_unbalanced_overlaps_force_impossible_nesting :
    let w : List Junction := [.east, .north, .west]
    ∃ (runs : List Run) (seg : Fin (w.length + 1) → Segment runs),
      word runs = w ∧ simpleCenterline runs = true ∧ matchingRays runs = true ∧
      balancedSegments runs = false ∧ List.ofFn seg = Segment.all runs ∧
      ∀ layout : TunnelWallOrder false w.get,
        ¬ (∀ i j, (seg i).height < (seg j).height → (seg i).Overlaps (seg j) →
          InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j)) := by
  refine ⟨enwRuns, enwSegments, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro layout realize
  have outside := realize 3 0 (by decide) (by unfold Segment.Overlaps; decide)
  have inside := realize 1 3 (by decide) (by unfold Segment.Overlaps; decide)
  have forced : InsideTunnel (wallInterval layout.wallRank 1) (wallInterval layout.wallRank 2) :=
    layout.same_side_turns_force_inside (j := 0) (k := 2)
      (by decide) (by decide) (by decide) (by decide) outside inside
  have step := layout.step 1
  have apart : BelowTunnel (wallInterval layout.wallRank 1) (wallInterval layout.wallRank 2) ∨
      BelowTunnel (wallInterval layout.wallRank 2) (wallInterval layout.wallRank 1) :=
    Or.inl step
  have innerOrdered : (wallInterval layout.wallRank 1).1 < (wallInterval layout.wallRank 1).2 :=
    layout.ordered 1
  unfold BelowTunnel at apart
  unfold InsideTunnel at forced
  omega

end MapFolding.RayDiagram
