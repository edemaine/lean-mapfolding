import MapFolding.TwoCeilingShortcutPorts

/-! Match the retained columns of the original drawing to the clipped
columns of the shorter exterior drawing. -/

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate DiagramSeparator

private def runData (r : Run) : List (Nat × Nat × Nat) :=
  (r.points.zip r.points.tail).map (r.height, ·)

private theorem columnData_eq (runs : List Run) : columnData runs = runs.flatMap runData :=
  Segment.all_traversalData runs

private theorem length_data (rs : List Run) :
    (rs.flatMap runData).length = (rs.map fun r => r.marks.length + 1).sum := by
  simp [List.length_flatMap, runData, Run.points, List.length_zip, Nat.add_assoc]

private theorem blank_column {r : Run} (blank : r.marks = []) :
    runData r = [(r.height, r.start, r.finish)] := by
  simp [runData, Run.points, blank]

/-- The part of a retained column inside the horizontal window. -/
def clipColumnDatum (lo hi : Nat) (d : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (d.1, min hi (max lo d.2.1), min hi (max lo d.2.2))

private theorem clip_blank_column {r : Run} {lo hi : Nat} (blank : r.marks = [])
    (positive : max lo r.left < min hi r.right) :
    runData (r.clipped lo hi) = (runData r).map (clipColumnDatum lo hi) := by
  have clipBlank : (r.clipped lo hi).marks = [] := by simp [blank]
  rw [blank_column blank, blank_column clipBlank]
  unfold Run.left Run.right at positive
  by_cases dir : r.start < r.finish
  · simp [Run.clipped, Run.forward, dir, Run.left, Run.right, min_eq_left dir.le, max_eq_right dir.le,
      clipColumnDatum]
    omega
  · have reverse := Nat.le_of_not_gt dir
    simp [Run.clipped, Run.forward, dir, Run.left, Run.right, min_eq_right reverse, max_eq_left reverse,
      clipColumnDatum]
    omega

private theorem map_unchanged_columns {rs : List Run} {lo hi : Nat}
    (ordered : ∀ r ∈ rs, r.wellOrdered = true)
    (limits : ∀ r ∈ rs, lo ≤ r.left ∧ r.right ≤ hi) :
    (rs.flatMap runData).map (clipColumnDatum lo hi) = rs.flatMap runData := by
  conv_rhs => rw [← List.map_id (rs.flatMap runData)]
  apply List.map_congr_left
  intro d dm
  obtain ⟨r, rm, inRun⟩ := List.mem_flatMap.mp dm
  obtain ⟨p, pm, rfl⟩ := List.mem_map.mp inRun
  have ⟨pLeft, pRight⟩ := List.of_mem_zip pm
  have left := r.point_between_edges (ordered r rm) pLeft
  have right := r.point_between_edges (ordered r rm) (List.mem_of_mem_tail pRight)
  obtain ⟨lower, upper⟩ := limits r rm
  simp [clipColumnDatum, max_eq_right (lower.trans left.1), max_eq_right (lower.trans right.1),
    min_eq_right (left.2.trans upper), min_eq_right (right.2.trans upper)]

/-- Every exterior column corresponds to its clipped copy in the
shortcut. Their original traversal order fixes the correspondence. -/
theorem exteriorColumnData_of_unmarked_crossings
    {w : List Junction} {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (aBlank : a.marks = []) (bBlank : b.marks = [])
    (shape : TurnShortcutWords w
      (word (pre ++ a.clipped (if a.forward then 0 else line) (if a.forward then line else bound) ::
        b.clipped (if a.forward then 0 else line) (if a.forward then line else bound) :: post)))
    (prefixSize : shape.before.length = (pre.map (fun r => r.marks.length + 1)).sum)
    (excursionSize : shape.excursion.length = (middle.map (fun r => r.marks.length + 1)).sum + 1) :
    let lo := if a.forward then 0 else line
    let hi := if a.forward then line else bound
    let full := pre ++ a :: (middle ++ b :: post)
    let short := pre ++ a.clipped lo hi :: b.clipped lo hi :: post
    ∀ p : Gap w, shape.IsExteriorColumn p →
      (columnData short)[(shape.exteriorColumn p).val]? =
        ((columnData full)[p.val]?).map (clipColumnDatum lo hi) := by
  let lo := if a.forward then 0 else line
  let hi := if a.forward then line else bound
  let full := pre ++ a :: (middle ++ b :: post)
  let a' := a.clipped lo hi
  let b' := b.clipped lo hi
  let short := pre ++ a' :: b' :: post
  have ⟨_, outside, _⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have fullMem (s : Run) (sm : s ∈ pre ++ post) : s ∈ full := by
    simp only [full, List.mem_append, List.mem_cons] at sm ⊢
    aesop
  have limits (s : Run) (sm : s ∈ pre ++ post) : lo ≤ s.left ∧ s.right ≤ hi := by
    have side := outside s sm
    have limit := bounded s (fullMem s sm)
    cases dir : a.forward <;> simp [dir, lo, hi] at side ⊢ <;> omega
  have ordered (s : Run) (sm : s ∈ pre ++ post) : s.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check checked) s (fullMem s sm)
  have stays (s : Run) (sm : s ∈ full) (cross : s.left < line ∧ line < s.right) :
      max lo s.left < min hi s.right := by
    have limit := bounded s sm
    cases dir : a.forward <;> simp [lo, hi, dir] <;> omega
  have clipA := clip_blank_column aBlank (stays a (by simp [full]) aCross)
  have clipB := clip_blank_column bBlank (stays b (by simp [full]) bCross)
  let lead := pre.flatMap runData ++ runData a
  let tail := runData b ++ post.flatMap runData
  let mid := middle.flatMap runData
  have aLen : (runData a).length = 1 := by simp [blank_column aBlank]
  have leadLen : lead.length = shape.before.length + 1 := by
    simp only [lead, List.length_append, aLen, length_data, prefixSize]
  have midLen : mid.length = shape.shift := by
    simp only [mid, length_data, TurnShortcutWords.shift, excursionSize, Nat.add_sub_cancel]
  have dataFull : columnData full = lead ++ mid ++ tail := by
    simp [columnData_eq, full, lead, mid, tail, List.flatMap_append, List.append_assoc]
  have dataShort : columnData short = (lead ++ tail).map (clipColumnDatum lo hi) := by
    have preMap := map_unchanged_columns (fun s sm => ordered s (List.mem_append_left _ sm))
      (fun s sm => limits s (List.mem_append_left _ sm))
    have postMap := map_unchanged_columns (fun s sm => ordered s (List.mem_append_right _ sm))
      (fun s sm => limits s (List.mem_append_right _ sm))
    simp only [columnData_eq, short, List.flatMap_append, List.flatMap_cons, lead, tail,
      List.map_append, preMap, postMap, clipA, clipB, a', b', List.append_assoc]
  change ∀ p : Gap w, shape.IsExteriorColumn p →
    (columnData short)[(shape.exteriorColumn p).val]? =
      ((columnData full)[p.val]?).map (clipColumnDatum lo hi)
  intro p exterior
  rw [dataFull, dataShort, List.getElem?_map]
  rcases exterior with early | late
  · have image : (shape.exteriorColumn p).val = p.val := by simp [TurnShortcutWords.exteriorColumn, early]
    have leadAt : p.val < lead.length := by rw [leadLen]; omega
    have shortAt : (lead ++ tail)[p.val]? = lead[p.val]? := List.getElem?_append_left leadAt
    have oldAt : (lead ++ mid ++ tail)[p.val]? = lead[p.val]? := by
      rw [List.append_assoc]
      exact List.getElem?_append_left leadAt
    rw [image, shortAt, oldAt]
  · have odd := shape.oddLength
    have notEarly : ¬ p.val ≤ shape.before.length := by omega
    have image : (shape.exteriorColumn p).val = p.val - shape.shift := by
      simp [TurnShortcutWords.exteriorColumn, notEarly]
    have imageBound : lead.length ≤ (shape.exteriorColumn p).val := by
      rw [leadLen, image, TurnShortcutWords.shift]
      omega
    have atTail : (lead ++ mid).length ≤ p.val := by
      rw [List.length_append, leadLen, midLen, TurnShortcutWords.shift]
      omega
    have offsets : (shape.exteriorColumn p).val - lead.length = p.val - (lead ++ mid).length := by
      simp only [image, List.length_append, midLen, leadLen]
      omega
    rw [List.getElem?_append_right imageBound, List.getElem?_append_right atTail, offsets]

namespace TurnShortcutWords

open TunnelInsertion StackAssembly

private theorem gap_span {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (p : Gap w) :
    min (x p.castSucc) (x p.succ) = x (gapLeft w p) ∧
      max (x p.castSucc) (x p.succ) = x (gapRight w p) := by
  have width := order.gaps p
  cases dir : goingRight w p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at width ⊢ <;> omega

/-- A compatible wall order of the exterior drawing lifts to the
original retained columns. Clipping preserves their overlap and heights. -/
theorem exists_exterior_order_of_clipped_data
    {w : List Junction} {full short : List Run} (shape : TurnShortcutWords w (word short))
    (long : 1 < shape.excursion.length) (lo hi : Nat)
    (data : ∀ p : Gap w, shape.IsExteriorColumn p →
      (columnData short)[(shape.exteriorColumn p).val]? = ((columnData full)[p.val]?).map (clipColumnDatum lo hi))
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (drawing : WordDrawingOrder x h) (drawn : drawWord x h = full)
    (valid : check short = true) (compatible : CompatibleDrawingOrders (word short)) (first : Bool) :
    ∃ out : PartialWallOrder first w.get shape.exteriorColumns,
      shape.ClearsPortLinks out ∧
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧ ∀ p q : Gap w, shape.IsExteriorColumn p → shape.IsExteriorColumn q →
        h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q) := by
  obtain ⟨y, k, order, injective, stations, shortDrawn⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨layout, nesting⟩ := compatible y k order injective (fun {_ _} => stations) (shortDrawn.symm ▸ valid) first
  refine ⟨shape.exteriorOrder long layout, shape.exteriorOrder_clearsPortLinks long layout, ?_, ?_⟩
  · intro p
    rw [exteriorOrder_coord]
    have fits := (layout.wallRank (p.1, shape.exteriorColumn p.2)).isLt
    have old := congrArg List.length shape.originalRead
    have new := congrArg List.length shape.shortRead
    have odd := shape.oddLength
    simp only [List.length_append, List.length_cons] at old new
    omega
  let clamp (u : Nat) := min hi (max lo u)
  have datum (p : Gap w) (kept : shape.IsExteriorColumn p) :
      k (gapRun (word short) (shape.exteriorColumn p)) = h (gapRun w p) ∧
      y (shape.exteriorColumn p).castSucc = clamp (x p.castSucc) ∧
      y (shape.exteriorColumn p).succ = clamp (x p.succ) := by
    have matched := data p kept
    have old := congrArg (fun rs => (columnData rs)[p.val]?) drawn
    have new := congrArg (fun rs => (columnData rs)[(shape.exteriorColumn p).val]?) shortDrawn
    rw [← new, ← old, columnDataAtGap order, columnDataAtGap drawing] at matched
    simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq, clipColumnDatum, clamp] using matched
  have span (p : Gap w) (kept : shape.IsExteriorColumn p) :
      y (gapLeft (word short) (shape.exteriorColumn p)) = clamp (x (gapLeft w p)) ∧
      y (gapRight (word short) (shape.exteriorColumn p)) = clamp (x (gapRight w p)) := by
    obtain ⟨oldLeft, oldRight⟩ := gap_span drawing p
    obtain ⟨newLeft, newRight⟩ := gap_span order (shape.exteriorColumn p)
    obtain ⟨_, left, right⟩ := datum p kept
    rw [← oldLeft, ← oldRight, ← newLeft, ← newRight, left, right]
    unfold clamp
    constructor <;> omega
  intro p q hp hq low overlap
  have heights : k (gapRun _ (shape.exteriorColumn p)) < k (gapRun _ (shape.exteriorColumn q)) := by
    rwa [(datum p hp).1, (datum q hq).1]
  have pSpan := span p hp
  have qSpan := span q hq
  have pWidth := order.gaps (shape.exteriorColumn p)
  have qWidth := order.gaps (shape.exteriorColumn q)
  rw [pSpan.1, pSpan.2] at pWidth
  rw [qSpan.1, qSpan.2] at qWidth
  have clipped : GapOverlap y (shape.exteriorColumn p) (shape.exteriorColumn q) := by
    unfold GapOverlap at overlap ⊢
    rw [pSpan.1, pSpan.2, qSpan.1, qSpan.2]
    dsimp only [clamp] at pWidth qWidth ⊢
    omega
  simpa only [coordinateInterval, exteriorOrder_coord, wallInterval] using
    nesting (shape.exteriorColumn p) (shape.exteriorColumn q) heights clipped

end TurnShortcutWords
/-- Identify the two exterior ports in the original drawing using
the positions of the unmarked crossing runs. -/
private theorem columnData_at_shortcut_ports
    {w short : List Junction} {pre middle post : List Run} {a b : Run}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (drawn : drawWord x h = pre ++ a :: (middle ++ b :: post))
    (shape : TurnShortcutWords w short) (aBlank : a.marks = []) (bBlank : b.marks = [])
    (prefixSize : shape.before.length = (pre.map (fun r => r.marks.length + 1)).sum)
    (excursionSize : shape.excursion.length = (middle.map (fun r => r.marks.length + 1)).sum + 1) :
    (h (gapRun w shape.leftPort), x shape.leftPort.castSucc, x shape.leftPort.succ) = (a.height, a.start, a.finish) ∧
      (h (gapRun w shape.rightPort), x shape.rightPort.castSucc, x shape.rightPort.succ) = (b.height, b.start, b.finish) := by
  let lead := pre.flatMap runData
  let mid := middle.flatMap runData
  let tail := post.flatMap runData
  have data : columnData (drawWord x h) = lead ++ [(a.height, a.start, a.finish)] ++ mid ++
      [(b.height, b.start, b.finish)] ++ tail := by
    rw [drawn, columnData_eq]
    simp only [List.flatMap_append, List.flatMap_cons, blank_column aBlank, blank_column bBlank,
      lead, mid, tail, List.append_assoc]
  have start : shape.leftPort.val = lead.length := by
    simp only [TurnShortcutWords.leftPort, lead, length_data, prefixSize]
  have finish : shape.rightPort.val =
      (lead ++ [(a.height, a.start, a.finish)] ++ mid).length := by
    simp only [TurnShortcutWords.rightPort, lead, mid, List.length_append, List.length_singleton, length_data,
      prefixSize, excursionSize]
    omega
  have firstDatum := columnDataAtGap order shape.leftPort
  have lastDatum := columnDataAtGap order shape.rightPort
  have firstAt : (columnData (drawWord x h))[shape.leftPort.val]? = some (a.height, a.start, a.finish) := by
    rw [data, start, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have lastAt : (columnData (drawWord x h))[shape.rightPort.val]? = some (b.height, b.start, b.finish) := by
    rw [data, finish]
    rw [List.append_assoc (lead ++ [(a.height, a.start, a.finish)] ++ mid),
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  exact ⟨Option.some.inj (firstDatum.symm.trans firstAt), Option.some.inj (lastDatum.symm.trans lastAt)⟩

theorem height_at_shortcut_ports
    {w short : List Junction} {pre middle post : List Run} {a b : Run}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (drawn : drawWord x h = pre ++ a :: (middle ++ b :: post))
    (shape : TurnShortcutWords w short) (aBlank : a.marks = []) (bBlank : b.marks = [])
    (prefixSize : shape.before.length = (pre.map (fun r => r.marks.length + 1)).sum)
    (excursionSize : shape.excursion.length = (middle.map (fun r => r.marks.length + 1)).sum + 1) :
    h (gapRun w shape.leftPort) = a.height ∧ h (gapRun w shape.rightPort) = b.height ∧
      goingRight w shape.leftPort.val = a.forward ∧ goingRight w shape.rightPort.val = b.forward := by
  obtain ⟨oldFirst, oldLast⟩ := columnData_at_shortcut_ports order drawn shape aBlank bBlank prefixSize excursionSize
  have direction (p : Gap w) (r : Run)
      (read : (h (gapRun w p), x p.castSucc, x p.succ) = (r.height, r.start, r.finish)) :
      goingRight w p.val = r.forward := by
    have bounds := order.gaps p
    have start := (Prod.mk.inj (Prod.mk.inj read).2).1
    have finish := (Prod.mk.inj (Prod.mk.inj read).2).2
    cases dir : goingRight w p.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true, start, finish] at bounds
    · exact (decide_eq_false bounds.not_gt).symm
    · exact (decide_eq_true bounds).symm
  exact ⟨congrArg Prod.fst oldFirst, congrArg Prod.fst oldLast, direction _ _ oldFirst, direction _ _ oldLast⟩

private theorem gap_extrema {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (p : Gap w) :
    x (gapLeft w p) = min (x p.castSucc) (x p.succ) ∧
      x (gapRight w p) = max (x p.castSucc) (x p.succ) := by
  have width := order.gaps p
  cases dir : goingRight w p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · simp [min_eq_right width.le, max_eq_left width.le]
  · simp [min_eq_left width.le, max_eq_right width.le]

private theorem gap_bounds_of_runData {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {p : Gap w} {r : Run} (ordered : r.wellOrdered = true)
    (data : (h (gapRun w p), x p.castSucc, x p.succ) ∈ runData r) :
    r.left ≤ x (gapLeft w p) ∧ x (gapRight w p) ≤ r.right := by
  obtain ⟨⟨s, t⟩, mem, eq⟩ := List.mem_map.mp data
  obtain ⟨left, right⟩ := List.of_mem_zip mem
  obtain ⟨start, finish⟩ := Prod.mk.inj (Prod.mk.inj eq).2
  have boundsL := r.point_between_edges ordered left
  have boundsR := r.point_between_edges ordered (List.mem_of_mem_tail right)
  rw [(gap_extrema order p).1, (gap_extrema order p).2, ← start, ← finish]
  exact ⟨le_min boundsL.1 boundsR.1, max_le boundsL.2 boundsR.2⟩

/-- If an exterior side consists of a single run, every gap of that
run lies horizontally within the adjacent crossing gap. -/
theorem exterior_overlaps_of_single_runs
    {w short : List Junction} {pre middle post : List Run} {a b : Run} {line : Nat}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (drawn : drawWord x h = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (shape : TurnShortcutWords w short) (aBlank : a.marks = []) (bBlank : b.marks = [])
    (prefixSize : shape.before.length = (pre.map (fun r => r.marks.length + 1)).sum)
    (excursionSize : shape.excursion.length = (middle.map (fun r => r.marks.length + 1)).sum + 1) :
    (pre.length ≤ 1 → ∀ p : Gap w, p.val < shape.leftPort.val → GapOverlap x p shape.leftPort) ∧
      (post.length ≤ 1 → ∀ p : Gap w, shape.rightPort.val < p.val → GapOverlap x p shape.rightPort) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let lead := pre.flatMap runData
  let mid := middle.flatMap runData
  let tail := post.flatMap runData
  let through := lead ++ runData a ++ mid ++ runData b
  have data : columnData (drawWord x h) = through ++ tail := by
    rw [drawn, columnData_eq]
    simp only [List.flatMap_append, List.flatMap_cons, lead, mid, tail, through, List.append_assoc]
  have leadLen : lead.length = shape.leftPort.val := by
    simp only [lead, length_data, prefixSize, TurnShortcutWords.leftPort]
  have throughLen : through.length = shape.rightPort.val + 1 := by
    simp only [through, leadLen, mid, List.length_append, length_data, blank_column aBlank,
      blank_column bBlank, List.length_singleton, TurnShortcutWords.leftPort, TurnShortcutWords.rightPort, excursionSize]
    omega
  obtain ⟨aData, bData⟩ := columnData_at_shortcut_ports order drawn shape aBlank bBlank prefixSize excursionSize
  have edges {p : Gap w} {r : Run}
      (eq : (h (gapRun w p), x p.castSucc, x p.succ) = (r.height, r.start, r.finish)) :
      x (gapLeft w p) = r.left ∧ x (gapRight w p) = r.right := by
    obtain ⟨start, finish⟩ := Prod.mk.inj (Prod.mk.inj eq).2
    rw [(gap_extrema order p).1, (gap_extrema order p).2, start, finish]
    exact ⟨rfl, rfl⟩
  have sides := runs_on_sides_of_two_crossings checked aCross bCross apart
  have ordered (s : Run) (mem : s ∈ full) := List.all_eq_true.mp (ordered_of_check checked) s mem
  have linkData {u v : Run} (mem : (u, v) ∈ full.zip full.tail) :
      u.finish = v.start ∧ u.forward ≠ v.forward := by
    have linked := (RunConnections.of_check checked).connectors u v mem
    simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at linked
    exact linked.1
  constructor
  · intro one p before
    have atP := columnDataAtGap order p
    rw [data, show through ++ tail = lead ++ (runData a ++ mid ++ runData b ++ tail) by
      simp [through, List.append_assoc], List.getElem?_append_left (leadLen.symm ▸ before)] at atP
    obtain ⟨r, mem, datum⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atP)
    have eq : pre = [r] := by
      cases pre with
      | nil => simp at mem
      | cons first rest =>
        have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at one; omega)
        rw [empty] at mem ⊢
        simp_all only [List.mem_singleton]
    have atR : r ∈ full := by simp [full, eq]
    have ⟨meet, flip⟩ := linkData (u := r) (v := a) (by simp [full, eq])
    have limits := sides.2.1 r (List.mem_append_left _ mem)
    obtain ⟨pLeft, pRight⟩ := gap_bounds_of_runData order (ordered r atR) datum
    obtain ⟨aLeft, aRight⟩ := edges aData
    have width := order.gaps p
    rw [GapOverlap, aRight, aLeft]
    cases af : a.forward <;> cases rf : r.forward <;> simp only [af, rf, ne_eq, not_true_eq_false,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at flip limits
    · have ax : a.finish ≤ a.start := Nat.le_of_not_gt (of_decide_eq_false af)
      have rx : r.start < r.finish := of_decide_eq_true rf
      simp only [Run.left, Run.right, min_eq_right ax, max_eq_left ax,
        min_eq_left rx.le, max_eq_right rx.le] at aCross limits pLeft pRight ⊢
      omega
    · have ax : a.start < a.finish := of_decide_eq_true af
      have rx : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false rf)
      simp only [Run.left, Run.right, min_eq_left ax.le, max_eq_right ax.le,
        min_eq_right rx, max_eq_left rx] at aCross limits pLeft pRight ⊢
      omega
  · intro one p after
    have atP := columnDataAtGap order p
    rw [data, List.getElem?_append_right (by omega)] at atP
    obtain ⟨r, mem, datum⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atP)
    have eq : post = [r] := by
      cases post with
      | nil => simp at mem
      | cons first rest =>
        have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at one; omega)
        rw [empty] at mem ⊢
        simp_all only [List.mem_singleton]
    have atR : r ∈ full := by simp [full, eq]
    have ⟨meet, flip⟩ := linkData (u := b) (v := r) (by
      rw [show full = (pre ++ a :: middle) ++ b :: post by simp [full, List.append_assoc]]
      rw [zip_tail_at_crossing]
      exact List.mem_append_right _ (by simp [eq]))
    have limits := sides.2.1 r (List.mem_append_right _ mem)
    obtain ⟨pLeft, pRight⟩ := gap_bounds_of_runData order (ordered r atR) datum
    obtain ⟨bLeft, bRight⟩ := edges bData
    have width := order.gaps p
    rw [GapOverlap, bRight, bLeft]
    cases af : a.forward <;> cases bf : b.forward <;> cases rf : r.forward <;>
      simp only [af, bf, rf, ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false] at flip limits
    all_goals try (exact (sides.1 (af.trans bf.symm)).elim)
    · have bx : b.start < b.finish := of_decide_eq_true bf
      have rx : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false rf)
      simp only [Run.left, Run.right, min_eq_left bx.le, max_eq_right bx.le,
        min_eq_right rx, max_eq_left rx] at bCross limits pLeft pRight ⊢
      omega
    · have bx : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false bf)
      have rx : r.start < r.finish := of_decide_eq_true rf
      simp only [Run.left, Run.right, min_eq_right bx, max_eq_left bx,
        min_eq_left rx.le, max_eq_right rx.le] at bCross limits pLeft pRight ⊢
      omega

/-- In an unmarked excursion, the clipped interior columns
are the clipped copies of one contiguous block of the original data. -/
theorem interiorColumnData_of_unmarked_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (aBlank : a.marks = []) (bBlank : b.marks = []) :
    let full := pre ++ a :: (middle ++ b :: post)
    let lo := if a.forward then line else 0
    let hi := if a.forward then bound else line
    let inside := slice full lo hi
    ∀ p : Gap (word inside),
      (columnData inside)[p.val]? =
        ((columnData full)[(pre.map (fun r => r.marks.length + 1)).sum + p.val]?).map
          (clipColumnDatum lo hi) := by
  let lo := if a.forward then line else 0
  let hi := if a.forward then bound else line
  let full := pre ++ a :: (middle ++ b :: post)
  let inside := slice full lo hi
  let core := a :: (middle ++ [b])
  have tailSide := (runs_on_sides_of_two_crossings checked aCross bCross apart).2.2
  have included (s : Run) (sm : s ∈ middle) : s ∈ full := by simp [full, sm]
  have ordered (s : Run) (sm : s ∈ middle) : s.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check checked) s (included s sm)
  have limits (s : Run) (sm : s ∈ middle) : lo ≤ s.left ∧ s.right ≤ hi := by
    have side := tailSide s sm
    have right := bounded s (included s sm)
    cases dir : a.forward <;> simp [dir, lo, hi] at side ⊢ <;> omega
  have keeps (s : Run) (sm : s ∈ full) (cross : s.left < line ∧ line < s.right) :
      max lo s.left < min hi s.right := by
    have limit := bounded s sm
    cases dir : a.forward <;> simp [dir, lo, hi] <;> omega
  have clipA := clip_blank_column aBlank (keeps a (by simp [full]) aCross)
  have clipB := clip_blank_column bBlank (keeps b (by simp [full]) bCross)
  have interior : columnData inside = (columnData core).map (clipColumnDatum lo hi) := by
    change columnData (slice full lo hi) = _
    rw [show slice full lo hi = a.clipped lo hi :: (middle ++ [b.clipped lo hi]) from
      slice_inside_excursion checked bounded aCross bCross apart]
    simp only [columnData_eq, core, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.map_append, clipA, clipB, map_unchanged_columns ordered limits]
  have fullData : columnData full = pre.flatMap runData ++ columnData core ++ post.flatMap runData := by
    simp only [columnData_eq, full, core, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
  change ∀ p : Gap (word inside), (columnData inside)[p.val]? =
    ((columnData full)[(pre.map (fun r => r.marks.length + 1)).sum + p.val]?).map
      (clipColumnDatum lo hi)
  intro p
  have nonempty : inside ≠ [] := by
    rw [show inside = a.clipped lo hi :: (middle ++ [b.clipped lo hi]) from
      slice_inside_excursion checked bounded aCross bCross apart]
    simp
  have size : (columnData core).length = (word inside).length + 1 := by
    rw [← List.length_map (f := clipColumnDatum lo hi), ← interior]
    unfold columnData
    rw [List.length_map, Segment.all_length nonempty]
  rw [interior, List.getElem?_map, fullData, List.append_assoc]
  have start := length_data pre
  rw [← start, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [size]; exact p.isLt)]

theorem interiorColumnData_of_unmarked_crossings
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (goRight : a.forward = true) (aBlank : a.marks = []) (bBlank : b.marks = []) :
    let full := pre ++ a :: (middle ++ b :: post)
    let inside := slice full line bound
    ∀ p : Gap (word inside),
      (columnData inside)[p.val]? =
        ((columnData full)[(pre.map (fun r => r.marks.length + 1)).sum + p.val]?).map
          (clipColumnDatum line bound) := by
  have data := interiorColumnData_of_unmarked_excursion checked bounded aCross bCross apart aBlank bBlank
  dsimp only at data
  rw [goRight, ite_eq_left rfl, ite_eq_left rfl] at data
  exact data

end MapFolding.RayDiagram
