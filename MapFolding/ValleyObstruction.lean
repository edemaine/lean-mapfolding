import MapFolding.EndpointReduction
import MapFolding.RayStationStack

/-! The factor `R E W R` is impossible when both occurrences of `R`
are ray junctions. The static proof uses two same-side link comparisons.
The geometric proof uses matching and clearance at the two turns. -/

namespace MapFolding

open GluingCandidate

/-- A descent and an ascent with a ray immediately before and after. -/
def EastWestBetweenRays (w : List Junction) : Prop :=
  ∃ (i : Nat) (bound : i + 3 < w.length),
    (w[i]'(by omega)).switchWalls = true ∧ w[i + 1]'(by omega) = .east ∧
      w[i + 2]'(by omega) = .west ∧ (w[i + 3]'bound).switchWalls = true

/-- The obstruction persists when adding arbitrary letters to either end. -/
theorem EastWestBetweenRays.in_context {w : List Junction} (obstruction : EastWestBetweenRays w)
    (leading trailing : List Junction) : EastWestBetweenRays (leading ++ (w ++ trailing)) := by
  obtain ⟨i, bound, left, east, west, right⟩ := obstruction
  have same (k : Nat) (hk : k < w.length) :
      (leading ++ (w ++ trailing))[leading.length + k]'(by simp; omega) = w[k] := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact List.getElem_append_left hk
  refine ⟨leading.length + i, by simp; omega, ?_, ?_, ?_, ?_⟩
  · rw [same i (by omega)]
    exact left
  · simp only [Nat.add_assoc, same (i + 1) (by omega)]
    exact east
  · simp only [Nat.add_assoc, same (i + 2) (by omega)]
    exact west
  · simp only [Nat.add_assoc, same (i + 3) bound]
    exact right

/-- The two rays force the outer tunnels of the turns to contain one
another in any proposed stack. -/
theorem EastWestBetweenRays.not_flatFoldable {w : List Junction} (obstruction : EastWestBetweenRays w)
    (first : Bool) : ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rw [flatFoldable_iff_tunnelWallOrder]
  rintro ⟨layout⟩
  obtain ⟨i, bound, rayL, east, west, rayR⟩ := obstruction
  let l : Fin w.length := ⟨i, by omega⟩
  let e : Fin w.length := ⟨i + 1, by omega⟩
  let j : Fin w.length := ⟨i + 2, by omega⟩
  let r : Fin w.length := ⟨i + 3, bound⟩
  have hE : w.get e = .east := east
  have hW : w.get j = .west := west
  have atE : w[e.val] = .east := hE
  have atW : w[j.val] = .west := hW
  have eTurn : (w.get e).switchWalls = false := by rw [hE]; rfl
  have jTurn : (w.get j).switchWalls = false := by rw [hW]; rfl
  have lRay : (w.get l).switchWalls = true := rayL
  have rRay : (w.get r).switchWalls = true := rayR
  have shared : e.succ = j.castSucc := Fin.ext (by change i + 1 + 1 = i + 2; omega)
  have eInner := layout.turn_inner_inside e eTurn
  have jInner := layout.turn_inner_inside j jTurn
  have insideLeft := layout.same_side_ray_turn_force_inside (j := l) (k := j)
    (fun eq => by have same := congrArg Fin.val eq; change i = i + 2 at same; omega)
    (by change i % 2 = (i + 2) % 2; omega) lRay jTurn (g := e.castSucc) (Or.inr rfl)
    (by simpa [TunnelWallOrder.turnInner, TunnelWallOrder.turnOuter, atE, atW, shared] using eInner)
  have insideRight := layout.same_side_ray_turn_force_inside (j := r) (k := e)
    (fun eq => by have same := congrArg Fin.val eq; change i + 3 = i + 1 at same; omega)
    (by change (i + 3) % 2 = (i + 1) % 2; omega) rRay eTurn (g := j.succ) (Or.inl rfl)
    (by simpa [TunnelWallOrder.turnInner, TunnelWallOrder.turnOuter, atE, atW, shared] using jInner)
  simp [TunnelWallOrder.turnOuter, atE, atW] at insideLeft insideRight
  exact Nat.lt_asymm insideLeft.1 insideRight.1

namespace RayDiagram

private theorem span_inside_of_avoids_far_end {near outer far : Nat}
    (side : (outer ≤ near ∧ far ≤ near) ∨ (near ≤ outer ∧ near ≤ far))
    (avoid : ¬ (min near outer ≤ far ∧ far ≤ max near outer)) :
    min near far ≤ min near outer ∧ max near outer ≤ max near far := by
  rcases side with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [min_eq_right a, max_eq_left a, min_eq_right b, max_eq_left b] at avoid ⊢
    omega
  · simp only [min_eq_left a, max_eq_right a, min_eq_left b, max_eq_right b] at avoid ⊢
    omega

private theorem join_ends_and_sides {runs : List Run} {a b : Run} (joined : joins runs a b = true) :
    a.finish = b.start ∧ ((a.start ≤ a.finish ∧ b.finish ≤ b.start) ∨
      (a.finish ≤ a.start ∧ b.start ≤ b.finish)) := by
  have ends := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1
  have sides := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).2
  refine ⟨beq_iff_eq.mp ends, ?_⟩
  cases da : a.forward <;> cases db : b.forward <;> simp [da, db] at sides
  · have aOrder : a.finish ≤ a.start := by simpa [Run.forward] using da
    have bOrder : b.start < b.finish := by simpa [Run.forward] using db
    exact Or.inr ⟨aOrder, bOrder.le⟩
  · have aOrder : a.start < a.finish := by simpa [Run.forward] using da
    have bOrder : b.finish ≤ b.start := by simpa [Run.forward] using db
    exact Or.inl ⟨aOrder.le, bOrder⟩

/-- A run strictly between the two joined heights avoids the connector's abscissa. -/
theorem avoids_connector_of_between {runs : List Run} {a b c : Run}
    (joined : joins runs a b = true) (mem : c ∈ runs)
    (between : min a.height b.height < c.height ∧ c.height < max a.height b.height) :
    ¬ (c.left ≤ a.finish ∧ a.finish ≤ c.right) := by
  have clear := List.all_eq_true.mp (Bool.and_eq_true_iff.mp joined).2 c mem
  intro covered
  simp [between, Run.covers, covered.1, covered.2] at clear

/-- If one outer run has height strictly between the middle run and the
other outer run, its whole horizontal span lies in the middle span. -/
theorem outer_span_inside_middle {runs : List Run} {a b c : Run}
    (left : joins runs a b = true) (right : joins runs b c = true) :
    (a ∈ runs → (min b.height c.height < a.height ∧ a.height < max b.height c.height) →
      b.left ≤ a.left ∧ a.right ≤ b.right) ∧
    (c ∈ runs → (min a.height b.height < c.height ∧ c.height < max a.height b.height) →
      b.left ≤ c.left ∧ c.right ≤ b.right) := by
  obtain ⟨ab, leftSide⟩ := join_ends_and_sides left
  obtain ⟨bc, rightSide⟩ := join_ends_and_sides right
  constructor
  · intro mem height
    have geometry : (a.start ≤ b.start ∧ b.finish ≤ b.start) ∨
        (b.start ≤ a.start ∧ b.start ≤ b.finish) := by simpa only [ab] using leftSide
    have clear := avoids_connector_of_between right mem height
    simp only [Run.left, Run.right, ab, min_comm a.start, max_comm a.start] at clear ⊢
    exact span_inside_of_avoids_far_end geometry clear
  · intro mem height
    have geometry : (c.finish ≤ b.finish ∧ b.start ≤ b.finish) ∨
        (b.finish ≤ c.finish ∧ b.finish ≤ b.start) := by
      exact rightSide.imp (fun h => ⟨h.2.trans_eq bc.symm, h.1⟩) (fun h => ⟨bc.trans_le h.2, h.1⟩)
    have clear := avoids_connector_of_between left mem height
    rw [ab] at clear
    simp only [Run.left, Run.right, ← bc] at clear ⊢
    have span := span_inside_of_avoids_far_end geometry clear
    simpa only [min_comm b.finish, max_comm b.finish] using span

/-- At a down-up pair of turns, the lower of the two outer runs has
its entire marker list matched inside the middle run. -/
theorem lower_outer_marks_in_middle {runs : List Run} (checked : check runs = true)
    {a b c : Run} (left : (a, b) ∈ runs.zip runs.tail) (right : (b, c) ∈ runs.zip runs.tail)
    (down : b.height < a.height) (up : b.height < c.height) (different : a.height ≠ c.height) :
    (∀ m ∈ a.marks, m ∈ b.marks) ∨ (∀ m ∈ c.marks, m ∈ b.marks) := by
  have aMem := (List.of_mem_zip left).1
  have bMem := (List.of_mem_zip right).1
  have cMem := List.mem_of_mem_tail (List.of_mem_zip right).2
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  obtain ⟨spanL, spanR⟩ := outer_span_inside_middle (joins_of_check checked left) (joins_of_check checked right)
  rcases lt_or_gt_of_ne different with ha | hc
  · have ⟨lo, hi⟩ := spanL aMem (by simpa [min_eq_left up.le, max_eq_right up.le] using And.intro down ha)
    refine Or.inl fun m mem => match_of_matchingRays matched aMem bMem mem down ?_
    have ⟨ml, mr⟩ := a.mark_inside ((List.all_eq_true.mp (ordered_of_check checked)) a aMem) mem
    simp [Run.covers, lo.trans ml.le, mr.le.trans hi]
  · have ⟨lo, hi⟩ := spanR cMem (by simpa [min_eq_right down.le, max_eq_left down.le] using And.intro up hc)
    refine Or.inr fun m mem => match_of_matchingRays matched cMem bMem mem up ?_
    have ⟨ml, mr⟩ := c.mark_inside ((List.all_eq_true.mp (ordered_of_check checked)) c cMem) mem
    simp [Run.covers, lo.trans ml.le, mr.le.trans hi]

/-- The connector at a turn joins the two incident heights at its indexed abscissa. -/
theorem turn_pair_at_station {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : WordDrawingOrder x height) (stations : ∀ {p q}, IsStation w p → x p = x q → p = q)
    (j : Fin w.length) (turn : (w.get j).switchWalls = false) :
    ∃ pair ∈ (drawWord x height).zip (drawWord x height).tail,
      pair.1.height = height (gapRun w j.castSucc) ∧ pair.2.height = height (gapRun w j.succ) ∧
      pair.1.finish = x (markerPoint j) := by
  have notRay : (toRay w[j.val]).isSome = false := (switchWalls_eq_isRay j).symm.trans turn
  obtain ⟨pair, mem, finishJ⟩ := drawWord_turn_pair x height j notRay
  obtain ⟨k, kTurn, finishK, h₁, h₂⟩ := drawn_connector_turn order stations mem
  have station : IsStation w (markerPoint j) := by
    have val : (markerPoint j).val - 1 = j.val := by simp [markerPoint]
    rw [IsStation, val, List.getElem?_eq_getElem j.isLt]
    cases hj : w[j.val] <;> simp_all [toRay]
  have same := markerPoint_injective (stations station (finishJ.symm.trans finishK))
  exact ⟨pair, mem, same.symm ▸ h₁, same.symm ▸ h₂, finishJ⟩

private theorem turn_pair_with_heights {w : List Junction} {x : WordPoint w → Nat}
    {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    (stations : ∀ {p q}, IsStation w p → x p = x q → p = q)
    (j : Fin w.length) (turn : (w.get j).switchWalls = false) :
    ∃ pair ∈ (drawWord x height).zip (drawWord x height).tail,
      pair.1.height = height (gapRun w j.castSucc) ∧ pair.2.height = height (gapRun w j.succ) := by
  obtain ⟨pair, mem, before, after, _⟩ := turn_pair_at_station order stations j turn
  exact ⟨pair, mem, before, after⟩

/-- A turn increases the traversal run number by one. -/
theorem turn_run_step {w : List Junction} (j : Fin w.length)
    (turn : (w.get j).switchWalls = false) :
    (gapRun w j.succ).val = (gapRun w j.castSucc).val + 1 := by
  have notRay : (toRay w[j.val]).isSome = false := (switchWalls_eq_isRay j).symm.trans turn
  simpa [gapRun, notRay] using runNumber_step (word := w) j.isLt

/-- A mark on the run between two turns lies strictly between them in the word. -/
theorem mark_between_turns {w : List Junction} {x : WordPoint w → Nat}
    {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {r : Run} (rMem : r ∈ drawWord x height)
    {a b : Fin w.length} (aTurn : (w.get a).switchWalls = false)
    (bTurn : (w.get b).switchWalls = false)
    (afterA : r.height = height (gapRun w a.succ))
    (beforeB : r.height = height (gapRun w b.castSucc))
    {mark : Nat × RayMatching.Ray} (marked : mark ∈ r.marks) :
    ∃ j : Fin w.length, ∃ ray : RayMatching.Ray, a.val < j.val ∧ j.val < b.val ∧
      toRay w[j.val] = some ray ∧ mark = (x (markerPoint j), ray) := by
  obtain ⟨j, ray, read, level, point⟩ := drawWord_mark_origin_of_order order rMem marked
  have matchesA := congrArg Fin.val (injective (afterA.symm.trans level))
  have matchesB := congrArg Fin.val (injective (beforeB.symm.trans level))
  have after : a.val < j.val := by
    by_contra! early
    have before := runNumber_mono w early
    change (gapRun w j.castSucc).val ≤ (gapRun w a.castSucc).val at before
    have succ := turn_run_step a aTurn
    omega
  have before : j.val < b.val := by
    by_contra! late
    have jRay : (w.get j).switchWalls = true := (switchWalls_eq_isRay j).trans (show (toRay w[j.val]).isSome = true by simp [read])
    have sep : b.val + 1 ≤ j.val := by
      by_contra! close
      have eq : b = j := Fin.ext (by omega)
      rw [eq, jRay] at bTurn
      cases bTurn
    have ahead := runNumber_mono w sep
    change (gapRun w b.succ).val ≤ (gapRun w j.castSucc).val at ahead
    have succ := turn_run_step b bTurn
    omega
  exact ⟨j, ray, after, before, read, point⟩

/-- A ray appears on the unique drawn run with its assigned height. -/
theorem marked_on_run {w : List Junction} {x : WordPoint w → Nat}
    {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {r : Run} (rMem : r ∈ drawWord x height)
    (j : Fin w.length) {color : RayMatching.Ray} (read : toRay w[j.val] = some color)
    (level : r.height = height (gapRun w j.castSucc)) :
    (x (markerPoint j), color) ∈ r.marks := by
  obtain ⟨s, sMem, sHeight, mark⟩ := drawWord_mark_of_order order read
  have equal := drawWord_run_eq_of_height injective sMem rMem (sHeight.trans level.symm)
  exact equal ▸ mark

/-- A valley bounded by two rays whose labels differ from its only
interior ray cannot satisfy ray matching. -/
theorem no_mismatched_marked_valley {w : List Junction} {x : WordPoint w → Nat}
    {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation w p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (i : Nat) (bound : i + 4 < w.length) (outer middle : RayMatching.Ray)
    (different : outer ≠ middle)
    (rayL : toRay (w[i]'(by omega)) = some outer) (east : w[i + 1]'(by omega) = .east)
    (rayM : toRay (w[i + 2]'(by omega)) = some middle) (west : w[i + 3]'(by omega) = .west)
    (rayR : toRay w[i + 4] = some outer) : False := by
  let l : Fin w.length := ⟨i, by omega⟩
  let e : Fin w.length := ⟨i + 1, by omega⟩
  let m : Fin w.length := ⟨i + 2, by omega⟩
  let j : Fin w.length := ⟨i + 3, by omega⟩
  let r : Fin w.length := ⟨i + 4, bound⟩
  have hE : w.get e = .east := east
  have hW : w.get j = .west := west
  have eTurn : (w.get e).switchWalls = false := by rw [hE]; rfl
  have jTurn : (w.get j).switchWalls = false := by rw [hW]; rfl
  have rays (k : Fin w.length) {color : RayMatching.Ray} (read : toRay w[k.val] = some color) :
      (w.get k).switchWalls = true := (switchWalls_eq_isRay k).trans (show (toRay w[k.val]).isSome = true by simp [read])
  have nextL : l.succ = e.castSucc := Fin.ext (by rfl)
  have nextE : e.succ = m.castSucc := Fin.ext (by rfl)
  have nextM : m.succ = j.castSucc := Fin.ext (by change i + 2 + 1 = i + 3; omega)
  have nextJ : j.succ = r.castSucc := Fin.ext (by rfl)
  have sameRun : gapRun w e.succ = gapRun w j.castSucc := by
    rw [nextE, ← nextM, ray_same_run m (rays m rayM)]
  obtain ⟨⟨a, b⟩, left, ah, bh⟩ := turn_pair_with_heights order stations e eTurn
  obtain ⟨⟨b', c⟩, right, b'h, ch⟩ := turn_pair_with_heights order stations j jTurn
  have equal : b = b' := drawWord_run_eq_of_height injective
    (List.mem_of_mem_tail (List.of_mem_zip left).2) (List.of_mem_zip right).1
    (bh.trans ((congrArg height sameRun).trans b'h.symm))
  subst b'
  have down : b.height < a.height := by rw [bh, ah]; exact order.east e hE
  have up : b.height < c.height := by rw [b'h, ch]; exact order.west j hW
  have distinct : a.height ≠ c.height := by
    intro eq
    have same := congrArg Fin.val (injective (ah.symm.trans (eq.trans ch)))
    have stepE := turn_run_step e eTurn
    have stepJ := turn_run_step j jTurn
    rw [sameRun] at stepE
    omega
  have leftMark := marked_on_run order injective (List.of_mem_zip left).1 l rayL
    (by simpa only [← nextL, ray_same_run l (rays l rayL)] using ah)
  have rightMark := marked_on_run order injective (List.mem_of_mem_tail (List.of_mem_zip right).2) r rayR
    (by simpa only [nextJ] using ch)
  have noOuter (p : Nat) (mem : (p, outer) ∈ b.marks) : False := by
    obtain ⟨q, color, lo, hi, read, eq⟩ :=
      mark_between_turns order injective (List.of_mem_zip right).1 eTurn jTurn bh b'h mem
    change i + 1 < q.val at lo
    change q.val < i + 3 at hi
    have atM : q = m := Fin.ext (by change q.val = i + 2; omega)
    subst q
    have colorEq : color = middle := Option.some.inj (read.symm.trans rayM)
    exact different ((congrArg Prod.snd eq).trans colorEq)
  rcases lower_outer_marks_in_middle checked left right down up distinct with fromL | fromR
  · exact noOuter _ (fromL _ leftMark)
  · exact noOuter _ (fromR _ rightMark)

-- The first and last runs cannot both carry marks when the second
-- run is unmarked and the three joins descend, ascend, and descend.
private theorem no_marked_down_up_down {runs : List Run} (checked : check runs = true)
    {a b c d : Run} (ab : (a, b) ∈ runs.zip runs.tail) (bc : (b, c) ∈ runs.zip runs.tail)
    (cd : (c, d) ∈ runs.zip runs.tail)
    (down : b.height < a.height) (up : b.height < c.height) (lastDown : d.height < c.height)
    (distinctAC : a.height ≠ c.height) (distinctBD : b.height ≠ d.height)
    (noMiddle : ∀ mark ∈ b.marks, False) {markA markD : Nat × RayMatching.Ray}
    (markedA : markA ∈ a.marks) (markedD : markD ∈ d.marks) : False := by
  have aMem := (List.of_mem_zip ab).1
  have bMem := (List.of_mem_zip bc).1
  have cMem := (List.of_mem_zip cd).1
  have dMem := List.mem_of_mem_tail (List.of_mem_zip cd).2
  have abClear := joins_of_check checked ab
  have bcClear := joins_of_check checked bc
  have cdClear := joins_of_check checked cd
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have reject {r : Run} (mem : r ∈ runs) (below : b.height < r.height)
      (span : b.left ≤ r.left ∧ r.right ≤ b.right)
      {mark : Nat × RayMatching.Ray} (marked : mark ∈ r.marks) : False := by
    have ⟨lo, hi⟩ := r.mark_inside (List.all_eq_true.mp (ordered_of_check checked) r mem) marked
    exact noMiddle _ (match_of_matchingRays matched mem bMem marked below
      (by simp [Run.covers, span.1.trans lo.le, hi.le.trans span.2]))
  obtain ⟨spanA, spanC⟩ := outer_span_inside_middle abClear bcClear
  rcases lt_or_gt_of_ne distinctAC with aLow | cLow
  · have insideA := spanA aMem (by simpa [min_eq_left up.le, max_eq_right up.le] using ⟨down, aLow⟩)
    exact reject aMem down insideA markedA
  · have insideC := spanC cMem (by simpa [min_eq_right down.le, max_eq_left down.le] using ⟨up, cLow⟩)
    have aboveB : b.height < d.height := by
      rcases lt_or_gt_of_ne distinctBD with less | less
      · exact less
      · have clear := avoids_connector_of_between cdClear bMem
          (by simpa [min_eq_right lastDown.le, max_eq_left lastDown.le] using ⟨less, up⟩)
        exact (clear ⟨insideC.1.trans (min_le_right _ _), (le_max_right _ _).trans insideC.2⟩).elim
    have insideD := (outer_span_inside_middle bcClear cdClear).2 dMem
      (by simpa [min_eq_left up.le, max_eq_right up.le] using ⟨aboveB, lastDown⟩)
    exact reject dMem aboveB ⟨insideC.1.trans insideD.1, insideD.2.trans insideC.2⟩ markedD

/-- Three consecutive alternating turns starting with a descent cannot
be immediately bounded by two rays in a checked drawing. -/
theorem no_ray_bounded_down_up_down {w : List Junction} {x : WordPoint w → Nat}
    {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation w p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (i : Nat) (bound : i + 4 < w.length)
    (rayL : (w[i]'(by omega)).switchWalls = true) (east : w[i + 1]'(by omega) = .east)
    (west : w[i + 2]'(by omega) = .west) (east' : w[i + 3]'(by omega) = .east)
    (rayR : w[i + 4].switchWalls = true) : False := by
  let l : Fin w.length := ⟨i, by omega⟩
  let e : Fin w.length := ⟨i + 1, by omega⟩
  let j : Fin w.length := ⟨i + 2, by omega⟩
  let k : Fin w.length := ⟨i + 3, by omega⟩
  let r : Fin w.length := ⟨i + 4, bound⟩
  have hE : w.get e = .east := east
  have hW : w.get j = .west := west
  have hK : w.get k = .east := east'
  have eTurn : (w.get e).switchWalls = false := by rw [hE]; rfl
  have jTurn : (w.get j).switchWalls = false := by rw [hW]; rfl
  have kTurn : (w.get k).switchWalls = false := by rw [hK]; rfl
  have le : l.succ = e.castSucc := Fin.ext rfl
  have ej : e.succ = j.castSucc := Fin.ext (by change i + 1 + 1 = i + 2; omega)
  have jk : j.succ = k.castSucc := Fin.ext (by change i + 2 + 1 = i + 3; omega)
  have kr : k.succ = r.castSucc := Fin.ext rfl
  obtain ⟨⟨a, b⟩, ab, ah, bh⟩ := turn_pair_with_heights order stations e eTurn
  obtain ⟨⟨b', c⟩, bc, b'h, ch⟩ := turn_pair_with_heights order stations j jTurn
  obtain ⟨⟨c', d⟩, cd, c'h, dh⟩ := turn_pair_with_heights order stations k kTurn
  have sameB : b = b' := drawWord_run_eq_of_height injective
    (List.mem_of_mem_tail (List.of_mem_zip ab).2) (List.of_mem_zip bc).1
    ((bh.trans (congrArg height (congrArg (gapRun w) ej))).trans b'h.symm)
  have sameC : c = c' := drawWord_run_eq_of_height injective
    (List.mem_of_mem_tail (List.of_mem_zip bc).2) (List.of_mem_zip cd).1
    ((ch.trans (congrArg height (congrArg (gapRun w) jk))).trans c'h.symm)
  subst b' c'
  have down : b.height < a.height := by rw [bh, ah]; exact order.east e hE
  have up : b.height < c.height := by rw [b'h, ch]; exact order.west j hW
  have lastDown : d.height < c.height := by rw [dh, c'h]; exact order.east k hK
  have stepE := turn_run_step e eTurn
  have stepJ := turn_run_step j jTurn
  have stepK := turn_run_step k kTurn
  rw [ej] at stepE
  rw [← jk] at stepK
  have distinctAC : a.height ≠ c.height := by
    intro eq
    have same := congrArg Fin.val (injective (ah.symm.trans (eq.trans ch)))
    omega
  have distinctBD : b.height ≠ d.height := by
    intro eq
    have same := congrArg Fin.val (injective (b'h.symm.trans (eq.trans dh)))
    omega
  have noMiddle (mark : Nat × RayMatching.Ray) (mem : mark ∈ b.marks) : False := by
    obtain ⟨q, _, lo, hi, _, _⟩ :=
      mark_between_turns order injective (List.of_mem_zip bc).1 eTurn jTurn bh b'h mem
    change i + 1 < q.val at lo
    change q.val < i + 2 at hi
    omega
  obtain ⟨lc, readL⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay l).symm.trans rayL)
  obtain ⟨rc, readR⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay r).symm.trans rayR)
  have leftMark := marked_on_run order injective (List.of_mem_zip ab).1 l readL
    (by simpa only [← le, ray_same_run l rayL] using ah)
  have rightMark := marked_on_run order injective (List.mem_of_mem_tail (List.of_mem_zip cd).2) r readR
    (by simpa only [kr] using dh)
  exact no_marked_down_up_down checked ab bc cd down up lastDown distinctAC distinctBD noMiddle leftMark rightMark

/-- A checked indexed drawing never contains E W immediately bounded
by two ray letters, irrespective of the rest of the word. -/
theorem not_eastWestBetweenRays {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation w p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) : ¬ EastWestBetweenRays w := by
  rintro ⟨i, bound, rayL, east, west, rayR⟩
  let l : Fin w.length := ⟨i, by omega⟩
  let e : Fin w.length := ⟨i + 1, by omega⟩
  let j : Fin w.length := ⟨i + 2, by omega⟩
  let r : Fin w.length := ⟨i + 3, bound⟩
  have hE : w.get e = .east := east
  have hW : w.get j = .west := west
  have eTurn : (w.get e).switchWalls = false := by rw [hE]; rfl
  have jTurn : (w.get j).switchWalls = false := by rw [hW]; rfl
  have lRay : (w.get l).switchWalls = true := rayL
  have rRay : (w.get r).switchWalls = true := rayR
  obtain ⟨⟨a, m⟩, left, aHeight, mHeight⟩ := turn_pair_with_heights order stations e eTurn
  obtain ⟨⟨m', c⟩, right, m'Height, cHeight⟩ := turn_pair_with_heights order stations j jTurn
  have aMem := (List.of_mem_zip left).1
  have mMem := List.mem_of_mem_tail (List.of_mem_zip left).2
  have cMem := List.mem_of_mem_tail (List.of_mem_zip right).2
  have same : m = m' := drawWord_run_eq_of_height injective mMem (List.of_mem_zip right).1
    (mHeight.trans m'Height.symm)
  subst m'
  have down : m.height < a.height := by rw [mHeight, aHeight]; exact order.east e hE
  have up : m.height < c.height := by rw [mHeight, cHeight]; exact order.west j hW
  have eStep := turn_run_step e eTurn
  have jStep := turn_run_step j jTurn
  have nextL : l.succ = e.castSucc := Fin.ext rfl
  have nextE : e.succ = j.castSucc := Fin.ext (by change i + 1 + 1 = i + 2; omega)
  have nextJ : j.succ = r.castSucc := Fin.ext (by change i + 2 + 1 = i + 3; omega)
  rw [nextE] at eStep
  have different : a.height ≠ c.height := by
    intro eq
    have sameRun := congrArg Fin.val (injective (aHeight.symm.trans (eq.trans cHeight)))
    omega
  have noMiddle (mark : Nat × RayMatching.Ray) (mem : mark ∈ m.marks) : False := by
    obtain ⟨q, _, lo, hi, _, _⟩ :=
      mark_between_turns order injective mMem eTurn jTurn mHeight m'Height mem
    change i + 1 < q.val at lo
    change q.val < i + 2 at hi
    omega
  obtain ⟨leftColor, readL⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay l).symm.trans lRay)
  obtain ⟨rightColor, readR⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay r).symm.trans rRay)
  have leftMark := marked_on_run order injective aMem l readL
    (by simpa only [← nextL, ray_same_run l lRay] using aHeight)
  have rightMark := marked_on_run order injective cMem r readR (by simpa only [nextJ] using cHeight)
  rcases lower_outer_marks_in_middle checked left right down up different with covered | covered
  · exact noMiddle _ (covered _ leftMark)
  · exact noMiddle _ (covered _ rightMark)

end RayDiagram

namespace GluingCandidate

/-- The cached solver rejects any word with an adjacent E W pair
bounded immediately by ray junctions. -/
theorem solveWordCached_reject_eastWestBetweenRays {w : List Junction} (obstruction : EastWestBetweenRays w) :
    solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  exact RayDiagram.not_eastWestBetweenRays order injective stations checked obstruction

/-- Both directions of map-level correctness can restrict the geometric
obligations to words that avoid a ray-bounded E W pair. -/
theorem solveAssignment_correct_iff_without_eastWestBetweenRays :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
    (∀ w : List Junction, ¬ EastWestBetweenRays w →
      (∃ runs : List RayDiagram.Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true) →
      FlatFoldable (Assignment.fromJunctions false w.get)) ∧
    (∀ w : List Junction, ¬ EastWestBetweenRays w → w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  rw [solveAssignment_correct_iff]
  constructor
  · rintro ⟨sound, complete⟩
    exact ⟨fun w _ => sound w, fun w _ => complete w⟩
  · rintro ⟨sound, complete⟩
    constructor
    · intro w diagram
      apply sound w _ diagram
      intro blocked
      have yes := (AcceptedGap.solveWordCached_iff_diagram w).mpr diagram
      exact Bool.false_ne_true ((solveWordCached_reject_eastWestBetweenRays blocked).symm.trans yes)
    · intro w firstRay lastRay east west folded
      exact complete w (fun blocked => blocked.not_flatFoldable false folded) firstRay lastRay east west folded

end GluingCandidate

end MapFolding
