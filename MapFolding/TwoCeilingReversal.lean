import MapFolding.TwoCeilingCutAssembly
import MapFolding.SeparatorShortcut
import MapFolding.RisingOverlap
import MapFolding.CeilingReversal

/-! Reversal of the original traversal preserves a cut met by exactly two gaps. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram

variable {w v : List Junction} {x : WordPoint w → Nat} {xs : WordPoint v → Nat}
variable {g q : Gap w}

/-- Gap intervals after reversing the traversal, with optional horizontal
reflection at the prescribed bound. -/
def ReversedSpans (x : WordPoint w → Nat) (xs : WordPoint v → Nat)
    (gaps : Gap w ≃ Gap v) (bound : Nat) (mirror : Bool) : Prop :=
  ∀ p : Gap w, x (gapLeft w p) ≤ bound ∧ x (gapRight w p) ≤ bound ∧
    (xs (gapLeft v (gaps p)), xs (gapRight v (gaps p))) =
      if mirror then (bound - x (gapRight w p), bound - x (gapLeft w p))
      else (x (gapLeft w p), x (gapRight w p))

/-- The gap data from a reversed indexed drawing gives the transported
intervals independently of its traversal indices. -/
theorem reversedSpans_of_gap_data {h : RunIndex w → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (reversed : WordDrawingOrder xs hs) (inj' : Function.Injective hs)
    (gaps : Gap w ≃ Gap v) (bound : Nat) (mirror : Bool)
    (data : ∀ p : Gap w,
      (RayFaceAccounting.gapSegment reversed inj' (gaps p)).height =
        (RayFaceAccounting.gapSegment order inj p).height ∧
      let a := RayFaceAccounting.gapSegment order inj p
      let b := RayFaceAccounting.gapSegment reversed inj' (gaps p)
      a.left ≤ bound ∧ a.right ≤ bound ∧
      (b.left, b.right) = if mirror then (bound - a.right, bound - a.left) else (a.left, a.right)) :
    ReversedSpans x xs gaps bound mirror :=
  fun p => (data p).2

/-- Reflecting a half-integer cut replaces its left integer coordinate
by the reflection of its right integer coordinate. -/
def reversed (cut : TwoCeilingCut x g q) {gaps : Gap w ≃ Gap v} {bound : Nat} {mirror : Bool}
    (spans : ReversedSpans x xs gaps bound mirror) : TwoCeilingCut xs (gaps g) (gaps q) := by
  let left := if mirror then bound - (cut.left + 1) else cut.left
  have lineBound : cut.left < bound := cut.insideFirst.2.trans_le (spans g).2.1
  have inside (p : Gap w) (cross : x (gapLeft w p) ≤ cut.left ∧ cut.left < x (gapRight w p)) :
      xs (gapLeft v (gaps p)) ≤ left ∧ left < xs (gapRight v (gaps p)) := by
    obtain ⟨oldLeft, oldRight, edges⟩ := spans p
    cases mirror <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq, left] at edges ⊢ <;> omega
  refine ⟨gaps.injective.ne cut.different, left, inside g cut.insideFirst, inside q cut.insideSecond, ?_⟩
  intro r rg rq
  obtain ⟨p, rfl⟩ := gaps.surjective r
  have outside := cut.excludes p (fun eq => rg (congrArg gaps eq)) (fun eq => rq (congrArg gaps eq))
  obtain ⟨oldLeft, oldRight, edges⟩ := spans p
  cases mirror <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq, left] at edges ⊢ <;> omega

/-- After doubling coordinates, the reversed cut retains exactly the
same gaps on its corresponding geometric side. -/
theorem hasGap_reversed_iff (cut : TwoCeilingCut x g q)
    {gaps : Gap w ≃ Gap v} {bound : Nat} {mirror : Bool} (spans : ReversedSpans x xs gaps bound mirror)
    (side : Bool) (p : Gap w) :
    DiagramCut.HasGap (fun t => 2 * xs t) (2 * (cut.reversed spans).left + 1) (side ^^ mirror) (gaps p) ↔
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) side p := by
  have lineBound : cut.left < bound := cut.insideFirst.2.trans_le (spans g).2.1
  obtain ⟨oldLeft, oldRight, edges⟩ := spans p
  change DiagramCut.HasGap (fun t => 2 * xs t)
    (2 * (if mirror then bound - (cut.left + 1) else cut.left) + 1) (side ^^ mirror) (gaps p) ↔ _
  cases side <;> cases mirror <;>
    simp only [DiagramCut.HasGap, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at edges ⊢ <;> omega

/-- The interval correspondence preserves positive overlaps. -/
theorem ReversedSpans.overlap {gaps : Gap w ≃ Gap v} {bound : Nat} {mirror : Bool}
    (spans : ReversedSpans x xs gaps bound mirror) (p r : Gap w) :
    GapOverlap xs (gaps p) (gaps r) ↔ GapOverlap x p r := by
  obtain ⟨pLeft, pRight, pEdges⟩ := spans p
  obtain ⟨rLeft, rRight, rEdges⟩ := spans r
  unfold GapOverlap
  cases mirror <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at pEdges rEdges <;> omega

/-- Exterior paths to the lower ceiling survive reversal, with the side
reflected exactly when the abscissas are reflected. -/
theorem rising_paths_reversed (cut : TwoCeilingCut x g q)
    {h : RunIndex w → Nat} {hs : RunIndex v → Nat}
    {gaps : Gap w ≃ Gap v} {bound : Nat} {mirror : Bool} (spans : ReversedSpans x xs gaps bound mirror)
    (level : ∀ p, hs (gapRun v (gaps p)) = h (gapRun w p))
    {side : Bool} {ceiling : Gap w}
    (paths : ∀ p : Gap w, DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) side p →
      p ≠ g → p ≠ q → Rising x h p ceiling) :
    ∀ p : Gap v,
      DiagramCut.HasGap (fun t => 2 * xs t) (2 * (cut.reversed spans).left + 1) (side ^^ mirror) p →
      p ≠ gaps g → p ≠ gaps q → Rising xs hs p (gaps ceiling) := by
  intro p member pg pq
  obtain ⟨p, rfl⟩ := gaps.surjective p
  have source := paths p ((cut.hasGap_reversed_iff spans side p).mp member)
    (fun eq => pg (congrArg gaps eq)) (fun eq => pq (congrArg gaps eq))
  exact Relation.TransGen.lift gaps (fun a b edge =>
    ⟨(spans.overlap a b).mpr edge.1, by rw [level a, level b]; exact edge.2⟩) p ceiling source

end MapFolding.ComponentAssembly.TwoCeilingCut

namespace MapFolding.DiagramSeparator.TwoRayExcursion

open RayDiagram

/-- A reversed excursion enters on the original leaving run and leaves
on the original entering run. -/
def ofReversedTraversal {runs : List Run} {line : Nat} (excursion : TwoRayExcursion runs line)
    (bound : Nat) (mirror : Bool) (bounded : ∀ r ∈ runs, r.right ≤ bound)
    (ordered : runs.all Run.wellOrdered = true)
    (fresh : reverseX bound mirror line ∉ stationAbscissas (reverseRuns runs bound mirror)) :
    TwoRayExcursion (reverseRuns runs bound mirror) (reverseX bound mirror line) := by
  let move := reverseRun bound mirror
  have bounds (r : Run) (rm : r ∈ runs) :
      ((move r).left, (move r).right) =
        if mirror then (bound - r.right, bound - r.left) else (r.left, r.right) :=
    (reverseRun_bounds_and_direction r bound mirror ((le_max_left _ _).trans (bounded r rm))
      ((le_max_right _ _).trans (bounded r rm)) (List.all_eq_true.mp ordered r rm)).1
  have crosses (r : Run) (rm : r ∈ runs) (crossing : r.left < line ∧ line < r.right) :
      (move r).left < reverseX bound mirror line ∧ reverseX bound mirror line < (move r).right := by
    have sides := bounds r rm
    have hBound := bounded r rm
    cases mirror <;> simp only [reverseX, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at sides ⊢ <;> omega
  have enterMem : excursion.entering ∈ runs :=
    (congrArg (fun rs => excursion.entering ∈ rs) excursion.drawing).mpr (by simp)
  have leaveMem : excursion.leaving ∈ runs :=
    (congrArg (fun rs => excursion.leaving ∈ rs) excursion.drawing).mpr (by simp)
  refine ⟨excursion.post.reverse.map move, excursion.middle.reverse.map move, excursion.pre.reverse.map move,
    move excursion.leaving, move excursion.entering, ?_, crosses _ leaveMem excursion.leaves,
    crosses _ enterMem excursion.enters, ?_, fresh⟩
  · refine (congrArg (fun rs => reverseRuns rs bound mirror) excursion.drawing).trans ?_
    simp [reverseRuns, move, List.reverse_append, List.reverse_cons, List.map_append, List.append_assoc]
  intro r rm
  have membership : r ∈ (excursion.post.reverse ++ excursion.middle.reverse ++ excursion.pre.reverse).map move := by
    simpa only [List.map_append] using rm
  obtain ⟨s, sm, rfl⟩ := List.mem_map.mp membership
  have outside : s ∈ excursion.pre ++ excursion.middle ++ excursion.post := by
    simpa only [List.mem_append, List.mem_reverse, or_comm, or_assoc, or_left_comm] using sm
  have smem : s ∈ runs := by
    rw [excursion.drawing]
    simp only [List.mem_append, List.mem_cons] at outside ⊢
    aesop
  have sides := bounds s smem
  have original := excursion.apart s outside
  have lineBound : line ≤ bound := excursion.enters.2.le.trans (bounded _ enterMem)
  have sBound := bounded s smem
  have sLeft : s.left ≤ bound := (min_le_left s.start s.finish).trans ((le_max_left _ _).trans sBound)
  cases mirror <;> simp only [reverseX, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at sides ⊢ <;> omega

/-- Reversal retains the exterior run and marker counts that pay for
the interior caps. -/
theorem reversed_exterior_size {runs : List Run} {line bound : Nat} {mirror : Bool}
    (e : TwoRayExcursion runs line) (bounded : ∀ r ∈ runs, r.right ≤ bound)
    (ordered : runs.all Run.wellOrdered = true)
    (fresh : reverseX bound mirror line ∉ stationAbscissas (reverseRuns runs bound mirror)) :
    let reversed := e.ofReversedTraversal bound mirror bounded ordered fresh
    (reversed.pre ++ reversed.post).length + 4 * ((reversed.pre ++ reversed.post).map (fun r => r.marks.length)).sum =
      (e.pre ++ e.post).length + 4 * ((e.pre ++ e.post).map (fun r => r.marks.length)).sum := by
  simp [ofReversedTraversal, reverseRun, List.map_map, Function.comp_def, List.map_reverse, Nat.add_comm]

private theorem take_before_crossing {line : Nat} {crossing : Run} (cross : crossing.left < line ∧ line < crossing.right)
    (before after : List Run) (outside : ∀ r ∈ before, r.right < line ∨ line < r.left) :
    (before ++ crossing :: after).takeWhile (fun r => !(decide (r.left < line ∧ line < r.right))) = before := by
  induction before with
  | nil => simp [cross]
  | cons r rest ih =>
    have apart := outside r List.mem_cons_self
    have misses : ¬ (r.left < line ∧ line < r.right) := by omega
    have later := ih (fun s sm => outside s (List.mem_cons_of_mem _ sm))
    simp only [List.cons_append, List.takeWhile, decide_eq_false misses, Bool.not_false, later]

/-- The two actual crossings uniquely determine the factorization
of the traversal and the three retained run lists. -/
theorem eq_of_crossings {runs : List Run} {line : Nat} (a b : TwoRayExcursion runs line) : a = b := by
  have factor := a.drawing.symm.trans b.drawing
  have beforeA := take_before_crossing a.enters a.pre (a.middle ++ a.leaving :: a.post)
    (fun s sm => a.apart s (List.mem_append_left _ (List.mem_append_left _ sm)))
  have beforeB := take_before_crossing b.enters b.pre (b.middle ++ b.leaving :: b.post)
    (fun s sm => b.apart s (List.mem_append_left _ (List.mem_append_left _ sm)))
  have prefixEq : a.pre = b.pre := beforeA.symm.trans (congrArg
    (fun rs => rs.takeWhile (fun r => !(decide (r.left < line ∧ line < r.right)))) factor) |>.trans beforeB
  rw [prefixEq] at factor
  obtain ⟨enterEq, inner⟩ := List.cons.inj (List.append_cancel_left factor)
  have middleA := take_before_crossing a.leaves a.middle a.post
    (fun s sm => a.apart s (List.mem_append_left _ (List.mem_append_right _ sm)))
  have middleB := take_before_crossing b.leaves b.middle b.post
    (fun s sm => b.apart s (List.mem_append_left _ (List.mem_append_right _ sm)))
  have middleEq : a.middle = b.middle := middleA.symm.trans (congrArg
    (fun rs => rs.takeWhile (fun r => !(decide (r.left < line ∧ line < r.right)))) inner) |>.trans middleB
  rw [middleEq] at inner
  obtain ⟨leaveEq, suffixEq⟩ := List.cons.inj (List.append_cancel_left inner)
  cases a
  cases b
  simp_all

end MapFolding.DiagramSeparator.TwoRayExcursion

namespace MapFolding.RayDiagram

/-- Doubling and traversal reversal commute when the reflection bound
is doubled along with the horizontal coordinates. -/
theorem double_reverseRuns (runs : List Run) (bound : Nat) (mirror : Bool) :
    (reverseRuns runs bound mirror).map (Run.reindex (2 * ·) id) =
      reverseRuns (runs.map (Run.reindex (2 * ·) id)) (2 * bound) mirror := by
  have coords (p : Nat) : 2 * reverseX bound mirror p = reverseX (2 * bound) mirror (2 * p) := by
    cases mirror <;> simp [reverseX, Nat.mul_sub_left_distrib]
  unfold reverseRuns
  rw [← List.map_reverse, List.map_map, List.map_map]
  apply List.map_congr_left
  intro r _
  obtain ⟨start, finish, height, marks⟩ := r
  simp only [Run.reindex, reverseRun, Function.comp_apply, id_eq, List.map_reverse, List.map_map]
  change Run.mk (2 * reverseX bound mirror finish) (2 * reverseX bound mirror start) height
    ((marks.map (fun m => (2 * reverseX bound mirror m.1, m.2))).reverse) =
    Run.mk (reverseX (2 * bound) mirror (2 * finish)) (reverseX (2 * bound) mirror (2 * start)) height
      ((marks.map (fun m => (reverseX (2 * bound) mirror (2 * m.1), m.2))).reverse)
  simp only [coords]

end MapFolding.RayDiagram

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting TunnelInsertion

variable {w v : List Junction} {x : WordPoint w → Nat} {xs : WordPoint v → Nat}
variable {h : RunIndex w → Nat} {hs : RunIndex v → Nat}

private theorem reversed_run_edges
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (reversed : WordDrawingOrder xs hs) (inj' : Function.Injective hs)
    (valid : check (drawWord x h) = true) {bound : Nat} {mirror : Bool}
    (drawn : drawWord xs hs = reverseRuns (drawWord x h) bound mirror)
    (gaps : Gap w ≃ Gap v)
    (levels : ∀ p, hs (gapRun v (gaps p)) = h (gapRun w p))
    (within : ∀ p, x p ≤ bound) (p : Gap w) :
    (xs (runLeftPoint (gaps p)).val, xs (runRightPoint (gaps p)).val) =
      if mirror then (bound - x (runRightPoint p).val, bound - x (runLeftPoint p).val)
      else (x (runLeftPoint p).val, x (runRightPoint p).val) := by
  obtain ⟨r, rm, level, lo, hi⟩ := drawWord_run_of_gap_of_order order.gaps inj p
  obtain ⟨s, sm, level', lo', hi'⟩ := drawWord_run_of_gap_of_order reversed.gaps inj' (gaps p)
  have mem : reverseRun bound mirror r ∈ drawWord xs hs := by
    rw [drawn]
    exact List.mem_map_of_mem (List.mem_reverse.mpr rm)
  have eq : reverseRun bound mirror r = s :=
    drawWord_run_eq_of_height inj' mem sm (level.trans ((levels p).symm.trans level'.symm))
  have rBound : r.right ≤ bound := hi ▸ within (runRightPoint p).val
  have edges := (reverseRun_bounds_and_direction r bound mirror
    ((le_max_left _ _).trans rBound) ((le_max_right _ _).trans rBound)
    (List.all_eq_true.mp (ordered_of_check valid) r rm)).1
  rw [eq, lo', hi', lo, hi] at edges
  exact edges

/-- A ray and the runs that can block its visibility have the same
relative positions and heights in the reversed drawing. -/
theorem visible_reversed_iff
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (reversed : WordDrawingOrder xs hs) (inj' : Function.Injective hs)
    (valid : check (drawWord x h) = true) {bound : Nat} {mirror : Bool}
    (drawn : drawWord xs hs = reverseRuns (drawWord x h) bound mirror)
    (read : v = reverseWord w)
    (gaps : Gap w ≃ Gap v) (points : WordPoint w ≃ WordPoint v)
    (index : ∀ p, (gaps p).val = w.length - p.val)
    (pointData : ∀ p, (points p).val = w.length + 1 - p.val ∧
      xs (points p) = if mirror then bound - x p else x p)
    (levels : ∀ p, hs (gapRun v (gaps p)) = h (gapRun w p))
    (spans : ReversedSpans x xs gaps bound mirror) (within : ∀ p, x p ≤ bound)
    (j : Fin w.length) (p : Gap w) :
    VisibleToGap xs hs (reverseIndex ((congrArg List.length read).trans (reverseWord_length w)) j) (gaps p) ↔
      VisibleToGap x h j p := by
  let length := (congrArg List.length read).trans (reverseWord_length w)
  let j' := reverseIndex length j
  have labels : v.get j' = (w.get j).reverseTurn := by
    have val := reverseIndex_val length j
    have eq : w.length - 1 - j'.val = j.val := by
      change j'.val = w.length - (j.val + 1) at val
      have := j.isLt
      omega
    change v[j'.val] = _
    rw [List.getElem_of_eq read]
    simp only [reverseWord, List.getElem_map, List.getElem_reverse]
    exact congrArg Junction.reverseTurn (congrArg w.get (Fin.ext eq))
  have rays : (v.get j').switchWalls = (w.get j).switchWalls := by rw [labels, Junction.switchWalls_reverseTurn]
  have rayStart : j'.castSucc = gaps j.succ := Fin.ext (by
    simp only [j', Fin.val_castSucc, reverseIndex_val, index, Fin.val_succ])
  have onRay (ray : (w.get j).switchWalls = true) :
      hs (gapRun v j'.castSucc) = h (gapRun w j.castSucc) := by
    rw [rayStart, levels, ray_same_run j ray]
  have markers : markerPoint j' = points (markerPoint j) := Fin.ext (by
    simp only [j', markerPoint, Fin.val_succ, Fin.val_castSucc, reverseIndex_val, (pointData _).1]
    have := j.isLt
    omega)
  have coordinate : xs (markerPoint j') =
      if mirror then bound - x (markerPoint j) else x (markerPoint j) := by
    rw [markers, (pointData _).2]
  have pointBound := within (markerPoint j)
  have inside : InGap xs (markerPoint j') (gaps p) ↔ InGap x (markerPoint j) p := by
    obtain ⟨left, right, edges⟩ := spans p
    unfold InGap
    cases mirror <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at coordinate edges <;> omega
  have blockSpan (k : Gap w) :
      xs (runLeftPoint (gaps k)).val ≤ xs (markerPoint j') ∧
        xs (markerPoint j') ≤ xs (runRightPoint (gaps k)).val ↔
      x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val := by
    have edges := reversed_run_edges order inj reversed inj' valid drawn gaps levels within k
    have left := within (runLeftPoint k).val
    have right := within (runRightPoint k).val
    cases mirror <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at coordinate edges <;> omega
  change VisibleToGap xs hs j' (gaps p) ↔ _
  unfold VisibleToGap
  by_cases ray : (w.get j).switchWalls = true
  · have noBlock : (∃ k : Gap v, hs (gapRun v j'.castSucc) < hs (gapRun v k) ∧
          hs (gapRun v k) < hs (gapRun v (gaps p)) ∧
          xs (runLeftPoint k).val ≤ xs (markerPoint j') ∧ xs (markerPoint j') ≤ xs (runRightPoint k).val) ↔
        (∃ k : Gap w, h (gapRun w j.castSucc) < h (gapRun w k) ∧
          h (gapRun w k) < h (gapRun w p) ∧
          x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val) := by
      rw [onRay ray, levels]
      constructor
      · rintro ⟨k, low, high, cross⟩
        obtain ⟨k, rfl⟩ := gaps.surjective k
        exact ⟨k, (levels k) ▸ low, (levels k) ▸ high, (blockSpan k).mp cross⟩
      · rintro ⟨k, low, high, cross⟩
        exact ⟨gaps k, (levels k).symm ▸ low, (levels k).symm ▸ high, (blockSpan k).mpr cross⟩
    rw [rays, inside, onRay ray, levels]
    have noBlock' := noBlock
    rw [onRay ray, levels] at noBlock'
    rw [noBlock']
  · rw [rays]
    simp only [ray, Bool.false_eq_true, false_and]

end MapFolding.ComponentAssembly.TwoCeilingCut
