import MapFolding.IndexedMatching
import MapFolding.RayNormalization
import MapFolding.RunEndpoints

/-! Reading a word as a centerline drawing with prescribed coordinates.
The order along each run and the directions of its turns are independent
of the checks for intersections and downward visibility. -/

namespace MapFolding.RayDiagram

open RayMatching GluingCandidate

/-- A junction with the abscissa of its mark or turn. It also records the height just after the letter. -/
structure DrawingPoint where
  junction : Junction
  x : Nat
  nextHeight : Nat

private def addMark (start : Nat) (mark : Mark) (drawing : Run × List Run) : Run × List Run :=
  ({drawing.1 with start, marks := mark :: drawing.1.marks}, drawing.2)

/-- Assemble the centerline from the two endpoints, the initial run
height, and the coordinates along the word. -/
def drawFrom (start finish height : Nat) : List DrawingPoint → Run × List Run
  | [] => (⟨start, finish, height, []⟩, [])
  | p :: rest =>
    match p.junction with
    | .north => addMark start (p.x, .north) (drawFrom p.x finish height rest)
    | .south => addMark start (p.x, .south) (drawFrom p.x finish height rest)
    | .east | .west =>
      let next := drawFrom p.x finish p.nextHeight rest
      (⟨start, p.x, height, []⟩, next.1 :: next.2)

def draw (start finish height : Nat) (points : List DrawingPoint) : List Run :=
  let drawing := drawFrom start finish height points
  drawing.1 :: drawing.2

/-- Each east turn descends, each west turn ascends, and a ray keeps
the same height. -/
def DrawingPoint.heightsAgree (height : Nat) : List DrawingPoint → Prop
  | [] => True
  | p :: rest =>
    match p.junction with
    | .north | .south => p.nextHeight = height ∧ heightsAgree height rest
    | .east => p.nextHeight < height ∧ heightsAgree p.nextHeight rest
    | .west => height < p.nextHeight ∧ heightsAgree p.nextHeight rest

private def horizontal (right : Bool) (a b : Nat) : Prop :=
  if right then a < b else b < a

/-- Neighboring points are in the direction of traversal, which flips
at each turn. The final endpoint belongs to the last run. -/
def DrawingPoint.ordered (right : Bool) (start finish : Nat) : List DrawingPoint → Prop
  | [] => horizontal right start finish
  | p :: rest =>
    horizontal right start p.x ∧
      ordered (if (toRay p.junction).isSome then right else !right) p.x finish rest

@[simp] theorem drawFrom_start (start finish height : Nat) (points : List DrawingPoint) :
    (drawFrom start finish height points).1.start = start := by
  cases points with
  | nil => rfl
  | cons p rest => cases h : p.junction <;> simp [drawFrom, h, addMark]

@[simp] theorem drawFrom_height (start finish height : Nat) (points : List DrawingPoint) :
    (drawFrom start finish height points).1.height = height := by
  induction points generalizing start height with
  | nil => rfl
  | cons p rest ih => cases h : p.junction <;> simp [drawFrom, h, addMark, ih]

/-- Run height and directed endpoints of each gap of a constructed
drawing, in the order in which the centerline visits them. -/
theorem draw_traversalData {start finish height : Nat} {points : List DrawingPoint}
    (agrees : DrawingPoint.heightsAgree height points) :
    (draw start finish height points).flatMap (fun r =>
      (r.points.zip r.points.tail).map (r.height, ·)) =
      (height :: points.map DrawingPoint.nextHeight).zip
        ((start :: points.map DrawingPoint.x ++ [finish]).zip (points.map DrawingPoint.x ++ [finish])) := by
  induction points generalizing start height with
  | nil => rfl
  | cons point rest ih =>
    have mark (ray : Ray) :
        let old := drawFrom point.x finish height rest
        let marked := addMark start (point.x, ray) old
        ((marked.1 :: marked.2).flatMap (fun r =>
          (r.points.zip r.points.tail).map (r.height, ·))) =
          (height, start, point.x) :: (draw point.x finish height rest).flatMap (fun r =>
            (r.points.zip r.points.tail).map (r.height, ·)) := by
      simp only [addMark, draw, Run.points, List.flatMap_cons, List.map_cons, List.cons_append,
        List.tail_cons, List.zip_cons_cons, drawFrom_start, drawFrom_height]
    cases letter : point.junction
    case north | south =>
      simp only [DrawingPoint.heightsAgree, letter] at agrees
      simp only [draw, drawFrom, letter]
      first | rw [mark .north] | rw [mark .south]
      rw [ih agrees.2]
      simp [agrees.1]
    case east | west =>
      simp only [DrawingPoint.heightsAgree, letter] at agrees
      have single :
          (draw start finish height (point :: rest)).flatMap (fun r =>
            (r.points.zip r.points.tail).map (r.height, ·)) =
            (height, start, point.x) :: (draw point.x finish point.nextHeight rest).flatMap (fun r =>
              (r.points.zip r.points.tail).map (r.height, ·)) := by simp [draw, drawFrom, letter, Run.points]
      rw [single, ih agrees.2]
      rfl

private theorem word_addMark (start : Nat) (mark : Mark) (drawing : Run × List Run) :
    let result := addMark start mark drawing
    word (result.1 :: result.2) =
      (if mark.2 = .north then .north else .south) :: word (drawing.1 :: drawing.2) := by
  rcases drawing with ⟨first, rest⟩
  simp [addMark, word]

/-- A drawing whose connector heights agree with the turns reads back
to the original word. -/
theorem word_draw {start finish height : Nat} {points : List DrawingPoint}
    (turns : DrawingPoint.heightsAgree height points) :
    word (draw start finish height points) = points.map DrawingPoint.junction := by
  induction points generalizing start height with
  | nil => rfl
  | cons p rest ih =>
    cases h : p.junction with
    | north =>
      simp only [DrawingPoint.heightsAgree, h] at turns
      simp only [draw, drawFrom, h, word_addMark, List.map_cons]
      exact congrArg (List.cons .north) (ih turns.2)
    | south =>
      simp only [DrawingPoint.heightsAgree, h] at turns
      simp only [draw, drawFrom, h, word_addMark, List.map_cons]
      exact congrArg (List.cons .south) (ih turns.2)
    | east =>
      simp only [DrawingPoint.heightsAgree, h] at turns
      simp only [draw, drawFrom, h]
      change (if height > (drawFrom p.x finish p.nextHeight rest).1.height then .east else .west) ::
        word (draw p.x finish p.nextHeight rest) = (p :: rest).map DrawingPoint.junction
      simp [h, turns.1, ih turns.2]
    | west =>
      simp only [DrawingPoint.heightsAgree, h] at turns
      simp only [draw, drawFrom, h]
      change (if height > (drawFrom p.x finish p.nextHeight rest).1.height then .east else .west) ::
        word (draw p.x finish p.nextHeight rest) = (p :: rest).map DrawingPoint.junction
      simp [h, Nat.not_lt_of_ge turns.1.le, ih turns.2]

/-- A run constructed in the indicated direction has increasing points
in that direction. Neighboring runs meet and go in opposite directions. -/
private theorem draw_shape {right : Bool} {start finish height : Nat} {points : List DrawingPoint}
    (ordered : DrawingPoint.ordered right start finish points) :
    let runs := draw start finish height points
    (drawFrom start finish height points).1.forward = right ∧
    (∀ r ∈ runs, r.points.IsChain (horizontal r.forward)) ∧
    runs.IsChain (fun a b => a.finish = b.start ∧ a.forward ≠ b.forward) := by
  have directed (r : Run) (dir : Bool) (chain : r.points.IsChain (horizontal dir)) :
      r.forward = dir := by
    cases dir with
    | false =>
      change r.points.IsChain (fun a b => b < a) at chain
      have span := (List.pairwise_cons.mp chain.pairwise).1 r.finish (by simp)
      simpa [Run.forward] using Nat.not_lt_of_ge span.le
    | true =>
      change r.points.IsChain (fun a b => a < b) at chain
      have span := (List.pairwise_cons.mp chain.pairwise).1 r.finish (by simp)
      simpa [Run.forward] using span
  have singleRun (a b h : Nat) (dir : Bool) (lr : horizontal dir a b) :
      let r : Run := ⟨a, b, h, []⟩
      r.forward = dir ∧ r.points.IsChain (horizontal r.forward) := by
    have chain : ([a, b] : List Nat).IsChain (horizontal dir) := by simpa using lr
    have go := directed ⟨a, b, h, []⟩ dir chain
    exact ⟨go, by simpa [go, Run.points] using chain⟩
  have extendMark (a m f h : Nat) (dir : Bool) (ray : Ray) (rest : List DrawingPoint)
      (am : horizontal dir a m)
      (next : (drawFrom m f h rest).1.forward = dir ∧
        (∀ r ∈ draw m f h rest, r.points.IsChain (horizontal r.forward)) ∧
        (draw m f h rest).IsChain (fun r s => r.finish = s.start ∧ r.forward ≠ s.forward)) :
      let drawing := addMark a (m, ray) (drawFrom m f h rest)
      drawing.1.forward = dir ∧
        (∀ r ∈ drawing.1 :: drawing.2, r.points.IsChain (horizontal r.forward)) ∧
        (drawing.1 :: drawing.2).IsChain (fun r s => r.finish = s.start ∧ r.forward ≠ s.forward) := by
    let old := drawFrom m f h rest
    let new := addMark a (m, ray) old
    have oldForward : old.1.forward = dir := next.1
    have tailChain := next.2.1 old.1 (List.mem_cons_self (l := old.2))
    rw [oldForward] at tailChain
    have newChain : new.1.points.IsChain (horizontal dir) := by
      change (a :: m :: (old.1.marks.map Prod.fst ++ [old.1.finish])).IsChain (horizontal dir)
      rw [List.isChain_cons_cons]
      exact ⟨am, by simpa [Run.points, old] using tailChain⟩
    have newForward := directed new.1 dir newChain
    refine ⟨newForward, ?_, ?_⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | tail
      · rwa [newForward]
      · exact next.2.1 r (List.mem_cons_of_mem _ tail)
    · have links := List.isChain_cons.mp next.2.2
      apply List.isChain_cons.mpr
      refine ⟨?_, links.2⟩
      intro r first
      have ⟨finishEq, reversed⟩ := links.1 r first
      exact ⟨finishEq, by rwa [newForward, ← oldForward]⟩
  have startTurn (a m f h hn : Nat) (dir : Bool) (rest : List DrawingPoint)
      (am : horizontal dir a m)
      (next : (drawFrom m f hn rest).1.forward = !dir ∧
        (∀ r ∈ draw m f hn rest, r.points.IsChain (horizontal r.forward)) ∧
        (draw m f hn rest).IsChain (fun r s => r.finish = s.start ∧ r.forward ≠ s.forward)) :
      let r : Run := ⟨a, m, h, []⟩
      let drawing := r :: draw m f hn rest
      r.forward = dir ∧
        (∀ s ∈ drawing, s.points.IsChain (horizontal s.forward)) ∧
        drawing.IsChain (fun r s => r.finish = s.start ∧ r.forward ≠ s.forward) := by
    obtain ⟨go, chain⟩ := singleRun a m h dir am
    refine ⟨go, ?_, List.isChain_cons_cons.mpr ⟨⟨by simp, ?_⟩, next.2.2⟩⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact chain
      · exact next.2.1 r tail
    · rw [go, next.1]
      cases dir <;> decide
  induction points generalizing start height right with
  | nil =>
    obtain ⟨go, chain⟩ := singleRun start finish height right ordered
    exact ⟨go, by simpa [draw, drawFrom] using chain, List.isChain_singleton _⟩
  | cons p rest ih =>
    have step := ordered
    cases h : p.junction with
    | north =>
      simp only [DrawingPoint.ordered, h, toRay, Option.isSome_some, ↓reduceIte] at step
      simpa only [draw, drawFrom, h] using extendMark start p.x finish height right .north rest step.1 (ih step.2)
    | south =>
      simp only [DrawingPoint.ordered, h, toRay, Option.isSome_some, ↓reduceIte] at step
      simpa only [draw, drawFrom, h] using extendMark start p.x finish height right .south rest step.1 (ih step.2)
    | east =>
      simp only [DrawingPoint.ordered, h, toRay, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at step
      simpa only [draw, drawFrom, h] using startTurn start p.x finish height p.nextHeight right rest step.1 (ih step.2)
    | west =>
      simp only [DrawingPoint.ordered, h, toRay, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at step
      simpa only [draw, drawFrom, h] using startTurn start p.x finish height p.nextHeight right rest step.1 (ih step.2)

private def locatedAt {w : List Junction} (x : WordPoint w → Nat) (height : RunIndex w → Nat)
    (j : Fin w.length) : DrawingPoint :=
  ⟨w[j.val], x (markerPoint j), height (gapRun w j.succ)⟩

/-- Put each letter at its word-point abscissa. A turn stores the height
of the run reached after passing the letter. -/
def drawingPoints {w : List Junction} (x : WordPoint w → Nat) (height : RunIndex w → Nat) :
    List DrawingPoint :=
  (List.finRange w.length).map (locatedAt x height)

/-- The concrete run list specified by word-point coordinates and run
heights. -/
def drawWord {w : List Junction} (x : WordPoint w → Nat) (height : RunIndex w → Nat) : List Run :=
  draw (x 0) (x (Fin.last (w.length + 1))) (height (gapRun w 0)) (drawingPoints x height)

private theorem drawFrom_reindex (f g : Nat → Nat) (points : List DrawingPoint) (start finish level : Nat) :
    drawFrom (f start) (f finish) (g level)
        (points.map fun p => ⟨p.junction, f p.x, g p.nextHeight⟩) =
      ((drawFrom start finish level points).1.reindex f g,
        (drawFrom start finish level points).2.map (Run.reindex f g)) := by
  induction points generalizing start level with
  | nil => rfl
  | cons p rest ih =>
    cases kind : p.junction <;>
      simp [drawFrom, kind, ih, addMark, Run.reindex] <;> rfl

/-- Applying a coordinate map to the indexed drawing agrees with
applying it to each run of the resulting centerline. -/
theorem drawWord_reindex {w : List Junction} (x : WordPoint w → Nat) (height : RunIndex w → Nat)
    (f g : Nat → Nat) :
    drawWord (f ∘ x) (g ∘ height) = (drawWord x height).map (Run.reindex f g) := by
  have points : drawingPoints (f ∘ x) (g ∘ height) =
      (drawingPoints x height).map (fun p => ⟨p.junction, f p.x, g p.nextHeight⟩) := by
    simp [drawingPoints, locatedAt, List.map_map, Function.comp_def]
  simp only [drawWord, draw, Function.comp_apply, points, drawFrom_reindex, List.map_cons]

/-- The abscissas of the marked junctions and the connecting turns in
centerline traversal order. -/
def junctionAbscissas : List Run → List Nat
  | [] => []
  | r :: rest => r.marks.map Prod.fst ++
      (match rest with | [] => [] | _ :: _ => [r.finish]) ++ junctionAbscissas rest

theorem junctionAbscissas_length (runs : List Run) : (junctionAbscissas runs).length = (word runs).length := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [junctionAbscissas, word]
    | cons b rest =>
      have positions : junctionAbscissas (a :: b :: rest) =
          a.marks.map Prod.fst ++ [a.finish] ++ junctionAbscissas (b :: rest) := rfl
      have reads : word (a :: b :: rest) =
          a.marks.map (fun m => if m.2 = .north then .north else .south) ++
            [if b.height < a.height then .east else .west] ++ word (b :: rest) := rfl
      rw [positions, reads]
      simp only [List.length_append, List.length_map, List.length_singleton, ih]

private theorem junctionAbscissas_addMark (start : Nat) (mark : Mark) (drawing : Run × List Run) :
    let result := addMark start mark drawing
    junctionAbscissas (result.1 :: result.2) = mark.1 :: junctionAbscissas (drawing.1 :: drawing.2) := by
  rcases drawing with ⟨first, rest⟩
  cases rest <;> simp [addMark, junctionAbscissas]

theorem junctionAbscissas_draw (start finish level : Nat) (points : List DrawingPoint) :
    junctionAbscissas (draw start finish level points) = points.map DrawingPoint.x := by
  induction points generalizing start level with
  | nil => rfl
  | cons p rest ih =>
    cases h : p.junction
    · simpa [draw, drawFrom, h, junctionAbscissas_addMark] using
        congrArg (List.cons p.x) (ih p.x level)
    · simpa [draw, drawFrom, h, junctionAbscissas_addMark] using
        congrArg (List.cons p.x) (ih p.x level)
    · simpa [draw, drawFrom, h, junctionAbscissas] using congrArg (List.cons p.x) (ih p.x p.nextHeight)
    · simpa [draw, drawFrom, h, junctionAbscissas] using congrArg (List.cons p.x) (ih p.x p.nextHeight)

theorem junctionAbscissas_drawWord {w : List Junction} (x : WordPoint w → Nat) (height : RunIndex w → Nat) :
    junctionAbscissas (drawWord x height) = (List.finRange w.length).map (x ∘ markerPoint) := by
  rw [drawWord, junctionAbscissas_draw]
  simp [drawingPoints, locatedAt, List.map_map, Function.comp_def]

private theorem drawingPoints_junctions {w : List Junction} (x : WordPoint w → Nat) (height : RunIndex w → Nat) :
    (drawingPoints x height).map DrawingPoint.junction = w := by
  apply List.ext_getElem
  · simp [drawingPoints]
  · intro i hi hw
    simp [drawingPoints, locatedAt]

/-- At a marker the traversal continues in the same direction. At a turn it reverses. -/
theorem directions_step {w : List Junction} (j : Fin w.length) :
    goingRight w j.succ.val =
      if (toRay w[j.val]).isSome then goingRight w j.val else !goingRight w j.val := by
  have step := runNumber_step (word := w) j.isLt
  change (runNumber w (j.val + 1) % 2 == 0) =
    if (toRay w[j.val]).isSome then (runNumber w j.val % 2 == 0) else !(runNumber w j.val % 2 == 0)
  rw [step]
  cases h : (toRay w[j.val]).isSome
  · have parity : (runNumber w j.val + 1) % 2 = 0 ↔ runNumber w j.val % 2 ≠ 0 := by omega
    by_cases even : runNumber w j.val % 2 = 0
    · have odd : (runNumber w j.val + 1) % 2 ≠ 0 := fun h => parity.mp h even
      simp [even, odd]
    · simp [even, parity.mpr even]
  · simp

/-- The local coordinate inequalities for drawing a word, independent
of the construction that supplied the coordinates. -/
structure WordDrawingOrder {w : List Junction} (x : WordPoint w → Nat) (height : RunIndex w → Nat) : Prop where
  gaps : ∀ g, x (gapLeft w g) < x (gapRight w g)
  east : ∀ j : Fin w.length, w[j.val] = .east → height (gapRun w j.succ) < height (gapRun w j.castSucc)
  west : ∀ j : Fin w.length, w[j.val] = .west → height (gapRun w j.castSucc) < height (gapRun w j.succ)

/-- The horizontal and vertical constraints of a gluing tree give the order
of its indexed centerline drawing. -/
theorem WordDrawingOrder.ofTree {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ a b, Horizontal.Before t a b → x a < x b)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b) : WordDrawingOrder x height :=
  ⟨fun g => xOrder _ _ (.gap g), fun j kind => heightOrder _ _ (.east j kind),
    fun j kind => heightOrder _ _ (.west j kind)⟩

private theorem drawingPoints_ordered {w : List Junction}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat} (order : WordDrawingOrder x height) :
    DrawingPoint.ordered true (x 0) (x (Fin.last (w.length + 1))) (drawingPoints x height) ∧
      DrawingPoint.heightsAgree (height (gapRun w 0)) (drawingPoints x height) := by
  let data := drawingPoints x height
  let finish := x (Fin.last (w.length + 1))
  have gapAt (i : Fin (w.length + 1)) : horizontal (goingRight w i.val) (x i.castSucc) (x i.succ) := by
    have checked := order.gaps i
    cases dir : goingRight w i.val <;> simpa [dir, horizontal, gapLeft, gapRight] using checked
  have path (remaining : Nat) (i : Fin (w.length + 1)) (len : i.val + remaining = w.length) :
      DrawingPoint.ordered (goingRight w i.val) (x i.castSucc) finish (data.drop i.val) ∧
      DrawingPoint.heightsAgree (height (gapRun w i)) (data.drop i.val) := by
    induction remaining generalizing i with
    | zero =>
      have last : i.succ = Fin.last (w.length + 1) := Fin.ext (by simp; omega)
      have empty : data.drop i.val = [] := List.drop_eq_nil_of_le (by simp [data, drawingPoints]; omega)
      rw [empty]
      exact ⟨by simpa [DrawingPoint.ordered, finish, ← last] using gapAt i, trivial⟩
    | succ remaining ih =>
      let j : Fin w.length := ⟨i.val, by omega⟩
      have tail := ih j.succ (by simp [j]; omega)
      have current : j.castSucc = i := Fin.ext rfl
      have xy : i.succ = markerPoint j := Fin.ext rfl
      have bound : i.val < data.length := by
        rw [show data.length = w.length by simp [data, drawingPoints]]
        exact j.isLt
      have head : data[i.val] = locatedAt x height j := by simp [data, drawingPoints, j]
      rw [List.drop_eq_getElem_cons bound, head]
      constructor
      · refine ⟨by simpa only [locatedAt, xy] using gapAt i, ?_⟩
        change DrawingPoint.ordered
          (if (toRay w[j.val]).isSome then goingRight w j.val else !goingRight w j.val)
          (x (markerPoint j)) finish (data.drop (i.val + 1))
        rw [← directions_step j]
        exact tail.1
      · have rayHeight (ray : (toRay w[j.val]).isSome = true) :
            height (gapRun w j.succ) = height (gapRun w i) := by
          have step := runNumber_step (word := w) j.isLt
          simp only [ray, ↓reduceIte, Nat.add_zero] at step
          exact congrArg height (Fin.ext step)
        change match w[j.val] with
          | .north | .south => height (gapRun w j.succ) = height (gapRun w i) ∧
              DrawingPoint.heightsAgree (height (gapRun w i)) (data.drop (i.val + 1))
          | .east => height (gapRun w j.succ) < height (gapRun w i) ∧
              DrawingPoint.heightsAgree (height (gapRun w j.succ)) (data.drop (i.val + 1))
          | .west => height (gapRun w i) < height (gapRun w j.succ) ∧
              DrawingPoint.heightsAgree (height (gapRun w j.succ)) (data.drop (i.val + 1))
        cases kind : w[j.val] with
        | north =>
          have same := rayHeight (by rw [kind]; rfl)
          exact ⟨same, same ▸ tail.2⟩
        | south =>
          have same := rayHeight (by rw [kind]; rfl)
          exact ⟨same, same ▸ tail.2⟩
        | east => exact ⟨by simpa only [current] using order.east j kind, tail.2⟩
        | west => exact ⟨by simpa only [current] using order.west j kind, tail.2⟩
  simpa [data, finish, goingRight] using path w.length 0 (by simp)

/-- The assembled drawing reads back to its word under the local
coordinate inequalities. -/
theorem word_drawWord_of_order {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : WordDrawingOrder x height) : word (drawWord x height) = w := by
  rw [drawWord, word_draw (drawingPoints_ordered order).2, drawingPoints_junctions]

/-- The indexed gap data in a drawing has the same traversal order as
the word gaps. -/
theorem drawWord_traversalData {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : WordDrawingOrder x height) :
    (drawWord x height).flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·)) =
      (List.finRange (w.length + 1)).map (fun g => (height (gapRun w g), x g.castSucc, x g.succ)) := by
  rw [drawWord, draw_traversalData (drawingPoints_ordered order).2]
  simp only [drawingPoints, List.map_map]
  let gaps := List.finRange (w.length + 1)
  have heights : height (gapRun w 0) :: (List.finRange w.length).map (DrawingPoint.nextHeight ∘ locatedAt x height) =
      gaps.map (height ∘ gapRun w) := by
    simp only [gaps, List.finRange_succ, List.map_cons, List.map_map]
    rfl
  have start : x 0 :: (List.finRange w.length).map (DrawingPoint.x ∘ locatedAt x height) =
      gaps.map (x ∘ Fin.castSucc) := by
    simp only [gaps, List.finRange_succ, List.map_cons, List.map_map]
    rfl
  have finish : (List.finRange w.length).map (DrawingPoint.x ∘ locatedAt x height) ++
      [x (Fin.last (w.length + 1))] = gaps.map (x ∘ Fin.succ) := by
    simp only [gaps, List.finRange_succ_last, List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl
  have zipAppend (l : List (Nat × Nat)) (a : Nat) :
      ((l.map Prod.fst) ++ [a]).zip (l.map Prod.snd) = l := by
    induction l with
    | nil => rfl
    | cons pair l ih => rcases pair with ⟨_, _⟩; simp [ih]
  have zipMap (l : List (Fin (w.length + 1))) (f : Fin (w.length + 1) → Nat)
      (g : Fin (w.length + 1) → Nat × Nat) :
      (l.map f).zip (l.map g) = l.map (fun a => (f a, g a)) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [heights, finish]
  have before : x 0 :: (List.finRange w.length).map (DrawingPoint.x ∘ locatedAt x height) ++
      [x (Fin.last (w.length + 1))] =
      (gaps.map (x ∘ Fin.castSucc)) ++ [x (Fin.last (w.length + 1))] := by
    rw [← start, List.cons_append]
  rw [before]
  have pairList : ((gaps.map (x ∘ Fin.castSucc)) ++ [x (Fin.last (w.length + 1))]).zip
      (gaps.map (x ∘ Fin.succ)) = gaps.map (fun g => (x g.castSucc, x g.succ)) := by
    have zipped := zipAppend (gaps.map (fun g => (x g.castSucc, x g.succ))) (x (Fin.last (w.length + 1)))
    rw [List.map_map, List.map_map] at zipped
    exact zipped
  rw [pairList]
  exact zipMap gaps (height ∘ gapRun w) (fun g => (x g.castSucc, x g.succ))

/-- The horizontal and vertical inequalities of the tree suffice to
recover the compass word from the assembled runs. -/
theorem word_drawWord {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ a b, Horizontal.Before t a b → x a < x b)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b) :
    word (drawWord x height) = w :=
  word_drawWord_of_order (WordDrawingOrder.ofTree xOrder heightOrder)

private def DrawingPoint.isTurn (p : DrawingPoint) : Bool :=
  !(toRay p.junction).isSome

private theorem WordDrawingOrder.of_drawingPoints {w : List Junction}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (horizontalOrder : DrawingPoint.ordered true (x 0) (x (Fin.last (w.length + 1))) (drawingPoints x height))
    (heightOrder : DrawingPoint.heightsAgree (height (gapRun w 0)) (drawingPoints x height)) :
    WordDrawingOrder x height := by
  let points := drawingPoints x height
  let finish := x (Fin.last (w.length + 1))
  have gapAt (g : Fin (w.length + 1)) :
      DrawingPoint.ordered (goingRight w g.val) (x g.castSucc) finish (points.drop g.val) ∧
      DrawingPoint.heightsAgree (height (gapRun w g)) (points.drop g.val) := by
    induction g using Fin.induction with
    | zero => exact ⟨horizontalOrder, heightOrder⟩
    | succ j ih =>
      have length : points.length = w.length := by simp [points, drawingPoints]
      have atPoint : points[j.val]'(length.symm ▸ j.isLt) = locatedAt x height j := by
        simp [points, drawingPoints]
      have split : points.drop j.val = locatedAt x height j :: points.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons (length.symm ▸ j.isLt), atPoint]
      change DrawingPoint.ordered _ _ _ (points.drop j.val) ∧ DrawingPoint.heightsAgree _ (points.drop j.val) at ih
      rw [split] at ih
      have next : DrawingPoint.ordered (goingRight w j.succ.val) (x (markerPoint j))
          finish (points.drop (j.val + 1)) := by
        rw [directions_step j]
        exact ih.1.2
      refine ⟨next, ?_⟩
      have levels := ih.2
      simp only [locatedAt, DrawingPoint.heightsAgree] at levels
      cases kind : w[j.val] <;> simp only [kind] at levels
      case north | south => rw [levels.1]; exact levels.2
      case east | west => exact levels.2
  refine ⟨?_, ?_, ?_⟩
  · intro g
    have atGap := (gapAt g).1
    have lengths : points.length = w.length := by simp [points, drawingPoints]
    have segment : horizontal (goingRight w g.val) (x g.castSucc) (x g.succ) := by
      by_cases terminal : g.val = w.length
      · have empty : points.drop g.val = [] := List.drop_eq_nil_of_le (by rw [lengths, terminal])
        have last : g.succ = Fin.last (w.length + 1) := Fin.ext (by simp [terminal])
        simpa only [empty, DrawingPoint.ordered, finish, last] using atGap
      · have inside : g.val < w.length := lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) terminal
        let j : Fin w.length := ⟨g.val, inside⟩
        have atPoint : points[g.val]'(lengths.symm ▸ inside) = locatedAt x height j := by
          simp [points, drawingPoints, j]
        rw [List.drop_eq_getElem_cons (lengths.symm ▸ inside), atPoint] at atGap
        exact atGap.1
    cases dir : goingRight w g.val <;> simpa [dir, horizontal, gapLeft, gapRight] using segment
  · intro j kind
    have atGap := (gapAt j.castSucc).2
    have length : points.length = w.length := by simp [points, drawingPoints]
    have atPoint : points[j.val]'(length.symm ▸ j.isLt) = locatedAt x height j := by
      simp [points, drawingPoints]
    change DrawingPoint.heightsAgree _ (points.drop j.val) at atGap
    rw [List.drop_eq_getElem_cons (length.symm ▸ j.isLt), atPoint] at atGap
    exact (by simpa only [DrawingPoint.heightsAgree, locatedAt, kind] using atGap :
      height (gapRun w j.succ) < height (gapRun w j.castSucc) ∧ _).1
  · intro j kind
    have atGap := (gapAt j.castSucc).2
    have length : points.length = w.length := by simp [points, drawingPoints]
    have atPoint : points[j.val]'(length.symm ▸ j.isLt) = locatedAt x height j := by
      simp [points, drawingPoints]
    change DrawingPoint.heightsAgree _ (points.drop j.val) at atGap
    rw [List.drop_eq_getElem_cons (length.symm ▸ j.isLt), atPoint] at atGap
    exact (by simpa only [DrawingPoint.heightsAgree, locatedAt, kind] using atGap :
      height (gapRun w j.castSucc) < height (gapRun w j.succ) ∧ _).1

private theorem drawingPoint_height_at_gap {points : List DrawingPoint} {height : Nat}
    (agrees : DrawingPoint.heightsAgree height points) (i : Nat) (hi : i ≤ points.length) :
    (height :: (points.filter DrawingPoint.isTurn).map DrawingPoint.nextHeight)[runNumber (points.map DrawingPoint.junction) i]? =
      (height :: points.map DrawingPoint.nextHeight)[i]? := by
  induction points generalizing height i with
  | nil =>
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    rfl
  | cons p rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h := Nat.le_of_succ_le_succ hi
      cases letter : p.junction
      case north | south =>
        simp only [DrawingPoint.heightsAgree, letter] at agrees
        simpa [DrawingPoint.isTurn, letter, toRay, runNumber, agrees.1] using ih agrees.2 i h
      case east | west =>
        simp only [DrawingPoint.heightsAgree, letter] at agrees
        simpa [DrawingPoint.isTurn, letter, toRay, runNumber, List.getElem?_cons_succ] using ih agrees.2 i h

/-- A drawing built from explicit junction points can also be built
with the indexed word coordinates. -/
theorem exists_drawWord_of_drawingPoints {points : List DrawingPoint} {start finish level : Nat}
    (ordered : DrawingPoint.ordered true start finish points)
    (heights : DrawingPoint.heightsAgree level points) :
    let w := points.map DrawingPoint.junction
    ∃ (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      WordDrawingOrder x height ∧ drawWord x height = draw start finish level points := by
  let w := points.map DrawingPoint.junction
  let x (p : WordPoint w) := (start :: points.map DrawingPoint.x ++ [finish])[p.val]?.getD 0
  let height (r : RunIndex w) := (level :: (points.filter DrawingPoint.isTurn).map DrawingPoint.nextHeight)[r.val]?.getD 0
  have first : x 0 = start := rfl
  have last : x (Fin.last (w.length + 1)) = finish := by
    simp [x, w]
  have atZero : height (gapRun w 0) = level := rfl
  have indexed : drawingPoints x height = points := by
    apply List.ext_getElem
    · simp [drawingPoints, w]
    · intro i idx source
      have h : i < w.length := by simpa [w] using source
      let j : Fin w.length := ⟨i, h⟩
      have jEq : (List.finRange w.length)[i]'(by simpa using h) = j := Fin.ext (by simp [j])
      have atX : x (markerPoint j) = points[i].x := by
        change ((start :: points.map DrawingPoint.x ++ [finish])[i + 1]?.getD 0) = _
        rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by simpa using source),
          List.getElem?_map, List.getElem?_eq_getElem source]
        rfl
      have atHeight : height (gapRun w j.succ) = points[i].nextHeight := by
        change ((level :: (points.filter DrawingPoint.isTurn).map DrawingPoint.nextHeight)[runNumber w (i + 1)]?).getD 0 = _
        rw [drawingPoint_height_at_gap heights (i + 1) (Nat.succ_le_of_lt source),
          List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem source]
        rfl
      have atLetter : w[j.val] = points[i].junction := List.getElem_map DrawingPoint.junction
      have atData : (drawingPoints x height)[i] = locatedAt x height j :=
        (List.getElem_map (locatedAt x height)).trans (congrArg (locatedAt x height) jEq)
      rw [atData]
      cases pts : points[i] with
      | mk a b c => simp [locatedAt, atLetter, atX, atHeight, pts]
  refine ⟨x, height, ?_, by rw [drawWord, first, last, atZero, indexed]⟩
  apply WordDrawingOrder.of_drawingPoints
  · rwa [first, last, indexed]
  · rwa [atZero, indexed]

private def DrawingPoint.ofMark (height : Nat) (m : Mark) : DrawingPoint :=
  ⟨if m.2 = .north then .north else .south, m.1, height⟩

private def pointsOfRuns : List Run → List DrawingPoint
  | [] => []
  | r :: rs => r.marks.map (DrawingPoint.ofMark r.height) ++
      (match rs with
      | [] => []
      | s :: _ =>
        [⟨if s.height < r.height then .east else .west, r.finish, s.height⟩]) ++ pointsOfRuns rs

private theorem drawFrom_change_start (a b finish height : Nat) (points : List DrawingPoint) :
    drawFrom a finish height points =
      ({(drawFrom b finish height points).1 with start := a}, (drawFrom b finish height points).2) := by
  cases points with
  | nil => rfl
  | cons p rest => cases h : p.junction <;> simp [drawFrom, h, addMark]

private theorem drawFrom_prepend_marks (start finish height : Nat) (marks : List Mark) (points : List DrawingPoint) :
    drawFrom start finish height (marks.map (DrawingPoint.ofMark height) ++ points) =
      ({(drawFrom start finish height points).1 with
          marks := marks ++ (drawFrom start finish height points).1.marks},
        (drawFrom start finish height points).2) := by
  induction marks generalizing start with
  | nil => rfl
  | cons m rest ih =>
    rcases m with ⟨x, ray⟩
    have moveStart := drawFrom_change_start x start finish height points
    cases ray <;>
      simp [List.map_cons, List.cons_append, drawFrom, DrawingPoint.ofMark, ih, addMark, moveStart, drawFrom_start]

private theorem draw_read_points (r : Run) (rs : List Run)
    (joins : (r :: rs).IsChain fun a b => a.finish = b.start)
    (distinct : ((r :: rs).map Run.height).Nodup) :
    let finish := ((r :: rs).getLast (by simp)).finish
    draw r.start finish r.height (pointsOfRuns (r :: rs)) = r :: rs := by
  induction rs generalizing r with
  | nil =>
    have read := drawFrom_prepend_marks r.start r.finish r.height r.marks []
    simp only [List.append_nil, drawFrom] at read
    simp only [pointsOfRuns, List.append_nil, List.getLast_singleton, draw, read]
  | cons s rs ih =>
    obtain ⟨connected, tail⟩ := List.isChain_cons_cons.mp joins
    have next := ih s tail (List.nodup_cons.mp distinct).2
    let finish := ((s :: rs).getLast (by simp)).finish
    have old : ((r :: s :: rs).getLast (by simp)).finish = finish := by simp [finish]
    rw [old]
    have head : {r with finish := s.start} = r := by
      rw [← connected]
    have pointsEq : pointsOfRuns (r :: s :: rs) = r.marks.map (DrawingPoint.ofMark r.height) ++
        ⟨if s.height < r.height then .east else .west, r.finish, s.height⟩ :: pointsOfRuns (s :: rs) := by
      rw (occs := .pos [1]) [pointsOfRuns]
      simp only [List.append_assoc, List.singleton_append]
    rw [pointsEq]
    dsimp only [draw]
    rw [drawFrom_prepend_marks]
    change draw s.start finish s.height (pointsOfRuns (s :: rs)) = s :: rs at next
    unfold draw at next
    by_cases down : s.height < r.height <;>
      simp only [down, ite_true, ite_false, drawFrom, List.append_nil, connected] <;>
      rw [next, head]

private theorem pointsOfRuns_heights (runs : List Run) (noDuplicates : (runs.map Run.height).Nodup) :
    DrawingPoint.heightsAgree ((runs.head?.map Run.height).getD 0) (pointsOfRuns runs) := by
  have prepend (height : Nat) (marks : List Mark) (points : List DrawingPoint) :
      DrawingPoint.heightsAgree height (marks.map (DrawingPoint.ofMark height) ++ points) ↔
        DrawingPoint.heightsAgree height points := by
    induction marks with
    | nil => rfl
    | cons m rest ih =>
      rcases m with ⟨_, ray⟩
      cases ray <;> simpa [DrawingPoint.ofMark, DrawingPoint.heightsAgree] using ih
  induction runs with
  | nil => trivial
  | cons r rs ih =>
    have other := List.nodup_cons.mp noDuplicates
    have rest := ih other.2
    cases rs with
    | nil =>
      simp only [List.head?_cons, Option.map_some, Option.getD_some, pointsOfRuns, List.append_nil]
      simpa only [List.append_nil] using (prepend r.height r.marks []).mpr trivial
    | cons s rs =>
      have ne : r.height ≠ s.height := fun eq => other.1 (eq.symm ▸ List.mem_cons_self)
      rw [pointsOfRuns, List.append_assoc]
      change DrawingPoint.heightsAgree r.height (r.marks.map (DrawingPoint.ofMark r.height) ++ _)
      apply (prepend _ _ _).mpr
      by_cases down : s.height < r.height
      · simp only [down, ite_true, List.singleton_append, DrawingPoint.heightsAgree]
        exact ⟨trivial, rest⟩
      · simp only [down, ite_false, List.singleton_append, DrawingPoint.heightsAgree]
        exact ⟨lt_of_le_of_ne (Nat.le_of_not_gt down) ne, rest⟩

private theorem isChain_of_forall_zip {α : Type*} {R : α → α → Prop}
    (xs : List α) (allows : ∀ a b, (a, b) ∈ xs.zip xs.tail → R a b) : xs.IsChain R := by
  induction xs with
  | nil => exact List.isChain_nil
  | cons a xs ih =>
    cases xs with
    | nil => exact List.isChain_singleton a
    | cons b rest =>
      exact List.IsChain.cons_cons (allows a b List.mem_cons_self)
        (ih fun _ _ later => allows _ _ (List.mem_cons_of_mem _ later))

private theorem ordered_prepend_marks (dir : Bool) {start stop finish height : Nat}
    {marks : List Mark} {points : List DrawingPoint}
    (chain : (start :: marks.map Prod.fst ++ [stop]).IsChain (horizontal dir))
    (after : ∀ before, horizontal dir before stop → DrawingPoint.ordered dir before finish points) :
    DrawingPoint.ordered dir start finish (marks.map (DrawingPoint.ofMark height) ++ points) := by
  induction marks generalizing start with
  | nil => exact after start (List.isChain_cons_cons.mp chain).1
  | cons m rest ih =>
    have step : (start :: m.1 :: rest.map Prod.fst ++ [stop]).IsChain (horizontal dir) := chain
    obtain ⟨first, tail⟩ := List.isChain_cons_cons.mp step
    rcases m with ⟨p, ray⟩
    cases ray <;>
      simpa [DrawingPoint.ofMark, DrawingPoint.ordered, toRay] using
        And.intro first (ih tail)

private theorem pointsOfRuns_ordered (r : Run) (rest : List Run)
    (joins : (r :: rest).IsChain fun a b => a.finish = b.start ∧ a.forward ≠ b.forward)
    (ordered : ∀ s ∈ r :: rest, s.wellOrdered = true) :
    DrawingPoint.ordered r.forward r.start ((r :: rest).getLast (by simp)).finish (pointsOfRuns (r :: rest)) := by
  induction rest generalizing r with
  | nil =>
    have h := List.all_eq_true.mp (ordered r List.mem_cons_self)
    have chain : r.points.IsChain (horizontal r.forward) :=
      isChain_of_forall_zip _ (fun a b member => by simpa [horizontal, Bool.cond_eq_ite] using h (a, b) member)
    simp only [List.getLast_singleton, pointsOfRuns, List.append_nil]
    simpa only [List.append_nil] using
      (ordered_prepend_marks (height := r.height) (points := []) r.forward chain (fun _ ab => ab))
  | cons s rest ih =>
    obtain ⟨⟨connected, different⟩, tail⟩ := List.isChain_cons_cons.mp joins
    let finish := ((s :: rest).getLast (by simp)).finish
    have old : ((r :: s :: rest).getLast (by simp)).finish = finish := by simp [finish]
    rw [old]
    have h := List.all_eq_true.mp (ordered r List.mem_cons_self)
    have chain : r.points.IsChain (horizontal r.forward) :=
      isChain_of_forall_zip _ (fun a b member => by simpa [horizontal, Bool.cond_eq_ite] using h (a, b) member)
    have next := ih s tail (fun t tm => ordered t (List.mem_cons_of_mem _ tm))
    have direction : (!r.forward) = s.forward := by
      cases hr : r.forward <;> cases hs : s.forward <;> simp_all
    have reads : pointsOfRuns (r :: s :: rest) = r.marks.map (DrawingPoint.ofMark r.height) ++
        ⟨if s.height < r.height then .east else .west, r.finish, s.height⟩ :: pointsOfRuns (s :: rest) := by
      rw (occs := .pos [1]) [pointsOfRuns]
      simp only [List.append_assoc, List.singleton_append]
    rw [reads]
    refine ordered_prepend_marks r.forward chain (fun before ab => ?_)
    have later : DrawingPoint.ordered (!r.forward) r.finish finish (pointsOfRuns (s :: rest)) := by
      rw [direction, connected]
      exact next
    by_cases down : s.height < r.height <;>
      simp only [down, ite_true, ite_false, DrawingPoint.ordered, toRay, Option.isSome_none,
        Bool.false_eq_true] <;> exact ⟨ab, later⟩

/-- A checked run diagram is recovered by assigning coordinates and
heights to the indices of the word it reads. -/
theorem exists_drawWord_of_check {runs : List Run} (checked : check runs = true) :
    ∃ (x : WordPoint (word runs) → Nat) (height : RunIndex (word runs) → Nat),
      WordDrawingOrder x height ∧ drawWord x height = runs := by
  cases runs with
  | nil => cases checked
  | cons r rs =>
    have connected : (r :: rs).IsChain (fun a b => a.finish = b.start ∧ a.forward ≠ b.forward) :=
      isChain_of_forall_zip _ (fun a b member => by
        have h := joins_of_check checked member
        simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
        exact h.1)
    have distinct := heights_nodup_of_check checked
    let points := pointsOfRuns (r :: rs)
    have heights : DrawingPoint.heightsAgree r.height points := pointsOfRuns_heights (r :: rs) distinct
    let finish := ((r :: rs).getLast (by simp)).finish
    have forward : r.forward = true := by
      have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
      simp only [simpleCenterline, Bool.and_eq_true] at center
      exact center.1.1.1.1.1.2
    have ordered : DrawingPoint.ordered true r.start finish points := by
      rw [← forward]
      exact pointsOfRuns_ordered r rs connected (List.all_eq_true.mp (ordered_of_check checked))
    have reconstruct := draw_read_points r rs (connected.imp (fun {_ _} h => h.1)) distinct
    change draw r.start finish r.height points = r :: rs at reconstruct
    have reads := word_draw (start := r.start) (finish := finish) heights
    rw [reconstruct] at reads
    have indexed := exists_drawWord_of_drawingPoints ordered heights
    dsimp only at indexed
    rw [reconstruct] at indexed
    exact reads.symm ▸ indexed

/-- The run heights are the initial height followed by the heights at
the turns, in traversal order. -/
theorem draw_heights (start finish height : Nat) (points : List DrawingPoint) :
    (draw start finish height points).map Run.height =
      height :: ((points.filter DrawingPoint.isTurn).map DrawingPoint.nextHeight) := by
  induction points generalizing start height with
  | nil => rfl
  | cons p rest ih =>
    cases h : p.junction
    all_goals
      have next := @ih p.x
      simp only [draw, List.map_cons, drawFrom_height] at next
      simp [draw, drawFrom, h, DrawingPoint.isTurn, toRay, addMark, next]

private theorem draw_finishes (start finish height : Nat) (points : List DrawingPoint) :
    (draw start finish height points).map Run.finish =
      (points.filter DrawingPoint.isTurn).map DrawingPoint.x ++ [finish] := by
  induction points generalizing start height with
  | nil => rfl
  | cons p rest ih =>
    cases h : p.junction
    all_goals
      have next := @ih p.x
      simp only [draw, List.map_cons] at next
      simp [draw, drawFrom, h, DrawingPoint.isTurn, toRay, addMark]
      exact next _

private theorem draw_starts (start finish height : Nat) (points : List DrawingPoint) :
    (draw start finish height points).map Run.start =
      start :: ((points.filter DrawingPoint.isTurn).map DrawingPoint.x) := by
  induction points generalizing start height with
  | nil => rfl
  | cons p rest ih =>
    have restStarts := @ih p.x
    simp only [draw, List.map_cons, drawFrom_start, List.cons.injEq, true_and] at restStarts
    cases h : p.junction <;> simp [draw, drawFrom, h, DrawingPoint.isTurn, toRay, addMark, restStarts]

/-- The stations occur at the endpoint and turn coordinates supplied
to the constructor. -/
theorem draw_stations (start finish height : Nat) (points : List DrawingPoint) :
    stationAbscissas (draw start finish height points) =
      start :: ((points.filter DrawingPoint.isTurn).map DrawingPoint.x ++ [finish]) := by
  rw [stationAbscissas, draw_finishes]
  simp [draw]

/-- Every mark is taken verbatim from the supplied N/S junction. -/
theorem draw_marks (start finish height : Nat) (points : List DrawingPoint) :
    (draw start finish height points).flatMap Run.marks =
      points.filterMap (fun p => (toRay p.junction).map (p.x, ·)) := by
  induction points generalizing start height with
  | nil => rfl
  | cons p rest ih =>
    cases h : p.junction
    all_goals
      have next := @ih p.x
      simp only [draw, List.flatMap_cons] at next
      simp [draw, drawFrom, h, toRay, addMark]
      exact next _

private theorem forall_zip_of_isChain {α : Type*} {r : α → α → Prop} {xs : List α}
    (chain : xs.IsChain r) :
    ∀ p ∈ xs.zip xs.tail, r p.1 p.2 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      simp only [List.isChain_cons_cons] at chain
      intro pair mem
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at mem
      rcases mem with rfl | later
      · exact chain.1
      · exact ih chain.2 pair later

private theorem Run.wellOrdered_of_points_chain {r : Run}
    (chain : r.points.IsChain (horizontal r.forward)) : r.wellOrdered = true := by
  rw [Run.wellOrdered, List.all_eq_true]
  intro p mem
  have order := forall_zip_of_isChain chain p mem
  cases dir : r.forward <;> simpa [horizontal, dir] using order

/-- The input inequalities guarantee the initial direction, internal
run ordering, and the meeting and reversal at each connector. -/
theorem drawWord_localGeometry_of_order {w : List Junction}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat} (order : WordDrawingOrder x height) :
    let runs := drawWord x height
    (runs.head?.map Run.forward).getD false = true ∧
    (∀ r ∈ runs, r.wellOrdered = true) ∧
    (∀ pair ∈ runs.zip runs.tail, pair.1.finish = pair.2.start ∧ pair.1.forward ≠ pair.2.forward) := by
  obtain ⟨first, ordered, links⟩ := draw_shape (drawingPoints_ordered order).1
  exact ⟨first, fun r hr => r.wellOrdered_of_points_chain (ordered r hr), forall_zip_of_isChain links⟩

theorem drawWord_localGeometry {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ a b, Horizontal.Before t a b → x a < x b)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b) :
    let runs := drawWord x height
    (runs.head?.map Run.forward).getD false = true ∧
    (∀ r ∈ runs, r.wellOrdered = true) ∧
    (∀ pair ∈ runs.zip runs.tail, pair.1.finish = pair.2.start ∧ pair.1.forward ≠ pair.2.forward) :=
  drawWord_localGeometry_of_order (WordDrawingOrder.ofTree xOrder heightOrder)

/-- The E/W indices in the original word. -/
def turnIndices (w : List Junction) : List (Fin w.length) :=
  (List.finRange w.length).filter fun j => !(toRay w[j.val]).isSome

private theorem turnIndex_isTurn {w : List Junction} {j : Fin w.length} (mem : j ∈ turnIndices w) :
    (toRay w[j.val]).isSome = false := by
  simpa using (List.mem_filter.mp mem).2

/-- The word-point indices for the stations of the constructed drawing. -/
def stationIndices (w : List Junction) : List (WordPoint w) :=
  0 :: ((turnIndices w).map markerPoint ++ [Fin.last (w.length + 1)])

theorem drawWord_stations {w : List Junction} (x : WordPoint w → Nat) (height : RunIndex w → Nat) :
    stationAbscissas (drawWord x height) = (stationIndices w).map x := by
  simp [drawWord, draw_stations, drawingPoints, DrawingPoint.isTurn, locatedAt, turnIndices, stationIndices,
    List.filter_map, List.map_map, Function.comp_def]

private theorem turnIndices_ordered (w : List Junction) : (turnIndices w).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange w.length).filter _

private theorem stationIndices_ordered (w : List Junction) : (stationIndices w).Pairwise (· < ·) := by
  unfold stationIndices
  rw [List.pairwise_cons, List.pairwise_append]
  have pos (j : Fin w.length) : 0 < markerPoint j := by
    change 0 < j.val + 1
    omega
  have beforeFinish (j : Fin w.length) : markerPoint j < Fin.last (w.length + 1) := by
    change j.val + 1 < w.length + 1
    exact Nat.succ_lt_succ j.isLt
  refine ⟨?_, (turnIndices_ordered w).map markerPoint (fun _ _ lt => Nat.succ_lt_succ lt), by simp, ?_⟩
  · intro a mem
    rcases List.mem_append.mp mem with turn | last
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp turn
      exact pos j
    · rw [List.mem_singleton.mp last]
      change 0 < w.length + 1
      omega
  · intro a aTurn b bLast
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp aTurn
    rw [List.mem_singleton.mp bLast]
    exact beforeFinish j

private theorem stationIndices_isStation {w : List Junction} {s : WordPoint w}
    (mem : s ∈ stationIndices w) : IsStation w s := by
  rcases List.mem_cons.mp mem with rfl | rest
  · exact Or.inl rfl
  rcases List.mem_append.mp rest with turn | finish
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp turn
    have kind := turnIndex_isTurn hj
    have index : (markerPoint j).val - 1 = j.val := by simp [markerPoint]
    rw [IsStation, index, List.getElem?_eq_getElem j.isLt]
    cases h : w[j.val] <;> simp [h, toRay] at kind ⊢
  · exact Or.inr (Or.inl (congrArg Fin.val (List.mem_singleton.mp finish)))

theorem mem_stationIndices_iff {w : List Junction} {s : WordPoint w} :
    s ∈ stationIndices w ↔ IsStation w s := by
  refine ⟨stationIndices_isStation, ?_⟩
  rintro (rfl | final | east | west)
  · simp [stationIndices]
  · have eq : s = Fin.last (w.length + 1) := Fin.ext final
    simp [stationIndices, eq]
  all_goals
    have turn : w[s.val - 1]? = some .east ∨ w[s.val - 1]? = some .west := by
      first | exact Or.inl ‹_› | exact Or.inr ‹_›
    by_cases zero : s.val = 0
    · have eq : s = 0 := Fin.ext zero
      simp [stationIndices, eq]
    have bound : s.val - 1 < w.length := by
      rcases turn with h | h <;> exact (List.getElem?_eq_some_iff.mp h).choose
    let j : Fin w.length := ⟨s.val - 1, bound⟩
    have eq : markerPoint j = s := Fin.ext (by dsimp [markerPoint, j]; omega)
    rw [List.getElem?_eq_getElem bound, Option.some.injEq, Option.some.injEq] at turn
    have jTurn : j ∈ turnIndices w := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_finRange _, by rcases turn with h | h <;> simp [j, h, toRay]⟩
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (eq ▸ List.mem_map_of_mem jTurn))

private def startGaps (w : List Junction) : List (Fin (w.length + 1)) :=
  0 :: (turnIndices w).map Fin.succ

private theorem cast_startGaps (w : List Junction) :
    (startGaps w).map Fin.castSucc = (stationIndices w).dropLast := by
  change (startGaps w).map Fin.castSucc =
    ((0 :: (turnIndices w).map markerPoint) ++ [Fin.last (w.length + 1)]).dropLast
  rw [List.dropLast_concat]
  simp [startGaps, List.map_map, Function.comp_def]
  intro a _
  rfl

private theorem drawWord_starts_of_gaps {w : List Junction} (x : WordPoint w → Nat)
    (height : RunIndex w → Nat) :
    (drawWord x height).map Run.start = (startGaps w).map (fun g => x g.castSucc) := by
  simp [drawWord, draw_starts, drawingPoints, DrawingPoint.isTurn, locatedAt, startGaps, markerPoint,
    turnIndices, List.filter_map, List.map_map, Function.comp_def]

private theorem drawWord_finishes_of_stations {w : List Junction} (x : WordPoint w → Nat)
    (height : RunIndex w → Nat) :
    (drawWord x height).map Run.finish = (stationIndices w).tail.map x := by
  simp [drawWord, draw_finishes, drawingPoints, DrawingPoint.isTurn, locatedAt, turnIndices, stationIndices,
    List.filter_map, List.map_map, Function.comp_def]

/-- Every E or W junction gives a connector at its indexed abscissa. -/
theorem drawWord_turn_pair {w : List Junction} (x : WordPoint w → Nat)
    (height : RunIndex w → Nat) (j : Fin w.length) (turn : (toRay w[j.val]).isSome = false) :
    ∃ pair ∈ (drawWord x height).zip (drawWord x height).tail, pair.1.finish = x (markerPoint j) := by
  let runs := drawWord x height
  let turns := turnIndices w
  have hj : j ∈ turns := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [turn]⟩
  obtain ⟨i, hi, atJ⟩ := List.mem_iff_getElem.mp hj
  have finishes : runs.map Run.finish = (turns.map (fun k => x (markerPoint k))) ++ [x (Fin.last (w.length + 1))] := by
    simpa [stationIndices, turns, List.map_map, Function.comp_def] using drawWord_finishes_of_stations x height
  have length : runs.length = turns.length + 1 := by simpa using congrArg List.length finishes
  have here : i < runs.length := by omega
  have next : i + 1 < runs.length := by omega
  have zipIndex : i < (runs.zip runs.tail).length := by simp [List.length_zip, List.length_tail]; omega
  refine ⟨(runs[i], runs[i + 1]), List.mem_iff_getElem.mpr ⟨i, zipIndex, ?_⟩, ?_⟩
  · simp only [List.getElem_zip, List.getElem_tail]
    rfl
  · have found := congrArg (fun xs : List Nat => xs[i]?) finishes
    have before : i < (turns.map (fun k => x (markerPoint k))).length := by simpa using hi
    simpa only [List.getElem?_append_left before, List.getElem?_map, List.getElem?_eq_getElem here,
      List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq, atJ] using found

private theorem drawWord_heights_of_gaps {w : List Junction} (x : WordPoint w → Nat)
    (height : RunIndex w → Nat) :
    (drawWord x height).map Run.height = (startGaps w).map (fun g => height (gapRun w g)) := by
  simp [drawWord, draw_heights, drawingPoints, DrawingPoint.isTurn, locatedAt, startGaps, turnIndices,
    List.filter_map, List.map_map, Function.comp_def]

private theorem no_station_between_neighbors {w : List Junction} {i : Nat}
    (next : i + 1 < (stationIndices w).length) {s : WordPoint w}
    (left : (stationIndices w)[i] < s) (right : s < (stationIndices w)[i + 1]) :
    ¬ IsStation w s := by
  intro station
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp (mem_stationIndices_iff.mpr station)
  have order := List.pairwise_iff_getElem.mp (stationIndices_ordered w)
  rcases lt_trichotomy k i with before | same | after
  · exact (not_lt_of_gt (eq ▸ order k i hk (by omega) before)) left
  · subst k
    exact left.ne eq
  · by_cases immediate : i + 1 = k
    · exact right.ne (immediate ▸ eq.symm)
    · exact (not_lt_of_gt (eq ▸ order (i + 1) k next hk (by omega))) right

private theorem starts_before_finish {w : List Junction} {i : Nat}
    (next : i + 1 < (stationIndices w).length)
    (g : Fin (w.length + 1)) (start : g.castSucc = (stationIndices w)[i]) :
    firstRunGap g = g ∧ (lastRunGap g).succ = (stationIndices w)[i + 1] := by
  let s := (stationIndices w)[i]
  let u := (stationIndices w)[i + 1]
  have ordered : s < u := List.pairwise_iff_getElem.mp (stationIndices_ordered w) i (i + 1) (by omega) next (by omega)
  have stationS : IsStation w s := mem_stationIndices_iff.mp (List.getElem_mem _)
  have stationU : IsStation w u := mem_stationIndices_iff.mp (List.getElem_mem next)
  obtain ⟨before, after⟩ := gap_in_run (g := g) rfl
  have span := congrArg Fin.val (lastRunGap_same g).symm
  have boundStart : s.val = g.val := (congrArg Fin.val start).symm
  change (firstRunGap g).val ≤ g.val at before
  change g.val ≤ (lastRunGap g).val at after
  constructor
  · apply Fin.ext
    by_contra ne
    have same := congrArg Fin.val (firstRunGap_same g)
    exact no_station_inside_run same (by omega) (by omega) stationS
  · rcases lt_trichotomy (lastRunGap g).succ u with early | same | late
    · have strict : s < (lastRunGap g).succ := by
        change s.val < (lastRunGap g).val + 1
        omega
      exact (no_station_between_neighbors next strict early (lastRunGap_isStation g)).elim
    · exact same
    · have inside : u.val ≤ (lastRunGap g).val := by
        change u.val < (lastRunGap g).val + 1 at late
        omega
      exact (no_station_inside_run span (by rwa [← boundStart]) inside stationU).elim

/-- Each drawn run has the height and the two scanned endpoints of its
word run. The endpoints are consecutive stations in traversal order. -/
theorem drawWord_run_endpoints {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    {r : Run} (mem : r ∈ drawWord x height) :
    ∃ g : Fin (w.length + 1), r.height = height (gapRun w g) ∧
      r.start = x (firstRunGap g).castSucc ∧ r.finish = x (lastRunGap g).succ := by
  let runs := drawWord x height
  obtain ⟨i, hi, same⟩ := List.mem_iff_getElem.mp mem
  have starts := drawWord_starts_of_gaps x height
  have finishes := drawWord_finishes_of_stations x height
  have heights := drawWord_heights_of_gaps x height
  have gapsLen : runs.length = (startGaps w).length := by
    simpa only [List.length_map] using congrArg List.length starts
  have finishLen : runs.length = (stationIndices w).length - 1 := by
    simpa only [List.length_map, List.length_tail] using congrArg List.length finishes
  have gapBound : i < (startGaps w).length := gapsLen ▸ hi
  have nextBound : i + 1 < (stationIndices w).length := by omega
  let g := (startGaps w)[i]
  have startEq : g.castSucc = (stationIndices w)[i] := by
    have atIndex := congrArg (fun l : List (WordPoint w) => l[i]?) (cast_startGaps w)
    have dropBound : i < (stationIndices w).dropLast.length := by simp [List.length_dropLast]; omega
    simpa only [List.getElem?_map, List.getElem?_eq_getElem gapBound, List.getElem?_eq_getElem dropBound,
      List.getElem_dropLast, Option.map_some, Option.some.injEq, g] using atIndex
  obtain ⟨first, last⟩ := starts_before_finish nextBound g startEq
  have startAt := congrArg (fun l : List Nat => l[i]?) starts
  have finishAt := congrArg (fun l : List Nat => l[i]?) finishes
  have heightAt := congrArg (fun l : List Nat => l[i]?) heights
  have tailBound : i < (stationIndices w).tail.length := by simp [List.length_tail]; omega
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem gapBound,
    List.getElem?_eq_getElem tailBound, List.getElem_tail, Option.map_some, Option.some.injEq, same]
      at startAt finishAt heightAt
  exact ⟨g, heightAt, by simpa only [first] using startAt, last.symm ▸ finishAt⟩

/-- At a horizontally extreme final station, all earlier runs lie strictly
on the approach side of the final run's endpoint. -/
theorem drawWord_earlier_runs_of_extreme_finish {w : List Junction} {x : WordPoint w → Nat}
    {height : RunIndex w → Nat} {past : List Run} {r : Run}
    (drawing : drawWord x height = past ++ [r])
    (extreme : (∀ p : WordPoint w, p ≠ Fin.last (w.length + 1) → x p < x (Fin.last (w.length + 1))) ∨
      (∀ p : WordPoint w, p ≠ Fin.last (w.length + 1) → x (Fin.last (w.length + 1)) < x p)) :
    ∀ s ∈ past, if r.forward then s.right < r.finish else r.finish < s.left := by
  let endpoint : WordPoint w := Fin.last (w.length + 1)
  have finishes : past.map Run.finish ++ [r.finish] =
      (turnIndices w).map (fun j => x (markerPoint j)) ++ [x endpoint] := by
    simpa [drawing, stationIndices, endpoint, List.map_map, Function.comp_def] using
      drawWord_finishes_of_stations x height
  obtain ⟨earlier, endEq⟩ := List.append_inj' finishes (by simp [congrArg List.length finishes])
  have finish : r.finish = x endpoint := List.singleton_inj.mp endEq
  have starts (s : Run) (mem : s ∈ drawWord x height) : ∃ p, p ≠ endpoint ∧ s.start = x p := by
    obtain ⟨g, _, start, _⟩ := drawWord_run_endpoints mem
    exact ⟨(firstRunGap g).castSucc, Fin.ne_of_lt (by
      change (firstRunGap g).val < w.length + 1
      exact (firstRunGap g).isLt), start⟩
  obtain ⟨p, hp, start⟩ := starts r (by simp [drawing])
  intro s sm
  obtain ⟨a, ha, startS⟩ := starts s (by simp [drawing, sm])
  have member : s.finish ∈ (turnIndices w).map (fun j => x (markerPoint j)) :=
    earlier ▸ List.mem_map_of_mem sm
  obtain ⟨j, _, hj⟩ := List.mem_map.mp member
  have hj' : markerPoint j ≠ endpoint := Fin.ne_of_lt (Nat.succ_lt_succ j.isLt)
  rcases extreme with upper | lower
  · have dir : r.forward = true := decide_eq_true (by rw [start, finish]; exact upper p hp)
    simpa [dir, Run.right, startS, ← hj, finish] using
      (max_lt_iff.mpr ⟨upper a ha, upper (markerPoint j) hj'⟩)
  · have dir : r.forward = false :=
      decide_eq_false (by rw [start, finish]; exact (lower p hp).asymm)
    simpa [dir, Run.left, startS, ← hj, finish] using
      (lt_min_iff.mpr ⟨lower a ha, lower (markerPoint j) hj'⟩)

/-- Under the horizontal inequalities a drawn run's physical span
is the interval between the corresponding left and right stations. -/
theorem drawWord_run_span_of_gaps {w : List Junction}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : ∀ g, x (gapLeft w g) < x (gapRight w g))
    {r : Run} (mem : r ∈ drawWord x height) :
    ∃ g : Fin (w.length + 1), r.height = height (gapRun w g) ∧
      r.left = x (runLeftPoint g).val ∧ r.right = x (runRightPoint g).val := by
  obtain ⟨g, heightEq, start, finish⟩ := drawWord_run_endpoints mem
  have ordered := runEndpoints_ordered_of_gaps order g
  refine ⟨g, heightEq, ?_, ?_⟩
  all_goals
    cases dir : goingRight w g.val <;>
      simp only [runLeftPoint, runRightPoint, dir, Bool.false_eq_true, ite_false, ite_true] at ordered ⊢
  · simp [Run.left, start, finish, min_eq_right ordered.le]
  · simp [Run.left, start, finish, min_eq_left ordered.le]
  · simp [Run.right, start, finish, max_eq_left ordered.le]
  · simp [Run.right, start, finish, max_eq_right ordered.le]

theorem drawWord_run_span {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {r : Run} (mem : r ∈ drawWord x height) :
    ∃ g : Fin (w.length + 1), r.height = height (gapRun w g) ∧
      r.left = x (runLeftPoint g).val ∧ r.right = x (runRightPoint g).val :=
  drawWord_run_span_of_gaps (fun g => order _ _ (.gap g)) mem

private theorem firstRunGap_mem_startGaps {w : List Junction} (g : Fin (w.length + 1)) :
    firstRunGap g ∈ startGaps w := by
  have startMem : (firstRunGap g).castSucc ∈ stationIndices w :=
    mem_stationIndices_iff.mpr (firstRunGap_isStation g)
  have starts : stationIndices w = (startGaps w).map Fin.castSucc ++ [Fin.last (w.length + 1)] := by
    simp [stationIndices, startGaps, markerPoint, List.map_map, Function.comp_def]
  rw [starts] at startMem
  rcases List.mem_append.mp startMem with before | last
  · obtain ⟨a, mem, eq⟩ := List.mem_map.mp before
    have values := congrArg Fin.val eq
    have same : a = firstRunGap g := Fin.ext values
    exact same ▸ mem
  · have value := congrArg Fin.val (List.mem_singleton.mp last)
    have := (firstRunGap g).isLt
    simp only [Fin.val_castSucc, Fin.val_last] at value
    omega

/-- A checked indexed drawing assigns different heights to different runs. -/
theorem drawWord_height_injective_of_check {w : List Junction} {x : WordPoint w → Nat}
    {height : RunIndex w → Nat} (checked : check (drawWord x height) = true) :
    Function.Injective height := by
  intro a b same
  obtain ⟨p, hp⟩ := gapRun_surjective w a
  obtain ⟨q, hq⟩ := gapRun_surjective w b
  have unique := heights_nodup_of_check checked
  rw [drawWord_heights_of_gaps] at unique
  have equal : height (gapRun w (firstRunGap p)) = height (gapRun w (firstRunGap q)) := by
    rw [firstRunGap_same, firstRunGap_same, hp, hq]
    exact same
  have starts := List.inj_on_of_nodup_map unique (firstRunGap_mem_startGaps p) (firstRunGap_mem_startGaps q) equal
  rw [← hp, ← hq, ← firstRunGap_same p, ← firstRunGap_same q, starts]

/-- Every word run appears in the drawing with the assigned height and
the coordinates of its endpoints. -/
theorem drawWord_run_of_gap_of_order {w : List Junction}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : ∀ g, x (gapLeft w g) < x (gapRight w g))
    (injective : Function.Injective height) (g : Fin (w.length + 1)) :
    ∃ r ∈ drawWord x height, r.height = height (gapRun w g) ∧
      r.left = x (runLeftPoint g).val ∧ r.right = x (runRightPoint g).val := by
  have sinceFirst := firstRunGap_mem_startGaps g
  have drawn : height (gapRun w g) ∈ (drawWord x height).map Run.height := by
    rw [drawWord_heights_of_gaps]
    exact List.mem_map.mpr ⟨_, sinceFirst, congrArg height (firstRunGap_same g)⟩
  obtain ⟨r, mem, eq⟩ := List.mem_map.mp drawn
  obtain ⟨other, h, lo, hi⟩ := drawWord_run_span_of_gaps order mem
  obtain ⟨leftEq, rightEq⟩ := run_endpoints_eq (injective (h.symm.trans eq))
  exact ⟨r, mem, eq, lo.trans (congrArg (fun s => x s.val) leftEq),
    hi.trans (congrArg (fun s => x s.val) rightEq)⟩

theorem drawWord_run_of_gap {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    (injective : Function.Injective height) (g : Fin (w.length + 1)) :
    ∃ r ∈ drawWord x height, r.height = height (gapRun w g) ∧
      r.left = x (runLeftPoint g).val ∧ r.right = x (runRightPoint g).val :=
  drawWord_run_of_gap_of_order (fun g => order _ _ (.gap g)) injective g

/-- Injective run heights give distinct heights in the assembled list.
The index increases strictly after every E/W letter. -/
theorem drawWord_heights_nodup {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (injective : Function.Injective height) : ((drawWord x height).map Run.height).Nodup := by
  rw [drawWord, draw_heights]
  have step {j : Fin w.length} (hj : j ∈ turnIndices w) :
      (gapRun w j.succ).val = runNumber w j.val + 1 := by
    exact (runNumber_step j.isLt).trans (by simp [turnIndex_isTurn hj])
  change (height (gapRun w 0) :: ((drawingPoints x height).filter DrawingPoint.isTurn).map
    DrawingPoint.nextHeight).Nodup
  have heights : (((drawingPoints x height).filter DrawingPoint.isTurn).map DrawingPoint.nextHeight) =
      (turnIndices w).map (fun j => height (gapRun w j.succ)) := by
    simp [drawingPoints, DrawingPoint.isTurn, locatedAt, turnIndices, List.filter_map, List.map_map,
      Function.comp_def]
  rw [heights, List.nodup_cons]
  constructor
  · intro mem
    obtain ⟨j, hj, same⟩ := List.mem_map.mp mem
    have equal := congrArg Fin.val (injective same)
    change (gapRun w j.succ).val = 0 at equal
    rw [step hj] at equal
    omega
  · rw [List.Nodup, List.pairwise_map]
    apply (turnIndices_ordered w).imp_of_mem
    intro a b _ hb ab same
    have earlier : runNumber w a.succ.val ≤ runNumber w b.val := runNumber_mono w ab
    have equal := congrArg Fin.val (injective same)
    change (gapRun w a.succ).val = (gapRun w b.succ).val at equal
    rw [step hb] at equal
    change (gapRun w a.succ).val ≤ runNumber w b.val at earlier
    omega

/-- A turn connector cannot cross any run strictly between its incident
runs in height. -/
def ConnectorsClear (runs : List Run) : Prop :=
  ∀ pair ∈ runs.zip runs.tail, ∀ r ∈ runs,
    min pair.1.height pair.2.height < r.height →
    r.height < max pair.1.height pair.2.height →
    r.covers pair.1.finish = false

/-- With distinct run heights and stations separated from other word
points, the tree's coordinate inequalities reduce the simple-centerline
check to the clearance of the vertical connectors. -/
theorem simpleCenterline_drawWord_iff_of_order {w : List Junction}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    (injectiveHeight : Function.Injective height)
    (separateStations : ∀ {a b}, IsStation w a → x a = x b → a = b) :
    simpleCenterline (drawWord x height) = true ↔ ConnectorsClear (drawWord x height) := by
  let runs := drawWord x height
  obtain ⟨first, wellOrdered, consecutive⟩ := drawWord_localGeometry_of_order order
  have nonempty : runs.isEmpty = false := rfl
  change (runs.head?.map Run.forward).getD false = true at first
  change ∀ r ∈ runs, r.wellOrdered = true at wellOrdered
  have heightUnique : (runs.map Run.height).Nodup := drawWord_heights_nodup (x := x) injectiveHeight
  have stations : (stationAbscissas runs).Nodup := by
    rw [drawWord_stations, List.Nodup, List.pairwise_map]
    apply (stationIndices_ordered w).imp_of_mem
    intro a b ha _ lt eq
    exact lt.ne (separateStations (stationIndices_isStation ha) eq)
  have marksClear : ∀ r ∈ runs, ∀ mark ∈ r.marks, (stationAbscissas runs).contains mark.1 = false := by
    intro r hr mark hm
    have member : mark ∈ runs.flatMap Run.marks := List.mem_flatMap.mpr ⟨r, hr, hm⟩
    change mark ∈ (drawWord x height).flatMap Run.marks at member
    rw [drawWord, draw_marks] at member
    change mark ∈ (drawingPoints x height).filterMap (fun p => (toRay p.junction).map (p.x, ·)) at member
    obtain ⟨p, hp, markEq⟩ := List.mem_filterMap.mp member
    change p ∈ (List.finRange w.length).map (locatedAt x height) at hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    cases ray : toRay w[j.val] with
    | none => simp [locatedAt, ray] at markEq
    | some color =>
      simp only [locatedAt, ray, Option.map_some, Option.some.injEq] at markEq
      change (stationAbscissas (drawWord x height)).contains mark.1 = false
      rw [← markEq, drawWord_stations, Bool.eq_false_iff]
      intro contains
      obtain ⟨s, hs, same⟩ := List.mem_map.mp (List.contains_iff_mem.mp contains)
      have equal := separateStations (stationIndices_isStation hs) same
      exact markerPoint_not_station (by simp [ray]) (equal ▸ stationIndices_isStation hs)
  have joinCheck (pair : Run × Run) (mem : pair ∈ runs.zip runs.tail) :
      joins runs pair.1 pair.2 = true ↔
        ∀ r ∈ runs, min pair.1.height pair.2.height < r.height →
          r.height < max pair.1.height pair.2.height → r.covers pair.1.finish = false := by
    obtain ⟨meet, reverse⟩ := consecutive pair mem
    simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, meet, true_and,
      List.all_eq_true, Bool.not_eq_true_eq_eq_false, Bool.and_eq_false_imp, decide_eq_true_eq, and_imp]
    exact and_iff_right reverse
  change simpleCenterline runs = true ↔ ConnectorsClear runs
  simp only [simpleCenterline, ConnectorsClear, nonempty, Bool.not_false, first, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, heightUnique, stations, List.all_eq_true,
    Bool.not_eq_true_eq_eq_false, and_true]
  constructor
  · rintro ⟨⟨_, joined⟩, _⟩ pair mem
    exact (joinCheck pair mem).mp (joined pair mem)
  · intro clear
    exact ⟨⟨wellOrdered, fun pair mem => (joinCheck pair mem).mpr (clear pair mem)⟩, marksClear⟩

theorem simpleCenterline_drawWord_iff {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ a b, Horizontal.Before t a b → x a < x b)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    (injectiveHeight : Function.Injective height)
    (separateStations : ∀ {a b}, IsStation w a → x a = x b → a = b) :
    simpleCenterline (drawWord x height) = true ↔ ConnectorsClear (drawWord x height) :=
  simpleCenterline_drawWord_iff_of_order (WordDrawingOrder.ofTree xOrder heightOrder) injectiveHeight separateStations

/-- A mark in the drawing is assigned to its specified height, also
when the run has been split from another by a turn. -/
theorem draw_markHeights {start finish height : Nat} {points : List DrawingPoint}
    (agree : DrawingPoint.heightsAgree height points) :
    (draw start finish height points).flatMap (fun r => r.marks.map (r.height, ·)) =
      points.filterMap (fun p => (toRay p.junction).map (fun ray => (p.nextHeight, p.x, ray))) := by
  induction points generalizing start height with
  | nil => rfl
  | cons p rest ih =>
    cases h : p.junction
    all_goals simp only [DrawingPoint.heightsAgree, h] at agree
    all_goals
      have next := ih (start := p.x) agree.2
      simp only [draw, List.flatMap_cons] at next
      simp [draw, drawFrom, h, toRay, addMark, agree.1]
      simpa [toRay] using next

/-- A word ray occurs at its word-point coordinate on the specified
run height of the constructed drawing. -/
theorem drawWord_mark_of_order {w : List Junction}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    {j : Fin w.length} {color : Ray} (ray : toRay w[j.val] = some color) :
    ∃ r ∈ drawWord x height, r.height = height (gapRun w j.castSucc) ∧
      (x (markerPoint j), color) ∈ r.marks := by
  have sameRun : gapRun w j.succ = gapRun w j.castSucc := by
    apply Fin.ext
    change runNumber w (j.val + 1) = runNumber w j.val
    have step := runNumber_step (word := w) j.isLt
    simpa [ray] using step
  have belongs : (height (gapRun w j.succ), x (markerPoint j), color) ∈
      (drawWord x height).flatMap (fun r => r.marks.map (r.height, ·)) := by
    rw [drawWord, draw_markHeights (drawingPoints_ordered order).2]
    exact List.mem_filterMap.mpr
      ⟨locatedAt x height j, List.mem_map_of_mem (List.mem_finRange j), by simp [locatedAt, ray]⟩
  obtain ⟨r, hr, marked⟩ := List.mem_flatMap.mp belongs
  obtain ⟨m, hm, eq⟩ := List.mem_map.mp marked
  have ⟨h, point⟩ := Prod.mk.inj eq
  exact ⟨r, hr, h.trans (congrArg height sameRun), point ▸ hm⟩

theorem drawWord_mark {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ a b, Horizontal.Before t a b → x a < x b)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    {j : Fin w.length} {color : Ray} (ray : toRay w[j.val] = some color) :
    ∃ r ∈ drawWord x height, r.height = height (gapRun w j.castSucc) ∧
      (x (markerPoint j), color) ∈ r.marks :=
  drawWord_mark_of_order (WordDrawingOrder.ofTree xOrder heightOrder) ray

/-- Each drawn mark has a word ray on the corresponding run. -/
theorem drawWord_mark_origin_of_order {w : List Junction}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    {r : Run} (mem : r ∈ drawWord x height) {mark : Mark} (marked : mark ∈ r.marks) :
    ∃ j : Fin w.length, ∃ ray : Ray, toRay w[j.val] = some ray ∧
      r.height = height (gapRun w j.castSucc) ∧ mark = (x (markerPoint j), ray) := by
  have inList : (r.height, mark) ∈ (drawWord x height).flatMap (fun r => r.marks.map (r.height, ·)) :=
    List.mem_flatMap.mpr ⟨r, mem, List.mem_map_of_mem marked⟩
  rw [drawWord, draw_markHeights (drawingPoints_ordered order).2] at inList
  obtain ⟨p, pMem, found⟩ := List.mem_filterMap.mp inList
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp pMem
  cases ray : toRay w[j.val] with
  | none => simp [locatedAt, ray] at found
  | some color =>
    have sameRun : gapRun w j.succ = gapRun w j.castSucc := by
      apply Fin.ext
      change runNumber w (j.val + 1) = runNumber w j.val
      simpa [ray] using runNumber_step j.isLt
    simp [locatedAt, ray, sameRun] at found
    exact ⟨j, color, ray, found.1.symm, found.2.symm⟩

theorem drawWord_mark_origin {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ a b, Horizontal.Before t a b → x a < x b)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    {r : Run} (mem : r ∈ drawWord x height) {mark : Mark} (marked : mark ∈ r.marks) :
    ∃ j : Fin w.length, ∃ ray : Ray, toRay w[j.val] = some ray ∧
      r.height = height (gapRun w j.castSucc) ∧ mark = (x (markerPoint j), ray) :=
  drawWord_mark_origin_of_order (WordDrawingOrder.ofTree xOrder heightOrder) mem marked

/-- A height identifies its run in a drawing with distinct run heights. -/
theorem drawWord_run_eq_of_height {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (injective : Function.Injective height) {a b : Run}
    (aMem : a ∈ drawWord x height) (bMem : b ∈ drawWord x height) (equal : a.height = b.height) : a = b := by
  obtain ⟨i, iBound, hi⟩ := List.mem_iff_getElem.mp aMem
  obtain ⟨j, jBound, hj⟩ := List.mem_iff_getElem.mp bMem
  have nodup := drawWord_heights_nodup (x := x) injective
  have iIn : i < ((drawWord x height).map Run.height).length := by simpa using iBound
  have jIn : j < ((drawWord x height).map Run.height).length := by simpa using jBound
  have same : i = j := (nodup.getElem_inj_iff (hi := iIn) (hj := jIn)).mp (by simpa [hi, hj] using equal)
  subst j
  exact hi.symm.trans hj

/-- A pair chosen by a finite strip match appears at a common abscissa
on the corresponding upper and lower runs of the reconstructed drawing. -/
theorem drawWord_matched_rays {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ a b, Horizontal.Before t a b → x a < x b)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    {v u : Fin (Prepared.all w exterior).length} (mem : t.Contains v) {p q : Fin 3}
    (strip : PortStrip w ((Prepared.all w exterior).get v).state ((Prepared.all w exterior).get u).state
      (((Prepared.all w exterior).get v).port p) (((Prepared.all w exterior).get u).port q))
    (left : mouth w ((Prepared.all w exterior).get v).state.gluing
      (((Prepared.all w exterior).get v).port p) = some strip.left)
    {tl tr bl br : Fin (w.length + 1)}
    (topL : strip.left.upper = some tl) (topR : strip.right.upper = some tr)
    (botL : strip.left.lower = some bl) (botR : strip.right.lower = some br)
    (matching : IndexedStripMatch w tl tr bl br strip.before strip.after)
    {top bottom : Fin w.length} (paired : matching.Matches top bottom)
    (aligned : x (markerPoint top) = x (markerPoint bottom)) :
    ∃ upper ∈ drawWord x height, ∃ lower ∈ drawWord x height, ∃ color : Ray,
      lower.height < upper.height ∧ (x (markerPoint top), color) ∈ upper.marks ∧
        (x (markerPoint top), color) ∈ lower.marks := by
  have readTop := (readStrip_fields strip.read).2.2.1
  rw [topL, topR] at readTop
  have ray : (toRay w[top.val]).isSome = true := by
    have topMem := (List.of_mem_zip paired).1
    cases read : runSlice w tl tr with
    | none => simp [boundarySlice, read] at readTop
    | some rays => exact sliceIndex_isRay read topMem
  cases color : toRay w[top.val] with
  | none => simp [color] at ray
  | some label =>
    have sameColor := matching.matched_color paired
    have bottomRay : toRay w[bottom.val] = some label := sameColor.symm.trans color
    obtain ⟨upper, upperMem, up, upperMark⟩ := drawWord_mark xOrder heightOrder color
    obtain ⟨lower, lowerMem, down, lowerMark⟩ := drawWord_mark xOrder heightOrder bottomRay
    have below := matching.paired_below mem strip left topL topR botL botR paired
    refine ⟨upper, upperMem, lower, lowerMem, label, ?_, upperMark, ?_⟩
    · rw [down, up]
      exact heightOrder _ _ below
    · rwa [aligned]

/-- Each ray agrees with the first run it meets below its origin. -/
def MatchesVisibleRays (runs : List Run) : Prop :=
  ∀ top ∈ runs, ∀ mark ∈ top.marks, ∀ bottom ∈ runs,
    bottom.covers mark.1 = true → visible runs bottom top mark.1 = true → mark ∈ bottom.marks

/-- Matching the first visible run suffices to match every run the ray
reaches. Applying the same rule at a matched lower marker continues the
ray downwards. -/
theorem matchingRays_iff_visible (runs : List Run)
    (ordered : ∀ r ∈ runs, r.wellOrdered = true) :
    matchingRays runs = true ↔ MatchesVisibleRays runs := by
  simp only [matchingRays, List.all_eq_true]
  constructor
  · intro matched top ht mark hm bottom hb covers sees
    have lower : bottom.height < top.height := by
      have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sees).1).1
      exact of_decide_eq_true h
    simpa [lower, covers] using matched top ht mark hm bottom hb
  · intro localMatch top ht mark hm bottom hb
    by_cases reached : bottom.height < top.height ∧ bottom.covers mark.1 = true
    · suffices mark ∈ bottom.marks by simpa [reached.1, reached.2] using this
      have matchBelow (gap : Nat) :
          ∀ {upper lower : Run}, upper ∈ runs → lower ∈ runs → mark ∈ upper.marks →
            lower.height < upper.height → lower.covers mark.1 = true →
            upper.height - lower.height = gap → mark ∈ lower.marks := by
        induction gap using Nat.strong_induction_on with
        | ind gap ih =>
          intro upper lower hu hl atUpper below atLower difference
          let between := fun r : Run =>
            decide (lower.height < r.height) && decide (r.height < upper.height) && r.covers mark.1
          by_cases mid : runs.any between = true
          · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp mid
            have hBetween : (lower.height < r.height ∧ r.height < upper.height) ∧
                r.covers mark.1 = true := by
              simpa only [between, Bool.and_eq_true, decide_eq_true_eq] using h
            obtain ⟨⟨lowerR, upperR⟩, covered⟩ := hBetween
            have first := ih (upper.height - r.height) (by omega) hu hr atUpper upperR covered rfl
            exact ih (r.height - lower.height) (by omega) hr hl first lowerR atLower rfl
          · have coverUpper : upper.covers mark.1 = true := by
              have inside := upper.mark_inside (ordered upper hu) atUpper
              simp [Run.covers, inside.1.le, inside.2.le]
            have nearest : visible runs lower upper mark.1 = true := by
              simp [visible, below, coverUpper, show runs.any between = false from Bool.eq_false_iff.mpr mid,
                between]
            exact localMatch upper hu mark atUpper lower hl atLower nearest
      exact matchBelow _ ht hb hm reached.1 reached.2 rfl
    · by_cases lower : bottom.height < top.height
      · have openBelow : bottom.covers mark.1 = false := Bool.eq_false_iff.mpr (fun cover => reached ⟨lower, cover⟩)
        simp [lower, openBelow]
      · simp [lower]

/-- The remaining geometric checks on the run list assembled from a
compatible coordinate assignment. -/
theorem check_drawWord_iff {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (xOrder : ∀ a b, Horizontal.Before t a b → x a < x b)
    (heightOrder : ∀ a b, Vertical.Below t a b → height a < height b)
    (injectiveHeight : Function.Injective height)
    (separateStations : ∀ {a b}, IsStation w a → x a = x b → a = b) :
    let runs := drawWord x height
    check runs = true ↔ ConnectorsClear runs ∧ MatchesVisibleRays runs ∧ balancedSegments runs = true := by
  have ordered := (drawWord_localGeometry xOrder heightOrder).2.1
  simp only [check, Bool.and_eq_true, simpleCenterline_drawWord_iff xOrder heightOrder injectiveHeight
    separateStations, matchingRays_iff_visible _ ordered, and_assoc]

end MapFolding.RayDiagram
