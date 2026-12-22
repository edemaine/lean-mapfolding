import MapFolding.RayExtension
import MapFolding.NestedTerminalCeilings

/-! Extending the highest initial gap preserves overlaps and lets the lower
terminal ceiling be pruned with an uncovered higher gap. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Translate all runs to the right and extend the first run back to zero. -/
def repairInitialRoof (head : Run) (tail : List Run) : List Run :=
  let lift := Run.reindex Nat.succ id
  { lift head with start := 0 } :: tail.map lift

/-- A highest first run without markers can extend to the far left.
Its only gap is then unconstrained, and no lower run's checks change. -/
theorem check_repairInitialRoof {head : Run} {tail : List Run}
    (checked : check (head :: tail) = true) (unmarked : head.marks = [])
    (highest : ∀ s ∈ tail, s.height < head.height) :
    check (repairInitialRoof head tail) = true := by
  let lift := Run.reindex Nat.succ id
  let old := lift head
  let rest := tail.map lift
  let roof : Run := {old with start := 0}
  change check (roof :: rest) = true
  have shifted : check (old :: rest) = true := by
    have order : CoordinateOrder (head :: tail) Nat.succ id :=
      ⟨fun _ _ => Nat.succ_lt_succ_iff, fun _ _ => Iff.rfl⟩
    exact order.check_reindex.trans checked
  have tailBelow (s : Run) (sm : s ∈ rest) : s.height < roof.height := by
    obtain ⟨t, tm, rfl⟩ := List.mem_map.mp sm
    exact highest t tm
  have oldPath := RunConnections.of_check shifted
  have oldConditions := RunConditions.of_check shifted
  have oldChecks := (RunConditions.iff_checks_against_lower _).mp oldConditions
  have oldHeading : old.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shifted).1).1
    simp only [simpleCenterline, Bool.and_eq_true, List.head?, Option.map, Option.getD_some] at simple
    exact simple.1.1.1.1.1.2
  have finishPos : 0 < old.finish := Nat.zero_lt_succ _
  have newHeading : roof.forward = true := decide_eq_true finishPos
  have blank : old.marks = [] := by simp [old, lift, Run.reindex, unmarked]
  have ordered : roof.wellOrdered = true := by simp [Run.wellOrdered, Run.points, Run.forward, roof, blank, finishPos]
  have segments : roof.segments = [(0, old.finish)] := by
    unfold Run.segments
    rw [newHeading]
    simp [Run.points, roof, blank]
  have leftPos (s : Run) (sm : s ∈ rest) : 0 < s.left := by
    obtain ⟨t, tm, rfl⟩ := List.mem_map.mp sm
    simp [lift, Run.reindex, Run.left]
  have newConditions : RunConditions (roof :: rest) := by
    apply (RunConditions.iff_checks_against_lower _).mpr
    refine ⟨oldChecks.1, ?_⟩
    intro s mem
    rcases List.mem_cons.mp mem with rfl | sm
    · refine ⟨ordered, by simp [roof, blank], ?_⟩
      intro a b sg covered
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (segments ▸ sg))
      obtain ⟨lower, lm, _, starts, _⟩ := (constrained_iff _ _ _ _).mp covered 0 le_rfl finishPos
      have below : lower ∈ rest := by
        obtain ⟨inRuns, below⟩ := List.mem_filter.mp lm
        rcases List.mem_cons.mp inRuns with rfl | kept
        · exact ((lt_irrefl _) (of_decide_eq_true below)).elim
        · exact kept
      exact ((leftPos lower below).not_ge starts).elim
    · have same : (roof :: rest).filter (fun t => t.height < s.height) =
          (old :: rest).filter (fun t => t.height < s.height) := by
        have lt := tailBelow s sm
        simp [lt.not_gt, show ¬ old.height < s.height from lt.not_gt]
      unfold belowHeight
      rw [same]
      exact oldChecks.2 s (List.mem_cons_of_mem _ sm)
  have finishPosRest (s : Run) (sm : s ∈ rest) : 0 < s.finish := by
    obtain ⟨t, tm, rfl⟩ := List.mem_map.mp sm
    exact Nat.zero_lt_succ _
  have stationShape : stationAbscissas (roof :: rest) = 0 :: (old.finish :: rest.map Run.finish) := rfl
  have previousStations : stationAbscissas (old :: rest) = old.start :: (old.finish :: rest.map Run.finish) := rfl
  have newPath : RunConnections (roof :: rest) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [stationShape, List.nodup_cons]
      refine ⟨?_, (List.nodup_cons.mp (previousStations ▸ oldPath.stations)).2⟩
      intro mem
      rcases List.mem_cons.mp mem with atHead | atEnd
      · exact finishPos.ne atHead
      · obtain ⟨s, sm, eq⟩ := List.mem_map.mp atEnd
        exact (finishPosRest s sm).ne' eq
    · have ignores (top a b : Run) (bound : max a.height b.height ≤ top.height) :
          joins (top :: rest) a b = joins rest a b := by
        have no : ¬ (min a.height b.height < top.height ∧ top.height < max a.height b.height) :=
          fun cross => bound.not_gt cross.2
        simp only [joins, List.all_cons, decide_eq_false no, Bool.false_and, Bool.not_false, Bool.true_and]
      intro a b cuts
      cases rEq : rest with
      | nil => simp [rEq] at cuts
      | cons next more =>
        have cases : (a,b) = (roof,next) ∨ (a,b) ∈ rest.zip rest.tail := by
          simpa [rEq] using cuts
        have nextIn : next ∈ rest := by simp [rEq]
        rcases cases with headCut | both
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj headCut
          have bBelow := tailBelow b nextIn
          have earlier := oldPath.connectors old b (by simp [rEq])
          rw [ignores old old b (max_le le_rfl bBelow.le)] at earlier
          rw [← rEq]
          rw [ignores roof roof b (max_le le_rfl bBelow.le)]
          unfold joins at earlier ⊢
          rw [oldHeading] at earlier
          rw [newHeading]
          exact earlier
        · have ba := tailBelow a (List.of_mem_zip both).1
          have bb := tailBelow b (List.mem_of_mem_tail (List.of_mem_zip both).2)
          have earlier := oldPath.connectors a b (by simpa [rEq] using Or.inr both)
          rw [ignores old a b (max_le ba.le bb.le)] at earlier
          rw [← rEq]
          rwa [ignores roof a b (max_le ba.le bb.le)]
    · intro s sm m mm
      rcases List.mem_cons.mp sm with rfl | sm
      · change m ∈ old.marks at mm
        simp [blank] at mm
      · have oldFree := oldPath.marks s (List.mem_cons_of_mem _ sm) m mm
        rw [previousStations] at oldFree
        rw [stationShape]
        intro used
        rcases List.mem_cons.mp used with atStart | inTail
        · obtain ⟨t, tm, rfl⟩ := List.mem_map.mp sm
          obtain ⟨mark, _, rfl⟩ := List.mem_map.mp mm
          exact Nat.succ_ne_zero _ atStart
        · exact oldFree (List.mem_cons_of_mem _ inTail)
  exact newPath.check newConditions newHeading

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open GluingCandidate RayFaceAccounting ComponentAssembly

/-- Shift all points right and move the initial endpoint to zero. -/
def extendOrigin {w : List Junction} (x : WordPoint w → Nat) (p : WordPoint w) : Nat :=
  if p = 0 then 0 else x p + 1

private theorem gapRight_ne_origin {w : List Junction} (g : Gap w) : gapRight w g ≠ 0 := by
  unfold gapRight
  split <;> rename_i dir
  · intro impossible
    have eq := congrArg Fin.val impossible
    simp only [Fin.val_succ, Fin.val_zero] at eq
    omega
  · intro atZero
    have eq : g = 0 := Fin.ext (by simpa only [Fin.val_castSucc, Fin.val_zero] using congrArg Fin.val atZero)
    subst g
    exact dir rfl

private theorem extendOrigin_lt {w : List Junction} {x : WordPoint w → Nat} {p q : WordPoint w}
    (lt : x p < x q) (right : q ≠ 0) : extendOrigin x p < extendOrigin x q := by
  by_cases left : p = 0 <;> simp [extendOrigin, left, right, lt]

theorem _root_.MapFolding.GapOverlap.extendOrigin {w : List Junction} {x : WordPoint w → Nat} {a b : Gap w}
    (overlap : GapOverlap x a b) : GapOverlap (extendOrigin x) a b :=
  ⟨extendOrigin_lt overlap.1 (gapRight_ne_origin b), extendOrigin_lt overlap.2 (gapRight_ne_origin a)⟩

private theorem gapLeft_ne_origin {w : List Junction} {g : Gap w} (ne : g ≠ 0) : gapLeft w g ≠ 0 := by
  unfold gapLeft
  split
  · intro eq
    exact ne (Fin.ext (by simpa only [Fin.val_castSucc, Fin.val_zero] using congrArg Fin.val eq))
  · intro eq
    have index := congrArg Fin.val eq
    simp only [Fin.val_succ, Fin.val_zero] at index
    omega

/-- Moving the initial endpoint leaves the overlap of two other gaps unchanged. -/
theorem gapOverlap_extendOrigin_iff {w : List Junction} {x : WordPoint w → Nat} {a b : Gap w}
    (aOld : a ≠ 0) (bOld : b ≠ 0) :
    GapOverlap (extendOrigin x) a b ↔ GapOverlap x a b := by
  simp [GapOverlap, extendOrigin, gapLeft_ne_origin aOld, gapLeft_ne_origin bOld, gapRight_ne_origin]

theorem inGap_marker_extendOrigin {w : List Junction} {x : WordPoint w → Nat} {g : Gap w}
    {j : Fin w.length} (through : InGap x (markerPoint j) g) : InGap (extendOrigin x) (markerPoint j) g := by
  have away : markerPoint j ≠ 0 := by
    intro eq
    have index := congrArg Fin.val eq
    simp only [markerPoint, Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at index
    omega
  exact ⟨extendOrigin_lt through.1 away, extendOrigin_lt through.2 (gapRight_ne_origin g)⟩

private theorem drawWord_extendOrigin {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    {head : Run} {tail : List Run} (drawn : drawWord x height = head :: tail) :
    drawWord (extendOrigin x) height = repairInitialRoof head tail := by
  let ys := Nat.succ ∘ x
  have points : drawingPoints (extendOrigin x) height = drawingPoints ys height := by
    unfold drawingPoints
    apply List.map_congr_left
    intro j _
    change DrawingPoint.mk _ (extendOrigin x (markerPoint j)) _ = DrawingPoint.mk _ (ys (markerPoint j)) _
    have away : markerPoint j ≠ 0 := by
      intro eq
      have index := congrArg Fin.val eq
      simp only [markerPoint, Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at index
      omega
    simp [extendOrigin, away, ys]
  have last : extendOrigin x (Fin.last (w.length + 1)) = ys (Fin.last (w.length + 1)) := by
    have away : Fin.last (w.length + 1) ≠ 0 := by
      intro eq
      have index := congrArg Fin.val eq
      simp only [Fin.val_last, Fin.val_zero] at index
      omega
    simp [extendOrigin, away, ys]
  have move (a b finish h : Nat) (data : List DrawingPoint) :
      draw a finish h data = (draw b finish h data).modify 0 (fun r => {r with start := a}) := by
    cases data with
    | nil => rfl
    | cons p rest => cases kind : p.junction <;> simp only [draw, drawFrom, kind] <;> rfl
  have translated : drawWord ys height = (head :: tail).map (Run.reindex Nat.succ id) :=
    (drawWord_reindex x height Nat.succ id).trans (congrArg (List.map (Run.reindex Nat.succ id)) drawn)
  rw [drawWord, points, last, show extendOrigin x 0 = 0 by simp [extendOrigin], move 0 (ys 0)]
  change (drawWord ys height).modify 0 _ = _
  rw [translated]
  rfl

/-- Extending the unique highest initial gap preserves the drawing
checks and leaves a free unit at the start of that gap. -/
theorem check_extendOrigin_of_highest {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (highest : ∀ g : Gap w, g ≠ 0 → height (gapRun w g) < height (gapRun w 0)) :
    WordDrawingOrder (extendOrigin x) height ∧ check (drawWord (extendOrigin x) height) = true ∧
      ∀ q : Gap w, GapUncoveredAfterRemovingCeiling (extendOrigin x) 0 q := by
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x height)
    (fun empty => by rw [empty] at checked; contradiction)
  have headHeight : head.height = height (gapRun w 0) := by
    have level := congrArg (fun rs : List Run => rs.head?.map Run.height) drawn
    simpa [drawWord, draw] using level.symm
  have unique (g : Gap w) (same : gapRun w g = gapRun w 0) : g = 0 := by
    by_contra ne
    exact (highest g ne).ne (congrArg height same)
  let roof := gapSegment order injective (0 : Gap w)
  have atHead : roof.run = head := by
    apply drawWord_run_eq_of_height injective roof.runMem (drawn.symm ▸ List.mem_cons_self)
    exact (gapSegment_height order injective 0).trans headHeight.symm
  have blank : head.marks = [] := atHead ▸ gapSegment_unmarked_of_unique_gap order injective checked unique
  have below (s : Run) (sm : s ∈ tail) : s.height < head.height := by
    have member : s ∈ drawWord x height := drawn.symm ▸ List.mem_cons_of_mem _ sm
    obtain ⟨p, level, _, _⟩ := drawWord_run_span_of_gaps order.gaps member
    have distinct := List.nodup_cons.mp (drawn ▸ heights_nodup_of_check checked)
    have pNe : p ≠ 0 := by
      intro eq
      exact distinct.1 (List.mem_map.mpr ⟨s, sm, level.trans (eq ▸ headHeight.symm)⟩)
    exact level.trans_lt ((highest p pNe).trans_eq headHeight.symm)
  have newOrder : WordDrawingOrder (extendOrigin x) height :=
    ⟨fun g => extendOrigin_lt (order.gaps g) (gapRight_ne_origin g), order.east, order.west⟩
  have drawnNew := drawWord_extendOrigin drawn
  refine ⟨newOrder, drawnNew.symm ▸ check_repairInitialRoof (drawn ▸ checked) blank below, ?_⟩
  intro q
  refine ⟨0, le_rfl, ?_, ?_⟩
  · exact newOrder.gaps 0
  · intro k notRoof _ inside
    obtain ⟨r, rm, hEq, lEq, _⟩ := drawWord_run_of_gap_of_order newOrder.gaps injective k
    rw [drawnNew] at rm
    rcases List.mem_cons.mp rm with rfl | rr
    · exact (highest k notRoof).ne (hEq.symm.trans headHeight)
    · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rr
      have pos : 0 < (s.reindex Nat.succ id).left := by simp [Run.reindex, Run.left]
      have zero : extendOrigin x 0 = 0 := by simp [extendOrigin]
      have upper := inside.1
      rw [← lEq, zero] at upper
      exact pos.not_ge upper

end MapFolding.RayDiagram

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly TunnelInsertion

private theorem Rising.extendOrigin {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {a b : Gap w} (path : Rising x h a b) : Rising (extendOrigin x) h a b :=
  Relation.TransGen.lift id (fun _ _ step => ⟨step.1.extendOrigin, step.2⟩) a b path

/-- Extending the first gap preserves a certificate for attaching the
lower terminal ceiling. The lower ceiling's contacts among the retained
gaps are unchanged. -/
theorem TerminalCeilingPlacement.of_extended_initial_roof {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {turn : Fin w.length}
    (fits : TerminalCeilingPlacement x h 0 turn) : TerminalCeilingPlacement (extendOrigin x) h 0 turn := by
  have tip : turn.succ ≠ (0 : Gap w) := Fin.succ_ne_zero _
  have oldContacts {i : Gap w} (old : i ≠ 0) (contact : GapOverlap (extendOrigin x) i turn.succ) :
      GapOverlap x i turn.succ := (gapOverlap_extendOrigin_iff old tip).mp contact
  have rises {a b : Gap w} (path : Rising x h a b) : Rising (extendOrigin x) h a b := by
    exact path.extendOrigin
  have reaches {i : Gap w} (path : ReachesRetainedCeiling x h 0 turn.succ i) :
      ReachesRetainedCeiling (extendOrigin x) h 0 turn.succ i := by
    rcases path with touch | ⟨a, roof, tip, touch, path⟩
    · exact Or.inl touch.extendOrigin
    · exact Or.inr ⟨a, roof, tip, touch.extendOrigin, rises path⟩
  have apart {p : Gap w} {k : Fin w.length} (side : PortSeparatedFromLink x h p k) :
      PortSeparatedFromLink (extendOrigin x) h p k := by
    obtain ⟨r, side, ray, port, left, right⟩ := side
    exact ⟨r, side, ray, port.imp id rises, left.imp id rises, right.imp id rises⟩
  have exposes {p : Gap w} {k : Fin w.length} (free : GapExposesLink x h p k) :
      GapExposesLink (extendOrigin x) h p k := by
    rcases free with through | ⟨left, right⟩ | ⟨left, right⟩ |
      ⟨r, far, host, rayK, rayR, direction, ⟨q, side, above⟩, same, across⟩
    · exact Or.inl (inGap_marker_extendOrigin through)
    · exact Or.inr (Or.inl ⟨rises left, rises right⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rises left, rises right⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r, far, host, rayK, rayR, direction, ⟨q, side, rises above⟩,
        same.imp id rises, across.imp id rises⟩))
  have agrees {p a : Gap w} {k : Fin w.length} (same : GapLinkRegionAgreement x h p a k) :
      GapLinkRegionAgreement (extendOrigin x) h p a k := by
    rcases same with ⟨away, cases⟩ | ⟨atLeft, below, port⟩ | ⟨atRight, below, port⟩
    · refine Or.inl ⟨away, ?_⟩
      rcases cases with ⟨first, second⟩ | ⟨ray, nested⟩ | ⟨left, right⟩ | ⟨left, right⟩
      · exact Or.inl ⟨exposes first, exposes second⟩
      · exact Or.inr (Or.inl ⟨ray, nested.imp rises rises⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rises left, rises right⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rises left, rises right⟩))
    · exact Or.inr (Or.inl ⟨atLeft, rises below, rises port⟩)
    · exact Or.inr (Or.inr ⟨atRight, rises below, rises port⟩)
  rcases fits with slots | ⟨atPort, contacts⟩ | ⟨anchor, place⟩
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · intro i old tip path
      exact reaches (slots.reaches i old tip (path.imp id (oldContacts old)))
    · intro k old page
      rcases slots.bands k old page with ⟨same, tag, path⟩ | ⟨same, tag, path⟩ | ⟨left, right, free⟩
      · exact Or.inl ⟨same, tag, rises path⟩
      · exact Or.inr (Or.inl ⟨same, tag, rises path⟩)
      · exact Or.inr (Or.inr ⟨left, right, free.imp apart exposes⟩)
    · intro k old page left right
      rcases slots.roofLinks k old page left right with ⟨reachesLeft, reachesRight⟩ |
        ⟨j, away, incident, same, free⟩
      · exact Or.inl ⟨reaches reachesLeft, reaches reachesRight⟩
      · exact Or.inr ⟨j, away, incident, same, free.imp apart exposes⟩
  · exact Or.inr (Or.inl ⟨reaches atPort, fun i old tip port contact =>
      rises (contacts i old tip port (oldContacts old contact))⟩)
  · refine Or.inr (Or.inr ⟨anchor, ⟨place.belowRoof.1, place.belowRoof.2.1, reaches place.belowRoof.2.2⟩,
      rises place.port, ?_, ?_⟩)
    · intro i old tip contact
      exact (place.covers i old tip (oldContacts old contact)).imp id rises
    · intro k old page
      rcases place.links k old page with ⟨incident, paths⟩ | ⟨left, right, agree⟩
      · exact Or.inl ⟨incident, paths.imp rises rises⟩
      · exact Or.inr ⟨left, right, agrees agree⟩

private theorem initial_gap_highest_of_terminal_pair {w : List Junction} {h : RunIndex w → Nat}
    {q : Gap w} (high : h (gapRun w q) < h (gapRun w 0))
    (lower : ∀ i : Gap w, i ≠ 0 → i ≠ q → h (gapRun w i) < h (gapRun w q))
    (i : Gap w) (old : i ≠ 0) : h (gapRun w i) < h (gapRun w 0) := by
  by_cases same : i = q
  · exact same ▸ high
  · exact (lower i old same).trans high

private theorem exists_layout_of_extended_initial_placement {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {turn : Fin w.length}
    (fits : TerminalCeilingPlacement (extendOrigin x) h 0 turn)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (terminal : turn.succ = Fin.last w.length) (separate : turn.castSucc ≠ 0)
    (high : h (gapRun w turn.succ) < h (gapRun w 0))
    (lower : ∀ i : Gap w, i ≠ 0 → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨newOrder, drawn, uncovered⟩ := check_extendOrigin_of_highest order injective checked
    (initial_gap_highest_of_terminal_pair high lower)
  have shape := TerminalBeneathCeiling.of_nonadjacent_highest newOrder injective
    (fun {_ _} => drawWord_stations_separate_of_check newOrder drawn) drawn
    (Or.inr (uncovered _)) terminal separate high lower fits
  obtain ⟨layout, nested⟩ := shape.exists_layout newOrder injective drawn high lower smaller first
  exact ⟨layout, fun _ _ lt overlap => nested _ _ lt overlap.extendOrigin⟩

/-- Extend the highest initial gap to an extreme, prune the lower terminal
ceiling there, and transport the restored order back to the original drawing. -/
theorem TerminalCeilingPlacement.exists_layout_below_highest_initial {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {turn : Fin w.length}
    (fits : TerminalCeilingPlacement x h 0 turn)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (terminal : turn.succ = Fin.last w.length) (separate : turn.castSucc ≠ 0)
    (high : h (gapRun w turn.succ) < h (gapRun w 0))
    (lower : ∀ i : Gap w, i ≠ 0 → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_extended_initial_placement fits.of_extended_initial_roof order injective checked
    terminal separate high lower smaller first

/-- A second-highest gap cannot pass through the downward turn after
the highest initial gap. If it starts before that turn, extending the
initial gap covers it from end to end. -/
private theorem terminal_gap_inside_extended_initial {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (separate : turn.castSucc ≠ 0)
    (high : h (gapRun w turn.succ) < h (gapRun w 0))
    (lower : ∀ i : Gap w, i ≠ 0 → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (reaches : x (gapLeft w turn.succ) < x (gapRight w 0)) :
    extendOrigin x (gapLeft w 0) ≤ extendOrigin x (gapLeft w turn.succ) ∧
      extendOrigin x (gapRight w turn.succ) ≤ extendOrigin x (gapRight w 0) := by
  let j : Fin w.length := ⟨0, Nat.zero_lt_of_lt turn.isLt⟩
  have first : j.castSucc = (0 : Gap w) := rfl
  have endpoint : markerPoint j = gapRight w 0 := rfl
  have next : j.succ ≠ turn.succ := fun eq => separate ((Fin.succ_injective _ eq).symm ▸ first)
  have east := (highest_column_incident_turns order (initial_gap_highest_of_terminal_pair high lower)).2 j first
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  have clear := (simpleCenterline_drawWord_iff_of_order order injective (fun {_ _} => stations)).mp
    (geometryValid_of_check checked).1
  have right : x (gapRight w turn.succ) ≤ x (gapRight w 0) := by
    by_contra outside
    have pass : InGap x (markerPoint j) turn.succ :=
      endpoint.symm ▸ ⟨reaches, Nat.lt_of_not_ge outside⟩
    have levels := height_outside_turn_of_through order injective (fun {_ _} => stations)
      clear (j := j) (by rw [east]; rfl) pass
    rw [first] at levels
    exact levels.elim (fun levels => high.not_gt levels.1)
      (fun levels => (lower j.succ (Fin.succ_ne_zero _) next).not_gt levels.2)
  refine ⟨?_, ?_⟩
  · simp [show gapLeft w 0 = 0 by rfl, extendOrigin]
  · simpa [extendOrigin, gapRight_ne_origin] using right

private theorem TerminalCeilingPlacement.of_enclosed_port_contacts {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (across : GapOverlap x turn.castSucc turn.succ)
    (inside : x (gapLeft w g) ≤ x (gapLeft w turn.succ) ∧
      x (gapRight w turn.succ) ≤ x (gapRight w g))
    (contacts : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → i ≠ turn.castSucc →
      GapOverlap x i turn.succ → Rising x h i turn.castSucc) : TerminalCeilingPlacement x h g turn :=
  Or.inr (Or.inl ⟨Or.inl ⟨across.1.trans_le inside.2, inside.1.trans_lt across.2⟩, contacts⟩)

/-- Extending the initial roof to the left can reach the other ceiling. -/
def InitialRoofReaches {w : List Junction} (x : WordPoint w → Nat) (g q : Gap w) : Prop :=
  g = 0 ∧ x (gapLeft w q) < x (gapRight w g)

/-- Extending the final roof in its direction of travel can reach the other ceiling. -/
def FinalRoofReaches {w : List Junction} (x : WordPoint w → Nat) (g q : Gap w) : Prop :=
  g = Fin.last w.length ∧
    if goingRight w g.val then x (gapLeft w g) < x (gapRight w q)
    else x (gapLeft w q) < x (gapRight w g)

/-- When the contacts below a final ceiling rise to its port, the port
overlaps the roof after extending an initial roof. For an interior roof,
connector clearance already encloses the final ceiling under it. -/
theorem exists_layout_below_highest_of_final_port_contacts {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (terminal : turn.succ = Fin.last w.length) (separate : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (reach : GapOverlap x g turn.succ ∨ InitialRoofReaches x g turn.succ)
    (contacts : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → i ≠ turn.castSucc →
      GapOverlap x i turn.succ → Rising x h i turn.castSucc)
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have portBelow := lower turn.castSucc separate (by
    intro eq
    have index : turn.val = turn.val + 1 := congrArg Fin.val eq
    omega)
  have kind : (w.get turn).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
    portBelow.ne (congrArg h (ray_same_run turn ray))
  have across := RayStationStack.incident_gaps_overlap_of_turn order kind
  by_cases atStart : g = 0
  · subst g
    have inside := terminal_gap_inside_extended_initial order injective checked separate high lower
      (reach.elim (fun overlap => overlap.2) And.right)
    have fits := TerminalCeilingPlacement.of_enclosed_port_contacts across.extendOrigin inside (by
      intro i old tip attaching contact
      exact (contacts i old tip attaching
        ((gapOverlap_extendOrigin_iff old (Fin.succ_ne_zero _)).mp contact)).extendOrigin)
    exact exists_layout_of_extended_initial_placement fits order injective checked terminal separate
      high lower smaller first
  · have distinct : turn.succ ≠ g := fun same => (lt_irrefl _) (same ▸ high)
    have overlap := reach.resolve_right (fun reaches => atStart reaches.1)
    have interior : 0 < g.val ∧ g.val < w.length := by
      refine ⟨Nat.pos_of_ne_zero (fun eq => atStart (Fin.ext eq)), ?_⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) (fun eq => distinct (terminal.trans (Fin.ext eq).symm))
    have atEnd : turn.val + 1 = w.length := congrArg Fin.val terminal
    have away : turn.succ.val + 1 ≠ g.val ∧ g.val + 1 ≠ turn.succ.val := by
      refine ⟨?_, ?_⟩
      · change turn.val + 1 + 1 ≠ g.val
        have bound := g.isLt
        omega
      · intro eq
        have same : g.val + 1 = turn.val + 1 := eq
        exact separate (Fin.ext (Nat.add_right_cancel same.symm))
    have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
    have inside := second_highest_span_inside_of_overlap order injective
      (fun {_ _} => stations) checked interior away high lower overlap
    have fits := TerminalCeilingPlacement.of_enclosed_port_contacts across inside contacts
    have shape := TerminalBeneathCeiling.of_interior_highest_of_placement order injective
      (fun {_ _} => stations) checked interior terminal separate high lower fits
    exact shape.exists_layout order injective checked high lower smaller first

/-- Reading the drawing backwards gives the port-contact construction
when the lower ceiling is initial. -/
theorem exists_layout_below_highest_of_initial_port_contacts {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (terminal : turn.castSucc = 0) (separate : turn.succ ≠ g)
    (high : h (gapRun w turn.castSucc) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.castSucc →
      h (gapRun w i) < h (gapRun w turn.castSucc))
    (reach : GapOverlap x g turn.castSucc ∨ FinalRoofReaches x g turn.castSucc)
    (contacts : ∀ i : Gap w, i ≠ g → i ≠ turn.castSucc → i ≠ turn.succ →
      GapOverlap x i turn.castSucc → Rising x h i turn.succ)
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, tip, bound, mirror, xs, hs, ord, inj, e, points, valid, _, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry order injective checked drawn
  let v := word (pre ++ [tip])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let j := reverseIndex length turn
  have jt : j.succ = e turn.castSucc := Fin.ext (by
    change j.val + 1 = (e turn.castSucc).val
    rw [index]
    simp only [j, reverseIndex_val, Fin.val_castSucc]
    have bound := turn.isLt
    omega)
  have jp : j.castSucc = e turn.succ := Fin.ext (by
    change j.val = (e turn.succ).val
    rw [index]
    simp only [j, reverseIndex_val, Fin.val_succ])
  have final : j.succ = Fin.last v.length := Fin.ext (by rw [jt, index, terminal]; simp [length])
  have notRoof : j.castSucc ≠ e g := by rw [jp]; exact fun eq => separate (e.injective eq)
  have level (p : Gap w) : hs (gapRun v (e p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (gapData p).1
  have overlaps := (reversed_gap_span_parity g e points bound mirror pointData gapData).2.2.2.2
  have across (a b : Gap w) : GapOverlap xs (e a) (e b) ↔ GapOverlap x a b := (overlaps a b).1
  have rising (a b : Gap w) (path : Rising x h a b) : Rising xs hs (e a) (e b) := by
    exact Relation.TransGen.lift e (fun p q edge =>
      ⟨(across p q).mpr edge.1, by
        change hs (gapRun v (e p)) < hs (gapRun v (e q))
        rw [level, level]
        exact edge.2⟩) a b path
  have below (i : Gap v) (old : i ≠ e g) (tip : i ≠ j.succ) :
      hs (gapRun v i) < hs (gapRun v j.succ) := by
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [jt, level, level]
    exact lower i (old ∘ congrArg e) (fun eq => tip (eq ▸ jt.symm))
  have portContacts (i : Gap v) (old : i ≠ e g) (tip : i ≠ j.succ) (port : i ≠ j.castSucc)
      (touch : GapOverlap xs i j.succ) : Rising xs hs i j.castSucc := by
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [jp]
    apply rising
    exact contacts i (old ∘ congrArg e) (fun eq => tip (eq ▸ jt.symm))
      (fun eq => port (eq ▸ jp.symm)) ((across i turn.castSucc).mp (jt ▸ touch))
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  have span : GapOverlap xs (e g) j.succ ∨ InitialRoofReaches xs (e g) j.succ := by
    rw [jt]
    rcases reach with overlap | ⟨rfl, reaches⟩
    · exact Or.inl ((across _ _).mpr overlap)
    · have roof : e (Fin.last w.length) = (0 : Gap v) := Fin.ext (by rw [index]; simp)
      rw [roof]
      refine Or.inr ⟨rfl, ?_⟩
      have attach : points (Fin.last w.length).castSucc = gapRight v 0 := Fin.ext (by
        rw [(pointData _).1]
        change w.length + 1 - w.length = 1
        omega)
      have free : points (Fin.last w.length).succ = gapLeft v 0 := Fin.ext (by
        rw [(pointData _).1]
        simp [show gapLeft v 0 = 0 by rfl])
      have right := (pointData (Fin.last w.length).castSucc).2
      have left := (pointData (Fin.last w.length).succ).2
      rw [attach] at right
      rw [free] at left
      have oldOrder := order.gaps (Fin.last w.length)
      have newOrder := ord.gaps (0 : Gap v)
      change xs (gapLeft v 0) < xs (gapRight v 0) at newOrder
      change xs (gapLeft v (e turn.castSucc)) < xs (gapRight v 0)
      have roofLeft : gapLeft w (Fin.last w.length) =
          if goingRight w w.length then (Fin.last w.length).castSucc else (Fin.last w.length).succ := rfl
      have roofRight : gapRight w (Fin.last w.length) =
          if goingRight w w.length then (Fin.last w.length).succ else (Fin.last w.length).castSucc := rfl
      have ends := (gapData turn.castSucc).2.2.2
      have leftBound := (gapData turn.castSucc).2.1
      have rightBound := (gapData turn.castSucc).2.2.1
      change (xs (gapLeft v (e turn.castSucc)), xs (gapRight v (e turn.castSucc))) =
        (if mirror then (bound - x (gapRight w turn.castSucc), bound - x (gapLeft w turn.castSucc))
          else (x (gapLeft w turn.castSucc), x (gapRight w turn.castSucc))) at ends
      change x (gapLeft w turn.castSucc) ≤ bound at leftBound
      change x (gapRight w turn.castSucc) ≤ bound at rightBound
      cases dir : goingRight w w.length <;> cases mirror <;>
        simp only [Fin.val_last, roofLeft, roofRight, dir, Bool.false_eq_true, ↓reduceIte] at reaches oldOrder <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at right left ends <;> omega
  obtain ⟨layout, nesting⟩ := exists_layout_below_highest_of_final_port_contacts ord inj valid final notRoof
    (by rwa [jt, level, level]) below span
    portContacts (fun u lt => smaller u (lt.trans_eq size)) first
  exact exists_layout_of_reversed_nesting read e index level (fun a b => (across a b).mpr) layout nesting first

end MapFolding.ComponentAssembly
