import MapFolding.TwoCeilingComponents
import MapFolding.TwoCeilingReflectedInside
import MapFolding.TwoCeilingParity
import MapFolding.TwoCeilingInteriorOrders
import MapFolding.TwoCeilingCutAssembly

/-! The indexed cut yields a checked exterior shortcut by doubling
coordinates and cutting strictly between all word points. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting DiagramSeparator TunnelInsertion StackAssembly

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

private theorem visible_doubled {j : Fin w.length} :
    VisibleToGap (fun p => 2 * x p) h j g ↔ VisibleToGap x h j g := by
  unfold VisibleToGap InGap
  simp only [Nat.mul_lt_mul_left (by decide : 0 < 2), Nat.mul_le_mul_left_iff (by decide : 0 < 2)]

private theorem doubled_run_data (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) :
    let y (p : WordPoint w) := 2 * x p
    let roof := (gapSegment (doubled_drawing_order order) inj g)
    let cap := (gapSegment (doubled_drawing_order order) inj q)
    let line := 2 * cut.left + 1
    (roof.run.left < line ∧ line < roof.run.right) ∧
    (cap.run.left < line ∧ line < cap.run.right) ∧
    (∀ s ∈ drawWord y h, s ≠ roof.run → s ≠ cap.run →
      s.right < line ∨ line < s.left) ∧ line ∉ stationAbscissas (drawWord y h) := by
  let y (p : WordPoint w) := 2 * x p
  let doubled : WordDrawingOrder y h := doubled_drawing_order order
  let roof := gapSegment doubled inj g
  let cap := gapSegment doubled inj q
  let line := 2 * cut.left + 1
  have cross (p : Gap w) (within : x (gapLeft w p) ≤ cut.left ∧ cut.left < x (gapRight w p)) :
      (gapSegment doubled inj p).run.left < line ∧ line < (gapSegment doubled inj p).run.right := by
    let seg := gapSegment doubled inj p
    have rOrder := (drawWord_localGeometry_of_order doubled).2.1 seg.run seg.runMem
    obtain ⟨l, r⟩ := Run.segment_endpoints_mem seg.segmentMem
    have left := (seg.run.point_between_edges rOrder l).1
    have right := (seg.run.point_between_edges rOrder r).2
    change seg.run.left ≤ 2 * x (gapLeft w p) at left
    change 2 * x (gapRight w p) ≤ seg.run.right at right
    change seg.run.left < 2 * cut.left + 1 ∧ 2 * cut.left + 1 < seg.run.right
    omega
  refine ⟨cross g cut.insideFirst, cross q cut.insideSecond, ?_, ?_⟩
  · intro s sm ng nq
    by_contra! meets
    obtain ⟨p, level, left, right⟩ := drawWord_run_span_of_gaps doubled.gaps sm
    have roofLevel := gapSegment_height doubled inj g
    have capLevel := gapSegment_height doubled inj q
    have sr : s.left = 2 * x (runLeftPoint p).val := left
    have sl : s.right = 2 * x (runRightPoint p).val := right
    have inside : s.left ≤ 2 * cut.left ∧ 2 * cut.left < s.right := by
      omega
    obtain ⟨a, b, piece, al, br⟩ := s.segment_covering_unit inside.1 inside.2
    obtain ⟨k, kLevel, ka, kb⟩ := gap_of_segment doubled inj sm piece
    have kg : k ≠ g := fun eq => ng (drawWord_run_eq_of_height inj sm roof.runMem
      (kLevel.trans (eq ▸ roofLevel.symm)))
    have kq : k ≠ q := fun eq => nq (drawWord_run_eq_of_height inj sm cap.runMem
      (kLevel.trans (eq ▸ capLevel.symm)))
    have out := cut.excludes k kg kq
    change a = 2 * x (gapLeft w k) at ka
    change b = 2 * x (gapRight w k) at kb
    omega
  · rw [drawWord_stations]
    intro mem
    obtain ⟨p, _, atLine⟩ := List.mem_map.mp mem
    change 2 * x p = 2 * cut.left + 1 at atLine
    omega

private theorem split_at_two_runs {runs : List Run} {a b : Run}
    (am : a ∈ runs) (bm : b ∈ runs) (ne : a ≠ b) :
    ∃ pre middle post, runs = pre ++ a :: (middle ++ b :: post) ∨
      runs = pre ++ b :: (middle ++ a :: post) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem am
  rcases List.mem_append.mp bm with early | late
  · obtain ⟨before, middle, rfl⟩ := List.append_of_mem early
    exact ⟨before, middle, post, Or.inr (by simp [List.append_assoc])⟩
  · obtain eq | after := List.mem_cons.mp late
    · exact (ne eq.symm).elim
    · obtain ⟨middle, tail, rfl⟩ := List.append_of_mem after
      exact ⟨pre, middle, tail, Or.inl rfl⟩

/-- Two unmarked exterior runs on the lower side of the excursion rise
toward its lower port when read from the exterior. -/
def AscendingExteriorPair {runs : List Run} {line : Nat} (e : TwoRayExcursion runs line) : Prop :=
  ∃ r s, r.marks = [] ∧ s.marks = [] ∧ r.height < s.height ∧
    ((e.pre = [r, s] ∧ e.post = [] ∧ s.height < e.entering.height ∧ e.entering.height < e.leaving.height) ∨
      (e.post = [s, r] ∧ e.pre = [] ∧ s.height < e.leaving.height ∧ e.leaving.height < e.entering.height))

/-- Exterior runs and markers can pay for the caps in drawing size.
A single unmarked run at the lower port can be replaced by the initial
cap. Two turns can be replaced by two caps when they climb toward
the excursion or occur one at each end. -/
def InteriorCapsFit {runs : List Run} {line : Nat} (e : TwoRayExcursion runs line) (caps : ReturnCaps) : Prop :=
  caps.cost < (e.pre ++ e.post).length + 4 * ((e.pre ++ e.post).map (fun r => r.marks.length)).sum ∨
  (caps = .initial ∧
    ((∃ r, e.pre = [r] ∧ r.marks = [] ∧ e.post = [] ∧ e.entering.height < e.leaving.height) ∨
      ∃ r, e.post = [r] ∧ r.marks = [] ∧ e.pre = [] ∧ e.leaving.height < e.entering.height)) ∨
  caps = .both ∧ ((∃ r s, e.pre = [r] ∧ e.post = [s] ∧ r.marks = [] ∧ s.marks = []) ∨
    AscendingExteriorPair e)

/-- A smaller rising interior inherits a compatible order, with the
exposure supplied by the selected caps. -/
def HasInsidePortOrders {runs : List Run} {line : Nat} (e : TwoRayExcursion runs line) (bound : Nat) : Prop :=
  e.entering.height < e.leaving.height → ∀ caps : ReturnCaps,
  InteriorCapsFit e caps →
  ∀ first : Bool,
    let lo := if e.entering.forward then line else 0
    let hi := if e.entering.forward then bound else line
    let inside := slice runs lo hi
    ∃ (nonempty : inside ≠ []) (order : TunnelWallOrder first (word inside).get),
      caps.Exposes order ∧ RespectsTraversalNesting order nonempty

/-- The shorter exterior drawing gives a compatible partial order
on the original retained columns. -/
def HasExteriorWallOrder {runs : List Run} {line : Nat} (e : TwoRayExcursion runs line)
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) (short : List Junction) : Prop :=
  ∃ words : TurnShortcutWords w short,
    words.before.length = (e.pre.map (fun r => r.marks.length + 1)).sum ∧
    words.after.length = (e.post.map (fun r => r.marks.length + 1)).sum ∧
    words.excursion.length = (e.middle.map (fun r => r.marks.length + 1)).sum + 1 ∧
    1 < words.excursion.length ∧
    words.excursion = word (e.entering :: (e.middle ++ [e.leaving])) ∧
    ((words.leftPort = g ∧ words.rightPort = q) ∨ (words.leftPort = q ∧ words.rightPort = g)) ∧
    g.val % 2 ≠ q.val % 2 ∧
    h (gapRun w words.leftPort) = e.entering.height ∧
    h (gapRun w words.rightPort) = e.leaving.height ∧
    goingRight w words.leftPort.val = e.entering.forward ∧
    words.exteriorColumns = DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := line) (!e.entering.forward) ∧
    words.interiorInterval.columns = DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := line) e.entering.forward ∧
    ((e.pre.length ≤ 1 → ∀ p : Gap w, p.val < words.leftPort.val → GapOverlap x p words.leftPort) ∧
      (e.post.length ≤ 1 → ∀ p : Gap w, words.rightPort.val < p.val → GapOverlap x p words.rightPort)) ∧
    (∀ first : Bool, ∃ out : PartialWallOrder first w.get words.exteriorColumns,
      words.ClearsPortLinks out ∧ (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧ ∀ p q : Gap w, words.IsExteriorColumn p → words.IsExteriorColumn q →
        h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
    (e.entering.height < e.leaving.height → ∀ caps : ReturnCaps, InteriorCapsFit e caps →
      ∀ first : Bool, ∃ out : PartialWallOrder first w.get words.interiorInterval.columns,
        (∀ p : Wall w.length, p.2 ∈ words.interiorInterval.columns → out.coord p < 2 * (w.length + 1)) ∧
        (∀ p q : Gap w, p ∈ words.interiorInterval.columns → q ∈ words.interiorInterval.columns →
          h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
          InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
        words.InteriorPortsExposed caps out)

/-- A cut intersecting only the top two gaps gives a checked exterior
shortcut. It decreases the induction size if any complete run is removed. -/
theorem exists_doubled_shortcut (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    {bound : Nat} (within : ∀ p, x p ≤ bound) :
    let runs := drawWord (fun p => 2 * x p) h
    let line := 2 * cut.left + 1
    ∃ e : TwoRayExcursion runs line,
      (e.entering.height = h (gapRun w g) ∧ e.leaving.height = h (gapRun w q) ∨
        e.entering.height = h (gapRun w q) ∧ e.leaving.height = h (gapRun w g)) ∧
      HasInsidePortOrders e (2 * bound) ∧
    (e.middle.map (fun r => r.marks.length + 1)).sum % 2 = 0 ∧
      ((e.middle = [] ∧ (g.val + 1 = q.val ∨ q.val + 1 = g.val)) ∨
        let lo := if e.entering.forward then 0 else line
        let hi := if e.entering.forward then line else 2 * bound
        let out := slice runs lo hi
        check out = true ∧ out = e.pre ++ e.entering.clipped lo hi :: e.leaving.clipped lo hi :: e.post ∧
          drawingSize (word out) < drawingSize w ∧ HasExteriorWallOrder e x h g q (word out)) := by
  classical
  have smaller (u : List Junction) (lt : drawingSize u < drawingSize w) :=
    prior u (drawingInductionSize_lt_of_drawingSize_lt lt)
  let y (p : WordPoint w) := 2 * x p
  let doubled : WordDrawingOrder y h := doubled_drawing_order order
  let runs := drawWord y h
  let line := 2 * cut.left + 1
  let roof := gapSegment doubled inj g
  let cap := gapSegment doubled inj q
  obtain ⟨roofCross, capCross, aside, fresh⟩ := cut.doubled_run_data order inj
  have valid : check runs = true := doubled_drawing_checked checked
  have roofLevel : roof.run.height = h (gapRun w g) := gapSegment_height doubled inj g
  have capLevel : cap.run.height = h (gapRun w q) := gapSegment_height doubled inj q
  have levels : cap.run.height < roof.run.height := by rwa [capLevel, roofLevel]
  have alone (p : Gap w) (same : gapRun w p = gapRun w g) : p = g := by
    by_contra ne
    have eq := congrArg h same
    by_cases pq : p = q
    · exact low.ne (pq ▸ eq)
    · exact ((below p ne pq).trans low).ne eq
  have roofLeft : roof.run.left = y (gapLeft w g) := by
    obtain ⟨r, mem, height, left, _⟩ := drawWord_run_of_gap_of_order doubled.gaps inj g
    have same := drawWord_run_eq_of_height inj roof.runMem mem (roofLevel.trans height.symm)
    exact (congrArg Run.left same).trans (left.trans (congrArg y (run_points_of_unique_gap alone).1))
  have roofRight : roof.run.right = y (gapRight w g) := by
    obtain ⟨r, mem, height, _, right⟩ := drawWord_run_of_gap_of_order doubled.gaps inj g
    have same := drawWord_run_eq_of_height inj roof.runMem mem (roofLevel.trans height.symm)
    exact (congrArg Run.right same).trans (right.trans (congrArg y (run_points_of_unique_gap alone).2))
  have balance (u v : Nat) (left : roof.run.left ≤ u) (right : v ≤ roof.run.right) :
      visibleBalance runs roof.run u v = 0 := by
    have eq := indexedVisibleBalance_window_eq doubled inj g (roofLeft ▸ left) (roofRight ▸ right)
    rw [← eq]
    have empty : (Finset.univ.filter
        (fun j : Fin w.length => VisibleToGap y h j g ∧ u < y (markerPoint j) ∧ y (markerPoint j) < v)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j mem =>
        invisible j (visible_doubled.mp (Finset.mem_filter.mp mem).2.1)
    rw [empty, Finset.sum_empty]
  have capAlone (p : Gap w) (same : gapRun w p = gapRun w q) : p = q := by
    by_contra ne
    have eq := congrArg h same
    by_cases pg : p = g
    · exact low.ne (pg ▸ eq).symm
    · exact (below p pg ne).ne eq
  let marking : TwoCeilingMarking runs :=
    ⟨roof.run, cap.run, line, roof.runMem, cap.runMem, roofCross, capCross,
      gapSegment_unmarked_of_unique_gap doubled inj valid alone,
      gapSegment_unmarked_of_unique_gap doubled inj valid capAlone, levels, ?_, fresh⟩
  case refine_1 =>
    intro s sm ng nq
    obtain ⟨p, level, _, _⟩ := drawWord_run_span_of_gaps doubled.gaps sm
    have pg : p ≠ g := fun eq => ng (drawWord_run_eq_of_height inj sm roof.runMem
      (level.trans (eq ▸ roofLevel.symm)))
    have pq : p ≠ q := fun eq => nq (drawWord_run_eq_of_height inj sm cap.runMem
      (level.trans (eq ▸ capLevel.symm)))
    exact ⟨level.trans_lt (capLevel.symm ▸ below p pg pq), aside s sm ng nq⟩
  have bounded (s : Run) (mem : s ∈ runs) : s.right ≤ 2 * bound := by
    obtain ⟨k, _, _, right⟩ := drawWord_run_span_of_gaps doubled.gaps mem
    exact right.trans_le (Nat.mul_le_mul_left _ (within _))
  have factor {pre middle post : List Run} {a b : Run}
      (split : runs = pre ++ a :: (middle ++ b :: post))
      (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
      (pair : (a = roof.run ∧ b = cap.run) ∨ (a = cap.run ∧ b = roof.run)) :
      ∃ e : TwoRayExcursion runs line,
        (e.entering.height = h (gapRun w g) ∧ e.leaving.height = h (gapRun w q) ∨
          e.entering.height = h (gapRun w q) ∧ e.leaving.height = h (gapRun w g)) ∧
        HasInsidePortOrders e (2 * bound) ∧
        (e.middle.map (fun r => r.marks.length + 1)).sum % 2 = 0 ∧
        ((e.middle = [] ∧ (g.val + 1 = q.val ∨ q.val + 1 = g.val)) ∨
          let lo := if e.entering.forward then 0 else line
          let hi := if e.entering.forward then line else 2 * bound
          let out := slice runs lo hi
          check out = true ∧ out = e.pre ++ e.entering.clipped lo hi :: e.leaving.clipped lo hi :: e.post ∧
            drawingSize (word out) < drawingSize w ∧ HasExteriorWallOrder e x h g q (word out)) := by
    have retained (s : Run) (sm : s ∈ pre ++ middle ++ post) :
        s.height < cap.run.height ∧ (s.right < line ∨ line < s.left) := by
      have member : s ∈ runs := by
        rw [split]
        simp only [List.mem_append, List.mem_cons] at sm ⊢
        aesop
      have nd : (pre ++ a :: (middle ++ b :: post)).Nodup :=
        split ▸ (heights_nodup_of_check valid).of_map
      simp only [List.nodup_append, List.nodup_cons] at nd
      have na : s ≠ a := by
        intro eq
        subst s
        simp only [List.mem_append] at sm
        rcases sm with (start | mid) | tail
        · exact nd.2.2 _ start _ List.mem_cons_self rfl
        · exact nd.2.1.1 (List.mem_append_left _ mid)
        · exact nd.2.1.1 (List.mem_append_right _ (List.mem_cons_of_mem _ tail))
      have nb : s ≠ b := by
        intro eq
        subst s
        simp only [List.mem_append] at sm
        rcases sm with (start | mid) | tail
        · exact nd.2.2 _ start _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl
        · exact nd.2.1.2.2.2 _ mid _ List.mem_cons_self rfl
        · exact nd.2.1.2.2.1.1 tail
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact marking.others s member na nb
      · exact marking.others s member nb na
    have apart (s : Run) (sm : s ∈ pre ++ middle ++ post) := (retained s sm).2
    let e : TwoRayExcursion runs line := ⟨pre, middle, post, a, b, split, aCross, bCross, apart, fresh⟩
    have read : word (pre ++ a :: (middle ++ b :: post)) = w :=
      split ▸ word_drawWord_of_order doubled
    have aBlank : a.marks = [] := pair.elim (fun eq => eq.1 ▸ marking.roofBlank) (fun eq => eq.1 ▸ marking.capBlank)
    have bBlank : b.marks = [] := pair.elim (fun eq => eq.2 ▸ marking.capBlank) (fun eq => eq.2 ▸ marking.roofBlank)
    have interior : HasInsidePortOrders e (2 * bound) := by
      intro rise caps outside first
      change a.height < b.height at rise
      have orderedPair : a = cap.run ∧ b = roof.run := by
        rcases pair with ⟨rfl, rfl⟩ | order
        · exact (levels.not_gt rise).elim
        · exact order
      let innerLo := if a.forward then line else 0
      let innerHi := if a.forward then 2 * bound else line
      let core := word (a :: (middle ++ [b]))
      have sliceRead : word (slice (pre ++ a :: (middle ++ b :: post)) innerLo innerHi) = core :=
        word_inside_of_unmarked_excursion (split ▸ valid) (split ▸ bounded)
          aCross bCross apart aBlank bBlank
      have firstTurn {r : Run} (single : pre = [r]) (blank : r.marks = []) :
          w = .west :: word (a :: (middle ++ b :: post)) := by
        have lower : r.height < a.height := by
          rw [orderedPair.1]
          exact (retained r (by simp [single])).1
        calc
          w = word (r :: a :: (middle ++ b :: post)) := by rw [← read, single]; rfl
          _ = _ := by rw [word]; simp only [blank, List.map_nil, List.nil_append, lower.not_gt, ite_false,
            List.singleton_append]
      have orders : CompatibleDrawingOrders (caps.word (word (slice
          (pre ++ a :: (middle ++ b :: post)) innerLo innerHi))) := by
        rcases outside with smallerSize | ⟨rfl, single | wrongWay⟩ |
          ⟨rfl, ⟨r, s, firstRun, lastRun, blankR, blankS⟩ | ⟨r, s, blankR, blankS, climbing, ascends | falls⟩⟩
        · apply smaller
          rw [← read]
          exact drawingSize_return_inside_lt
            (slice_inside_excursion (split ▸ valid) (split ▸ bounded) aCross bCross apart) caps smallerSize
        · obtain ⟨r, single, blank, nothing, _⟩ := single
          change post = [] at nothing
          have whole : w = .west :: core := by
            rw [firstTurn single blank, nothing]
          have nonempty : core ≠ [] := by
            cases middle with
            | nil => simp [core, word, aBlank, bBlank]
            | cons m rest => simp [core, word, aBlank]
          rw [sliceRead]
          apply prior
          rw [whole]
          exact drawingInductionSize_initial_cap core nonempty
        · obtain ⟨_, _, _, _, fall⟩ := wrongWay
          exact (rise.not_gt fall).elim
        · change post = [s] at lastRun
          have lower : s.height < b.height := ((retained s (by simp [lastRun])).1.trans levels).trans_eq
            (congrArg Run.height orderedPair.2).symm
          have finalTurn : word (a :: (middle ++ b :: post)) = core ++ [Junction.east] := by
            rw [lastRun]
            simpa only [List.cons_append, List.append_assoc, List.nil_append, core, lower, ite_true] using
              word_snoc_unmarked (a :: middle) b s blankS
          have whole : w = Junction.west :: core ++ [Junction.east] := by
            rw [firstTurn firstRun blankR, finalTurn, List.cons_append]
          rw [sliceRead]
          apply prior
          rw [whole]
          exact drawingInductionSize_two_caps core
        · obtain ⟨prePair, postEmpty, next, _⟩ := ascends
          change pre = [r, s] at prePair
          change post = [] at postEmpty
          change s.height < a.height at next
          have whole : w = .west :: .west :: core := by
            rw [← read, prePair, postEmpty]
            change word (r :: s :: a :: (middle ++ [b])) = _
            rw [word, word]
            simp only [core, blankR, blankS, List.map_nil, List.nil_append, climbing.not_gt, next.not_gt,
              ite_false, List.singleton_append]
          rw [sliceRead]
          apply prior
          rw [whole]
          exact drawingInductionSize_two_caps_of_west_pair core
        · exact (rise.not_gt falls.2.2.2).elim
      have ports := orders_of_two_high_excursion (split ▸ valid)
        (split ▸ bounded) aCross bCross apart (split ▸ fresh) rise
        (by rw [← split, orderedPair.2]; exact balance) caps orders first
      rwa [← split] at ports
    refine ⟨e, ?_, interior, ?_, ?_⟩
    · rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨roofLevel, capLevel⟩
      · exact Or.inr ⟨capLevel, roofLevel⟩
    · exact marking.even_excursion_length valid split pair balance
    · let lo := if a.forward then 0 else line
      let hi := if a.forward then line else 2 * bound
      let out := pre ++ a.clipped lo hi :: b.clipped lo hi :: post
      obtain ⟨raw, prefixSize, excursionSize, excursionWord⟩ := turnShortcutWords_of_unmarked_crossings
        (split ▸ valid) aCross bCross apart aBlank bBlank (by simp [aBlank]) (by simp [bBlank])
        (Run.clipped_height ..) (Run.clipped_height ..) (marking.even_excursion_length valid split pair balance)
      let words : TurnShortcutWords w (word out) := raw.reindexOriginal read
      have prefixRead : words.before.length = (pre.map (fun r => r.marks.length + 1)).sum :=
        prefixSize
      have excursionRead : words.excursion.length = (middle.map (fun r => r.marks.length + 1)).sum + 1 :=
        excursionSize
      obtain ⟨leftHeight, rightHeight, leftDirection, _⟩ := height_at_shortcut_ports doubled split words aBlank bBlank
        prefixRead excursionRead
      have atRoof (p : Gap w) (level : h (gapRun w p) = roof.run.height) : p = g :=
        alone p (inj (level.trans roofLevel))
      have atCap (p : Gap w) (level : h (gapRun w p) = cap.run.height) : p = q :=
        capAlone p (inj (level.trans capLevel))
      have ports : (words.leftPort = g ∧ words.rightPort = q) ∨
          (words.leftPort = q ∧ words.rightPort = g) := by
        rcases pair with ⟨ra, rb⟩ | ⟨ra, rb⟩
        · exact Or.inl ⟨atRoof _ (leftHeight.trans (congrArg Run.height ra)),
            atCap _ (rightHeight.trans (congrArg Run.height rb))⟩
        · exact Or.inr ⟨atCap _ (leftHeight.trans (congrArg Run.height ra)),
            atRoof _ (rightHeight.trans (congrArg Run.height rb))⟩
      have suffixRead : words.after.length = (post.map (fun r => r.marks.length + 1)).sum := by
        have count := word_length_from_run_sizes (runs := pre ++ a :: (middle ++ b :: post)) (by simp)
        rw [read, words.originalRead] at count
        simp only [List.length_append, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          aBlank, bBlank, List.length_nil, Nat.zero_add, prefixRead, excursionRead] at count
        omega
      by_cases empty : middle = []
      · have adjacent : words.leftPort.val + 1 = words.rightPort.val := by
          change words.before.length + 1 = words.before.length + words.excursion.length
          simp [excursionRead, empty]
        refine Or.inl ⟨empty, ?_⟩
        rcases ports with ⟨left, right⟩ | ⟨left, right⟩
        · exact Or.inl (by simpa only [left, right] using adjacent)
        · exact Or.inr (by simpa only [left, right] using adjacent)
      apply Or.inr
      have top : (if a.height < b.height then b else a) = roof.run := by
        rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [levels.not_gt]
        · simp [levels]
      have short := check_slice_outside_two_high_runs (split ▸ valid)
        (split ▸ bounded) aCross bCross apart (split ▸ fresh) (by rw [top, ← split]; exact balance) empty
      have eqOut : slice (pre ++ a :: (middle ++ b :: post)) lo hi = out := short.2.1
      have shortValid : check out = true := by rw [← eqOut]; exact short.1
      have shortSize : drawingSize (word out) < drawingSize w := by
        rw [← read, ← eqOut]
        exact short.2.2
      have data := exteriorColumnData_of_unmarked_crossings (split ▸ valid) (split ▸ bounded)
        aCross bCross apart aBlank bBlank words prefixRead excursionRead
      have cost : 0 < (middle.map (fun r => r.marks.length + 1)).sum := by
        cases middle with
        | nil => exact (empty rfl).elim
        | cons r rs => simp
      have chronological : words.leftPort < words.rightPort := by
        change words.before.length < words.before.length + words.excursion.length
        have odd := words.oddLength
        omega
      obtain ⟨oriented, sameLine⟩ : ∃ oriented : TwoCeilingCut x words.leftPort words.rightPort,
          oriented.left = cut.left := by
        rcases ports with ⟨left, right⟩ | ⟨left, right⟩
        · rw [left, right]
          exact ⟨cut, rfl⟩
        · rw [left, right]
          exact ⟨cut.swap, rfl⟩
      have opposite : g.val % 2 ≠ q.val % 2 := by
        have diff : words.leftPort.val % 2 ≠ words.rightPort.val % 2 := by
          change words.before.length % 2 ≠ (words.before.length + words.excursion.length) % 2
          have odd := words.oddLength
          omega
        rcases ports with ⟨left, right⟩ | ⟨left, right⟩
        · rwa [left, right] at diff
        · rw [left, right] at diff
          exact diff.symm
      have columns : words.exteriorColumns = DiagramCut.pieceColumns (x := y)
          (cut := line) (!a.forward) := by
        rw [← leftDirection]
        ext p
        have side := oriented.doubled_hasGap_iff order chronological (!goingRight w words.leftPort.val) p
        rw [sameLine] at side
        rw [words.mem_exteriorColumns, DiagramCut.mem_pieceColumns, side]
        change (p.val ≤ words.before.length ∨ words.before.length + words.excursion.length ≤ p.val) ↔ _
        cases goingRight w words.leftPort.val <;> simp [TurnShortcutWords.leftPort, TurnShortcutWords.rightPort]
      have interiorColumns : words.interiorInterval.columns = DiagramCut.pieceColumns (x := y)
          (cut := line) a.forward := by
        rw [← leftDirection]
        ext p
        have side := oriented.doubled_hasGap_iff order chronological (goingRight w words.leftPort.val) p
        rw [sameLine] at side
        rw [words.mem_interiorColumns, DiagramCut.mem_pieceColumns, side, ite_eq_left rfl]
        rfl
      have exterior : HasExteriorWallOrder e x h g q (word out) := by
        refine ⟨words, prefixRead, suffixRead, excursionRead, (by rw [excursionRead]; omega), excursionWord, ports,
          opposite, leftHeight, rightHeight, leftDirection, columns, interiorColumns, ?_, ?_, ?_⟩
        · obtain ⟨left, right⟩ := exterior_overlaps_of_single_runs doubled split (split ▸ valid)
            aCross bCross apart words aBlank bBlank prefixRead excursionRead
          simpa only [GapOverlap, y, Nat.mul_lt_mul_left (by decide : 0 < 2)] using And.intro left right
        · intro first
          obtain ⟨walls, clear, bound, nested⟩ := words.exists_exterior_order_of_clipped_data
            (by rw [excursionRead]; omega) lo hi data doubled split shortValid (smaller _ shortSize) first
          refine ⟨walls, clear, bound, fun p q hp hq lt ov => nested p q hp hq lt ?_⟩
          exact ⟨Nat.mul_lt_mul_of_pos_left ov.1 (by decide), Nat.mul_lt_mul_of_pos_left ov.2 (by decide)⟩
        · intro rise caps enough first
          let innerLo := if a.forward then line else 0
          let innerHi := if a.forward then 2 * bound else line
          have core : word (slice runs innerLo innerHi) = words.excursion := by
            rw [split, word_inside_of_unmarked_excursion (split ▸ valid) (split ▸ bounded)
              aCross bCross apart aBlank bBlank]
            exact excursionWord.symm
          have insideData (p : Gap (word (slice runs innerLo innerHi))) :
              (columnData (slice runs innerLo innerHi))[p.val]? =
                ((columnData runs)[words.before.length + p.val]?).map (clipColumnDatum innerLo innerHi) := by
            have atP := interiorColumnData_of_unmarked_excursion
              (split ▸ valid) (split ▸ bounded) aCross bCross apart aBlank bBlank
            let index := p.cast (congrArg (fun rs => (word (slice rs innerLo innerHi)).length + 1) split)
            have indexVal : index.val = p.val := rfl
            have readData := atP index
            rw [indexVal] at readData
            change (columnData (slice (pre ++ a :: (middle ++ b :: post)) innerLo innerHi))[p.val]? =
              ((columnData (pre ++ a :: (middle ++ b :: post)))[(pre.map
                (fun r => r.marks.length + 1)).sum + p.val]?).map (clipColumnDatum innerLo innerHi) at readData
            rw [← split, ← prefixRead] at readData
            exact readData
          have insideOrdered : (slice runs innerLo innerHi).all Run.wellOrdered = true := by
            apply List.all_eq_true.mpr
            intro r rm
            obtain ⟨s, sm, positive, rfl⟩ := mem_slice.mp rm
            exact Run.clipped_ordered (List.all_eq_true.mp (ordered_of_check valid) s sm) positive
          obtain ⟨walls, bounds, nested, exposed⟩ := words.exists_transferred_interior_order core
            innerLo innerHi insideData doubled rfl insideOrdered (interior rise caps enough) first
          refine ⟨walls, bounds, fun p q hp hq lt ov => nested p q hp hq lt ?_, exposed⟩
          exact ⟨Nat.mul_lt_mul_of_pos_left ov.1 (by decide), Nat.mul_lt_mul_of_pos_left ov.2 (by decide)⟩
      have sliceRead : slice runs lo hi = out := split.symm ▸ eqOut
      change check (slice runs lo hi) = true ∧ slice runs lo hi = out ∧
        drawingSize (word (slice runs lo hi)) < drawingSize w ∧ HasExteriorWallOrder e x h g q (word (slice runs lo hi))
      rw [sliceRead]
      exact ⟨shortValid, rfl, shortSize, exterior⟩
  obtain ⟨pre, middle, post, split | split⟩ :=
    split_at_two_runs roof.runMem cap.runMem (fun eq => levels.ne (congrArg Run.height eq.symm))
  · exact factor split roofCross capCross (Or.inl ⟨rfl, rfl⟩)
  · exact factor split capCross roofCross (Or.inr ⟨rfl, rfl⟩)

/-- Orders supplied by induction for the exterior shortcut and the
interior with exposed ports. -/
def HasClippedOrders (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat) : Prop :=
  let runs := drawWord (fun p => 2 * x p) h
  let line := 2 * cut.left + 1
  ∃ (bound : Nat) (e : TwoRayExcursion runs line), (∀ p, x p ≤ bound) ∧
    (∀ onLeft, cut.SliceRoots h bound onLeft) ∧
    (e.entering.height = h (gapRun w g) ∧ e.leaving.height = h (gapRun w q) ∨
      e.entering.height = h (gapRun w q) ∧ e.leaving.height = h (gapRun w g)) ∧
    HasInsidePortOrders e (2 * bound) ∧
    (e.middle.map (fun r => r.marks.length + 1)).sum % 2 = 0 ∧
    ((e.middle = [] ∧ (g.val + 1 = q.val ∨ q.val + 1 = g.val)) ∨
      let lo := if e.entering.forward then 0 else line
      let hi := if e.entering.forward then line else 2 * bound
      let out := slice runs lo hi
      check out = true ∧ out = e.pre ++ e.entering.clipped lo hi :: e.leaving.clipped lo hi :: e.post ∧
        CompatibleDrawingOrders (word out) ∧ HasExteriorWallOrder e x h g q (word out))

theorem hasClippedOrders (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (withinRoof : ∀ p : Gap w, (gapSegment order inj p).Within (gapSegment order inj g))
    (withinCap : ∀ p : Gap w, p ≠ g → (gapSegment order inj p).Within (gapSegment order inj q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u) :
    cut.HasClippedOrders h := by
  let bound := Finset.univ.sup x
  have within (p : WordPoint w) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  have roots (onLeft : Bool) := cut.exists_slice_roots order inj checked withinRoof withinCap within onLeft
  obtain ⟨e, levels, ports, even, empty | ⟨valid, shape, less, exterior⟩⟩ :=
    cut.exists_doubled_shortcut order inj checked low below invisible prior within
  · exact ⟨bound, e, within, roots, levels, ports, even, Or.inl empty⟩
  · exact ⟨bound, e, within, roots, levels, ports, even,
      Or.inr ⟨valid, shape, prior _ (drawingInductionSize_lt_of_drawingSize_lt less), exterior⟩⟩

end MapFolding.ComponentAssembly.TwoCeilingCut
