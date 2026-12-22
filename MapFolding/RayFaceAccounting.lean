import MapFolding.RayFaces

/-! Each straight event on a nonexterior face counts one visible ray
occurrence on one of the face's ceiling gaps. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayParity RayGeometry RayFaces Cslib.Complexity Graph

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

/-- The drawn segment of an indexed word gap. -/
noncomputable def gapSegment (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1)) :
    RayDiagram.Segment (RayDiagram.drawWord x height) :=
  let witness := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
  let spec := Classical.choose_spec witness
  ⟨Classical.choose witness, x (gapLeft word g), x (gapRight word g), spec.1,
    DiagramSeparator.gap_segment order injective spec.1 spec.2.1 spec.2.2.1 spec.2.2.2⟩

theorem gapSegment_height (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1)) :
    (gapSegment order injective g).run.height = height (gapRun word g) :=
  (Classical.choose_spec (RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g)).2.1

/-- A gap that exhausts its run has the same endpoints as that run. -/
theorem run_points_of_unique_gap {g : Fin (word.length + 1)}
    (alone : ∀ p, gapRun word p = gapRun word g → p = g) :
    (runLeftPoint g).val = gapLeft word g ∧ (runRightPoint g).val = gapRight word g := by
  have starts := alone _ (firstRunGap_same g)
  have ends := alone _ (lastRunGap_same g)
  cases dir : goingRight word g.val <;>
    simp [runLeftPoint, runRightPoint, gapLeft, gapRight, starts, ends, dir]

/-- A run with a single word gap has no ray markers. -/
theorem gapSegment_unmarked_of_unique_gap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {g : Fin (word.length + 1)} (alone : ∀ p, gapRun word p = gapRun word g → p = g) :
    (gapSegment order injective g).run.marks = [] := by
  let seg := gapSegment order injective g
  have endpoints := (Classical.choose_spec (RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g)).2.2
  change seg.run.left = x (runLeftPoint g).val ∧ seg.run.right = x (runRightPoint g).val at endpoints
  obtain ⟨left, right⟩ := run_points_of_unique_gap alone
  rw [left, right] at endpoints
  have segment : (seg.run.left, seg.run.right) ∈ seg.run.segments := by
    rw [endpoints.1, endpoints.2]
    exact seg.segmentMem
  have ordered := List.all_eq_true.mp (RayDiagram.ordered_of_check checked) seg.run seg.runMem
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro mark mem
  exact seg.run.no_point_inside_segment ordered segment
    (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mem)))
    (seg.run.mark_inside ordered mem)

private theorem gapSegment_eq_of_bounds (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Fin (word.length + 1)}
    {s : RayDiagram.Segment (RayDiagram.drawWord x height)}
    (h : s.run.height = height (gapRun word g))
    (lo : s.left = x (gapLeft word g)) (hi : s.right = x (gapRight word g)) :
    s = gapSegment order injective g := by
  have same := RayDiagram.drawWord_run_eq_of_height injective s.runMem (gapSegment order injective g).runMem
    (h.trans (gapSegment_height order injective g).symm)
  have ext {runs : List RayDiagram.Run} (a b : RayDiagram.Segment runs)
      (hr : a.run = b.run) (hl : a.left = b.left) (hi : a.right = b.right) : a = b := by
    cases a
    cases b
    cases hr
    cases hl
    cases hi
    rfl
  exact ext _ _ same lo hi

private theorem ofColumn_data (order : RayDiagram.WordDrawingOrder x height)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (g : Fin (word.length + 1)) :
    let s := RayDiagram.Segment.ofColumn checked
      (Fin.cast (congrArg (fun w : List Junction => w.length + 1)
        (RayDiagram.word_drawWord_of_order order).symm) g)
    s.run.height = height (gapRun word g) ∧ s.traversalEndpoints = (x g.castSucc, x g.succ) := by
  let runs := RayDiagram.drawWord x height
  let j := Fin.cast (congrArg (fun w : List Junction => w.length + 1)
    (RayDiagram.word_drawWord_of_order order).symm) g
  let s := RayDiagram.Segment.ofColumn checked j
  have data := (RayDiagram.Segment.all_traversalData runs).trans (RayDiagram.drawWord_traversalData order)
  have pick := congrArg (fun xs : List (Nat × Nat × Nat) => xs[g.val]?) data
  have nonempty : runs ≠ [] := by simp [runs, RayDiagram.drawWord, RayDiagram.draw]
  have bound : g.val < (RayDiagram.Segment.all runs).length := by
    rw [RayDiagram.Segment.all_length nonempty,
      RayDiagram.word_drawWord_of_order order]
    exact g.isLt
  have find : (RayDiagram.Segment.all runs)[g.val] = s := rfl
  have index : g.val < (List.finRange (word.length + 1)).length := by simpa using g.isLt
  have input : (List.finRange (word.length + 1))[g.val] = g := Fin.ext (by simp)
  change ((RayDiagram.Segment.all runs).map (fun t => (t.run.height, t.traversalEndpoints)))[g.val]? =
    ((List.finRange (word.length + 1)).map (fun k => (height (gapRun word k), x k.castSucc, x k.succ)))[g.val]? at pick
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem?_eq_getElem index, find, input] at pick
  exact Prod.mk.inj (Option.some.inj pick)

/-- The segment of a drawn gap occurs at that gap's index in the
centerline traversal. -/
theorem gapSegment_eq_ofColumn (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (g : Fin (word.length + 1)) :
    gapSegment order injective g =
      RayDiagram.Segment.ofColumn checked
        (Fin.cast (congrArg (fun w : List Junction => w.length + 1)
          (RayDiagram.word_drawWord_of_order order).symm) g) := by
  let j := Fin.cast (congrArg (fun w : List Junction => w.length + 1)
    (RayDiagram.word_drawWord_of_order order).symm) g
  let s := RayDiagram.Segment.ofColumn checked j
  have atIndex : s.run.height = height (gapRun word g) ∧ s.traversalEndpoints = (x g.castSucc, x g.succ) :=
    ofColumn_data order checked g
  have bounds : s.left = x (gapLeft word g) ∧ s.right = x (gapRight word g) := by
    have wide := s.nonempty checked
    have gaps := order.gaps g
    have same := atIndex.2
    cases df : s.run.forward <;> cases dir : goingRight word g.val <;>
      simp only [RayDiagram.Segment.traversalEndpoints, df, gapLeft, gapRight, dir, Bool.false_eq_true,
        ite_false, ite_true, Prod.mk.injEq] at same gaps ⊢ <;> omega
  exact (gapSegment_eq_of_bounds order injective atIndex.1 bounds.1 bounds.2).symm

/-- The traversal endpoints of the indexed gap are its consecutive
word points. -/
theorem gapSegment_traversalEndpoints (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (g : Fin (word.length + 1)) :
    (gapSegment order injective g).traversalEndpoints = (x g.castSucc, x g.succ) := by
  rw [gapSegment_eq_ofColumn order injective checked]
  exact (ofColumn_data order checked g).2

/-- Distinct indexed gaps give distinct segments of the drawn runs. -/
theorem gapSegment_injective (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) : Function.Injective (gapSegment order injective) := by
  intro g k eq
  exact gap_eq_of_height_endpoints order injective
    ((gapSegment_height order injective g).symm.trans
      ((congrArg (fun s => s.run.height) eq).trans (gapSegment_height order injective k)))
    (congrArg RayDiagram.Segment.left eq) (congrArg RayDiagram.Segment.right eq)

/-- Indexed gaps are in bijection with the segments of the drawn runs. -/
theorem gapSegment_bijective (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) : Function.Bijective (gapSegment order injective) := by
  refine ⟨gapSegment_injective order injective, fun s => ?_⟩
  obtain ⟨g, atHeight, atLeft, atRight⟩ :=
    DiagramSeparator.gap_of_segment order injective s.runMem s.segmentMem
  exact ⟨g, (gapSegment_eq_of_bounds order injective atHeight atLeft atRight).symm⟩

private abbrev Mark := Nat × RayMatching.Ray

private def visibleAt {runs : List RayDiagram.Run} (s : RayDiagram.Segment runs)
    (lower : RayDiagram.Run) (m : Mark) : Bool :=
  s.left < m.1 && m.1 < s.right && RayDiagram.visible runs lower s.run m.1

/-- Retain the lower run when listing each visible occurrence. -/
private def visibleOccurrences {runs : List RayDiagram.Run} (s : RayDiagram.Segment runs) :
    List (RayDiagram.Run × Mark) :=
  runs.flatMap fun lower => (lower.marks.filter (visibleAt s lower)).map (lower, ·)

private theorem mem_visibleOccurrences {runs : List RayDiagram.Run} {s : RayDiagram.Segment runs}
    {lower : RayDiagram.Run} {m : Mark} :
    (lower, m) ∈ visibleOccurrences s ↔
      lower ∈ runs ∧ m ∈ lower.marks ∧ s.left < m.1 ∧ m.1 < s.right ∧
        RayDiagram.visible runs lower s.run m.1 = true := by
  constructor
  · intro h
    obtain ⟨r, rm, rs⟩ := List.mem_flatMap.mp h
    obtain ⟨p, pm, eq⟩ := List.mem_map.mp rs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨mark, cond⟩ := List.mem_filter.mp pm
    simp only [visibleAt, Bool.and_eq_true, decide_eq_true_eq] at cond
    exact ⟨rm, mark, cond.1.1, cond.1.2, cond.2⟩
  · rintro ⟨hr, hm, left, right, vis⟩
    exact List.mem_flatMap.mpr ⟨lower, hr, List.mem_map.mpr
      ⟨m, List.mem_filter.mpr ⟨hm, by simp [visibleAt, left, right, vis]⟩, rfl⟩⟩

private theorem visibleOccurrences_length {runs : List RayDiagram.Run} (s : RayDiagram.Segment runs) :
    (visibleOccurrences s).length = (RayDiagram.visibleMarks runs s.run s.left s.right).length := by
  simp only [visibleOccurrences, RayDiagram.visibleMarks, List.length_flatMap, List.length_map]
  rfl

private theorem tagged_flatMap_nodup {α β : Type*} {l : List α} (nd : l.Nodup) (f : α → List β)
    (pieces : ∀ a ∈ l, (f a).Nodup) :
    (l.flatMap fun a => (f a).map (a, ·)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a ha => (pieces a ha).map (fun _ _ eq => congrArg Prod.snd eq), ?_⟩
  apply nd.imp
  intro a b neq p pa pb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp pa
  obtain ⟨_, _, same⟩ := List.mem_map.mp pb
  exact neq (congrArg Prod.fst same.symm)

private theorem marks_nodup {r : RayDiagram.Run} (ordered : r.wellOrdered = true) : r.marks.Nodup := by
  have orderedMarks : (r.marksLeftToRight.map Prod.fst).Nodup :=
    (List.pairwise_map.mpr (r.marks_increasing ordered)).imp Nat.ne_of_lt
  have distinct := orderedMarks.of_map Prod.fst
  cases forward : r.forward <;> simpa [RayDiagram.Run.marksLeftToRight, forward] using distinct

private theorem visibleOccurrences_nodup (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (s : RayDiagram.Segment (RayDiagram.drawWord x height)) :
    (visibleOccurrences s).Nodup := by
  unfold visibleOccurrences
  apply tagged_flatMap_nodup
  · exact (RayDiagram.drawWord_heights_nodup (x := x) injective).of_map _
  · intro r mem
    exact (marks_nodup ((RayDiagram.drawWord_localGeometry_of_order order).2.1 r mem)).filter _

private theorem visible_occurrence_origin (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Fin (word.length + 1)} {p : RayDiagram.Run × Mark}
    (mem : p ∈ visibleOccurrences (gapSegment order injective g)) :
    ∃ (j : Fin word.length) (color : RayMatching.Ray), toRay word[j.val] = some color ∧
      p.1.height = height (gapRun word j.castSucc) ∧ p.2 = (x (markerPoint j), color) ∧
      InGap x (markerPoint j) g ∧ height (gapRun word j.castSucc) < height (gapRun word g) := by
  obtain ⟨lower, mark⟩ := p
  obtain ⟨inRuns, marked, left, right, visible⟩ := mem_visibleOccurrences.mp mem
  obtain ⟨j, color, read, atHeight, atMark⟩ := RayDiagram.drawWord_mark_origin_of_order order inRuns marked
  have below := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp visible).1).1
  rw [atMark] at left right
  rw [atHeight, gapSegment_height order injective g] at below
  exact ⟨j, color, read, atHeight, atMark, ⟨left, right⟩, below⟩

/-- A constrained gap with a visible mark has at least three distinct
strictly lower gaps overlapping it. Balance requires two visible rays,
whose incident gaps occupy at least three positions of the word. -/
theorem three_lower_gaps_of_visible_constrained (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {g : Fin (word.length + 1)}
    (covered : RayDiagram.constrained (RayDiagram.drawWord x height)
      (gapSegment order injective g).run (x (gapLeft word g)) (x (gapRight word g)) = true)
    (marked : RayDiagram.visibleMarks (RayDiagram.drawWord x height)
      (gapSegment order injective g).run (x (gapLeft word g)) (x (gapRight word g)) ≠ []) :
    ∃ a b c : Fin (word.length + 1), a < b ∧ b < c ∧
      (height (gapRun word a) < height (gapRun word g) ∧ GapOverlap x a g) ∧
      (height (gapRun word b) < height (gapRun word g) ∧ GapOverlap x b g) ∧
      (height (gapRun word c) < height (gapRun word g) ∧ GapOverlap x c g) := by
  let s := gapSegment order injective g
  let marks := visibleOccurrences s
  have notNil : marks ≠ [] := by
    intro nil
    have len := visibleOccurrences_length s
    change marks.length = _ at len
    rw [nil] at len
    exact marked (List.length_eq_zero_iff.mp len.symm)
  have even : Even marks.length := by
    rw [show marks.length = _ from visibleOccurrences_length s]
    exact RayDiagram.even_visibleMarks_of_check checked s.runMem s.segmentMem covered
  obtain ⟨p, rest, split⟩ := List.exists_cons_of_ne_nil notNil
  have hasSecond : rest ≠ [] := by
    rintro rfl
    obtain ⟨m, twice⟩ := even
    rw [split] at twice
    simp at twice
    omega
  obtain ⟨q, tail, more⟩ := List.exists_cons_of_ne_nil hasSecond
  have both : marks = p :: q :: tail := split.trans (congrArg (p :: ·) more)
  have pMem : p ∈ marks := both.symm ▸ List.mem_cons_self
  have qMem : q ∈ marks := both.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have nodup : marks.Nodup := visibleOccurrences_nodup order injective s
  have pNeQ : p ≠ q := by
    intro eq
    rw [both, eq] at nodup
    exact (List.nodup_cons.mp nodup).1 List.mem_cons_self
  obtain ⟨j, rayJ, readJ, hJ, mJ, insideJ, lowJ⟩ := visible_occurrence_origin order injective pMem
  obtain ⟨k, rayK, readK, hK, mK, insideK, lowK⟩ := visible_occurrence_origin order injective qMem
  have distinct : j ≠ k := by
    rintro rfl
    have sameColor := Option.some.inj (readJ.symm.trans readK)
    have sameRun := RayDiagram.drawWord_run_eq_of_height injective
      (mem_visibleOccurrences.mp pMem).1 (mem_visibleOccurrences.mp qMem).1 (hJ.trans hK.symm)
    exact pNeQ (Prod.ext sameRun (mJ.trans (sameColor ▸ mK.symm)))
  let eligible (a : Fin (word.length + 1)) : Prop :=
    height (gapRun word a) < height (gapRun word g) ∧ GapOverlap x a g
  have ports {i : Fin word.length} {color : RayMatching.Ray} (read : toRay word[i.val] = some color)
      (inside : InGap x (markerPoint i) g) (low : height (gapRun word i.castSucc) < height (gapRun word g)) :
      eligible i.castSucc ∧ eligible i.succ := by
    have ray : (word.get i).switchWalls = true := (switchWalls_eq_isRay i).trans (by simp [read])
    have overlapL := (RayDiagram.gap_overlap_at_end inside (order.gaps i.castSucc) (Or.inr rfl)).symm
    have overlapR := (RayDiagram.gap_overlap_at_end inside (order.gaps i.succ) (Or.inl rfl)).symm
    exact ⟨⟨low, overlapL⟩, ⟨by rwa [← ray_same_run i ray], overlapR⟩⟩
  have select {i k : Fin word.length} (before : i < k)
      (eligibleI : eligible i.castSucc ∧ eligible i.succ) (eligibleK : eligible k.castSucc ∧ eligible k.succ) :
      ∃ a b c : Fin (word.length + 1), a < b ∧ b < c ∧ eligible a ∧ eligible b ∧ eligible c :=
    ⟨i.castSucc, i.succ, k.succ, Nat.lt_succ_self _, Nat.succ_lt_succ before,
      eligibleI.1, eligibleI.2, eligibleK.2⟩
  rcases lt_or_gt_of_ne distinct with before | after
  · exact select before (ports readJ insideJ lowJ) (ports readK insideK lowK)
  · exact select after (ports readK insideK lowK) (ports readJ insideJ lowJ)

private theorem visible_ceiling_unique (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {lower : RayDiagram.Run}
    {s t : RayDiagram.Segment (RayDiagram.drawWord x height)} {m : Nat}
    (sn : s.left < m ∧ m < s.right) (tn : t.left < m ∧ m < t.right)
    (sv : RayDiagram.visible (RayDiagram.drawWord x height) lower s.run m = true)
    (tv : RayDiagram.visible (RayDiagram.drawWord x height) lower t.run m = true) : s = t := by
  have noBetween {u : RayDiagram.Run} {v : RayDiagram.Segment (RayDiagram.drawWord x height)}
      (seen : RayDiagram.visible (RayDiagram.drawWord x height) lower v.run m = true)
      (mem : u ∈ RayDiagram.drawWord x height) (cover : u.covers m = true)
      (low : lower.height < u.height) (high : u.height < v.run.height) : False := by
    have yes : ((RayDiagram.drawWord x height).any fun r =>
        lower.height < r.height && r.height < v.run.height && r.covers m) = true :=
      List.any_eq_true.mpr ⟨u, mem, by simp [low, high, cover]⟩
    simp [RayDiagram.visible, yes] at seen
  have sFacts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sv).1
  have tFacts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tv).1
  have heightEq : s.run.height = t.run.height := by
    rcases lt_trichotomy s.run.height t.run.height with below | eq | above
    · exact (noBetween tv s.runMem sFacts.2 (of_decide_eq_true sFacts.1) below).elim
    · exact eq
    · exact (noBetween sv t.runMem tFacts.2 (of_decide_eq_true tFacts.1) above).elim
  have runEq := RayDiagram.drawWord_run_eq_of_height injective s.runMem t.runMem heightEq
  have endpoints : (s.left, s.right) = (t.left, t.right) := by
    by_contra different
    have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 s.run s.runMem
    have separated := s.run.segments_separated ordered s.segmentMem (runEq.symm ▸ t.segmentMem) different
    omega
  obtain ⟨sl, sr, su, sm, ss⟩ := s
  obtain ⟨tl, tr, tu, tm, ts⟩ := t
  cases runEq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj endpoints
  rfl

private abbrev Occurrence (word : List Junction) :=
  Fin (word.length + 1) × (RayDiagram.Run × Mark)

/-- The indexed gaps seen from below on the given face. -/
noncomputable def ceilingGaps (r : RotationSystem (graph x height)) (f : r.Face) :
    List (Fin (word.length + 1)) := by
  classical
  exact (List.finRange _).filter fun g => decide ((Quotient.mk _ (ceilingDart x height g) : r.Face) = f)

theorem mem_ceilingGaps (r : RotationSystem (graph x height)) {f : r.Face}
    {g : Fin (word.length + 1)} :
    g ∈ ceilingGaps r f ↔ (Quotient.mk _ (ceilingDart x height g) : r.Face) = f := by
  classical
  simp [ceilingGaps]

private noncomputable def faceOccurrences (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (r : RotationSystem (graph x height)) (f : r.Face) :
    List (Occurrence word) :=
  (ceilingGaps r f).flatMap fun g => (visibleOccurrences (gapSegment order injective g)).map (g, ·)

private theorem mem_faceOccurrences (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (r : RotationSystem (graph x height)) {f : r.Face}
    {p : Occurrence word} :
    p ∈ faceOccurrences order injective r f ↔
      (Quotient.mk _ (ceilingDart x height p.1) : r.Face) = f ∧
        p.2 ∈ visibleOccurrences (gapSegment order injective p.1) := by
  constructor
  · intro h
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp hs
    exact ⟨(mem_ceilingGaps r).mp hg, sm⟩
  · rintro ⟨hg, hs⟩
    exact List.mem_flatMap.mpr ⟨p.1, (mem_ceilingGaps r).mpr hg, List.mem_map_of_mem hs⟩

private theorem faceOccurrences_nodup (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (r : RotationSystem (graph x height)) (f : r.Face) :
    (faceOccurrences order injective r f).Nodup := by
  unfold faceOccurrences
  apply tagged_flatMap_nodup
  · exact (List.nodup_finRange _).filter _
  · intro g _
    exact visibleOccurrences_nodup order injective (gapSegment order injective g)


private theorem visibleOccurrences_map_mark {runs : List RayDiagram.Run} (s : RayDiagram.Segment runs) :
    (visibleOccurrences s).map Prod.snd = RayDiagram.visibleMarks runs s.run s.left s.right := by
  simp [visibleOccurrences, RayDiagram.visibleMarks, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

private theorem sum_turns (marks : List Mark) :
    (marks.map (fun m => m.2.turn)).sum = RayMatching.balance (marks.map Prod.snd) := by
  induction marks with
  | nil => rfl
  | cons m rest ih => simp only [List.map_cons, List.sum_cons, RayMatching.balance, ih]

section IndexedBalance

open RayMatching

/-- A ray marker visible in a gap, specified by word indices and the
horizontal spans of the intermediate runs. -/
def VisibleToGap (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (j : Fin word.length) (g : Fin (word.length + 1)) : Prop :=
  (word.get j).switchWalls = true ∧ InGap x (markerPoint j) g ∧
    height (gapRun word j.castSucc) < height (gapRun word g) ∧
    ¬ ∃ k : Fin (word.length + 1),
      height (gapRun word j.castSucc) < height (gapRun word k) ∧
      height (gapRun word k) < height (gapRun word g) ∧
      x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val

instance (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (j : Fin word.length) (g : Fin (word.length + 1)) : Decidable (VisibleToGap x height j g) := by
  unfold VisibleToGap InGap
  infer_instance

private theorem visible_iff_clear_of_gap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {j : Fin word.length} {g : Fin (word.length + 1)}
    {lower : RayDiagram.Run} (lowerHeight : lower.height = height (gapRun word j.castSucc))
    (inside : InGap x (markerPoint j) g) :
    RayDiagram.visible (RayDiagram.drawWord x height) lower (gapSegment order injective g).run
      (x (markerPoint j)) = true ↔
      height (gapRun word j.castSucc) < height (gapRun word g) ∧
      ¬ ∃ k : Fin (word.length + 1),
        height (gapRun word j.castSucc) < height (gapRun word k) ∧
        height (gapRun word k) < height (gapRun word g) ∧
        x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val := by
  let upper := gapSegment order injective g
  have upperHeight : upper.run.height = height (gapRun word g) := gapSegment_height order injective g
  have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 upper.run upper.runMem
  obtain ⟨l, r⟩ := RayDiagram.Run.segment_endpoints_mem upper.segmentMem
  have covers : upper.run.covers (x (markerPoint j)) = true := by
    have nearLeft := (upper.run.point_between_edges ordered l).1.trans inside.1.le
    have nearRight := inside.2.le.trans (upper.run.point_between_edges ordered r).2
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true nearLeft, decide_eq_true nearRight⟩
  have blockers :
      ((RayDiagram.drawWord x height).any fun r =>
        lower.height < r.height && r.height < upper.run.height && r.covers (x (markerPoint j))) = true ↔
      ∃ k : Fin (word.length + 1),
        height (gapRun word j.castSucc) < height (gapRun word k) ∧
        height (gapRun word k) < height (gapRun word g) ∧
        x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, RayDiagram.Run.covers,
      lowerHeight, upperHeight]
    constructor
    · intro yes
      obtain ⟨r, hr, ⟨low, high⟩, l, u⟩ := yes
      obtain ⟨k, atHeight, left, right⟩ := RayDiagram.drawWord_run_span_of_gaps order.gaps hr
      exact ⟨k, atHeight ▸ low, atHeight ▸ high, left ▸ l, right ▸ u⟩
    · rintro ⟨k, low, high, l, u⟩
      obtain ⟨r, hr, atHeight, left, right⟩ := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective k
      exact ⟨r, hr, ⟨atHeight.symm ▸ low, atHeight.symm ▸ high⟩, left.symm ▸ l, right.symm ▸ u⟩
  change RayDiagram.visible _ lower upper.run _ = true ↔ _
  simp only [RayDiagram.visible, covers, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.eq_false_iff]
  exact and_congr (by rw [lowerHeight, upperHeight]) (not_congr blockers)

private theorem visibleToGap_of_occurrence (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Fin (word.length + 1)}
    {p : RayDiagram.Run × Mark} (mem : p ∈ visibleOccurrences (gapSegment order injective g)) :
    ∃ j : Fin word.length, VisibleToGap x height j g ∧
      p.1.height = height (gapRun word j.castSucc) ∧
      p.2 = (x (markerPoint j), p.2.2) ∧ toRay (word.get j) = some p.2.2 := by
  obtain ⟨j, color, read, atHeight, mark, inside, _⟩ := visible_occurrence_origin order injective mem
  have seen := (mem_visibleOccurrences.mp mem).2.2.2.2
  have atX : p.2.1 = x (markerPoint j) := congrArg Prod.fst mark
  have atColor : p.2.2 = color := congrArg Prod.snd mark
  rw [atX] at seen
  have fit := (visible_iff_clear_of_gap order injective atHeight inside).mp seen
  refine ⟨j, ⟨(switchWalls_eq_isRay j).trans (by simp [read]), inside, fit⟩,
    atHeight, Prod.ext atX rfl, atColor.symm ▸ read⟩

private theorem occurrence_of_visibleToGap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Fin (word.length + 1)} {j : Fin word.length}
    (sees : VisibleToGap x height j g) :
    ∃ (p : RayDiagram.Run × Mark), p ∈ visibleOccurrences (gapSegment order injective g) ∧
      p.1.height = height (gapRun word j.castSucc) ∧ p.2.1 = x (markerPoint j) := by
  obtain ⟨ray, inside, lower, noBlock⟩ := sees
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
  obtain ⟨r, hr, atHeight, hm⟩ := RayDiagram.drawWord_mark_of_order order read
  have seen := (visible_iff_clear_of_gap order injective atHeight inside).mpr ⟨lower, noBlock⟩
  exact ⟨(r, (x (markerPoint j), color)), mem_visibleOccurrences.mpr ⟨hr, hm, inside.1, inside.2, seen⟩,
    atHeight, rfl⟩

/-- The signed weight of a letter, with turns contributing zero. -/
def signedRay (j : Junction) : Int := ((toRay j).map Ray.turn).getD 0

/-- The signed balance of rays visible to a gap, computed on word indices. -/
def indexedVisibleBalance (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) : Int :=
  ∑ j ∈ Finset.univ.filter (fun j => VisibleToGap x height j g), signedRay (word.get j)

private theorem visibleOccurrence_sum_eq_indexed (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1)) (keep : Nat → Bool) :
    let source := ((visibleOccurrences (gapSegment order injective g)).filter fun p => keep p.2.1).toFinset
    (∑ p ∈ source, p.2.2.turn) =
      ∑ j ∈ Finset.univ.filter (fun j => VisibleToGap x height j g ∧ keep (x (markerPoint j)) = true),
        signedRay (word.get j) := by
  classical
  let marks := visibleOccurrences (gapSegment order injective g)
  let source := (marks.filter fun p => keep p.2.1).toFinset
  let origin (p : RayDiagram.Run × Mark) (mem : p ∈ source) : Fin word.length :=
    Classical.choose (visibleToGap_of_occurrence order injective (List.mem_of_mem_filter (List.mem_toFinset.mp mem)))
  have orig (p : RayDiagram.Run × Mark) (mem : p ∈ source) :
      VisibleToGap x height (origin p mem) g ∧
        p.1.height = height (gapRun word (origin p mem).castSucc) ∧
        p.2 = (x (markerPoint (origin p mem)), p.2.2) ∧
        toRay (word.get (origin p mem)) = some p.2.2 :=
    Classical.choose_spec (visibleToGap_of_occurrence order injective (List.mem_of_mem_filter (List.mem_toFinset.mp mem)))
  apply Finset.sum_bij origin
  · intro p hp
    have kept := (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
    rw [congrArg Prod.fst (orig p hp).2.2.1] at kept
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orig p hp).1, kept⟩
  · intro p hp q hq same
    obtain ⟨_, ph, pm, pc⟩ := orig p hp
    obtain ⟨_, qh, qm, qc⟩ := orig q hq
    rw [same] at ph pm pc
    have pMem := (mem_visibleOccurrences.mp (List.mem_of_mem_filter (List.mem_toFinset.mp hp))).1
    have qMem := (mem_visibleOccurrences.mp (List.mem_of_mem_filter (List.mem_toFinset.mp hq))).1
    have run := RayDiagram.drawWord_run_eq_of_height injective pMem qMem (ph.trans qh.symm)
    have coord := (congrArg Prod.fst pm).trans (congrArg Prod.fst qm).symm
    exact Prod.ext run (Prod.ext coord (Option.some.inj (pc.symm.trans qc)))
  · intro j hj
    have ⟨sees, kept⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨p, hp, pHeight, pX⟩ := occurrence_of_visibleToGap order injective sees
    have sourceMem : p ∈ source := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp, pX.symm ▸ kept⟩)
    refine ⟨p, sourceMem, ?_⟩
    obtain ⟨seesP, hP, mP, _⟩ := orig p sourceMem
    exact ray_eq_of_same_height_and_x order.gaps injective seesP.1 sees.1
      (hP.symm.trans pHeight) ((congrArg Prod.fst mP).symm.trans pX)
  · intro p hp
    have color : toRay (word.get (origin p hp)) = some p.2.2 := (orig p hp).2.2.2
    change p.2.2.turn = ((toRay (word.get (origin p hp))).map Ray.turn).getD 0
    rw [color]
    rfl

/-- A window of a gap counts only the visible word indices strictly
between its two abscissas. -/
theorem indexedVisibleBalance_window_eq (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1)) {lo hi : Nat}
    (left : x (gapLeft word g) ≤ lo) (right : hi ≤ x (gapRight word g)) :
    (∑ j ∈ Finset.univ.filter
        (fun j => VisibleToGap x height j g ∧ lo < x (markerPoint j) ∧ x (markerPoint j) < hi),
      signedRay (word.get j)) =
      RayDiagram.visibleBalance (RayDiagram.drawWord x height) (gapSegment order injective g).run lo hi := by
  classical
  let s := gapSegment order injective g
  let keep (p : Nat) : Bool := lo < p && p < hi
  let marks := (visibleOccurrences s).filter fun p => keep p.2.1
  have correspondence := visibleOccurrence_sum_eq_indexed order injective g keep
  have sum : (∑ p ∈ marks.toFinset, p.2.2.turn) =
      ∑ j ∈ Finset.univ.filter
        (fun j => VisibleToGap x height j g ∧ lo < x (markerPoint j) ∧ x (markerPoint j) < hi),
      signedRay (word.get j) := by
    simpa only [keep, Bool.and_eq_true, decide_eq_true_eq] using correspondence
  have listEq : marks.map Prod.snd = RayDiagram.visibleMarks (RayDiagram.drawWord x height) s.run lo hi := by
    change ((visibleOccurrences s).filter ((fun m : Mark => keep m.1) ∘ Prod.snd)).map Prod.snd = _
    rw [← List.filter_map, visibleOccurrences_map_mark]
    unfold RayDiagram.visibleMarks
    rw [List.filter_flatMap]
    apply List.flatMap_congr
    intro lower _
    rw [List.filter_filter]
    apply List.filter_congr
    intro m _
    change s.left ≤ lo at left
    change hi ≤ s.right at right
    apply Bool.eq_iff_iff.mpr
    simp only [keep, Bool.and_eq_true, decide_eq_true_eq]
    change ((lo < m.1 ∧ m.1 < hi) ∧
      (s.left < m.1 ∧ m.1 < s.right) ∧ RayDiagram.visible (RayDiagram.drawWord x height) lower s.run m.1 = true) ↔
      (lo < m.1 ∧ m.1 < hi) ∧ RayDiagram.visible (RayDiagram.drawWord x height) lower s.run m.1 = true
    exact ⟨fun both => ⟨both.1, both.2.2⟩, fun hit =>
      ⟨hit.1, ⟨left.trans_lt hit.1.1, hit.1.2.trans_le right⟩, hit.2⟩⟩
  rw [← sum, List.sum_toFinset _ ((visibleOccurrences_nodup order injective s).filter _),
    ← RayDiagram.balance_visibleMarks, ← listEq]
  simpa only [List.map_map, Function.comp_def] using sum_turns (marks.map Prod.snd)

/-- The run-based balance and the signed sum over visible word indices
coincide. This applies to exterior as well as bounded faces. -/
theorem indexedVisibleBalance_eq (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1)) :
    indexedVisibleBalance x height g =
      let s := gapSegment order injective g
      RayDiagram.visibleBalance (RayDiagram.drawWord x height) s.run s.left s.right := by
  classical
  have filters : (Finset.univ.filter fun j : Fin word.length =>
      VisibleToGap x height j g ∧ x (gapLeft word g) < x (markerPoint j) ∧ x (markerPoint j) < x (gapRight word g)) =
      Finset.univ.filter fun j => VisibleToGap x height j g := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun visible => ⟨visible, visible.2.1⟩⟩
  change indexedVisibleBalance x height g = RayDiagram.visibleBalance (RayDiagram.drawWord x height)
    (gapSegment order injective g).run (x (gapLeft word g)) (x (gapRight word g))
  simpa only [indexedVisibleBalance, filters] using
    indexedVisibleBalance_window_eq order injective g (lo := x (gapLeft word g))
      (hi := x (gapRight word g)) le_rfl le_rfl

/-- Segment balance can be checked on the indexed gaps of a word. -/
theorem balancedSegments_iff_indexed (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) :
    RayDiagram.balancedSegments (RayDiagram.drawWord x height) = true ↔
      ∀ g : Fin (word.length + 1),
        (let s := gapSegment order injective g
         RayDiagram.constrained (RayDiagram.drawWord x height) s.run s.left s.right = true) →
        indexedVisibleBalance x height g = 0 := by
  constructor
  · intro balanced g constrained
    let s := gapSegment order injective g
    rw [indexedVisibleBalance_eq order injective g]
    exact RayDiagram.balance_of_balancedSegments balanced s.runMem s.segmentMem constrained
  · intro balances
    unfold RayDiagram.balancedSegments
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    rintro ⟨l,h⟩ segment
    let s : RayDiagram.Segment (RayDiagram.drawWord x height) := ⟨r, l, h, hr, segment⟩
    obtain ⟨g, reads⟩ := (gapSegment_bijective order injective).2 s
    by_cases covered : RayDiagram.constrained (RayDiagram.drawWord x height) r l h = true
    · have same : (let p := gapSegment order injective g
          RayDiagram.constrained (RayDiagram.drawWord x height) p.run p.left p.right = true) := by
        rw [reads]
        exact covered
      have zero := balances g same
      rw [indexedVisibleBalance_eq order injective g] at zero
      change RayDiagram.visibleBalance (RayDiagram.drawWord x height) (gapSegment order injective g).run
        (gapSegment order injective g).left (gapSegment order injective g).right = 0 at zero
      rw [reads] at zero
      change RayDiagram.visibleBalance (RayDiagram.drawWord x height) r l h = 0 at zero
      simp [covered, zero]
    · simp [covered]

/-- Coverage of a gap by lower runs, checked at word points in its
half-open span. In particular this tests its left endpoint and the right
endpoints of lower runs at which coverage could stop. -/
def GapCovered (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) : Prop :=
  ∀ p : WordPoint word, x (gapLeft word g) ≤ x p → x p < x (gapRight word g) →
    ∃ k : Fin (word.length + 1), height (gapRun word k) < height (gapRun word g) ∧
      x (runLeftPoint k).val ≤ x p ∧ x p < x (runRightPoint k).val

instance (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) : Decidable (GapCovered x height g) := by
  unfold GapCovered
  infer_instance

/-- Interval coverage is determined by the indexed word points. -/
theorem gapSegment_constrained_iff (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1)) :
    (let s := gapSegment order injective g;
      RayDiagram.constrained (RayDiagram.drawWord x height) s.run s.left s.right = true) ↔
    GapCovered x height g := by
  let s := gapSegment order injective g
  have upper : s.run.height = height (gapRun word g) := gapSegment_height order injective g
  constructor
  · intro checked p lo hi
    obtain ⟨r, mem, low, left, right⟩ :=
      (RayDiagram.constrained_iff _ _ _ _).mp checked (x p) lo hi
    obtain ⟨k, atHeight, atLeft, atRight⟩ := RayDiagram.drawWord_run_span_of_gaps order.gaps mem
    exact ⟨k, by rwa [atHeight, upper] at low, atLeft ▸ left, atRight ▸ right⟩
  · intro checked
    have cover (p : WordPoint word) (lo : s.left ≤ x p) (hi : x p < s.right) :
        ∃ r ∈ RayDiagram.drawWord x height, r.height < s.run.height ∧ r.left ≤ x p ∧ x p < r.right := by
      obtain ⟨k, low, left, right⟩ := checked p lo hi
      obtain ⟨r, mem, atHeight, atLeft, atRight⟩ :=
        RayDiagram.drawWord_run_of_gap_of_order order.gaps injective k
      exact ⟨r, mem, by rwa [atHeight, upper], atLeft.symm ▸ left, atRight.symm ▸ right⟩
    apply (RayDiagram.constrained_iff_endpoints _ _ _ _).mpr
    intro p tested lo hi
    rcases List.mem_cons.mp tested with rfl | ending
    · exact cover (gapLeft word g) lo hi
    · obtain ⟨r, mem, rfl⟩ := List.mem_map.mp ending
      obtain ⟨k, _, _, atRight⟩ := RayDiagram.drawWord_run_span_of_gaps order.gaps mem
      rw [atRight] at lo hi ⊢
      exact cover (runRightPoint k).val lo hi

/-- A drawing is checked exactly when its geometry is valid and the
signed visible-marker sum is zero at every covered gap. -/
theorem check_iff_indexed_balance (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) :
    RayDiagram.check (RayDiagram.drawWord x height) = true ↔
      RayDiagram.GeometryValid (RayDiagram.drawWord x height) ∧
      ∀ g : Fin (word.length + 1), GapCovered x height g → indexedVisibleBalance x height g = 0 := by
  simp only [RayDiagram.check, Bool.and_eq_true, RayDiagram.GeometryValid,
    balancedSegments_iff_indexed order injective, gapSegment_constrained_iff order injective]

/-- A geometrically valid redraw is checked if each of its covered gaps
inherits the visible ray set of a covered gap in a checked drawing.
The correspondence may delete or insert stations and may rearrange
coordinates. It preserves the sign of each retained marker. -/
theorem check_of_visible_ray_correspondence
    (oldOrder : RayDiagram.WordDrawingOrder x height) (oldInjective : Function.Injective height)
    (valid : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {redrawn : List Junction} {y : WordPoint redrawn → Nat} {level : RunIndex redrawn → Nat}
    (newOrder : RayDiagram.WordDrawingOrder y level) (newInjective : Function.Injective level)
    (newGeometry : RayDiagram.GeometryValid (RayDiagram.drawWord y level))
    (marker : Fin redrawn.length → Fin word.length) (distinct : Function.Injective marker)
    (sameSign : ∀ j, signedRay (redrawn.get j) = signedRay (word.get (marker j)))
    (ceilingCorrespondence : ∀ g, GapCovered y level g → ∃ k, GapCovered x height k ∧
      (∀ j, VisibleToGap y level j g ↔ VisibleToGap x height (marker j) k) ∧
      ∀ i, VisibleToGap x height i k → ∃ j, marker j = i) :
    RayDiagram.check (RayDiagram.drawWord y level) = true := by
  refine (check_iff_indexed_balance newOrder newInjective).mpr ⟨newGeometry, ?_⟩
  intro g covered
  obtain ⟨k, oldCovered, sameVisible, onVisible⟩ := ceilingCorrespondence g covered
  have sameBalance : indexedVisibleBalance y level g = indexedVisibleBalance x height k := by
    unfold indexedVisibleBalance
    apply Finset.sum_bij (fun j _ => marker j)
    · intro j jMem
      have sees := (Finset.mem_filter.mp jMem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sameVisible j).mp sees⟩
    · exact fun a _ b _ eq => distinct eq
    · intro i iMem
      have sees := (Finset.mem_filter.mp iMem).2
      obtain ⟨j, eq⟩ := onVisible i sees
      have jSees : VisibleToGap y level j g := (sameVisible j).mpr (eq.symm ▸ sees)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, jSees⟩, eq⟩
    · exact fun j _ => sameSign j
  rw [sameBalance]
  exact ((check_iff_indexed_balance oldOrder oldInjective).mp valid).2 k oldCovered

end IndexedBalance

section Count

variable (order : RayDiagram.WordDrawingOrder x height)
variable (injective : Function.Injective height)
variable (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
variable (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height))

private noncomputable abbrev drawingRotation : RotationSystem (graph x height) :=
  (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation

private theorem occurrence_ray {f : (drawingRotation order injective stations checked).Face} {p : Occurrence word}
    (mem : p ∈ faceOccurrences order injective (drawingRotation order injective stations checked) f) :
    ∃ j : Fin word.length,
      (word.get j).switchWalls = true ∧ p.2.1.height = height (gapRun word j.castSucc) ∧
      x (markerPoint j) = p.2.2.1 ∧ toRay (word.get j) = some p.2.2.2 ∧
      straightEvent (drawingRotation order injective stations checked) (floorIncoming x height j) = true ∧
      (Quotient.mk _ (floorIncoming x height j) : (drawingRotation order injective stations checked).Face) = f := by
  obtain ⟨atFace, h⟩ := (mem_faceOccurrences order injective (drawingRotation order injective stations checked)).mp mem
  obtain ⟨lower, mark, lo, hi, visible⟩ := mem_visibleOccurrences.mp h
  obtain ⟨j, ray, xx, low, color, _, straight, same⟩ :=
    visible_occurrence_straight_event order injective stations checked (gapSegment order injective p.1)
      (gapSegment_height order injective p.1) rfl rfl lower mark lo hi visible
  exact ⟨j, ray, low, xx, color, straight, same.trans atFace⟩

private theorem occurrence_eq_of_lower_mark {f : (drawingRotation order injective stations checked).Face} {p q : Occurrence word}
    (hp : p ∈ faceOccurrences order injective (drawingRotation order injective stations checked) f) (hq : q ∈ faceOccurrences order injective (drawingRotation order injective stations checked) f)
    (runEq : p.2.1 = q.2.1) (markEq : p.2.2 = q.2.2) : p = q := by
  obtain ⟨_, pm⟩ := (mem_faceOccurrences order injective (drawingRotation order injective stations checked)).mp hp
  obtain ⟨_, qm⟩ := (mem_faceOccurrences order injective (drawingRotation order injective stations checked)).mp hq
  obtain ⟨_, _, pl, pr, pv⟩ := mem_visibleOccurrences.mp pm
  obtain ⟨_, _, ql, qr, qv⟩ := mem_visibleOccurrences.mp qm
  rw [← runEq, ← markEq] at qv
  rw [← markEq] at ql qr
  have same := visible_ceiling_unique order injective ⟨pl, pr⟩ ⟨ql, qr⟩ pv qv
  have y := (gapSegment_height order injective p.1).symm.trans
    ((congrArg (fun s : RayDiagram.Segment (RayDiagram.drawWord x height) => s.run.height) same).trans
      (gapSegment_height order injective q.1))
  exact Prod.ext
    (gap_eq_of_height_endpoints order injective y
      (congrArg RayDiagram.Segment.left same) (congrArg RayDiagram.Segment.right same))
    (Prod.ext runEq markEq)

private def terminalRay (d : Dart (graph x height)) : Option RayMatching.Ray :=
  word[d.reverse.vertex - 1]?.bind toRay

private noncomputable def straightDarts (r : RotationSystem (graph x height)) (f : r.Face) :
    Finset (Dart (graph x height)) := by
  classical
  exact ((Finset.univ.filter fun d : Dart (graph x height) =>
    (Quotient.mk _ d : r.Face) = f).filter fun d => straightEvent r d = true)

/-- Sum weights on the straight events of a face by the ray at each event's
terminal vertex. Non-marker vertices receive the weight of `none`. -/
noncomputable def faceStraightWeight {M : Type*} [AddCommMonoid M]
    (r : RotationSystem (graph x height)) (f : r.Face) (weightRay : Option RayMatching.Ray → M) : M :=
  ∑ d ∈ straightDarts r f, weightRay (terminalRay d)

private theorem sum_flatMap {α M : Type*} [AddCommMonoid M] (f : α → List M) (l : List α) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a tail ih => simp [ih]

/-- Each straight event on a nonexterior face corresponds to a visible
occurrence of the same ray type on one of its ceiling gaps. This accounting
uses simplicity and matching without the segment balance check. -/
theorem straightWeight_eq_visible {M : Type*} [AddCommMonoid M]
    (f : (drawingRotation order injective stations checked).Face)
    (bounded : f ≠ exteriorFace order injective stations checked)
    (weightRay : Option RayMatching.Ray → M) :
    faceStraightWeight (drawingRotation order injective stations checked) f weightRay =
      ((ceilingGaps (drawingRotation order injective stations checked) f).map fun g =>
        let s := gapSegment order injective g
        ((RayDiagram.visibleMarks (RayDiagram.drawWord x height) s.run s.left s.right).map fun m =>
          weightRay (some m.2)).sum).sum := by
  classical
  let ls := faceOccurrences order injective (drawingRotation order injective stations checked) f
  let source := ls.toFinset
  let target := straightDarts (drawingRotation order injective stations checked) f
  let origin (p : Occurrence word) (mem : p ∈ source) : Fin word.length :=
    Classical.choose (occurrence_ray order injective stations checked (List.mem_toFinset.mp mem))
  have orig (p : Occurrence word) (mem : p ∈ source) :=
    Classical.choose_spec (occurrence_ray order injective stations checked (List.mem_toFinset.mp mem))
  let send (p : Occurrence word) (mem : p ∈ source) := floorIncoming x height (origin p mem)
  have bij : (∑ p ∈ source, weightRay (some p.2.2.2)) =
      ∑ d ∈ target, weightRay (terminalRay d) := by
    apply Finset.sum_bij send
    · intro p hp
      obtain ⟨_, _, _, _, straight, face⟩ := orig p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, face⟩, straight⟩
    · intro p hp q hq eq
      obtain ⟨rayP, lowP, xP, cP, _, _⟩ := orig p hp
      obtain ⟨rayQ, lowQ, xQ, cQ, _, _⟩ := orig q hq
      have sameJ : origin p hp = origin q hq := by
        apply markerPoint_injective
        apply Fin.ext
        exact (floorIncoming_end (x := x) (height := height) rayP).symm.trans
          ((congrArg (fun a : Dart (graph x height) => a.reverse.vertex) eq).trans
            (floorIncoming_end (x := x) (height := height) rayQ))
      have pm := (mem_faceOccurrences order injective (drawingRotation order injective stations checked)).mp (List.mem_toFinset.mp hp)
      have qm := (mem_faceOccurrences order injective (drawingRotation order injective stations checked)).mp (List.mem_toFinset.mp hq)
      have runEq := RayDiagram.drawWord_run_eq_of_height injective
        (mem_visibleOccurrences.mp pm.2).1 (mem_visibleOccurrences.mp qm.2).1
        (lowP.trans ((congrArg (fun j : Fin word.length => height (gapRun word j.castSucc)) sameJ).trans lowQ.symm))
      have markEq : p.2.2 = q.2.2 := Prod.ext
        (xP.symm.trans ((congrArg (fun j : Fin word.length => x (markerPoint j)) sameJ).trans xQ))
        (Option.some.inj (cP.symm.trans ((congrArg (fun j : Fin word.length => toRay (word.get j)) sameJ).trans cQ)))
      exact occurrence_eq_of_lower_mark order injective stations checked (List.mem_toFinset.mp hp)
        (List.mem_toFinset.mp hq) runEq markEq
    · intro d hd
      obtain ⟨there, straight⟩ := Finset.mem_filter.mp hd
      have face := (Finset.mem_filter.mp there).2
      have here : (Quotient.mk _ d : (drawingRotation order injective stations checked).Face) ≠ exteriorFace order injective stations checked := face ▸ bounded
      obtain ⟨j, g, ceiling, lower, color, ray, dEq, gh, gl, gr, lmem, level, mark, lo, hi, visible, ceilFace⟩ :=
        bounded_straightEvent_visible order injective stations checked straight here
      let p : Occurrence word := (g, lower, (x (markerPoint j), color))
      have sEq := gapSegment_eq_of_bounds order injective gh gl gr
      have pValid : p ∈ source := by
        apply List.mem_toFinset.mpr
        apply (mem_faceOccurrences order injective (drawingRotation order injective stations checked)).mpr
        refine ⟨ceilFace.symm.trans face, ?_⟩
        rw [← sEq]
        exact mem_visibleOccurrences.mpr ⟨lmem, mark, lo, hi, visible⟩
      obtain ⟨otherRay, otherLevel, otherX, _, _, _⟩ := orig p pValid
      have sameJ : origin p pValid = j :=
        ray_eq_of_same_height_and_x order.gaps injective otherRay ray (otherLevel.symm.trans level) otherX
      exact ⟨p, pValid, (congrArg (floorIncoming x height) sameJ).trans dEq.symm⟩
    · intro p hp
      obtain ⟨ray, _, _, color, _, _⟩ := orig p hp
      have endpoint : (floorIncoming x height (origin p hp)).reverse.vertex =
          (markerPoint (origin p hp)).val :=
        floorIncoming_end ray
      have index : (markerPoint (origin p hp)).val - 1 = (origin p hp).val := by
        simp [markerPoint]
      have read : word[(origin p hp).val]? = some (word.get (origin p hp)) :=
        List.getElem?_eq_getElem (origin p hp).isLt
      change weightRay (some p.2.2.2) =
        weightRay (word[(floorIncoming x height (origin p hp)).reverse.vertex - 1]?.bind toRay)
      rw [endpoint, index, read]
      exact congrArg weightRay color.symm
  rw [faceStraightWeight, ← bij, List.sum_toFinset _ (faceOccurrences_nodup order injective _ f)]
  unfold faceOccurrences
  rw [List.map_flatMap, sum_flatMap]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  rw [← visibleOccurrences_map_mark]
  simp only [List.map_map, Function.comp_def]

private theorem sum_ones_eq_length {α : Type*} (l : List α) :
    (l.map fun _ => (1 : Nat)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a tail _ => simp [Nat.add_comm]

/-- Straight darts and visible occurrences on the ceiling of a nonexterior
face have the same cardinality. -/
theorem straightCount_eq_visible (f : (drawingRotation order injective stations checked).Face)
    (bounded : f ≠ exteriorFace order injective stations checked) :
    straightCount (drawingRotation order injective stations checked) f =
      (((ceilingGaps (drawingRotation order injective stations checked) f).map (gapSegment order injective)).map fun s =>
        (RayDiagram.visibleMarks (RayDiagram.drawWord x height) s.run s.left s.right).length).sum := by
  classical
  have count := straightWeight_eq_visible order injective stations checked f bounded (fun _ => (1 : Nat))
  simpa only [faceStraightWeight, ← Finset.card_eq_sum_ones, straightDarts, straightCount,
    sum_ones_eq_length, List.map_map, Function.comp_def] using count

/-- The north-minus-south count at straight events of a bounded face equals
the sum of the visible balances of its ceiling gaps. -/
theorem straightBalance_eq_visible (f : (drawingRotation order injective stations checked).Face)
    (bounded : f ≠ exteriorFace order injective stations checked) :
    faceStraightWeight (drawingRotation order injective stations checked) f
      (fun ray => (ray.map RayMatching.Ray.turn).getD 0) =
      ((ceilingGaps (drawingRotation order injective stations checked) f).map fun g =>
        let s := gapSegment order injective g
        RayDiagram.visibleBalance (RayDiagram.drawWord x height) s.run s.left s.right).sum := by
  rw [straightWeight_eq_visible order injective stations checked f bounded]
  congr 1
  apply List.map_congr_left
  intro g _
  rw [← RayDiagram.balance_visibleMarks]
  exact sum_turns _

/-- Every bounded face of a checked diagram has equally many north and
south straight ray events. -/
theorem straightBalance_eq_zero
    (valid : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (f : (drawingRotation order injective stations checked).Face)
    (bounded : f ≠ exteriorFace order injective stations checked) :
    faceStraightWeight (drawingRotation order injective stations checked) f
      (fun ray => (ray.map RayMatching.Ray.turn).getD 0) = 0 := by
  rw [straightBalance_eq_visible order injective stations checked f bounded]
  apply List.sum_eq_zero
  intro value mem
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
  let s := gapSegment order injective g
  have face := (mem_ceilingGaps (drawingRotation order injective stations checked)).mp hg
  have covered : RayDiagram.constrained (RayDiagram.drawWord x height) s.run s.left s.right = true :=
    ceiling_constrained order injective stations checked (face ▸ bounded) (gapSegment_height order injective g)
  exact RayDiagram.balance_of_check valid s.runMem s.segmentMem covered

include order injective stations in
/-- Morgan's three checks force aligned rays to lie on the same folded side. -/
theorem alignedRaysSameSide
    (valid : RayDiagram.check (RayDiagram.drawWord x height) = true) : AlignedRaysSameSide x height := by
  let checked := RayDiagram.geometryValid_of_check valid
  apply aligned_of_visible_face_accounting (drawingRotation order injective stations checked) (numericalGenusZero order injective stations checked)
    valid (faceNext_path_of_contact order injective stations checked)
    (exteriorFace order injective stations checked)
    (fun f => (ceilingGaps (drawingRotation order injective stations checked) f).map (gapSegment order injective))
  · intro f bounded s mem
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
    have face := (mem_ceilingGaps (drawingRotation order injective stations checked)).mp hg
    exact ceiling_constrained order injective stations checked (face ▸ bounded) (gapSegment_height order injective g)
  · exact straightCount_eq_visible order injective stations checked

end Count

end MapFolding.RayFaceAccounting
