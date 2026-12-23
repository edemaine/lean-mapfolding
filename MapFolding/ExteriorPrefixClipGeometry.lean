import MapFolding.ClippedExteriorPrefix
import MapFolding.RunTraversalIndex

/-! Recover the clipping data from the positions of the gaps before and
after a separating ray. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

private theorem index_eq_of_getElem? {levels : List Nat} (distinct : levels.Nodup)
    {i j level : Nat} (atI : levels[i]? = some level) (atJ : levels[j]? = some level) : i = j := by
  obtain ⟨_, hi⟩ := List.getElem?_eq_some_iff.mp atI
  obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.mp atJ
  exact distinct.getElem_inj_iff.mp (hi.trans hj.symm)

private theorem last_abscissa_of_last_run {pre : List Run} {r : Run} {z : Nat}
    (last : (r.marks.map Prod.fst).getLast? = some z) :
    (junctionAbscissas (pre ++ [r])).getLast? = some z := by
  induction pre with
  | nil => simpa [junctionAbscissas] using last
  | cons s pre ih =>
    have nonempty : junctionAbscissas (pre ++ [r]) ≠ [] := by
      intro empty
      simp [empty] at ih
    have step : junctionAbscissas ((s :: pre) ++ [r]) =
        (s.marks.map Prod.fst ++ [s.finish]) ++ junctionAbscissas (pre ++ [r]) := by
      cases pre <;> rfl
    rw [step, List.getLast?_append_of_ne_nil _ nonempty]
    exact ih

private theorem last_of_largest_mark {marks : List Nat} {z : Nat}
    (ordered : marks.Pairwise (· < ·)) (mem : z ∈ marks) (largest : ∀ m ∈ marks, m ≤ z) :
    marks.getLast? = some z := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  cases after with
  | nil => simp
  | cons m rest =>
    have greater := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 m (by simp)
    exact (greater.not_ge (largest m (by simp))).elim

/-- If the private gaps before the ray are to its left and the later
private gaps start strictly to its right, the only lower run crossing
the doubled clip is the run of the ray. -/
theorem HasLowPrefixClip.of_separated_ray
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    {j : Fin w.length} (beforeQ : j.val + 1 < q.val) (beforeG : j.val + 1 < g.val)
    (ray : (w.get j).switchWalls = true) (forward : goingRight w j.val = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {lo : Nat} (loLine : lo < 2 * x (markerPoint j) + 1) (loFresh : lo = 0 ∨ lo % 2 = 1)
    (loSide : ∀ p : Gap w, p ≠ g → p ≠ q → 2 * x (gapRight w p) ≤ lo ∨ lo ≤ 2 * x (gapLeft w p))
    (far : ∀ p : Gap w, p ≤ j.castSucc → lo ≤ 2 * x (gapLeft w p) ∧ x (gapRight w p) ≤ x (markerPoint j))
    (near : ∀ p : Gap w, j.succ < p → p ≠ g → p ≠ q →
      2 * x (gapRight w p) ≤ lo ∨ x (markerPoint j) < x (gapLeft w p))
    (alone : ∀ k : Fin w.length, x (markerPoint k) = x (markerPoint j) → k = j) :
    HasLowPrefixClip x h q j := by
  classical
  let t := 2 * x (markerPoint j)
  let line := t + 1
  let y (p : WordPoint w) := 2 * x p
  let runs := drawWord y h
  let levels := runs.map Run.height
  let seg := gapSegment (doubled_drawing_order order) injective j.succ
  let r := seg.run
  have ord : WordDrawingOrder y h := doubled_drawing_order order
  have valid : check runs = true := doubled_drawing_checked checked
  have distinct := heights_nodup_of_check valid
  have ordered {s : Run} (mem : s ∈ runs) : s.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check valid) s mem
  have width {s : Run} (mem : s ∈ runs) : s.left < s.right := by
    have ne := s.start_ne_finish (ordered mem)
    unfold Run.left Run.right
    omega
  have rMem : r ∈ runs := seg.runMem
  have rHeight : r.height = h (gapRun w j.succ) := gapSegment_height ord injective j.succ
  have rLow : r.height < h (gapRun w q) := rHeight.trans_lt
    (below _ (fun eq => beforeG.ne (congrArg Fin.val eq)) (fun eq => beforeQ.ne (congrArg Fin.val eq)))
  have ends : seg.left = t ∧ line < seg.right := by
    have next : goingRight w j.succ.val = true :=
      (congrArg (fun n : RunIndex w => n.val % 2 == 0) (ray_same_run j ray).symm).trans forward
    have wide := order.gaps j.succ
    change y (gapLeft w j.succ) = t ∧ line < y (gapRight w j.succ)
    simp only [gapLeft, gapRight, next, ↓reduceIte] at wide ⊢
    have shared : j.succ.castSucc = markerPoint j := Fin.ext rfl
    rw [shared] at wide ⊢
    exact ⟨rfl, by unfold line t y; omega⟩
  have direction : r.forward = true := by
    have walk := gapSegment_traversalEndpoints ord injective valid j.succ
    have pos := seg.nonempty valid
    have shared : j.succ.castSucc = markerPoint j := Fin.ext rfl
    have showWalk : seg.traversalEndpoints = (t, y j.succ.succ) := by simpa only [shared] using walk
    cases rr : r.forward
    · change (if r.forward then (seg.left, seg.right) else (seg.right, seg.left)) = _ at showWalk
      simp only [rr, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at showWalk
      exact False.elim (pos.ne (ends.1.trans showWalk.1.symm))
    · rfl
  have startEnd : r.start < line ∧ line < r.finish := by
    have go : r.start < r.finish := of_decide_eq_true direction
    have spanL := (r.point_between_edges (ordered rMem) (r.segment_endpoints_mem seg.segmentMem).1).1
    have spanR := (r.point_between_edges (ordered rMem) (r.segment_endpoints_mem seg.segmentMem).2).2
    rw [Run.left, min_eq_left go.le, ends.1] at spanL
    rw [Run.right, max_eq_right go.le] at spanR
    exact ⟨spanL.trans_lt (Nat.lt_succ_self _), ends.2.trans_le spanR⟩
  obtain ⟨pre, post, read⟩ := List.append_of_mem rMem
  have preMem (s : Run) (mem : s ∈ pre) : s ∈ runs := read.symm ▸ List.mem_append_left _ mem
  have postMem (s : Run) (mem : s ∈ post) : s ∈ runs := read.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)
  have atGap (p : Gap w) : levels[(gapRun w p).val]? = some (h (gapRun w p)) :=
    drawWord_height_at_runNumber ord p
  have atR : levels[pre.length]? = some r.height := by
    simp [levels, read, List.map_append]
  have jIndex : (gapRun w j.succ).val = pre.length :=
    index_eq_of_getElem? distinct (rHeight.symm ▸ atGap j.succ) atR
  have onPre {s : Run} (mem : s ∈ pre) {p : Gap w} (height : s.height = h (gapRun w p)) : p ≤ j.castSucc := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have atS : levels[i]? = some s.height := by
      simp [levels, read, List.map_append, List.getElem?_append_left (show i < (pre.map Run.height).length by simpa),
        List.getElem?_eq_getElem hi, eq]
    have pIndex := index_eq_of_getElem? distinct (atS.trans (congrArg some height)) (atGap p)
    change p.val ≤ j.val
    by_contra! after
    have mono := runNumber_mono w (show j.succ.val ≤ p.val from after)
    change (gapRun w j.succ).val ≤ (gapRun w p).val at mono
    omega
  have onPost {s : Run} (mem : s ∈ post) {p : Gap w} (height : s.height = h (gapRun w p)) : j.succ < p := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have atS : levels[pre.length + 1 + i]? = some s.height := by
      have diff : pre.length + 1 + i - pre.length = i + 1 := by omega
      simp only [levels, read, List.map_append, List.map_cons]
      rw [List.getElem?_append_right (by simp; omega), List.length_map, diff,
        List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hi, eq]
      rfl
    have pIndex := index_eq_of_getElem? distinct (atS.trans (congrArg some height)) (atGap p)
    by_contra! before
    have mono := runNumber_mono w (show p.val ≤ j.succ.val from before)
    change (gapRun w p).val ≤ (gapRun w j.succ).val at mono
    omega
  have gapAt {s : Run} (mem : s ∈ runs) {a : Nat} (inside : s.left ≤ a) (before : a < s.right) :
      ∃ p : Gap w, s.height = h (gapRun w p) ∧ y (gapLeft w p) ≤ a ∧ a < y (gapRight w p) := by
    obtain ⟨l, u, seg, ll, uu⟩ := s.segment_covering_unit inside before
    let piece : Segment runs := ⟨s, l, u, mem, seg⟩
    obtain ⟨p, same⟩ := (gapSegment_bijective ord injective).2 piece
    have level : s.height = h (gapRun w p) := (congrArg Segment.height same.symm).trans (gapSegment_height ord injective p)
    exact ⟨p, level, (congrArg Segment.left same).trans_le ll, uu.trans_eq (congrArg Segment.right same).symm⟩
  have lowDistinct {s : Run} {p : Gap w} (lowS : s.height < h (gapRun w q))
      (level : s.height = h (gapRun w p)) : p ≠ g ∧ p ≠ q :=
    ⟨fun eq => (level.trans (congrArg (h ∘ gapRun w) eq)).not_lt (lowS.trans low),
      fun eq => lowS.ne (level.trans (congrArg (h ∘ gapRun w) eq))⟩
  have atLo {s : Run} (mem : s ∈ runs) (lowS : s.height < h (gapRun w q)) :
      s.right ≤ lo ∨ lo ≤ s.left := by
    by_contra! crossesLo
    obtain ⟨p, level, ll, rr⟩ := gapAt mem crossesLo.2.le crossesLo.1
    obtain ⟨pg, pq⟩ := lowDistinct lowS level
    have leftEdge : 2 * x (gapLeft w p) ≤ lo := ll
    have before : lo < 2 * x (gapRight w p) := rr
    rcases loFresh with zero | odd
    · omega
    · rcases loSide p pg pq with left | right <;> omega
  have rLeft : lo ≤ r.left :=
    (atLo rMem rLow).resolve_left (fun past => (startEnd.2.trans_le
      (Nat.le_max_right r.start r.finish)).not_ge (past.trans loLine.le))
  have rStart : lo ≤ r.start := rLeft.trans (min_le_left _ _)
  have separator : IsSeparator (belowHeight runs (h (gapRun w q))) lo := by
    intro s mem a b part through
    obtain ⟨whole, lower⟩ := mem_belowHeight.mp mem
    obtain ⟨aa, bb⟩ := s.segment_endpoints_mem part
    have sLeft := (s.point_between_edges (ordered whole) aa).1
    have sRight := (s.point_between_edges (ordered whole) bb).2
    rcases atLo whole lower with l | r <;> omega
  have before (s : Run) (mem : s ∈ pre) : s.height < h (gapRun w q) ∧ lo ≤ s.left ∧ s.right < line := by
    have whole := preMem s mem
    obtain ⟨p, level, atFirst, _⟩ := gapAt whole (le_refl s.left) (width whole)
    have atP := onPre mem level
    have pVal : p.val ≤ j.val := atP
    refine ⟨level.trans_lt (below p ?_ ?_), ?_, ?_⟩
    · intro eq
      have hEq : p.val = g.val := congrArg Fin.val eq
      omega
    · intro eq
      have hEq : p.val = q.val := congrArg Fin.val eq
      omega
    · exact (far p atP).1.trans atFirst
    by_contra! crossRight
    have tx : t < s.right := (Nat.lt_succ_self _).trans_le crossRight
    obtain ⟨p', hP, _, endP⟩ := gapAt whole (Nat.le_max_right t s.left) (max_lt tx (width whole))
    have le := Nat.mul_le_mul_left 2 (far p' (onPre mem hP)).2
    change y (gapRight w p') ≤ t at le
    exact (endP.trans_le le).not_ge (le_max_left ..)
  have after (s : Run) (mem : s ∈ post) (lowS : s.height < h (gapRun w q)) : s.right ≤ lo ∨ line < s.left := by
    have whole := postMem s mem
    rcases atLo whole lowS with left | right
    · exact Or.inl left
    · obtain ⟨p, level, ll, rr⟩ := gapAt whole (le_refl s.left) (width whole)
      obtain ⟨pg, pq⟩ := lowDistinct lowS level
      have first := (near p (onPost mem level) pg pq).resolve_left
        (fun le => rr.not_ge (le.trans right))
      change 2 * x (gapLeft w p) ≤ s.left at ll
      exact Or.inr (by unfold line t; omega)
  let bound := runs.toFinset.sup Run.right
  have bounded (s : Run) (mem : s ∈ runs) : s.right ≤ bound := Finset.le_sup (List.mem_toFinset.mpr mem)
  have clear (m : RayMatching.Mark) (mem : m ∈ r.marks) : m.1 ≠ line := by
    obtain ⟨k, _, _, _, atK⟩ := drawWord_mark_origin_of_order ord rMem mem
    have eq : m.1 = 2 * x (markerPoint k) := congrArg Prod.fst atK
    unfold line t
    omega
  obtain ⟨color, rayRead⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
  obtain ⟨run, mem, rh, marked⟩ := drawWord_mark_of_order ord rayRead
  have same : run = r := drawWord_run_eq_of_height injective mem rMem (rh.trans
    ((congrArg h (ray_same_run j ray)).trans rHeight.symm))
  have inR : (t, color) ∈ r.marks := same ▸ marked
  let trimmed := r.clipped lo line
  let marks := trimmed.marks.map Prod.fst
  have inTrimmed : (t, color) ∈ trimmed.marks := by
    change _ ∈ (r.clipped lo line).marks
    rw [Run.clipped_marks, List.mem_filter]
    have positive : lo < t := rLeft.trans_lt (r.mark_inside (ordered rMem) inR).1
    exact ⟨inR, by simp [positive, line]⟩
  have runOrder : r.points.Pairwise (· < ·) := by
    simpa only [Run.pointsLeftToRight, direction, ↓reduceIte] using r.pointsLeftToRight_increasing (ordered rMem)
  have markOrder : (r.marks.map Prod.fst).Pairwise (· < ·) :=
    (List.pairwise_append.mp (List.pairwise_cons.mp runOrder).2).1
  have sorted : marks.Pairwise (· < ·) := by
    change (((r.clipped lo line).marks).map Prod.fst).Pairwise (· < ·)
    rw [Run.clipped_marks]
    exact markOrder.sublist (List.filter_sublist.map _)
  have last : marks.getLast? = some t := last_of_largest_mark sorted
    (List.mem_map.mpr ⟨_, inTrimmed, rfl⟩) (by
      intro m mem
      obtain ⟨mark, mm, rfl⟩ := List.mem_map.mp mem
      change mark ∈ (r.clipped lo line).marks at mm
      rw [Run.clipped_marks] at mm
      have bounds : lo < mark.1 ∧ mark.1 ≤ t := by simpa [line] using (List.mem_filter.mp mm).2
      exact bounds.2)
  have allMarks := junction_abscissas_clip_prefix (pre := pre) (post := post) (ordered rMem)
    startEnd ⟨rLeft, bounded r rMem⟩ clear
  let n := (word (pre ++ [trimmed])).length
  have size : (junctionAbscissas (pre ++ [trimmed])).length = n := junctionAbscissas_length _
  have lastAbscissa := last_abscissa_of_last_run (pre := pre) (r := trimmed) last
  have atN : (junctionAbscissas (pre ++ [trimmed]))[n - 1]? = some t := by
    rwa [List.getLast?_eq_getElem?, size] at lastAbscissa
  have index := (List.getElem?_eq_some_iff.mp atN).1
  have atOld : (junctionAbscissas runs)[n - 1]? = some t := by
    change junctionAbscissas (pre ++ r :: post) = _ at allMarks
    rw [read, allMarks, List.getElem?_append_left index]
    exact atN
  change (junctionAbscissas (drawWord y h))[n - 1]? = some t at atOld
  rw [junctionAbscissas_drawWord, List.getElem?_map] at atOld
  have kBound := (List.getElem?_eq_some_iff.mp (show ((List.finRange w.length).map (y ∘ markerPoint))[n - 1]? =
    some t by rwa [List.getElem?_map])).1
  have kLt : n - 1 < w.length := by simpa using kBound
  let k : Fin w.length := ⟨n - 1, kLt⟩
  have finBound : n - 1 < (List.finRange w.length).length := by simpa using kLt
  rw [List.getElem?_eq_getElem finBound,
    show (List.finRange w.length)[n - 1] = k from Fin.ext (by simp [k])] at atOld
  have equal : 2 * x (markerPoint k) = 2 * x (markerPoint j) := Option.some.inj atOld
  have kJ := congrArg Fin.val (alone k (Nat.eq_of_mul_eq_mul_left (by decide) equal))
  change n - 1 = j.val at kJ
  have len : n = j.val + 1 := by rw [size] at index; omega
  exact ⟨pre, post, r, lo, bound, read, rStart, startEnd.1, startEnd.2, before, rLow, after,
    (fun s mem => bounded s (read.symm ▸ mem)), read ▸ separator, len⟩

/-- A rightward separating ray gives the clipped exterior order, even
when there are more rays earlier in the prefix. The other boundary of
the window excludes the interior when the lower ceiling points left. -/
theorem HasClippedExteriorPrefix.of_separating_ray
    (cut : TwoCeilingCut x q g) (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (terminal : g.val = w.length) (qBefore : q < g)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {j : Fin w.length} (before : j.val + 1 < q.val)
    (ray : (w.get j).switchWalls = true) (forward : goingRight w j.val = true)
    (turns : ∀ k : Fin w.length, j < k → k.val < q.val → (w.get k).switchWalls = false)
    (distinct : ∀ k : Fin w.length, k.val < q.val → k ≠ j → x (markerPoint k) ≠ x (markerPoint j))
    (noThrough : ∀ p : Gap w, p.val < q.val → ¬ InGap x (markerPoint j) p) :
    HasClippedExteriorPrefix x h g q := by
  let lo := if goingRight w q.val then 0 else 2 * cut.left + 1
  have prefixSide (s : WordPoint w) (bound : s.val ≤ w.length) :
      s.val ≤ q.val ↔ if goingRight w q.val then x s ≤ cut.left else cut.left < x s := by
    have side := cut.word_point_le_iff order qBefore s
    cases dir : goingRight w q.val <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte, terminal] at side ⊢ <;> omega
  have atJ := (prefixSide (markerPoint j) j.isLt).mp before.le
  have loLine : lo < 2 * x (markerPoint j) + 1 := by
    cases dir : goingRight w q.val <;> simp [lo, dir] at atJ ⊢ <;> omega
  have loFresh : lo = 0 ∨ lo % 2 = 1 := by
    cases dir : goingRight w q.val <;> simp [lo, dir]
  have loSide {p : Gap w} (pg : p ≠ g) (pq : p ≠ q) :
      2 * x (gapRight w p) ≤ lo ∨ lo ≤ 2 * x (gapLeft w p) := by
    cases dir : goingRight w q.val
    · by_contra! both
      have inside : DiagramCut.Straddles (fun p => 2 * x p) (2 * cut.left + 1) p := by
        change 2 * x (gapLeft w p) < 2 * cut.left + 1 ∧ 2 * cut.left + 1 < 2 * x (gapRight w p)
        simpa only [lo, dir, Bool.false_eq_true, ↓reduceIte] using And.intro both.2 both.1
      exact ((cut.doubled_straddles_iff p).mp inside).elim pq pg
    · exact Or.inr (by simp [lo, dir])
  have alone (k : Fin w.length) (eq : x (markerPoint k) = x (markerPoint j)) : k = j := by
    by_contra ne
    have known := (prefixSide (markerPoint k) k.isLt).mpr (by rwa [eq])
    exact distinct k (show k.val < q.val from known) ne eq
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  have pointOnly {s : WordPoint w} (eq : x s = x (markerPoint j)) : s = markerPoint j := by
    have nonstation : ¬ IsStation w s := fun station =>
      markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray) (stations station eq ▸ station)
    obtain ⟨k, point, _⟩ := RayParity.exists_ray_of_not_station nonstation
    exact point.symm.trans (congrArg markerPoint (alone k (point.symm ▸ eq)))
  have leftEnd (p : Gap w) : gapLeft w p = p.castSucc ∨ gapLeft w p = p.succ := by
    cases d : goingRight w p.val <;> simp [gapLeft, d]
  have rightEnd (p : Gap w) : gapRight w p = p.castSucc ∨ gapRight w p = p.succ := by
    cases d : goingRight w p.val <;> simp [gapRight, d]
  have far (p : Gap w) (hp : p ≤ j.castSucc) : lo ≤ 2 * x (gapLeft w p) ∧ x (gapRight w p) ≤ x (markerPoint j) := by
    have side := (onRaySide_iff_of_interval order hp false
      (fun a _ hi => noThrough a (Nat.lt_of_le_of_lt hi (Nat.lt_of_succ_lt before)))
      (fun k _ hi => fun eq => (Nat.not_succ_le_self _) ((alone k eq) ▸ hi))).mpr
        (by simpa only [forward, Bool.not_true] using (sides_at_exterior_ray (x := x) ray).1)
    refine ⟨?_, side⟩
    have pp : p.val ≤ j.val := hp
    have leftBound : (gapLeft w p).val ≤ q.val :=
      (leftEnd p).elim (fun eq => eq.symm ▸ (show p.val ≤ q.val by omega))
        (fun eq => eq.symm ▸ (show p.val + 1 ≤ q.val by omega))
    have beforeEnd : (gapLeft w p).val ≤ w.length :=
      (leftBound.trans (show q.val ≤ g.val from qBefore.le)).trans terminal.le
    have prefixBound := (prefixSide _ beforeEnd).mp leftBound
    cases d : goingRight w q.val <;> simp [lo, d] at prefixBound ⊢ <;> omega
  have near (p : Gap w) (after : j.succ < p) (pg : p ≠ g) (pq : p ≠ q) :
      2 * x (gapRight w p) ≤ lo ∨ x (markerPoint j) < x (gapLeft w p) := by
    by_cases outside : p.val < q.val
    · apply Or.inr
      have side := (onRaySide_iff_of_interval order after.le true
        (fun a _ hi => noThrough a (Nat.lt_of_le_of_lt hi outside))
        (fun k lo _ => fun eq => (Nat.not_succ_le_self _) ((alone k eq) ▸ lo))).mp
          (by simpa only [forward] using (sides_at_exterior_ray (x := x) ray).2)
      refine lt_of_le_of_ne side (fun eq => ?_)
      have atRay := pointOnly eq.symm
      rcases leftEnd p with cast | succ
      · rw [cast] at atRay
        have idx : p.val = j.val + 1 := congrArg Fin.val atRay
        exact after.ne' (Fin.ext idx)
      · rw [succ] at atRay
        have idx : p.val + 1 = j.val + 1 := congrArg Fin.val atRay
        have bound : j.val + 1 < p.val := after
        omega
    · have later : q.val < p.val := lt_of_le_of_ne (Nat.le_of_not_gt outside) (Fin.val_injective.ne pq).symm
      have inMiddle : q.val < (gapLeft w p).val := (leftEnd p).elim
        (fun eq => eq.symm ▸ later) (fun eq => eq.symm ▸ later.trans (Nat.lt_succ_self _))
      have inMiddleR : q.val < (gapRight w p).val := (rightEnd p).elim
        (fun eq => eq.symm ▸ later) (fun eq => eq.symm ▸ later.trans (Nat.lt_succ_self _))
      have beforeEnd : p.val < w.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt)
        (fun eq => pg (Fin.ext (eq.trans terminal.symm)))
      have beforeEndPoint : (gapLeft w p).val ≤ w.length := (leftEnd p).elim
        (fun eq => eq.symm ▸ beforeEnd.le) (fun eq => eq.symm ▸ beforeEnd)
      have beforeEndR : (gapRight w p).val ≤ w.length := (rightEnd p).elim
        (fun eq => eq.symm ▸ beforeEnd.le) (fun eq => eq.symm ▸ beforeEnd)
      have insideL := fun side => inMiddle.not_ge ((prefixSide _ beforeEndPoint).mpr side)
      have insideR := fun side => inMiddleR.not_ge ((prefixSide _ beforeEndR).mpr side)
      cases d : goingRight w q.val
      · simp only [d, Bool.false_eq_true, ↓reduceIte] at insideR
        have rightBound : x (gapRight w p) ≤ cut.left := Nat.le_of_not_gt insideR
        exact Or.inl (by simp only [lo, d, Bool.false_eq_true, ↓reduceIte]; omega)
      · simp only [d, ↓reduceIte] at atJ insideL
        exact Or.inr (atJ.trans_lt (Nat.lt_of_not_ge insideL))
  exact ⟨terminal, j, before, ray, forward, turns, distinct, noThrough,
    HasLowPrefixClip.of_separated_ray order injective checked before (Nat.lt_trans before qBefore)
      ray forward low below loLine loFresh (fun _ => loSide) far near alone⟩

/-- Assemble the terminal cut from the geometry of a separating prefix
ray, without assuming an order or a checked drawing for the farther
block. -/
theorem exists_layout_of_final_ceiling_with_separating_prefix_ray
    (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (smaller : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h) (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (terminal : g.val = w.length)
    {j : Fin w.length} (before : j.val + 1 < q.val)
    (ray : (w.get j).switchWalls = true) (forward : goingRight w j.val = true)
    (turns : ∀ k : Fin w.length, j < k → k.val < q.val → (w.get k).switchWalls = false)
    (distinct : ∀ k : Fin w.length, k.val < q.val → k ≠ j → x (markerPoint k) ≠ x (markerPoint j))
    (noThrough : ∀ p : Gap w, p.val < q.val → ¬ InGap x (markerPoint j) p)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have qBound : q ≤ g := Fin.le_def.mpr (terminal.symm ▸ Nat.le_of_lt_succ q.isLt)
  exact cut.exists_layout_of_final_ceiling_with_clipped_exterior order injective checked low below
    smaller clipped separated
    (HasClippedExteriorPrefix.of_separating_ray cut.swap order injective checked terminal
      (lt_of_le_of_ne qBound cut.different.symm) low below before ray forward turns distinct noThrough) first

end MapFolding.ComponentAssembly.TwoCeilingCut
