import MapFolding.RaySplice
import MapFolding.PeakDiagram

/-! Reflect the paper rows. The compass word exchanges north and south
while east and west are unchanged. In a ray diagram this exchanges
marker labels and negates each visible balance. -/

namespace MapFolding

/-- Exchange north and south while keeping the horizontal turns. -/
def Junction.reflectRows : Junction → Junction
  | .north => .south
  | .south => .north
  | .east => .east
  | .west => .west

@[simp] theorem Junction.reflectRows_reflectRows (j : Junction) :
    j.reflectRows.reflectRows = j := by cases j <;> rfl

@[simp] theorem Junction.switchWalls_reflectRows (j : Junction) :
    j.reflectRows.switchWalls = j.switchWalls := by cases j <;> rfl

/-- The reflected word uses the opposite initial phase and the same
wall ranks. -/
def TunnelWallOrder.reflectRows {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) :
    TunnelWallOrder (!first) (fun j => (word j).reflectRows) where
  wallRank := layout.wallRank
  distinct := layout.distinct
  ordered := layout.ordered
  laminar := layout.laminar
  step := by
    intro j
    have phase (i : Fin (n + 1)) :
        tunnelPhase (!first) (fun j => (word j).reflectRows) i = !tunnelPhase first word i := by
      induction i using Fin.induction with
      | zero => rfl
      | succ k ih =>
        simp only [tunnelPhase_succ, ih, Junction.switchWalls_reflectRows]
        cases tunnelPhase first word k.castSucc <;> cases (word k).switchWalls <;> rfl
    rw [phase]
    cases letter : word j <;> cases p : tunnelPhase first word j.castSucc <;>
      simpa [letter, p, Junction.reflectRows, TunnelStep] using layout.step j
  links := by
    intro j k ne side a b
    simpa only [Junction.switchWalls_reflectRows] using layout.links j k ne side a b

/-- Reflect a compass word across the seam between the two rows. -/
def reflectWord (w : List Junction) : List Junction := w.map Junction.reflectRows

@[simp] theorem reflectWord_length (w : List Junction) : (reflectWord w).length = w.length := by
  simp [reflectWord]

@[simp] theorem reflectWord_reflectWord (w : List Junction) : reflectWord (reflectWord w) = w := by
  simp [reflectWord, List.map_map, Function.comp_def]

theorem flatFoldable_iff_reflectWord (first : Bool) (w : List Junction) :
    FlatFoldable (Assignment.fromJunctions first w.get) ↔
      FlatFoldable (Assignment.fromJunctions first (reflectWord w).get) := by
  have forward (v : List Junction) (folded : FlatFoldable (Assignment.fromJunctions first v.get)) :
      FlatFoldable (Assignment.fromJunctions first (reflectWord v).get) := by
    obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
    let swapped := reflectWord v
    let letters (j : Fin v.length) := swapped.get (j.cast (reflectWord_length v).symm)
    have read : letters = fun j => (v.get j).reflectRows := by
      funext j
      simp only [letters, swapped, reflectWord, List.get_eq_getElem, List.getElem_map]
      rfl
    have flip := (flatFoldable_iff_tunnelWallOrder (!first) letters).mpr
      ⟨read.symm ▸ layout.reflectRows⟩
    have sameFirst := (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first letters)).mpr
      ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode (!first) letters)).mp flip)
    have castLength (m : Nat) (eq : swapped.length = m) :
        FlatFoldable (Assignment.fromJunctions first swapped.get) ↔
          FlatFoldable (Assignment.fromJunctions first (fun j : Fin m => swapped.get (j.cast eq.symm))) := by
      subst m
      rfl
    exact (castLength _ (reflectWord_length v)).mpr sameFirst
  have same := congrArg (fun v : List Junction => FlatFoldable (Assignment.fromJunctions first v.get))
    (reflectWord_reflectWord w)
  exact ⟨forward w, fun folded => same ▸ forward (reflectWord w) folded⟩

namespace RayMatching

/-- Reflect a ray label without changing its abscissa. -/
def Ray.reflectRows : Ray → Ray
  | .north => .south
  | .south => .north

@[simp] theorem Ray.reflectRows_reflectRows (label : Ray) : label.reflectRows.reflectRows = label := by
  cases label <;> rfl

@[simp] theorem Ray.turn_reflectRows (label : Ray) : label.reflectRows.turn = -label.turn := by
  cases label <;> decide

private theorem balance_reflectRows (labels : List Ray) :
    balance (labels.map Ray.reflectRows) = -balance labels := by
  induction labels with
  | nil => decide
  | cons a as ih =>
    change a.reflectRows.turn + balance (as.map Ray.reflectRows) = -(a.turn + balance as)
    rw [Ray.turn_reflectRows, ih]
    omega

end RayMatching

namespace RayDiagram

open RayMatching

private def reflectMark (m : Mark) : Mark := (m.1, m.2.reflectRows)

/-- Reflect the ray labels of a run while keeping its geometry. -/
def Run.reflectRows (r : Run) : Run := {r with marks := r.marks.map reflectMark}

@[simp] private theorem reflected_points (r : Run) : r.reflectRows.points = r.points := by
  simp [Run.reflectRows, Run.points, List.map_map, Function.comp_def, reflectMark]

@[simp] private theorem reflected_height (r : Run) : r.reflectRows.height = r.height := rfl
@[simp] private theorem reflected_start (r : Run) : r.reflectRows.start = r.start := rfl
@[simp] private theorem reflected_finish (r : Run) : r.reflectRows.finish = r.finish := rfl
@[simp] private theorem reflected_forward (r : Run) : r.reflectRows.forward = r.forward := rfl
@[simp] private theorem reflected_covers (r : Run) (x : Nat) : r.reflectRows.covers x = r.covers x := rfl
@[simp] private theorem reflected_right (r : Run) : r.reflectRows.right = r.right := rfl

private theorem reflected_visible (runs : List Run) (lo hi : Run) (x : Nat) :
    visible (runs.map Run.reflectRows) lo.reflectRows hi.reflectRows x = visible runs lo hi x := by
  simp only [visible, reflected_height, reflected_covers, List.any_map, Function.comp_def,
    reflected_height, reflected_covers]
  rfl

private theorem reflected_balance (runs : List Run) (r : Run) (a b : Nat) :
    visibleBalance (runs.map Run.reflectRows) r.reflectRows a b = -visibleBalance runs r a b := by
  have markBalance (lo : Run) :
      balanceWhere (fun m => a < m.1 && m.1 < b &&
        visible (runs.map Run.reflectRows) lo.reflectRows r.reflectRows m.1) lo.reflectRows.marks =
        -balanceWhere (fun m => a < m.1 && m.1 < b && visible runs lo r m.1) lo.marks := by
    let pick (m : Mark) := a < m.1 && m.1 < b &&
      visible (runs.map Run.reflectRows) lo.reflectRows r.reflectRows m.1
    change balanceWhere pick (lo.marks.map reflectMark) = _
    have selected : pick ∘ reflectMark =
        (fun m : Mark => a < m.1 && m.1 < b && visible runs lo r m.1) := by
      funext m
      simp only [Function.comp_apply, pick, reflected_visible, reflectMark]
      rfl
    unfold balanceWhere
    rw [List.filter_map, selected, List.map_map]
    have label : Prod.snd ∘ reflectMark = Ray.reflectRows ∘ Prod.snd := rfl
    rw [label, ← List.map_map, RayMatching.balance_reflectRows]
  unfold visibleBalance
  simp only [List.map_map, Function.comp_def, markBalance]
  let totals := runs.map fun lo => balanceWhere
    (fun (x, _) => a < x && x < b && visible runs lo r x) lo.marks
  change (runs.map (Neg.neg ∘ fun lo => balanceWhere
    (fun (x, _) => a < x && x < b && visible runs lo r x) lo.marks)).sum = -totals.sum
  rw [← List.map_map]
  change (totals.map Neg.neg).sum = -totals.sum
  induction totals with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

@[simp] private theorem reflected_stations (runs : List Run) :
    stationAbscissas (runs.map Run.reflectRows) = stationAbscissas runs := by
  simp only [stationAbscissas, List.head?_map, Option.map_map, List.map_map, Function.comp_def, reflected_start,
    reflected_finish]

private theorem reflected_constrained (runs : List Run) (r : Run) (a b : Nat) :
    constrained (runs.map Run.reflectRows) r.reflectRows a b = constrained runs r a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [constrained_iff, List.mem_map]
  constructor
  · intro covered p lo hi
    obtain ⟨s, ⟨q, mem, rfl⟩, low, left, right⟩ := covered p lo hi
    exact ⟨q, mem, low, left, right⟩
  · intro covered p lo hi
    obtain ⟨q, mem, low, left, right⟩ := covered p lo hi
    exact ⟨q.reflectRows, ⟨q, mem, rfl⟩, low, left, right⟩

private theorem matching_reflectRows {runs : List Run} (old : matchingRays runs = true) :
    matchingRays (runs.map Run.reflectRows) = true := by
  apply List.all_eq_true.mpr
  rintro _ memb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp memb
  apply List.all_eq_true.mpr
  rintro _ memb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp memb
  apply List.all_eq_true.mpr
  rintro _ memb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp memb
  change (if decide (q.height < r.height) && q.covers m.1 then
    q.reflectRows.marks.contains (reflectMark m) else true) = true
  cases hits : decide (q.height < r.height) && q.covers m.1
  · rfl
  · obtain ⟨low, covers⟩ := Bool.and_eq_true_iff.mp hits
    have found := match_of_matchingRays old hr hq hm (of_decide_eq_true low) covers
    have mem : reflectMark m ∈ q.reflectRows.marks := List.mem_map_of_mem found
    simp [mem]

private theorem balanced_reflectRows {runs : List Run} (old : balancedSegments runs = true) :
    balancedSegments (runs.map Run.reflectRows) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have same : q.reflectRows.segments = q.segments := by
    simp only [Run.segments, reflected_points, reflected_forward]
  apply List.all_eq_true.mpr
  rintro ⟨a, b⟩ atGap
  rw [same] at atGap
  have checked := List.all_eq_true.mp (List.all_eq_true.mp old q hq) (a, b) atGap
  change (!constrained (runs.map Run.reflectRows) q.reflectRows a b ||
    visibleBalance (runs.map Run.reflectRows) q.reflectRows a b == 0) = true
  rw [reflected_constrained, reflected_balance]
  simpa using checked

/-- Exchanging all north and south labels preserves valid ray diagrams. -/
theorem check_reflectRows {runs : List Run} (checked : check runs = true) :
    check (runs.map Run.reflectRows) = true := by
  have oldGeometry := RunConnections.of_check checked
  have old := RunConditions.of_check checked
  have oldHeading : (runs.head?.map Run.forward).getD false = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  refine RunConnections.check ⟨by simpa using oldGeometry.stations, ?_, ?_⟩
    ⟨?_, ?_, matching_reflectRows old.matched, balanced_reflectRows old.balanced⟩ ?_
  · intro a b mem
    rw [← List.map_tail, List.zip_map] at mem
    obtain ⟨⟨p, q⟩, oldMem, same⟩ := List.mem_map.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have joinsEq : joins (runs.map Run.reflectRows) p.reflectRows q.reflectRows = joins runs p q := by
      simp only [joins, reflected_finish, reflected_start, reflected_forward, List.all_map,
        Function.comp_def, reflected_height, reflected_covers]
      rfl
    rw [joinsEq]
    exact oldGeometry.connectors p q oldMem
  · intro r hr m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    rw [reflected_stations]
    exact oldGeometry.marks q hq n hn
  · have same (r : Run) : r.reflectRows.wellOrdered = r.wellOrdered := by
      simp only [Run.wellOrdered, reflected_points, reflected_forward]
      rfl
    simpa only [List.all_map, Function.comp_def, same] using old.ordered
  · simpa only [List.map_map, Function.comp_def, reflected_height] using old.heights
  · simpa only [List.head?_map, Option.map_map, Function.comp_def, reflected_forward] using oldHeading

/-- Reading a reflected diagram exchanges north and south in the word. -/
theorem word_reflectRows (runs : List Run) : word (runs.map Run.reflectRows) = reflectWord (word runs) := by
  have marks (r : Run) :
      (r.reflectRows.marks.map fun (_, m) => if m = .north then Junction.north else Junction.south) =
        reflectWord (r.marks.map fun (_, m) => if m = .north then Junction.north else Junction.south) := by
    unfold reflectWord
    simp only [Run.reflectRows, List.map_map]
    apply List.map_congr_left
    rintro ⟨x, label⟩ _
    cases label <;> rfl
  induction runs with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, word, reflectWord, List.map_append] at ih ⊢
    rw [marks head, ih]
    unfold reflectWord
    cases tail with
    | nil => rfl
    | cons next rest =>
      simp only [List.map_cons, reflected_height]
      by_cases lower : next.height < head.height <;> simp [lower, Junction.reflectRows]

end RayDiagram

namespace GluingCandidate
open List

/-- Swapping north and south leaves cached solver acceptance invariant. -/
theorem solveWordCached_reflectWord (w : List Junction) :
    solveWordCached (reflectWord w) = solveWordCached w := by
  have forward (v : List Junction) (accepted : solveWordCached v = true) :
      solveWordCached (reflectWord v) = true := by
    obtain ⟨runs, rfl, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram v).mp accepted
    exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
      ⟨runs.map RayDiagram.Run.reflectRows, RayDiagram.word_reflectRows runs,
        RayDiagram.check_reflectRows checked⟩
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simpa only [reflectWord_reflectWord] using forward (reflectWord w) h, forward w⟩

/-- Reflection and removal of terminal turns reduce completeness to
north-opening words of length at most the original word's length. -/
theorem solveWordCached_complete_of_north_cases_at_most (w : List Junction)
    (complete : ∀ u : List Junction, u.length ≤ w.length → u.head? = some .north →
      u.getLast?.any Junction.switchWalls = true → [.east, .west] <+ u →
      FlatFoldable (Assignment.fromJunctions false u.get) → solveWordCached u = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  apply solveWordCached_complete_of_ray_endpoint_cases_at_most false w _ folded
  intro u bound first last _ _ folded
  by_cases valley : [.east, .west] <+ u
  · revert bound first last folded valley
    cases u with
    | nil => simp
    | cons j tail =>
      intro bound first last folded valley
      cases j with
      | north => exact complete (.north :: tail) bound rfl last valley folded
      | south =>
        let reflected := reflectWord (.south :: tail)
        have north : reflected.head? = some .north := rfl
        have atEnd : reflected.getLast?.any Junction.switchWalls = true := by
          simpa only [reflected, reflectWord, List.getLast?_map, Option.any_map, Function.comp_def,
            Junction.switchWalls_reflectRows] using last
        have eastBeforeWest : [.east, .west] <+ reflected := by
          simpa only [reflected, reflectWord, List.map_cons, List.map_nil, Junction.reflectRows]
            using valley.map Junction.reflectRows
        have len : reflected.length ≤ w.length := by simpa [reflected,reflectWord] using bound
        have accepted := complete reflected len north atEnd eastBeforeWest
          ((flatFoldable_iff_reflectWord false (.south :: tail)).mp folded)
        exact solveWordCached_reflectWord (.south :: tail) ▸ accepted
      | east => simp [Junction.switchWalls] at first
      | west => simp [Junction.switchWalls] at first
  · exact solveWordCached_of_no_east_before_west valley

/-- For general completeness, one can orient the rows so that the
first ray is north. The ending ray can have either label. -/
theorem solveAssignment_complete_iff_north_endpoint_with_east_before_west :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
    (∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → [.east, .west] <+ w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  rw [solveAssignment_complete_iff_ray_endpoints_with_east_before_west]
  constructor
  · intro complete w north last valley folded
    exact complete w (by simp [north, Junction.switchWalls]) last valley folded
  · intro complete w _ _ _ folded
    exact solveWordCached_complete_of_north_cases_at_most w (fun u _ => complete u) folded

end GluingCandidate
end MapFolding
