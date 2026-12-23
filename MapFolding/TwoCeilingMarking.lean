import MapFolding.RaySplice

/-! Insert one matching marker into each of the two highest runs at
a cut with no other crossing. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- The two upper runs cross a line strictly between stations.
Every other run is below them and stays to one side of the line. -/
structure TwoCeilingMarking (runs : List Run) where
  roof : Run
  cap : Run
  line : Nat
  roofMem : roof ∈ runs
  capMem : cap ∈ runs
  roofCross : roof.left < line ∧ line < roof.right
  capCross : cap.left < line ∧ line < cap.right
  roofBlank : roof.marks = []
  capBlank : cap.marks = []
  high : cap.height < roof.height
  others : ∀ r ∈ runs, r ≠ roof → r ≠ cap →
    r.height < cap.height ∧ (r.right < line ∨ line < r.left)
  fresh : line ∉ stationAbscissas runs

namespace TwoCeilingMarking

variable {runs : List Run} (cut : TwoCeilingMarking runs)

def mark : Mark := (cut.line, .north)

def selected (r : Run) : Prop := r = cut.roof ∨ r = cut.cap

instance (r : Run) : Decidable (cut.selected r) := inferInstanceAs (Decidable (_ ∨ _))

def update (r : Run) : Run :=
  {r with marks := if cut.selected r then r.marks ++ [cut.mark] else r.marks}

def diagram : List Run := runs.map cut.update

@[simp] theorem start_update (r : Run) : (cut.update r).start = r.start := rfl
@[simp] theorem finish_update (r : Run) : (cut.update r).finish = r.finish := rfl
@[simp] theorem height_update (r : Run) : (cut.update r).height = r.height := rfl
@[simp] theorem forward_update (r : Run) : (cut.update r).forward = r.forward := rfl
@[simp] theorem covers_update (r : Run) (x : Nat) : (cut.update r).covers x = r.covers x := rfl

theorem update_of_not_selected {r : Run} (miss : ¬ cut.selected r) : cut.update r = r := by
  cases r
  simp [update, miss]

theorem mem_marks_update {r : Run} {m : Mark} :
    m ∈ (cut.update r).marks ↔ m ∈ r.marks ∨ cut.selected r ∧ m = cut.mark := by
  by_cases hit : cut.selected r <;> simp [update, hit]

private theorem stations_update : stationAbscissas cut.diagram = stationAbscissas runs := by
  simp [stationAbscissas, diagram, Function.comp_def]

private theorem joins_update (a b : Run) :
    joins cut.diagram (cut.update a) (cut.update b) = joins runs a b := by
  simp only [joins, diagram, start_update, finish_update, forward_update, height_update,
    covers_update, List.all_map, Function.comp_def]
  rfl

private theorem connections (checked : check runs = true) : RunConnections cut.diagram := by
  have old := RunConnections.of_check checked
  refine ⟨cut.stations_update ▸ old.stations, ?_, ?_⟩
  · intro a b mem
    unfold diagram at mem
    rw [← List.map_tail, List.zip_map] at mem
    obtain ⟨⟨p, q⟩, adjacent, eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [cut.joins_update]
    exact old.connectors _ _ adjacent
  · intro r hr m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    rw [cut.stations_update]
    rcases cut.mem_marks_update.mp hm with kept | ⟨_, rfl⟩
    · exact old.marks q hq m kept
    · exact cut.fresh

private theorem covers_only_selected {s : Run} (sm : s ∈ runs)
    (covers : s.covers cut.line = true) : cut.selected s := by
  by_contra miss
  have apart := (cut.others s sm (fun eq => miss (Or.inl eq)) (fun eq => miss (Or.inr eq))).2
  simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq] at covers
  omega

private theorem matched (checked : check runs = true) : matchingRays cut.diagram = true := by
  have old := RunConditions.of_check checked
  simp only [matchingRays, diagram, List.all_map, Function.comp_def, List.all_eq_true]
  intro r hr m hm s sm
  change (if decide (s.height < r.height) && s.covers m.1 then
    (cut.update s).marks.contains m else true) = true
  split
  · rename_i hits
    obtain ⟨low, covers⟩ := Bool.and_eq_true_iff.mp hits
    have lower := of_decide_eq_true low
    apply List.contains_iff_mem.mpr
    apply cut.mem_marks_update.mpr
    rcases cut.mem_marks_update.mp hm with kept | ⟨_, rfl⟩
    · exact Or.inl (match_of_matchingRays old.matched hr sm kept lower covers)
    · exact Or.inr ⟨cut.covers_only_selected sm covers, rfl⟩
  · rfl

private theorem ordered_at_selected {r : Run} (hit : cut.selected r) :
    (cut.update r).wellOrdered = true := by
  have blank : r.marks = [] := hit.elim (fun eq => eq ▸ cut.roofBlank) (fun eq => eq ▸ cut.capBlank)
  have cross : r.left < cut.line ∧ cut.line < r.right :=
    hit.elim (fun eq => eq ▸ cut.roofCross) (fun eq => eq ▸ cut.capCross)
  unfold Run.left Run.right at cross
  by_cases dir : r.start < r.finish
  · have start : r.start < cut.line := by rw [min_eq_left dir.le] at cross; exact cross.1
    have finish : cut.line < r.finish := by rw [max_eq_right dir.le] at cross; exact cross.2
    simp [Run.wellOrdered, Run.points, update, hit, blank, Run.forward, mark, dir, start, finish]
  · have order := Nat.le_of_not_gt dir
    have start : cut.line < r.start := by rw [max_eq_left order] at cross; exact cross.2
    have finish : r.finish < cut.line := by rw [min_eq_right order] at cross; exact cross.1
    simp [Run.wellOrdered, Run.points, update, hit, blank, Run.forward, mark, dir, start, finish]

private theorem selected_segments {r : Run} (hit : cut.selected r) :
    (cut.update r).segments = [(r.left, cut.line), (cut.line, r.right)] := by
  have blank : r.marks = [] := hit.elim (fun eq => eq ▸ cut.roofBlank) (fun eq => eq ▸ cut.capBlank)
  by_cases dir : r.start < r.finish
  · simp [Run.segments, Run.points, update, hit, blank, Run.forward, mark, dir, Run.left, Run.right,
      min_eq_left dir.le, max_eq_right dir.le]
  · have order := Nat.le_of_not_gt dir
    simp [Run.segments, Run.points, update, hit, blank, Run.forward, mark, dir, Run.left, Run.right,
      min_eq_right order, max_eq_left order]

private theorem visible_update (a b : Run) (x : Nat) :
    visible cut.diagram (cut.update a) (cut.update b) x = visible runs a b x := by
  simp only [visible, diagram, List.any_map, Function.comp_def, height_update, covers_update]
  rfl

private theorem constrained_update (a : Run) (l u : Nat) :
    constrained cut.diagram (cut.update a) l u = constrained runs a l u := by
  apply Bool.eq_iff_iff.mpr
  rw [constrained_iff, constrained_iff]
  constructor
  · intro cover x lo hi
    obtain ⟨s, sm, low, left, right⟩ := cover x lo hi
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp sm
    exact ⟨r, rm, low, left, right⟩
  · intro cover x lo hi
    obtain ⟨r, rm, low, left, right⟩ := cover x lo hi
    exact ⟨cut.update r, List.mem_map_of_mem rm, low, left, right⟩

private theorem balance_update {r : Run} {l u : Nat}
    (exclude : l = cut.line ∨ u = cut.line ∨ r.height ≤ cut.cap.height) :
    visibleBalance cut.diagram (cut.update r) l u = visibleBalance runs r l u := by
  unfold visibleBalance
  rw [show cut.diagram = runs.map cut.update from rfl, List.map_map]
  change (runs.map fun s => balanceWhere
    (fun m => l < m.1 && m.1 < u && visible cut.diagram (cut.update s) (cut.update r) m.1)
    (cut.update s).marks).sum = _
  simp only [cut.visible_update]
  congr 1
  apply List.map_congr_left
  intro s _
  by_cases hit : cut.selected s
  · have keep : (l < cut.mark.1 && cut.mark.1 < u && visible runs s r cut.mark.1) = false := by
      rcases exclude with rfl | rfl | low
      · simp [mark]
      · simp [mark]
      · have notVisible : ¬ s.height < r.height := by
          obtain rfl | rfl := hit
          · exact fun lt => cut.high.not_ge (lt.le.trans low)
          · exact fun lt => lt.not_ge low
        simp [visible, notVisible]
    simp [update, hit, balanceWhere, keep]
  · rw [cut.update_of_not_selected hit]

private theorem cap_uncovered {l u : Nat} (width : l < u)
    (endpoint : l = cut.line ∨ u = cut.line) : constrained runs cut.cap l u = false := by
  apply Bool.eq_false_iff.mpr
  intro isCovered
  have covers := (constrained_iff _ _ _ _).mp isCovered
  have noCover (s : Run) (sm : s ∈ runs) (low : s.height < cut.cap.height)
      (atLine : s.covers cut.line = true) : False := by
    obtain eq | eq := cut.covers_only_selected sm atLine
    · exact cut.high.not_gt (eq ▸ low)
    · exact (lt_irrefl _) (eq ▸ low)
  rcases endpoint with rfl | rfl
  · obtain ⟨s, sm, low, left, right⟩ := covers cut.line le_rfl width
    exact noCover s sm low (by simp [Run.covers, left, right.le])
  · obtain ⟨s, sm, low, left, right⟩ := covers (cut.line - 1) (by omega) (by omega)
    exact noCover s sm low (by simp [Run.covers, show s.left ≤ cut.line by omega, show cut.line ≤ s.right by omega])

/-- The matching marks preserve validity when the original roof
has zero visible balance in every subinterval of its run. -/
theorem check_update (checked : check runs = true)
    (roofBalanced : ∀ l u, cut.roof.left ≤ l → u ≤ cut.roof.right → visibleBalance runs cut.roof l u = 0) :
    check cut.diagram = true := by
  have old := RunConditions.of_check checked
  have heading : (runs.head?.map Run.forward).getD false = true := by
    have geometry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at geometry
    exact geometry.1.1.1.1.1.2
  refine (cut.connections checked).check ⟨?_, ?_, cut.matched checked, ?_⟩ ?_
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp hr
    by_cases hit : cut.selected s
    · exact cut.ordered_at_selected hit
    · rw [cut.update_of_not_selected hit]
      exact List.all_eq_true.mp old.ordered s sm
  · simpa only [diagram, List.map_map, Function.comp_def, height_update] using old.heights
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp hr
    apply List.all_eq_true.mpr
    rintro ⟨l, u⟩ piece
    change (!constrained cut.diagram (cut.update s) l u ||
      visibleBalance cut.diagram (cut.update s) l u == 0) = true
    rw [cut.constrained_update]
    by_cases hit : cut.selected s
    · rw [cut.selected_segments hit] at piece
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at piece
      have inCut : l = cut.line ∨ u = cut.line := piece.elim (fun p => Or.inr p.2) (fun p => Or.inl p.1)
      obtain rfl | rfl := hit
      · have limits := cut.roofCross
        have balance := roofBalanced l u (by omega) (by omega)
        rw [cut.balance_update (inCut.imp_right Or.inl), balance]
        simp
      · have limits := cut.capCross
        simp [cut.cap_uncovered (by omega : l < u) inCut]
    · have low := (cut.others s sm (fun eq => hit (Or.inl eq)) (fun eq => hit (Or.inr eq))).1
      rw [cut.balance_update (Or.inr (Or.inr low.le))]
      rw [cut.update_of_not_selected hit] at piece
      exact List.all_eq_true.mp (List.all_eq_true.mp old.balanced s sm) (l, u) piece
  · simpa only [diagram, List.head?_map, Option.map_map, Function.comp_def, forward_update] using heading

end TwoCeilingMarking
end MapFolding.RayDiagram
