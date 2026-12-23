import MapFolding.CeilingHalfOrders
import MapFolding.ThreeGapComponents

/-! A cut through an uncovered ceiling produces smaller checked
instances whose component wall orders can be used for reassembly. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

/-- Same-side walls at opposite exterior interfaces must lie in the
order required for joining this component to its neighbors. -/
def Blocks.ExteriorPortOrder {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} {first : Bool} (blocks : Blocks first x)
    {i : Fin (blocks.boundaries + 1)} (result : blocks.LocalWallOrder height i) : Prop :=
  ∀ {j k : Fin word.length}, j.val % 2 = k.val % 2 →
    blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = i →
    blocks.index (leftTunnelColumn word k) = i →
    if RayStationStack.leftBelow first word k then
      BelowTunnel (coordinateInterval result.order.coord (rightTunnelColumn word j))
        (coordinateInterval result.order.coord (leftTunnelColumn word k))
    else BelowTunnel (coordinateInterval result.order.coord (leftTunnelColumn word k))
      (coordinateInterval result.order.coord (rightTunnelColumn word j))

/-- The maximum gap encloses its component, and its exterior
interfaces can be joined while preserving overlap nesting. -/
def Blocks.HasCheckedComponentOrder {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} {first : Bool} (blocks : Blocks first x)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∃ result : blocks.LocalWallOrder height i,
    (∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → p ≠ q →
      (gapSegment order injective q).IsTop →
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord q)) ∧
    blocks.ExteriorPortOrder result

/-- The component-order induction property for checked drawings of a
given word. -/
def CheckedComponentOrders (word : List Junction) : Prop :=
  ∀ first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (blocks : Blocks first x),
    (∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
    ∀ i, blocks.HasCheckedComponentOrder order injective i

/-- The walls enclosing a partial order are exposed to every folded
side. The claim also applies to the port of a deleted terminal run. -/
theorem _root_.MapFolding.TunnelInsertion.PartialWallOrder.exposed_of_enclosing
    {n : Nat} {first : Bool} {word : Fin n → Junction} {columns : Finset (Column n)}
    (order : PartialWallOrder first word columns) {p : Column n} (pm : p ∈ columns)
    (encloses : ∀ q ∈ columns, q ≠ p →
      InsideTunnel (coordinateInterval order.coord q) (coordinateInterval order.coord p))
    (side : Nat) (wall : Bool) : order.Exposed side (wall, p) := by
  have bound (a : Bool) {q : Column n} (qm : q ∈ columns) :
      order.coord (false, p) ≤ order.coord (a, q) ∧
      order.coord (a, q) ≤ order.coord (true, p) := by
    by_cases eq : q = p
    · subst q
      cases a
      · exact ⟨le_rfl, (order.ordered p pm).le⟩
      · exact ⟨(order.ordered p pm).le, le_rfl⟩
    · have inside := encloses q qm eq
      have ordered := order.ordered q qm
      cases a
      · exact ⟨inside.1.le, (ordered.trans inside.2).le⟩
      · exact ⟨(inside.1.trans ordered).le, inside.2.le⟩
  intro j kept _ a
  have lo : order.coord (false, p) ≤ order.coord (link word j a).1 ∧
      order.coord (link word j a).1 ≤ order.coord (true, p) :=
    bound (link word j a).1.1 (q := (link word j a).1.2) kept.1
  have hi : order.coord (false, p) ≤ order.coord (link word j a).2 ∧
      order.coord (link word j a).2 ≤ order.coord (true, p) :=
    bound (link word j a).2.1 (q := (link word j a).2.2) kept.2
  change ¬ TunnelWallOrder.BetweenWalls _ _ _
  intro between
  cases wall
  · exact between.elim (fun h => lo.1.not_gt h.1) (fun h => hi.1.not_gt h.1)
  · exact between.elim (fun h => hi.2.not_gt h.2) (fun h => lo.2.not_gt h.2)

/-- A local order that encloses the component in its highest gap
and satisfies the exterior port order satisfies the induction property. -/
theorem Blocks.hasCheckedComponentOrder_of_outermost_and_ports
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    (result : blocks.LocalWallOrder height i)
    (enclosed : ∀ p ∈ blocks.columns i, p ≠ g →
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g))
    (ports : blocks.ExteriorPortOrder result) :
    blocks.HasCheckedComponentOrder order injective i := by
  have roof := blocks.highest_gap_eq_top_root checked top gm highest
  refine ⟨result, ?_, ports⟩
  · intro p q pm qm ne maximal
    have same := (top q g).mp ((blocks.mem_columns.mp qm).symm.trans (blocks.mem_columns.mp gm))
    have withinRoof : (gapSegment order injective q).Within (gapSegment order injective g) := by
      rw [roof, ← same]
      exact within_topComponent checked _
    have eq := gapSegment_injective order injective (maximal _ withinRoof)
    subst q
    exact enclosed p pm ne

/-- For opposite exterior sides the compatibility condition is vacuous. -/
theorem Blocks.hasCheckedComponentOrder_of_outermost
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    (result : blocks.LocalWallOrder height i)
    (enclosed : ∀ p ∈ blocks.columns i, p ≠ g →
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g))
    (opposite : ∀ {j k : Fin word.length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_outermost_and_ports top gm highest result enclosed
  intro j k same jCross kCross enters exits
  exact (opposite jCross kCross enters exits same).elim

namespace CeilingCut

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word} (cut : CeilingCut x g)

def normalizedSlice (height : RunIndex word → Nat) (bound : Nat) (b : Bool) : List Run :=
  let window := cut.doubledWindow bound b
  orientRight (slice (drawWord (fun p => 2 * x p) height) window.1 window.2) (2 * bound)

theorem word_normalizedSlice (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (b : Bool) :
    RayDiagram.word (cut.normalizedSlice height bound b) =
      if b == goingRight word g.val then word.take g.val else word.drop g.val := by
  unfold normalizedSlice
  rw [word_orientRight]
  have read := cut.doubled_words order injective checked within
  cases b <;> cases travel : goingRight word g.val <;>
    simp [doubledWindow, travel] at read ⊢ <;> first | exact read.1 | exact read.2

/-- The original interval read by the normalized slice, including
the ceiling gap at its clipped end. -/
def normalizedSliceInterval (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) :
    JunctionInterval word.length (RayDiagram.word (cut.normalizedSlice height bound b)).length where
  start := if b == goingRight word g.val then 0 else g.val
  fits := by
    rw [cut.word_normalizedSlice order injective checked within b]
    split <;> simp [List.length_take, List.length_drop, Nat.add_sub_of_le (Nat.le_of_lt_succ g.isLt)]

theorem normalizedSliceInterval_letters (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) :
    (cut.normalizedSliceInterval order injective checked within b).letters word.get =
      (RayDiagram.word (cut.normalizedSlice height bound b)).get := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  have read := cut.word_normalizedSlice order injective checked within b
  funext j
  let k := (cut.normalizedSliceInterval order injective checked within b).junction j
  have compare (i : Nat) (position : k.val = i) (letter : short[j.val]? = word[i]?) :
      word.get k = short.get j := by
    change word[k.val] = short[j.val]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem k.isLt, ← List.getElem?_eq_getElem j.isLt, position, letter]
  have letter := congrArg (fun w : List Junction => w[j.val]?) read
  change short[j.val]? = (if b == goingRight word g.val then word.take g.val else word.drop g.val)[j.val]? at letter
  have index : j.val < short.length := j.isLt
  by_cases before : (b == goingRight word g.val) = true
  · have bound : j.val < g.val := by
      rw [show short = word.take g.val by simpa [short, before] using read] at index
      have len : (word.take g.val).length ≤ g.val := by simp
      exact index.trans_le len
    refine compare j.val ?_ (by simpa only [before, ite_true, List.getElem?_take_of_lt bound] using letter)
    simp [k, JunctionInterval.junction, normalizedSliceInterval, before]
  · refine compare (g.val + j.val) ?_ ?_
    · simp [k, JunctionInterval.junction, normalizedSliceInterval, before]
    · simpa only [before, Bool.false_eq_true, ite_false, List.getElem?_drop] using letter

theorem normalizedSliceInterval_retains (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (q : Gap (RayDiagram.word (cut.normalizedSlice height bound b))) :
    let p := (cut.normalizedSliceInterval order injective checked within b).gap q
    p = g ∨ if b then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p) := by
  let interval := cut.normalizedSliceInterval order injective checked within b
  let p := interval.gap q
  have read := cut.word_normalizedSlice order injective checked within b
  have start := cut.word_point_le_iff order p.castSucc
  have finish := cut.word_point_le_iff order p.succ
  change (x p.castSucc ≤ cut.left ↔
    if goingRight word g.val then p.val ≤ g.val else g.val < p.val) at start
  change (x p.succ ≤ cut.left ↔
    if goingRight word g.val then p.val + 1 ≤ g.val else g.val < p.val + 1) at finish
  change p = g ∨ if b then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)
  by_cases eq : p = g
  · exact Or.inl eq
  · refine Or.inr ?_
    have value : p.val = (if b == goingRight word g.val then 0 else g.val) + q.val := rfl
    have bound := q.isLt
    have gBound : g.val ≤ word.length := Nat.le_of_lt_succ g.isLt
    have ne := Fin.val_injective.ne eq
    cases b <;> cases dir : goingRight word g.val <;> cases travel : goingRight word p.val <;>
      simp [dir, travel, read, List.length_take, List.length_drop, Nat.min_eq_left gBound, gapLeft, gapRight]
        at value bound start finish ⊢ <;> omega

/-- The first column of an appended run starts at its attaching station
and ends at its first mark or, for an unmarked run, its finish. -/
theorem _root_.MapFolding.RayDiagram.Segment.ofColumn_first_of_final_run {pre : List Run} {r : Run}
    (nonempty : pre ≠ []) (valid : check (pre ++ [r]) = true)
    (g : Fin ((RayDiagram.word (pre ++ [r])).length + 1)) (atStart : g.val = (RayDiagram.word pre).length + 1) :
    (ofColumn valid g).run = r ∧
      (ofColumn valid g).traversalEndpoints = (r.start, (r.marks.head?.map Prod.fst).getD r.finish) := by
  let data {runs : List Run} (s : Segment runs) := (s.run.height, s.traversalEndpoints)
  let flatData (runs : List Run) := runs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·))
  have read : (all (pre ++ [r])).map data = (all pre).map data ++ flatData [r] := by
    rw [all_traversalData]
    change flatData (pre ++ [r]) = _
    rw [show flatData (pre ++ [r]) = flatData pre ++ flatData [r] from List.flatMap_append]
    exact congrArg (· ++ flatData [r]) (all_traversalData pre).symm
  have split : ((all pre).map data).length = g.val := by
    rw [List.length_map, all_length nonempty, atStart]
  have atG := congrArg (fun xs : List (Nat × Nat × Nat) => xs[g.val]?) read
  have start : (flatData [r])[0]? = some (r.height, r.start, (r.marks.head?.map Prod.fst).getD r.finish) := by
    cases r with
    | mk start finish height marks =>
      cases marks <;> rfl
  have inWhole : g.val < (all (pre ++ [r])).length := by
    rw [all_length (by simp)]
    exact g.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem inWhole,
    List.getElem?_append_right split.le, split, Nat.sub_self, start] at atG
  have selected : data (ofColumn valid g) = (r.height, r.start, (r.marks.head?.map Prod.fst).getD r.finish) :=
    Option.some.inj atG
  have same := List.inj_on_of_nodup_map (heights_nodup_of_check valid) (ofColumn valid g).runMem
    (List.mem_append_right _ (List.mem_singleton_self r)) (congrArg Prod.fst selected)
  exact ⟨same, congrArg Prod.snd selected⟩

/-- Casting the drawing preserves the gap segment at its traversal index. -/
theorem cast_gapSegment_eq_ofColumn {short : List Junction} {runs : List Run}
    {x : WordPoint short → Nat} {height : RunIndex short → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check runs = true) (drawing : drawWord x height = runs) (q : Gap short) :
    cast (congrArg Segment drawing) (gapSegment order injective q) =
      Segment.ofColumn checked (Fin.cast
        (congrArg (fun w : List Junction => w.length + 1)
          ((word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawing))) q) := by
  subst runs
  exact gapSegment_eq_ofColumn order injective checked q

/-- Coordinates for the shorter prefix of a maximal final run,
with each gap identified by its unchanged traversal index. -/
theorem exists_indexed_prefix_of_maximal_final_run {pre : List Run} {r : Run}
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop) :
    let short := RayDiagram.word pre
    ∃ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
      (drawing : drawWord xs hs = pre),
      (∀ {s t}, IsStation short s → xs s = xs t → s = t) ∧
      check (drawWord xs hs) = true ∧
      ∀ (p : Gap short) (q : Fin ((RayDiagram.word (pre ++ [r])).length + 1)), p.val = q.val →
        (cast (congrArg Segment drawing) (gapSegment ord inj p)).ofPrefix = Segment.ofColumn whole q := by
  have checked := check_prefix_of_maximal_final_run whole nonempty maximal
  obtain ⟨xs, hs, ord, inj, station, drawing⟩ := exists_indexed_drawing_of_check checked
  have valid : check (drawWord xs hs) = true := drawing.symm ▸ checked
  refine ⟨xs, hs, ord, inj, drawing, station, valid, ?_⟩
  intro p q index
  rw [cast_gapSegment_eq_ofColumn ord inj checked drawing p]
  exact Segment.ofColumn_ofPrefix checked whole _ q index

/-- Coordinates for the shorter prefix of a maximal terminal run,
with each gap identified by its unchanged traversal index. -/
theorem exists_indexed_prefix_of_top_terminal_run {pre : List Run} {r : Run}
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (_unmarked : r.marks = [])
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop) :
    let short := RayDiagram.word pre
    ∃ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
      (drawing : drawWord xs hs = pre),
      (∀ {s t}, IsStation short s → xs s = xs t → s = t) ∧
      check (drawWord xs hs) = true ∧
      ∀ (p : Gap short) (q : Fin ((RayDiagram.word (pre ++ [r])).length + 1)), p.val = q.val →
        (cast (congrArg Segment drawing) (gapSegment ord inj p)).ofPrefix = Segment.ofColumn whole q :=
  exists_indexed_prefix_of_maximal_final_run whole nonempty maximal

/-- An unmarked final run has one gap, so maximality of its gap
gives maximality for every segment on that run. -/
theorem maximal_unmarked_final_run {pre : List Run} {r : Run}
    (unmarked : r.marks = []) (root : Segment (pre ++ [r]))
    (run : root.run = r) (maximal : root.IsTop) :
    ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop := by
  have lone : r.segments = [(r.left, r.right)] := by
    simp only [Run.segments, Run.forward, Run.points, unmarked, List.map_nil,
      Run.left, Run.right, Nat.min_def, Nat.max_def]
    split <;> simp_all <;> omega
  have unique : ∀ s : Segment (pre ++ [r]), s.run = r → s = root := by
    intro s sameRun
    have bounds (t : Segment (pre ++ [r])) (eq : t.run = r) :
        (t.left, t.right) = (r.left, r.right) := by
      have mem := t.segmentMem
      rw [eq, lone] at mem
      exact List.mem_singleton.mp mem
    have both := (bounds s sameRun).trans (bounds root run).symm
    have equalRun := sameRun.trans run.symm
    obtain ⟨left, right⟩ := Prod.mk.inj both
    cases s
    cases root
    simp only [Segment.mk.injEq]
    exact ⟨equalRun, left, right⟩
  exact fun s eq => (unique s eq).symm ▸ maximal

/-- After a maximal final run is removed, the lower components
of its root are exactly the corresponding indexed prefix components. -/
theorem exists_indexed_lower_components_of_maximal_final_run {pre : List Run} {r : Run}
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (root : Segment (pre ++ [r])) (run : root.run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop) :
    let short := RayDiagram.word pre
    ∃ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
      (valid : check (drawWord xs hs) = true) (drawing : drawWord xs hs = pre),
      (∀ (a : Gap short) (p : Fin ((RayDiagram.word (pre ++ [r])).length + 1)), a.val = p.val →
        (cast (congrArg Segment drawing) (gapSegment ord inj a)).ofPrefix = Segment.ofColumn whole p) ∧
      (∀ {s t}, IsStation short s → xs s = xs t → s = t) ∧
      ∀ (a b : Gap short) (p q : Fin ((RayDiagram.word (pre ++ [r])).length + 1)),
        a.val = p.val → b.val = q.val → (Segment.ofColumn whole p).Within root →
        (topComponent valid (gapSegment ord inj a) = topComponent valid (gapSegment ord inj b) ↔
          ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q)) := by
  have maximal := suffixTop root run
  have removed : root.run ∉ pre := by
    rw [run]
    intro mem
    have heights := heights_nodup_of_check whole
    rw [List.map_append, List.nodup_append] at heights
    exact heights.2.2 _ (List.mem_map_of_mem mem) _ (by simp) rfl
  obtain ⟨xs, hs, ord, inj, drawing, stations, valid, related⟩ :=
    exists_indexed_prefix_of_maximal_final_run whole nonempty suffixTop
  have checked : check pre = true := drawing ▸ valid
  refine ⟨xs, hs, ord, inj, valid, drawing, related, stations, ?_⟩
  intro a b p q ap bq under
  let sa := cast (congrArg Segment drawing) (gapSegment ord inj a)
  let sb := cast (congrArg Segment drawing) (gapSegment ord inj b)
  have pa : sa.ofPrefix = Segment.ofColumn whole p := related a p ap
  have qb : sb.ofPrefix = Segment.ofColumn whole q := related b q bq
  have compare := topComponent_prefix_eq_iff_connected_below_root_of_maximal_suffix maximal removed
    (fun s mem => suffixTop s (List.mem_singleton.mp mem))
    (fun s mem => by change s.run.height = root.run.height; rw [List.mem_singleton.mp mem, run])
    whole checked
    (show sa.ofPrefix.Within root from pa.symm ▸ under) (b := sb)
  rw [pa, qb] at compare
  have preserve {rs ts : List Run} (eq : rs = ts) (ok : check rs = true) (u v : Segment rs) :
      topComponent ok u = topComponent ok v ↔
        topComponent (eq ▸ ok) (cast (congrArg Segment eq) u) =
          topComponent (eq ▸ ok) (cast (congrArg Segment eq) v) := by cases eq; rfl
  exact (preserve drawing valid _ _).trans compare

/-- After a maximal terminal run is removed, the lower components
of its root are exactly the corresponding indexed prefix components. -/
theorem exists_indexed_lower_components_of_terminal_root {pre : List Run} {r : Run}
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (root : Segment (pre ++ [r])) (run : root.run = r) (maximal : root.IsTop) :
    let short := RayDiagram.word pre
    ∃ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
      (valid : check (drawWord xs hs) = true) (drawing : drawWord xs hs = pre),
      (∀ (a : Gap short) (p : Fin ((RayDiagram.word (pre ++ [r])).length + 1)), a.val = p.val →
        (cast (congrArg Segment drawing) (gapSegment ord inj a)).ofPrefix = Segment.ofColumn whole p) ∧
      (∀ {s t}, IsStation short s → xs s = xs t → s = t) ∧
      ∀ (a b : Gap short) (p q : Fin ((RayDiagram.word (pre ++ [r])).length + 1)),
        a.val = p.val → b.val = q.val → (Segment.ofColumn whole p).Within root →
        (topComponent valid (gapSegment ord inj a) = topComponent valid (gapSegment ord inj b) ↔
          ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q)) :=
  exists_indexed_lower_components_of_maximal_final_run whole nonempty root run
    (maximal_unmarked_final_run unmarked root run maximal)

/-- The normalized half reads its original interval, preserving the
component containment relation under the embedding of its gap indices. -/
theorem exists_normalizedSlice_geometry_with_endpoints (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) :
    let short := RayDiagram.word (cut.normalizedSlice height bound b)
    let interval := cut.normalizedSliceInterval order injective checked within b
    ∃ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs),
      (∀ {s t}, IsStation short s → xs s = xs t → s = t) ∧
      check (drawWord xs hs) = true ∧
      (∀ p q : Gap short, (gapSegment ord inj p).Within (gapSegment ord inj q) ↔
        (gapSegment order injective (interval.gap p)).Within (gapSegment order injective (interval.gap q))) ∧
      (∀ p q : Gap short, GapOverlap xs p q ↔ GapOverlap x (interval.gap p) (interval.gap q)) ∧
      (∀ p : Gap short, hs (gapRun short p) = height (gapRun word (interval.gap p))) ∧
      ∃ forward : Bool, ∀ p : Gap short,
        let window := cut.doubledWindow bound b
        let transform (t : Nat) := if forward then t else 2 * bound - t
        xs p.castSucc = transform (min window.2 (max window.1 (2 * x (interval.gap p).castSucc))) ∧
          xs p.succ = transform (min window.2 (max window.1 (2 * x (interval.gap p).succ))) := by
  let normalized := cut.normalizedSlice height bound b
  let short := RayDiagram.word normalized
  let interval := cut.normalizedSliceInterval order injective checked within b
  have valid : check normalized = true := cut.doubled_slice_orientRight_checked order injective checked within b
  obtain ⟨xs, hs, ord, inj, stations, drawing⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨e, levels, overlaps, relates, columns, ends⟩ := cut.doubled_slice_orientRight_equiv_with_endpoints order injective checked within b
  let old := fun p => gapSegment order injective (interval.gap p)
  let validOld := RunConditions.of_check (doubled_drawing_checked checked)
  have keeps (p : Gap short) : interval.gap p = g ∨
      if b then x (gapRight word (interval.gap p)) ≤ cut.left else cut.left < x (gapLeft word (interval.gap p)) :=
    cut.normalizedSliceInterval_retains order injective checked within b p
  let piece (p : Gap short) := Segment.clip validOld
    (cut.doubled_retained_gap order injective within b (interval.gap p) (keeps p))
  have atColumn (p : Gap short) :
      cast (congrArg Segment drawing) (gapSegment ord inj p) = e (piece p) := by
    have oldCol := cast_gapSegment_eq_ofColumn ord inj valid drawing p
    obtain ⟨j, value, atJ⟩ := columns (interval.gap p) (keeps p)
    have pv : (interval.gap p).val = (if b == goingRight word g.val then 0 else g.val) + p.val := rfl
    have same : j = p := by
      apply Fin.ext
      rw [value, pv]
      split <;> simp
    subst j
    exact oldCol.trans atJ.symm
  refine ⟨xs, hs, ord, inj, stations, drawing.symm ▸ valid, ?_, ?_, ?_, ?_⟩
  · intro p q
    have castWithin {rs ts : List Run} (eq : rs = ts) (s t : Segment rs) :
        (cast (congrArg Segment eq) s).Within (cast (congrArg Segment eq) t) ↔ s.Within t := by
      cases eq
      rfl
    rw [← castWithin drawing, atColumn p, atColumn q]
    refine (relates (piece p) (piece q)).trans ?_
    change (piece p).Within (piece q) ↔ (old p).Within (old q)
    have equivalent := cut.doubled_retained_gap_connectedBelow_iff order injective checked within b
      (old q).height (keeps p) (keeps q)
    unfold Segment.Within piece
    rw [Segment.clip_height]
    simpa only [doubled_retained_gap, Segment.height, gapSegment_height, old] using equivalent

  · intro p q
    have castOverlaps {rs ts : List Run} (eq : rs = ts) (s t : Segment rs) :
        (cast (congrArg Segment eq) s).Overlaps (cast (congrArg Segment eq) t) ↔ s.Overlaps t := by
      cases eq
      rfl
    change (gapSegment ord inj p).Overlaps (gapSegment ord inj q) ↔ _
    rw [← castOverlaps drawing, atColumn p, atColumn q]
    exact (overlaps (piece p) (piece q)).trans (by
      unfold piece
      rw [Segment.overlaps_clip_iff]
      change 2 * x (gapLeft word (interval.gap p)) < 2 * x (gapRight word (interval.gap q)) ∧
        2 * x (gapLeft word (interval.gap q)) < 2 * x (gapRight word (interval.gap p)) ↔
          x (gapLeft word (interval.gap p)) < x (gapRight word (interval.gap q)) ∧
            x (gapLeft word (interval.gap q)) < x (gapRight word (interval.gap p))
      omega)
  · intro p
    have castHeight {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment eq) s : Segment ts).height = s.height := by
      cases eq
      rfl
    have hp := (castHeight drawing (gapSegment ord inj p)).symm.trans
      ((congrArg Segment.height (atColumn p)).trans (levels (piece p)))
    unfold piece at hp
    rw [Segment.clip_height] at hp
    have values : (gapSegment ord inj p).height = hs (gapRun short p) := gapSegment_height ord inj p
    have original : (cut.doubled_retained_gap order injective within b (interval.gap p) (keeps p)).val.height =
        height (gapRun word (interval.gap p)) := by
      simp only [doubled_retained_gap, Segment.height, gapSegment_height]
    exact values.symm.trans (hp.trans original)
  · let window := cut.doubledWindow bound b
    let clipped := slice (drawWord (fun p => 2 * x p) height) window.1 window.2
    refine ⟨(clipped.head?.map Run.forward).getD false, ?_⟩
    intro p
    have castEnds {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment eq) s).traversalEndpoints = s.traversalEndpoints := by
      cases eq
      rfl
    have forward := ends (piece p)
    have same := (gapSegment_traversalEndpoints ord inj (drawing.symm ▸ valid) p).symm.trans
      ((castEnds drawing (gapSegment ord inj p)).symm.trans
        ((congrArg Segment.traversalEndpoints (atColumn p)).trans forward))
    have bounds := Segment.clip_traversalEndpoints validOld
      (cut.doubled_retained_gap order injective within b (interval.gap p) (keeps p))
    have oldEnds := gapSegment_traversalEndpoints (doubled_drawing_order order) injective
      (doubled_drawing_checked checked) (interval.gap p)
    change (gapSegment (doubled_drawing_order order) injective (interval.gap p)).traversalEndpoints =
      (2 * x (interval.gap p).castSucc, 2 * x (interval.gap p).succ) at oldEnds
    change (piece p).traversalEndpoints = _ at bounds
    rw [doubled_retained_gap, oldEnds] at bounds
    rw [bounds] at same
    exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

theorem exists_normalizedSlice_geometry (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) :
    let short := RayDiagram.word (cut.normalizedSlice height bound b)
    let interval := cut.normalizedSliceInterval order injective checked within b
    ∃ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs),
      (∀ {s t}, IsStation short s → xs s = xs t → s = t) ∧
      check (drawWord xs hs) = true ∧
      (∀ p q : Gap short, (gapSegment ord inj p).Within (gapSegment ord inj q) ↔
        (gapSegment order injective (interval.gap p)).Within (gapSegment order injective (interval.gap q))) ∧
      (∀ p q : Gap short, GapOverlap xs p q ↔ GapOverlap x (interval.gap p) (interval.gap q)) ∧
      ∀ p : Gap short, hs (gapRun short p) = height (gapRun word (interval.gap p)) := by
  obtain ⟨xs,hs,ord,inj,stations,valid,relates,overlaps,levels,_⟩ :=
    cut.exists_normalizedSlice_geometry_with_endpoints order injective checked within b
  exact ⟨xs,hs,ord,inj,stations,valid,relates,overlaps,levels⟩

theorem normalizedSliceInterval_mem (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) (p : Gap word) :
    p ∈ (cut.normalizedSliceInterval order injective checked within b).columns ↔
      if b == goingRight word g.val then p.val ≤ g.val else g.val ≤ p.val := by
  rw [JunctionInterval.mem_columns_iff_bounds]
  have read := cut.word_normalizedSlice order injective checked within b
  have boundG : g.val ≤ word.length := Nat.le_of_lt_succ g.isLt
  by_cases before : (b == goingRight word g.val) = true
  · have length := congrArg List.length (show RayDiagram.word (cut.normalizedSlice height bound b) = word.take g.val by
      simpa only [before, ite_true] using read)
    simp [normalizedSliceInterval, before, length, List.length_take, Nat.min_eq_left boundG]
  · have length := congrArg List.length (show RayDiagram.word (cut.normalizedSlice height bound b) = word.drop g.val by
      simpa only [before, Bool.false_eq_true, ite_false] using read)
    simp [normalizedSliceInterval, before, length, List.length_drop, Nat.add_sub_of_le boundG,
      Nat.le_of_lt_succ p.isLt]

/-- Join compatible orders of the normalized halves of a drawing
at an empty ceiling cut. The orders need only expose the cut on the
inward page, and the resulting layout preserves the original overlaps. -/
theorem exists_layout_of_exposed_normalized_halves {first : Bool}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (halves : ∀ b,
      let short := RayDiagram.word (cut.normalizedSlice height bound b)
      let interval := cut.normalizedSliceInterval order injective checked within b
      ∃ layout : TunnelWallOrder (tunnelPhase first word.get (interval.gap 0)) short.get,
        (∀ p q : Gap short, height (gapRun word (interval.gap p)) < height (gapRun word (interval.gap q)) →
          GapOverlap x (interval.gap p) (interval.gap q) →
          InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q)) ∧
        if b == goingRight word g.val then layout.TerminalPageExposed else layout.InitialPageExposed) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  let cols (b : Bool) := if b == goingRight word g.val then
    (JunctionInterval.beforeGap word g).columns else (JunctionInterval.afterGap word g).columns
  let page (b : Bool) := if b == goingRight word g.val then g.val % 2 else (g.val + 1) % 2
  have placed (b : Bool) : ∃ part : PartialWallOrder first word.get (cols b),
      (∀ p : Wall word.length, p.2 ∈ cols b → part.coord p < 2 * (word.length + 1)) ∧
      (∀ {p q : Gap word}, p ∈ cols b → q ∈ cols b →
        height (gapRun word p) < height (gapRun word q) → GapOverlap x p q →
        InsideTunnel (coordinateInterval part.coord p) (coordinateInterval part.coord q)) ∧
      ∀ a, part.Exposed (page b) (a, g) := by
    let short := RayDiagram.word (cut.normalizedSlice height bound b)
    let interval := cut.normalizedSliceInterval order injective checked within b
    let phase := tunnelPhase first word.get (interval.gap 0)
    obtain ⟨layout, nesting, free⟩ := halves b
    have read : interval.letters word.get = short.get := cut.normalizedSliceInterval_letters order injective checked within b
    let shifted : TunnelWallOrder phase (interval.letters word.get) := read.symm ▸ layout
    have ranks : shifted.wallRank = layout.wallRank := by
      dsimp only [shifted]
      generalize interval.letters word.get = labels at read
      subst labels
      rfl
    have shiftedFree : if b == goingRight word g.val then shifted.TerminalPageExposed else shifted.InitialPageExposed := by
      dsimp only [shifted]
      generalize interval.letters word.get = labels at read
      subst labels
      exact free
    let localWall := PartialWallOrder.restrict shifted Finset.univ
    obtain ⟨out, copied, expose⟩ := interval.exists_transferred_partial_wall_order_for_side localWall
    have columns : interval.columns = cols b := by
      ext p
      rw [cut.normalizedSliceInterval_mem order injective checked within b p]
      by_cases before : (b == goingRight word g.val) = true
      · rw [ite_eq_left before]
        simpa only [cols, before, ite_true] using (JunctionInterval.beforeGap_mem (word := word) (g := g) (p := p)).symm
      · rw [ite_eq_right before]
        simpa only [cols, before, Bool.false_eq_true, ite_false] using (JunctionInterval.afterGap_mem (word := word) (g := g) (p := p)).symm
    have rank (p : Wall short.length) : out.coord (interval.wall p) = (layout.wallRank p).val := by
      rw [copied p (Finset.mem_univ _)]
      exact congrArg Fin.val (congrFun ranks p)
    suffices ∃ part : PartialWallOrder first word.get interval.columns,
        (∀ p : Wall word.length, p.2 ∈ interval.columns → part.coord p < 2 * (word.length + 1)) ∧
        (∀ {p q : Gap word}, p ∈ interval.columns → q ∈ interval.columns →
          height (gapRun word p) < height (gapRun word q) → GapOverlap x p q →
          InsideTunnel (coordinateInterval part.coord p) (coordinateInterval part.coord q)) ∧
        ∀ a, part.Exposed (page b) (a, g) by exact columns ▸ this
    refine ⟨out, ?_, ?_, ?_⟩
    · rintro ⟨a, p⟩ pm
      obtain ⟨q, rfl⟩ := interval.mem_columns.mp pm
      change out.coord (interval.wall (a, q)) < _
      rw [rank]
      have length := interval.fits
      have bound := (layout.wallRank (a, q)).isLt
      omega
    · intro p q pm qm low ov
      obtain ⟨u, rfl⟩ := interval.mem_columns.mp pm
      obtain ⟨v, rfl⟩ := interval.mem_columns.mp qm
      simpa only [InsideTunnel, coordinateInterval, wallInterval, ← rank, JunctionInterval.wall] using
        nesting u v low ov
    · intro a
      have readWord := cut.word_normalizedSlice order injective checked within b
      by_cases before : (b == goingRight word g.val) = true
      · have len : short.length = g.val := by
          change (RayDiagram.word (cut.normalizedSlice height bound b)).length = g.val
          rw [readWord, ite_eq_left before, List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ g.isLt)]
        have seam : interval.wall (a, Fin.last short.length) = (a, g) := by
          simp [JunctionInterval.wall, JunctionInterval.gap, interval, normalizedSliceInterval, before, len]
        have startZero : interval.start = 0 := by simp [interval, normalizedSliceInterval, before]
        rw [ite_eq_left before] at shiftedFree
        have old : localWall.Exposed (short.length % 2) (a, Fin.last short.length) :=
          fun j _ side w => shiftedFree j side a w
        have new := expose short.length (a, Fin.last short.length) (Finset.mem_univ _) old
        change (out : PartialWallOrder first word.get (Finset.univ.map interval.gapEmbedding)).Exposed (page b) (a, g)
        simpa only [page, before, ite_true, startZero, Nat.zero_add, len, seam] using new
      · have seam : interval.wall (a, (0 : Gap short)) = (a, g) := by
          simp [JunctionInterval.wall, JunctionInterval.gap, interval, normalizedSliceInterval, before]
        have starts : interval.start = g.val := by simp [interval, normalizedSliceInterval, before]
        rw [ite_eq_right before] at shiftedFree
        have old : localWall.Exposed (1 % 2) (a, (0 : Gap short)) :=
          fun j _ side w => shiftedFree j side a w
        have new := expose 1 (a, (0 : Gap short)) (Finset.mem_univ _) old
        change (out : PartialWallOrder first word.get (Finset.univ.map interval.gapEmbedding)).Exposed (page b) (a, g)
        simpa only [page, before, Bool.false_eq_true, ite_false, starts, seam] using new
  let dir := goingRight word g.val
  have frontResult := placed dir
  rw [show cols dir = (JunctionInterval.beforeGap word g).columns by simp [cols, dir],
    show page dir = g.val % 2 by simp [page, dir]] at frontResult
  obtain ⟨pre, preBound, preNest, preFree⟩ := frontResult
  have rearResult := placed (!dir)
  rw [show cols (!dir) = (JunctionInterval.afterGap word g).columns by simp [cols, dir],
    show page (!dir) = (g.val + 1) % 2 by simp [page, dir]] at rearResult
  obtain ⟨post, postBound, postNest, postFree⟩ := rearResult
  obtain ⟨layout, nested, _⟩ := cut.exists_layout_join_interval_orders order injective pre post
    (fun p pm => preBound p (JunctionInterval.beforeGap_mem.mpr pm))
    (fun p pm => postBound p (JunctionInterval.afterGap_mem.mpr pm))
    (fun pm qm => preNest (JunctionInterval.beforeGap_mem.mpr pm) (JunctionInterval.beforeGap_mem.mpr qm))
    (fun pm qm => postNest (JunctionInterval.afterGap_mem.mpr pm) (JunctionInterval.afterGap_mem.mpr qm))
    preFree postFree
  exact ⟨layout, nested⟩

/-- A cut endpoint is a strict horizontal extreme in the corresponding
normalized half. This formulation uses the endpoint coordinates from
the indexed clipping construction. -/
theorem normalizedSlice_cut_endpoint_extreme (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (xs : WordPoint (RayDiagram.word (cut.normalizedSlice height bound b)) → Nat)
    (forward : Bool)
    (ends : ∀ p : Gap (RayDiagram.word (cut.normalizedSlice height bound b)),
      let interval := cut.normalizedSliceInterval order injective checked within b
      let window := cut.doubledWindow bound b
      let transform (t : Nat) := if forward then t else 2 * bound - t
      xs p.castSucc = transform (min window.2 (max window.1 (2 * x (interval.gap p).castSucc))) ∧
        xs p.succ = transform (min window.2 (max window.1 (2 * x (interval.gap p).succ)))) :
    let short := RayDiagram.word (cut.normalizedSlice height bound b)
    let endpoint : WordPoint short := if b == goingRight word g.val then Fin.last (short.length + 1) else 0
    (∀ p, p ≠ endpoint → xs p < xs endpoint) ∨ (∀ p, p ≠ endpoint → xs endpoint < xs p) := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  let endpoint : WordPoint short := if b == goingRight word g.val then Fin.last (short.length + 1) else 0
  let window := cut.doubledWindow bound b
  let transform (t : Nat) := if forward then t else 2 * bound - t
  let clip (t : Nat) := min window.2 (max window.1 (2 * t))
  let original (p : WordPoint short) : WordPoint word :=
    ⟨interval.start + p.val, by have h : interval.start + short.length ≤ word.length := interval.fits; have hp := p.isLt; omega⟩
  have maps (p : WordPoint short) : xs p = transform (clip (x (original p))) := by
    cases p using Fin.lastCases with
    | cast p => exact (ends p).1
    | last =>
      let lastGap : Gap short := Fin.last short.length
      have last : lastGap.succ = Fin.last (short.length + 1) := Fin.ext rfl
      rw [← last]
      have same : original lastGap.succ = (interval.gap lastGap).succ := Fin.ext (by
        change interval.start + (lastGap.val + 1) = interval.start + lastGap.val + 1
        omega)
      rw [same]
      exact (ends lastGap).2
  have boundCut : cut.left < bound := cut.inside.2.trans_le (within _)
  have positions : (∀ p : WordPoint short, p ≠ endpoint → (x (original p) ≤ cut.left ↔ b = true)) ∧
      (x (original endpoint) ≤ cut.left ↔ b = false) := by
    have read := cut.word_normalizedSlice order injective checked within b
    by_cases before : (b == goingRight word g.val) = true
    · have len : short.length = g.val := by
        change (RayDiagram.word (cut.normalizedSlice height bound b)).length = g.val
        rw [read, ite_eq_left before, List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ g.isLt)]
      have dir : goingRight word g.val = b := (beq_iff_eq.mp before).symm
      have start : interval.start = 0 := by simp [interval, normalizedSliceInterval, before]
      have last : endpoint = Fin.last (short.length + 1) := by simp [endpoint, before]
      constructor
      · intro p ne
        have early : p.val ≤ g.val := by
          have neVal : p.val ≠ short.length + 1 := fun eq => ne (last.symm ▸ Fin.ext eq)
          have hp := p.isLt
          omega
        have value : (original p).val = p.val := by simp [original, start]
        rw [cut.word_point_le_iff order, value, dir]
        cases b <;> simp <;> omega
      · have value : (original endpoint).val = g.val + 1 := by simp [original, start, last, len]
        rw [cut.word_point_le_iff order, value, dir]
        cases b <;> simp
    · have dir : goingRight word g.val = !b := by
        cases hb : b <;> cases hd : goingRight word g.val <;> simp_all
      have start : interval.start = g.val := by simp [interval, normalizedSliceInterval, before]
      have zero : endpoint = 0 := by simp [endpoint, before]
      constructor
      · intro p ne
        have late : g.val < (original p).val := by
          have pos : 0 < p.val := Nat.pos_of_ne_zero (fun eq => ne (zero.symm ▸ Fin.ext eq))
          change g.val < interval.start + p.val
          omega
        rw [cut.word_point_le_iff order, dir]
        cases b <;> simp <;> omega
      · have value : (original endpoint).val = g.val := by simp [original, start, zero]
        rw [cut.word_point_le_iff order, value, dir]
        cases b <;> simp
  have endpointClip : clip (x (original endpoint)) = 2 * cut.left + 1 := by
    have atEnd := positions.2
    unfold clip window doubledWindow
    cases b <;> simp at atEnd ⊢ <;> omega
  have clipped (p : WordPoint short) (ne : p ≠ endpoint) :
      (if b then clip (x (original p)) < clip (x (original endpoint))
        else clip (x (original endpoint)) < clip (x (original p))) := by
    have atSide := positions.1 p ne
    have atBound := within (original p)
    rw [endpointClip]
    unfold clip window doubledWindow
    cases b <;> simp at atSide ⊢ <;> omega
  have inBound (t : Nat) : clip t ≤ 2 * bound := by
    unfold clip window doubledWindow
    cases b
    · simp
    · simp; omega
  change (∀ p, p ≠ endpoint → xs p < xs endpoint) ∨ (∀ p, p ≠ endpoint → xs endpoint < xs p)
  cases b <;> cases forward
  · left
    intro p ne
    have comp := clipped p ne
    have a := inBound (x (original p))
    have z := inBound (x (original endpoint))
    rw [maps p, maps endpoint]
    simp only [transform, Bool.false_eq_true, ite_false]
    simp only [Bool.false_eq_true, ite_false] at comp
    omega
  · right
    intro p ne
    simpa only [transform, maps, ite_true, Bool.false_eq_true, ite_false] using clipped p ne
  · right
    intro p ne
    have comp := clipped p ne
    have a := inBound (x (original p))
    have z := inBound (x (original endpoint))
    rw [maps p, maps endpoint]
    simp only [transform, Bool.false_eq_true, ite_false]
    simp only [ite_true] at comp
    omega
  · left
    intro p ne
    simpa only [transform, maps, ite_true] using clipped p ne

/-- For a particular checked drawing with an extreme endpoint,
realize its overlaps in a layout exposing that endpoint's next page. -/
def _root_.MapFolding.ComponentAssembly.ExtremeEndpointOrders (u : List Junction) : Prop :=
  ∀ (xs : WordPoint u → Nat) (hs : RunIndex u → Nat),
    WordDrawingOrder xs hs → Function.Injective hs →
    (∀ {s t}, IsStation u s → xs s = xs t → s = t) →
    check (drawWord xs hs) = true →
    ∀ (terminal phase : Bool),
      let endpoint : WordPoint u := if terminal then Fin.last (u.length + 1) else 0
      ((∀ p, p ≠ endpoint → xs p < xs endpoint) ∨ (∀ p, p ≠ endpoint → xs endpoint < xs p)) →
      ∃ layout : TunnelWallOrder phase u.get, RespectsTunnelNesting layout xs hs ∧
        if terminal then layout.TerminalPageExposed else layout.InitialPageExposed

/-- Only the endpoint at the cut needs an exposed order on each half. -/
def _root_.MapFolding.ComponentAssembly.ExtremeEndpointOrdersAt (u : List Junction) (terminal : Bool) : Prop :=
  ∀ (xs : WordPoint u → Nat) (hs : RunIndex u → Nat),
    WordDrawingOrder xs hs → Function.Injective hs →
    (∀ {s t}, IsStation u s → xs s = xs t → s = t) →
    check (drawWord xs hs) = true →
    ∀ phase : Bool,
      let endpoint : WordPoint u := if terminal then Fin.last (u.length + 1) else 0
      ((∀ p, p ≠ endpoint → xs p < xs endpoint) ∨ (∀ p, p ≠ endpoint → xs endpoint < xs p)) →
      ∃ layout : TunnelWallOrder phase u.get, RespectsTunnelNesting layout xs hs ∧
        if terminal then layout.TerminalPageExposed else layout.InitialPageExposed

omit cut in
/-- Assemble a cut from a terminal exposure of the prefix and an
initial exposure of the suffix. -/
theorem exists_layout_of_extreme_orders_for_halves {first : Bool}
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (halves : ∀ terminal, ExtremeEndpointOrdersAt
      (if terminal then word.take g.val else word.drop g.val) terminal) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  classical
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  apply cut.exists_layout_of_exposed_normalized_halves order injective checked within
  intro b
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  obtain ⟨xs, hs, ord, inj, stations, valid, _, overlap, levels, forward, ends⟩ :=
    cut.exists_normalizedSlice_geometry_with_endpoints order injective checked within b
  have extreme := cut.normalizedSlice_cut_endpoint_extreme order injective checked within b xs forward ends
  have exposedOrders : ExtremeEndpointOrdersAt short (b == goingRight word g.val) := by
    dsimp only [short]
    rw [cut.word_normalizedSlice order injective checked within b]
    exact halves _
  obtain ⟨layout, nesting, exposed⟩ := exposedOrders xs hs ord inj
    (fun {_ _} => stations) valid (tunnelPhase first word.get (interval.gap 0)) extreme
  refine ⟨layout, ?_, exposed⟩
  intro p q low ov
  exact nesting p q (by rw [levels p, levels q]; exact low) ((overlap p q).mpr ov)

omit cut in
/-- A clean interior cut reduces compatibility with the original
drawing to exposed orders of strictly shorter drawings. -/
theorem exists_layout_of_extreme_orders_for_subwords {first : Bool}
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (prefixNonempty : 0 < g.val)
    (suffixNonempty : g.val < word.length)
    (smaller : ∀ u : List Junction, u.length < word.length → u.Sublist word → ExtremeEndpointOrders u) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  apply cut.exists_layout_of_extreme_orders_for_halves order injective checked
  intro terminal
  have shortLen : (if terminal then word.take g.val else word.drop g.val).length < word.length := by
    cases terminal <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_take, List.length_drop] <;> omega
  have subword : (if terminal then word.take g.val else word.drop g.val).Sublist word := by
    cases terminal
    · exact List.drop_sublist _ _
    · exact List.take_sublist _ _
  intro xs hs ord inj stations valid phase
  dsimp only
  intro extreme
  exact smaller _ shortLen subword xs hs ord inj (fun {_ _} => stations) valid terminal phase extreme

omit cut in
/-- A clean interior cut reduces compatibility with the original
drawing to exposed orders of strictly shorter drawings, with a
strictly extreme endpoint at the exposed page. -/
theorem exists_layout_of_shorter_extreme_orders {first : Bool}
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (prefixNonempty : 0 < g.val)
    (suffixNonempty : g.val < word.length)
    (smaller : ∀ u : List Junction, u.length < word.length → ExtremeEndpointOrders u) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height :=
  cut.exists_layout_of_extreme_orders_for_subwords order injective checked prefixNonempty suffixNonempty
    (fun u shorter _ => smaller u shorter)

variable {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}

/-- The order of the ceiling's component in a normalized half
transports to the corresponding columns of the original component. -/
theorem exists_half_order_of_shorter_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (smaller : CheckedComponentOrders (RayDiagram.word (cut.normalizedSlice height bound b))) :
    ∃ result : PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)),
      (∀ p ∈ cut.sideColumns blocks i b,
        InsideTunnel (coordinateInterval result.coord p) (coordinateInterval result.coord g)) ∧
      (∀ {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval result.coord p) (coordinateInterval result.coord q)) ∧
      ∀ (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
        blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, result.Exposed (j.val % 2) (a, p) := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  let initial := tunnelPhase first word.get (interval.gap 0)
  obtain ⟨xs, hs, ord, inj, stations, valid, related, overlaps, levels⟩ :=
    cut.exists_normalizedSlice_geometry order injective checked within b
  let seg := gapSegment order injective
  let subSeg := gapSegment ord inj
  obtain ⟨partition, indexed⟩ := exists_blocks initial ord inj stations valid
  have includes : insert g (cut.sideColumns blocks i b) ⊆ interval.columns := by
    intro p pm
    apply (cut.normalizedSliceInterval_mem order injective checked within b p).mpr
    rcases Finset.mem_insert.mp pm with rfl | lower
    · split <;> exact le_rfl
    · have le := cut.side_columns_before_after order lower
      by_cases before : (b == goingRight word g.val) = true <;>
        simp only [before, ite_true, ite_false, Bool.false_eq_true] at le ⊢ <;> exact le.le
  obtain ⟨root, atRoot⟩ := interval.mem_columns.mp (includes (Finset.mem_insert_self _ _))
  let smallBlock := partition.index root
  have oldRoot := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have topRoot : (seg g).IsTop := by
    change (gapSegment order injective g).IsTop
    rw [oldRoot]
    exact (topComponent checked (seg g)).property
  have rootCoord : seg (interval.gap root) = seg g := congrArg seg atRoot
  have topShort : (subSeg root).IsTop := by
    intro s hs
    obtain ⟨q, rfl⟩ := (gapSegment_bijective ord inj).2 s
    have h : (seg g).Within (seg (interval.gap q)) := by
      rw [← rootCoord]
      exact (related root q).mp hs
    have equal := (gapSegment_bijective order injective).1 (topRoot _ h)
    have same : root = q := interval.gapEmbedding.injective (atRoot.trans equal)
    exact congrArg subSeg same
  have rootTop : topComponent valid (subSeg root) = ⟨subSeg root, topShort⟩ := by
    apply Subtype.ext
    exact (topShort _ (within_topComponent valid _)).symm
  have inOld (p : Gap word) : (seg p).Within (seg g) ↔ p ∈ blocks.columns i := by
    rw [show seg g = (topComponent checked (seg g)).val from oldRoot]
    constructor
    · intro h
      have same := topComponent_eq_of_within checked h
      exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top p g).mpr same).symm)
    · intro pm
      have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
      rw [← same]
      exact within_topComponent checked _
  have identifies (p : Gap short) :
      p ∈ partition.columns smallBlock ↔ interval.gap p ∈ blocks.columns i := by
    have small : p ∈ partition.columns smallBlock ↔ (subSeg p).Within (subSeg root) := by
      constructor
      · intro pm
        have same := (indexed p root).mp ((partition.mem_columns.mp pm).symm)
        have h := within_topComponent valid (subSeg p)
        change (subSeg p).Within (topComponent valid (subSeg p)).val at h
        rw [same, rootTop] at h
        exact h
      · intro hp
        have eq := topComponent_eq_of_within valid
          (show (subSeg p).Within (⟨subSeg root, topShort⟩ : TopComponent _) from hp)
        rw [← rootTop] at eq
        exact partition.mem_columns.mpr ((indexed p root).mpr eq).symm
    refine small.trans ((related p root).trans ?_)
    change (seg (interval.gap p)).Within (seg (interval.gap root)) ↔ _
    rw [rootCoord]
    exact inOld _
  have image : (partition.columns smallBlock).map interval.gapEmbedding = insert g (cut.sideColumns blocks i b) := by
    ext p
    constructor
    · intro pm
      obtain ⟨q, qm, rfl⟩ := Finset.mem_map.mp pm
      rcases cut.normalizedSliceInterval_retains order injective checked within b q with eq | side
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · by_cases eq : interval.gap q = g
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (cut.mem_sideColumns.mpr ⟨(identifies q).mp qm, eq, side⟩)
    · intro pm
      obtain ⟨q, rfl⟩ := interval.mem_columns.mp (includes pm)
      refine Finset.mem_map.mpr ⟨q, (identifies q).mpr ?_, rfl⟩
      rcases Finset.mem_insert.mp pm with eq | side
      · exact eq.symm ▸ gm
      · exact (cut.mem_sideColumns.mp side).1
  obtain ⟨subOrder, subContains, _⟩ := smaller initial xs hs ord inj stations valid partition indexed smallBlock
  have sameLetters : interval.letters word.get = short.get := cut.normalizedSliceInterval_letters order injective checked within b
  let adjusted : PartialWallOrder initial (interval.letters word.get) (partition.columns smallBlock) :=
    sameLetters.symm ▸ subOrder.order
  obtain ⟨transferred, rank, exposure⟩ := interval.exists_transferred_partial_wall_order adjusted
  let result : PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)) := image ▸ transferred
  have coords : result.coord = transferred.coord := by
    dsimp only [result]
    generalize insert g (cut.sideColumns blocks i b) = targets at image
    subst targets
    rfl
  have adjustedCoords : adjusted.coord = subOrder.order.coord := by
    dsimp only [adjusted]
    generalize interval.letters word.get = letters at sameLetters
    subst letters
    rfl
  have tunnel (p : Gap short) (pm : p ∈ partition.columns smallBlock) :
      coordinateInterval result.coord (interval.gap p) = coordinateInterval subOrder.order.coord p := by
    rw [coords]
    exact Prod.ext ((rank (false, p) pm).trans (congrFun adjustedCoords _))
      ((rank (true, p) pm).trans (congrFun adjustedCoords _))
  refine ⟨result, ?_, ?_, ?_⟩
  · intro p pm
    obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    have ne := (cut.mem_sideColumns.mp pm).2.1
    have inside := subContains um (partition.mem_columns.mpr rfl) (fun same => ne ((congrArg interval.gap same).trans atRoot))
      topShort
    change InsideTunnel (coordinateInterval result.coord (interval.gap u)) (coordinateInterval result.coord g)
    have atCeiling := congrArg (coordinateInterval result.coord) atRoot
    rw [← atCeiling, tunnel u um, tunnel root (partition.mem_columns.mpr rfl)]
    exact inside
  · intro p q pm qm overlap low
    obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    obtain ⟨v, vm, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem qm)
    have lower : hs (gapRun short u) < hs (gapRun short v) := by
      have lu : hs (gapRun short u) = height (gapRun word (interval.gap u)) := levels u
      have lv : hs (gapRun short v) = height (gapRun word (interval.gap v)) := levels v
      rw [lu, lv]
      exact low
    change InsideTunnel (coordinateInterval result.coord (interval.gap u)) (coordinateInterval result.coord (interval.gap v))
    rw [tunnel u um, tunnel v vm]
    exact subOrder.contains um vm ((overlaps u v).mpr overlap) lower
  · intro j p pm port cross a
    have includesJ : RetainedCut interval.columns j := by
      have side := cut.side_columns_before_after order pm
      have atPort : p.val = j.val ∨ p.val = j.val + 1 := port.imp (congrArg Fin.val) (congrArg Fin.val)
      have left := cut.normalizedSliceInterval_mem order injective checked within b j.castSucc
      have right := cut.normalizedSliceInterval_mem order injective checked within b j.succ
      change j.castSucc ∈ interval.columns ↔ _ at left
      change j.succ ∈ interval.columns ↔ _ at right
      refine ⟨left.mpr ?_, right.mpr ?_⟩
      all_goals
        by_cases before : (b == goingRight word g.val) = true <;>
          simp only [before, ite_true, ite_false, Bool.false_eq_true, Fin.val_castSucc, Fin.val_succ] at side ⊢ <;> omega
    obtain ⟨k, rfl⟩ := interval.junction_of_retained includesJ
    obtain ⟨q, qm, eq⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    change interval.gap q = p at eq
    have shortPort : GapIncident q k := by
      rcases port with left | right
      · exact Or.inl (interval.gapEmbedding.injective (eq.trans (left.trans (interval.gap_castSucc k).symm)))
      · exact Or.inr (interval.gapEmbedding.injective (eq.trans (right.trans (interval.gap_succ k).symm)))
    have shortCross : partition.index k.castSucc ≠ partition.index k.succ := by
      intro same
      have both : k.castSucc ∈ partition.columns smallBlock ∧ k.succ ∈ partition.columns smallBlock := by
        rcases shortPort with rfl | rfl
        · exact ⟨qm, partition.mem_columns.mpr ((partition.mem_columns.mp qm).trans same)⟩
        · exact ⟨partition.mem_columns.mpr ((partition.mem_columns.mp qm).trans same.symm), qm⟩
      have l := (identifies k.castSucc).mp both.1
      have r := (identifies k.succ).mp both.2
      rw [interval.gap_castSucc] at l
      rw [interval.gap_succ] at r
      exact cross ((blocks.mem_columns.mp l).symm.trans (blocks.mem_columns.mp r))
    have free := subOrder.exposed shortCross shortPort qm a
    have castWord {w v : Fin short.length → Junction} (eq : w = v)
        (o : PartialWallOrder initial w (partition.columns smallBlock)) (side : Nat) (p : Wall short.length) :
        (eq ▸ o : PartialWallOrder initial v (partition.columns smallBlock)).Exposed side p ↔ o.Exposed side p := by
      cases eq
      rfl
    have source : adjusted.Exposed (k.val % 2) (a, q) := (castWord sameLetters.symm subOrder.order _ _).mpr free
    have transferredFree := exposure k (a, q) qm source
    have castCols {us vs : Finset (Gap word)} (eq : us = vs)
        (o : PartialWallOrder first word.get us) (side : Nat) (p : Wall word.length) :
        (eq ▸ o : PartialWallOrder first word.get vs).Exposed side p ↔ o.Exposed side p := by
      cases eq
      rfl
    have lifted := (castCols image transferred _ _).mpr transferredFree
    have wallEq : interval.wall (a, q) = (a, p) := Prod.ext rfl eq
    exact wallEq ▸ lifted

/-- An empty cut at a nonterminal ceiling reduces its component to
the component-order property on strictly shorter checked words. -/
theorem assemble_of_shorter_component_orders_with_ordered_ports (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (shareSide : cut.SameSideExteriorTurns blocks i)
    (lowerPorts : ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 = k.val % 2 → rightTunnelColumn word j ≠ g ∧ leftTunnelColumn word k ≠ g)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  have shorter (b : Bool) : (RayDiagram.word (cut.normalizedSlice height bound b)).length < word.length := by
    rw [cut.word_normalizedSlice order injective checked within b]
    split
    · exact (show (word.take g.val).length ≤ g.val by simp).trans_lt nonterminal.2
    · simp only [List.length_drop]
      omega
  have halves (b : Bool) :=
    cut.exists_half_order_of_shorter_components order injective checked top gm highest within b
      (smaller _ (shorter b))
  choose orderHalf specifications using halves
  obtain ⟨leftFirst, direction⟩ := exists_exit_direction blocks i
  obtain ⟨result, _, enclosed, across⟩ := cut.assemble_halves_in_direction order leftFirst gm highest
    orderHalf (fun b => (specifications b).1) (fun b => (specifications b).2.1)
    (fun b => (specifications b).2.2) shareSide
  apply blocks.hasCheckedComponentOrder_of_outermost_and_ports top gm (fun {_} => highest _) result enclosed
  intro j k same jCross kCross enters exits
  obtain ⟨leftNe, rightNe⟩ := lowerPorts jCross kCross enters exits same
  have left := cut.entering_port_mem_left gm jCross enters leftNe
  have right := cut.exiting_port_mem_right gm kCross exits rightNe
  rw [direction kCross exits]
  cases leftFirst
  · exact across (p := (false, rightTunnelColumn word j)) (q := (true, leftTunnelColumn word k)) left right
  · exact across (p := (true, rightTunnelColumn word j)) (q := (false, leftTunnelColumn word k)) left right

/-- With opposite exterior sides the additional port comparison is
vacuous. -/
theorem assemble_of_shorter_component_orders_of_port_separation (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (shareSide : cut.SameSideExteriorTurns blocks i)
    (opposite : ∀ {j k : Fin word.length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  refine cut.assemble_of_shorter_component_orders_with_ordered_ports order injective stations checked top
    gm highest nonterminal shareSide ?_ smaller
  intro j k jCross kCross enters exits same
  exact (opposite jCross kCross enters exits same).elim

/-- Reassemble the aligned nonterminal case by shorter-word induction. -/
theorem assemble_of_shorter_component_orders (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  exact cut.assemble_of_shorter_component_orders_of_port_separation order injective stations checked top
    gm highest nonterminal
    (cut.sameSideExteriorTurns_of_aligned_interfaces order injective stations checked
      highest leftInterface rightInterface)
    (fun {_ _} jCross kCross enters exits =>
      Blocks.opposite_sides_of_spanning_gap order injective stations checked
        (leftInterface jCross enters) (rightInterface kCross exits)) smaller

end CeilingCut
/-- The geometric hypotheses for the shorter-word induction at an
uncovered ceiling. -/
structure Blocks.AlignedNonterminalCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) (height : RunIndex word → Nat)
    (i : Fin (blocks.boundaries + 1)) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  nonterminal : 0 < ceiling.val ∧ ceiling.val < word.length
  leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (rightTunnelColumn word j) = i → x (gapLeft word ceiling) = x (markerPoint j)
  rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (leftTunnelColumn word j) = i → x (gapRight word ceiling) = x (markerPoint j)

/-- A nonterminal uncovered ceiling with compatible half ports. -/
structure Blocks.NonterminalCeilingWithSeparatedPorts {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) (height : RunIndex word → Nat)
    (i : Fin (blocks.boundaries + 1)) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  nonterminal : 0 < ceiling.val ∧ ceiling.val < word.length
  shareSide : cut.SameSideExteriorTurns blocks i
  lowerPorts : ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 = k.val % 2 → rightTunnelColumn word j ≠ ceiling ∧ leftTunnelColumn word k ≠ ceiling

/-- A nonterminal uncovered ceiling at an exterior interface has
compatible half ports when the two exterior interfaces are on
opposite folded sides. The other interface can be unaligned. -/
def Blocks.nonterminalCeiling_of_exterior_port
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {g : Gap word} (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    {c : Fin word.length} (exterior : blocks.index c.castSucc ≠ blocks.index c.succ)
    (port : g = rightTunnelColumn word c ∨ g = leftTunnelColumn word c)
    (opposite : ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2) : blocks.NonterminalCeilingWithSeparatedPorts height i :=
  ⟨g, cut, gm, highest, nonterminal,
    cut.sameSideExteriorTurns_of_exterior_ceiling order injective stations checked gm exterior port,
    fun jCross kCross enters exits same => (opposite jCross kCross enters exits same).elim⟩

/-- A set with no retained cuts admits a wall order realizing strict
containment in the drawing. -/
theorem exists_wall_order_of_no_retained_cuts
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (first : Bool) (columns : Finset (Gap word))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (cutFree : ∀ j : Fin word.length, ¬ RetainedCut columns j) :
    ∃ walls : PartialWallOrder first word.get columns,
      ∀ {p q}, p ≠ q → (gapSegment order injective p).Within (gapSegment order injective q) →
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q) := by
  obtain ⟨wall, distinct, ordered, nesting, separated, _⟩ :=
    Segment.exists_ordered_component_walls checked (RayStationStack.rayDirection first x)
  let seg := gapSegment order injective
  let coord (p : Wall word.length) := wall (p.1, seg p.2)
  have nested {p q : Gap word} (ne : p ≠ q) (inside : (seg p).Within (seg q)) :
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q) :=
    nesting inside (fun eq => ne ((gapSegment_injective order injective) eq))
  let walls : PartialWallOrder first word.get columns := ⟨coord, by
    rintro ⟨a, p⟩ _ ⟨b, q⟩ _ equal
    obtain ⟨side, columns⟩ := Prod.mk.inj (distinct equal)
    exact Prod.ext side (gapSegment_injective order injective columns), fun p _ => ordered (seg p), by
    intro p q _ _ ne
    by_cases forward : (seg p).Within (seg q)
    · exact Or.inr (Or.inr (Or.inl (nested ne forward)))
    · by_cases backward : (seg q).Within (seg p)
      · exact Or.inr (Or.inr (Or.inr (nested ne.symm backward)))
      · exact (separated forward backward).imp id (fun h => Or.inl h),
    fun j kept => (cutFree j kept).elim, fun j _ kept => (cutFree j kept).elim⟩
  exact ⟨walls, nested⟩

/-- If a component retains no junctions, the geometric containment
forest already supplies all required comparisons and exposed walls. -/
theorem Blocks.hasCheckedComponentOrder_of_no_retained_cuts
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cutFree : ∀ j : Fin word.length, ¬ RetainedCut (blocks.columns i) j) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨walls, nested⟩ := exists_wall_order_of_no_retained_cuts first (blocks.columns i)
    order injective checked cutFree
  let seg := gapSegment order injective
  let result : blocks.LocalWallOrder height i := ⟨walls, by
    intro p q _ _ overlap low
    have ne : p ≠ q := fun eq => low.ne (congrArg (height ∘ gapRun word) eq)
    have levels : (seg p).height ≤ (seg q).height := by
      simpa only [seg, Segment.height, gapSegment_height] using low.le
    exact nested ne (Within.of_overlap levels overlap), by
    intro _ _ _ _ _ _ j kept
    exact (cutFree j kept).elim⟩
  refine ⟨result, ?_, ?_⟩
  · intro p q pm qm ne maximal
    have same := (top p q).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp qm))
    have root := maximal _ (within_topComponent checked (seg q))
    have inside := within_topComponent checked (seg p)
    change (seg p).Within (topComponent checked (seg p)).val at inside
    rw [same, ← root] at inside
    exact nested ne inside
  intro j k same jCross kCross enters exits
  obtain ⟨t, _, left, right, _, _⟩ := blocks.nonterminal_ray_of_adjacent_interfaces_same_side order injective
    stations checked jCross kCross (enters.trans exits.symm) same
  exact (cutFree t
    ⟨blocks.mem_columns.mpr (enters.symm.trans left.symm),
      blocks.mem_columns.mpr (enters.symm.trans right.symm)⟩).elim

/-- In a turn-only component the sweep can put the geometric
maximum outside all other tunnels. -/
theorem Blocks.hasCheckedComponentOrder_of_internal_turns
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (onlyTurns : blocks.InternalTurns i) :
    blocks.HasCheckedComponentOrder order injective i := by
  by_cases nonempty : (blocks.columns i).Nonempty
  swap
  · exact blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
      (fun j kept => nonempty ⟨j.castSucc, kept.1⟩)
  obtain ⟨start, startMem⟩ := nonempty
  let seg := gapSegment order injective
  let root := topComponent checked (seg start)
  obtain ⟨g, atRoot⟩ := (gapSegment_bijective order injective).2 root.val
  have sameRoot : topComponent checked (seg g) = root :=
    topComponent_eq_of_within checked (atRoot.symm ▸ Within.refl root.val)
  have gm : g ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp startMem).trans ((top g start).mpr sameRoot).symm)
  have inside {p} (pm : p ∈ blocks.columns i) : (seg p).Within (seg g) := by
    rw [show seg g = root.val from atRoot, ← sameRoot, ← (top p g).mp
      ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))]
    exact within_topComponent checked (seg p)
  have highest (p) (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have own := inside pm
    have lt := lt_of_le_of_ne own.height_le
      (fun eq => ne (gapSegment_injective order injective (own.eq_of_height_eq checked eq)))
    simpa only [seg, Segment.height, gapSegment_height] using lt
  obtain ⟨forest, contains, outer⟩ := blocks.exists_turn_forest_of_internal_turns_with_maximum
    order injective stations checked onlyTurns (some g)
    (fun selected p pm ne => by cases Option.some.inj selected; exact highest p pm ne)
  have notRetained (j : Fin word.length) (crosses : blocks.index j.castSucc ≠ blocks.index j.succ)
      (kept : RetainedCut (blocks.columns i) j) : False :=
    crosses ((blocks.mem_columns.mp kept.1).symm.trans (blocks.mem_columns.mp kept.2))
  obtain ⟨walls, overlap, exposed, nested⟩ :=
    ComponentAssembly.TurnContainments.exists_wall_order_preserving_forest
      (first := first) contains onlyTurns notRetained
  let result : blocks.LocalWallOrder height i := ⟨walls, overlap,
    fun {j} crosses {p} port mem => exposed j crosses (p := p) port mem⟩
  refine ⟨result, ?_, ?_⟩
  · intro p q pm qm ne maximal
    have eq := gapSegment_injective order injective (maximal _ (inside qm))
    subst q
    exact nested (outer rfl gm pm ne)
  · intro j k side jCross kCross enters exits
    obtain ⟨c, ray, left, right, _, _⟩ := blocks.nonterminal_ray_of_adjacent_interfaces_same_side
      order injective stations checked jCross kCross (enters.trans exits.symm) side
    have kept : RetainedCut (blocks.columns i) c :=
      ⟨blocks.mem_columns.mpr (enters.symm.trans left.symm),
        blocks.mem_columns.mpr (enters.symm.trans right.symm)⟩
    exact Bool.noConfusion ((onlyTurns c kept).symm.trans ray)

/-- When every nonmaximal gap is on one run, each of those gaps
overlaps the maximum, so the local comparison already gives enclosure. -/
theorem Blocks.hasCheckedComponentOrder_of_single_lower_run
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) =
        topComponent checked (gapSegment order injective b))
    (shape : blocks.HasCeilingOverSingleLowerRun height i) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, gm, lower, low, sameRun⟩ := shape
  obtain ⟨start, n, ⟨chain⟩⟩ := blocks.exists_run_ceiling
    order injective checked top gm lower low sameRun
  obtain ⟨⟨result⟩, opposite⟩ := blocks.hasLocalOrderWithOppositeInterfaces_of_single_lower_run
    order injective stations checked top
    (show blocks.HasCeilingOverSingleLowerRun height i from ⟨g, gm, lower, @low, @sameRun⟩)
  apply blocks.hasCheckedComponentOrder_of_outermost top gm low result _ opposite
  intro p pm ne
  have onRun : p ∈ rayRunColumns word start n :=
    (Finset.mem_insert.mp (chain.columns ▸ pm)).resolve_left ne
  exact result.contains pm gm (chain.overlap onRun) (low pm ne)

/-- A checked drawing with at most two runs has an order for every
component, including enclosure of the maximal gap and exterior exposure. -/
theorem checkedComponentOrders_of_at_most_one_turn {word : List Junction}
    (few : runNumber word word.length ≤ 1) : CheckedComponentOrders word := by
  intro first x height order injective stations checked blocks top i
  by_cases free : ∀ j : Fin word.length, ¬ RetainedCut (blocks.columns i) j
  · exact blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top free
  push Not at free
  obtain ⟨j, pMem, qMem⟩ := free
  let seg := gapSegment order injective
  let roof := topComponent checked (seg j.castSucc)
  obtain ⟨g, roofEq⟩ := (gapSegment_bijective order injective).2 roof.val
  change seg g = roof.val at roofEq
  have maximum : (seg g).IsTop := roofEq ▸ roof.property
  have gTop : topComponent checked (seg g) = roof := by
    apply Subtype.ext
    exact (maximum _ (within_topComponent checked (seg g))).symm.trans roofEq
  have gm : g ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp pMem).trans ((top _ _).mpr gTop).symm)
  have lower : ∃ p ∈ blocks.columns i, p ≠ g := by
    by_cases eq : j.castSucc = g
    · exact ⟨j.succ, qMem, fun same => Fin.castSucc_lt_succ.ne (eq.trans same.symm)⟩
    · exact ⟨j.castSucc, pMem, eq⟩
  have low {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
    have inside : (seg p).Within (seg g) := by
      have h := within_topComponent checked (seg p)
      rw [same, gTop, ← roofEq] at h
      exact h
    have less := lt_of_le_of_ne inside.height_le
      (fun eq => ne (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
    simpa only [seg, Segment.height, gapSegment_height] using less
  refine blocks.hasCheckedComponentOrder_of_single_lower_run order injective stations checked top
    ⟨g, gm, lower, @low, ?_⟩
  intro p q pm pn qm qn
  have pg := (low pm pn).ne
  have qg := (low qm qn).ne
  apply Fin.ext
  have pBound := (gapRun word p).isLt
  have qBound := (gapRun word q).isLt
  have gBound := (gapRun word g).isLt
  have valNe (p : Gap word) (ne : height (gapRun word p) ≠ height (gapRun word g)) :
      (gapRun word p).val ≠ (gapRun word g).val :=
    fun eq => ne (congrArg height (Fin.ext eq))
  have pNe := valNe p pg
  have qNe := valNe q qg
  change (gapRun word p).val < runNumber word word.length + 1 at pBound
  change (gapRun word q).val < runNumber word word.length + 1 at qBound
  change (gapRun word g).val < runNumber word word.length + 1 at gBound
  exact (by omega : (gapRun word p).val = (gapRun word q).val)

/-- A spanning covered-ceiling certificate supplies the local
order and puts the highest gap outside all its lower tunnels. -/
theorem Blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.SpanningCoveredCeiling i order injective stations checked) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, ceiling⟩ := blocks.exists_local_order_with_covered_ceiling_outermost shape.chain
    stations checked shape.covered shape.columns shape.opposite shape.children shape.turns shape.exterior_spans_of_incident
  have gm : shape.ceiling ∈ blocks.columns i := shape.columns.symm ▸ Finset.mem_insert_self _ _
  have highest {p} (pm : p ∈ blocks.columns i) (ne : p ≠ shape.ceiling) :
      height (gapRun word p) < height (gapRun word shape.ceiling) := by
    have lower := (Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne
    have h := ((shape.chain.mem_lowerColumns_iff_within checked).mp lower).1
    simpa only [Segment.height, gapSegment_height] using h
  exact blocks.hasCheckedComponentOrder_of_outermost top gm highest result
    (fun p pm ne => ceiling p ((Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne))
    (blocks.opposite_interfaces_of_covered_ceiling_chain shape.chain stations checked shape.covered
      shape.columns shape.opposite shape.exterior)

/-- An aligned covered ceiling supplies its local order, including the
exposure of exterior ports and enclosure by the highest gap. -/
theorem Blocks.hasCheckedComponentOrder_of_aligned_covered_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.AlignedCoveredCeiling i order injective stations checked) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result,ceiling,opposite⟩ := blocks.exists_local_order_of_aligned_covered_ceiling shape.chain
    stations checked shape.covered shape.columns shape.opposite shape.children shape.turns
    shape.leftAligned shape.rightAligned shape.leftWitness shape.rightWitness
  have gm : shape.ceiling ∈ blocks.columns i := shape.columns.symm ▸ Finset.mem_insert_self _ _
  have highest {p} (pm : p ∈ blocks.columns i) (ne : p ≠ shape.ceiling) :
      height (gapRun word p) < height (gapRun word shape.ceiling) := by
    have lower := (Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne
    have h := ((shape.chain.mem_lowerColumns_iff_within checked).mp lower).1
    simpa only [Segment.height, gapSegment_height] using h
  exact blocks.hasCheckedComponentOrder_of_outermost top gm highest result
    (fun p pm ne => ceiling p ((Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne)) opposite

/-- An uncovered ceiling can enclose its component when both open
chains supply orders for their children and exposed end ports. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_chain_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.UncoveredChainCeiling i order injective stations checked) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, enclosed⟩ := shape.cut.exists_local_wall_order_with_outermost_ceiling_of_chains
    checked stations top shape.ceilingMem shape.highest shape.contacts shape.phase shape.chain shape.alternates
    shape.children shape.ends (shape.cut.portsCompatible_of_aligned_interfaces order injective stations checked
      shape.highest shape.leftInterface shape.rightInterface)
  apply blocks.hasCheckedComponentOrder_of_outermost top shape.ceilingMem (fun {_} => shape.highest _) result enclosed
  intro j k jCross kCross enters exits
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.leftInterface jCross enters) (shape.rightInterface kCross exits)

/-- The cut-free construction also covers a terminal maximum and
permits one of the two sides to be empty. -/
theorem Blocks.hasCheckedComponentOrder_of_cut_free_uncovered_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CutFreeUncoveredCeiling i order injective) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, enclosed⟩ := shape.exists_local_order_with_outermost_ceiling stations checked top
  apply blocks.hasCheckedComponentOrder_of_outermost top shape.ceilingMem (fun {_} => shape.highest _) result enclosed
  intro j k jCross kCross enters exits
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.leftInterface jCross enters) (shape.rightInterface kCross exits)

/-- Order a ceiling's child by transporting its order in
a shorter contiguous word. The attaching walls are exposed when the port
encloses the child or the child retains no links on its folded side. -/
theorem RayChainSections.exists_child_order_from_interval_with_coordinates
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first subFirst : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainSections first x columns count)
    {blocks : Blocks subFirst xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (interval : JunctionInterval word.length short.length)
    (startPhase : tunnelPhase first word.get (interval.gap 0) = subFirst)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (attached : ∀ p ∈ blocks.columns idx, ∀ j : Fin word.length,
      GapIncident (interval.gap p) j →
      (j.val < interval.start ∨ interval.start + short.length ≤ j.val) →
      (∀ q ∈ blocks.columns idx, q ≠ p →
        InsideTunnel (coordinateInterval localOrder.order.coord q)
          (coordinateInterval localOrder.order.coord p)) ∨
      (∀ k : Fin word.length, RetainedCut (chain.part child) k → k.val % 2 ≠ j.val % 2)) :
    ∃ out : chain.ChildOrder height child, ∀ p ∈ blocks.columns idx,
      coordinateInterval out.order.coord (interval.gap p) =
        coordinateInterval localOrder.order.coord p := by
  let shifted : PartialWallOrder (tunnelPhase first word.get (interval.gap 0))
      (interval.letters word.get) (blocks.columns idx) := startPhase.symm ▸ letters.symm ▸ localOrder.order
  have shiftCoord : shifted.coord = localOrder.order.coord := by
    generalize tunnelPhase first word.get (interval.gap 0) = phase at startPhase shifted
    generalize interval.letters word.get = read at letters shifted
    subst phase
    subst read
    rfl
  obtain ⟨tilted, coord, expose⟩ := interval.exists_transferred_partial_wall_order shifted
  let walls : PartialWallOrder first word.get (chain.part child) := image ▸ tilted
  have wallCoord : walls.coord = tilted.coord := by
    generalize chain.part child = cols at image walls
    subst cols
    rfl
  have exposeWalls (s : Nat) (w : Wall word.length) : walls.Exposed s w ↔ tilted.Exposed s w := by
    generalize chain.part child = cols at image walls
    subst cols
    rfl
  have sameCoord (p : Gap short) (pm : p ∈ blocks.columns idx) :
      coordinateInterval walls.coord (interval.gap p) = coordinateInterval localOrder.order.coord p := by
    rw [wallCoord, ← shiftCoord]
    exact Prod.ext (coord (false, p) pm) (coord (true, p) pm)
  refine ⟨⟨walls, ?_, ?_⟩, sameCoord⟩
  · intro p q pm qm ov low
    obtain ⟨s, sm, rfl⟩ := Finset.mem_map.mp (image.symm ▸ pm)
    obtain ⟨t, tm, rfl⟩ := Finset.mem_map.mp (image.symm ▸ qm)
    change InsideTunnel (coordinateInterval walls.coord (interval.gap s))
      (coordinateInterval walls.coord (interval.gap t))
    rw [sameCoord s sm, sameCoord t tm]
    exact localOrder.contains sm tm (overlaps s t ov) (by
      change height (gapRun word (interval.gap s)) < height (gapRun word (interval.gap t)) at low
      rwa [← levels s, ← levels t])
  · intro j leaves p pm incident a
    obtain ⟨q, qm, eq⟩ := Finset.mem_map.mp (image.symm ▸ pm)
    change interval.gap q = p at eq
    subst p
    apply (exposeWalls _ _).mpr
    by_cases inside : interval.start ≤ j.val ∧ j.val < interval.start + short.length
    · let k : Fin short.length := ⟨j.val - interval.start, by omega⟩
      have atJ : interval.junction k = j := Fin.ext (Nat.add_sub_of_le inside.1)
      have atQ : GapIncident q k := by
        rcases incident with left | right
        · exact Or.inl (interval.gapEmbedding.injective (left.trans (atJ ▸ interval.gap_castSucc k).symm))
        · exact Or.inr (interval.gapEmbedding.injective (right.trans (atJ ▸ interval.gap_succ k).symm))
      have crosses : blocks.index k.castSucc ≠ blocks.index k.succ := by
        intro same
        have member : RetainedCut (blocks.columns idx) k := by
          rcases atQ with rfl | rfl
          · exact ⟨qm, blocks.mem_columns.mpr ((blocks.mem_columns.mp qm).trans same)⟩
          · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp qm).trans same.symm), qm⟩
        apply leaves
        rw [← atJ, RetainedCut, ← interval.gap_castSucc, ← interval.gap_succ, ← image]
        exact ⟨Finset.mem_map.mpr ⟨_, member.1, rfl⟩, Finset.mem_map.mpr ⟨_, member.2, rfl⟩⟩
      have free := localOrder.exposed crosses atQ qm a
      have source : shifted.Exposed (k.val % 2) (a, q) := by
        generalize tunnelPhase first word.get (interval.gap 0) = phase at startPhase shifted
        generalize interval.letters word.get = read at letters shifted
        subst phase
        subst read
        exact free
      rw [← atJ]
      exact expose k (a, q) qm source
    · rcases attached q qm j incident (by omega) with enclosed | free
      · have extreme : ∀ p ∈ (blocks.columns idx).map interval.gapEmbedding, p ≠ interval.gap q →
            InsideTunnel (coordinateInterval tilted.coord p) (coordinateInterval tilted.coord (interval.gap q)) := by
          intro p pm ne
          obtain ⟨v, vm, rfl⟩ := Finset.mem_map.mp pm
          have same (p : Gap short) (pm : p ∈ blocks.columns idx) :
              coordinateInterval tilted.coord (interval.gap p) = coordinateInterval localOrder.order.coord p := by
            rw [← wallCoord]
            exact sameCoord p pm
          change InsideTunnel (coordinateInterval tilted.coord (interval.gap v))
            (coordinateInterval tilted.coord (interval.gap q))
          rw [same v vm, same q qm]
          exact enclosed v vm (fun eq => ne (congrArg interval.gap eq))
        exact tilted.exposed_of_enclosing (Finset.mem_map.mpr ⟨q, qm, rfl⟩) extreme _ a
      · intro k kept parity _
        exact (free k (image ▸ kept) parity).elim

theorem RayChainPartition.exists_child_order_from_interval
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first subFirst : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainPartition first x columns count)
    {blocks : Blocks subFirst xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (interval : JunctionInterval word.length short.length)
    (startPhase : tunnelPhase first word.get (interval.gap 0) = subFirst)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (attached : ∀ p ∈ blocks.columns idx, ∀ j : Fin word.length,
      GapIncident (interval.gap p) j →
      (j.val < interval.start ∨ interval.start + short.length ≤ j.val) →
      (∀ q ∈ blocks.columns idx, q ≠ p →
        InsideTunnel (coordinateInterval localOrder.order.coord q)
          (coordinateInterval localOrder.order.coord p)) ∨
      (∀ k : Fin word.length, RetainedCut (chain.part child) k → k.val % 2 ≠ j.val % 2)) :
    Nonempty (chain.ChildOrder height child) := by
  obtain ⟨out, _⟩ := chain.sections.exists_child_order_from_interval_with_coordinates interval startPhase letters
    image overlaps levels localOrder attached
  exact ⟨⟨out.order,out.contains,out.exposed⟩⟩

/-- Order a ceiling's child by transporting its order in
the shorter prefix. The attaching walls are exposed when the port
encloses the child or the child retains no links on its folded side. -/
theorem RayChainSections.exists_child_order_from_prefix_with_coordinates
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainSections first x columns count)
    {blocks : Blocks first xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (interval : JunctionInterval word.length short.length) (start : interval.start = 0)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (attached : ∀ p ∈ blocks.columns idx, p.val = short.length →
      (∀ q ∈ blocks.columns idx, q ≠ p →
        InsideTunnel (coordinateInterval localOrder.order.coord q)
          (coordinateInterval localOrder.order.coord p)) ∨
      (∀ j : Fin word.length, RetainedCut (chain.part child) j → j.val % 2 ≠ short.length % 2)) :
    ∃ out : chain.ChildOrder height child, ∀ p ∈ blocks.columns idx,
      coordinateInterval out.order.coord (interval.gap p) =
        coordinateInterval localOrder.order.coord p := by
  have startPhase : tunnelPhase first word.get (interval.gap 0) = first := by
    have zero : interval.gap 0 = 0 := Fin.ext (by simp [JunctionInterval.gap, start])
    rw [zero]
    rfl
  apply chain.exists_child_order_from_interval_with_coordinates interval startPhase letters image overlaps levels localOrder
  intro q qm j incident outside
  have ends : q.val = short.length ∧ j.val = short.length := by
    have idx := j.isLt
    have qBound := q.isLt
    rcases incident with left | right
    · have eq := congrArg Fin.val left
      change interval.start + q.val = j.val at eq
      omega
    · have eq := congrArg Fin.val right
      change interval.start + q.val = j.val + 1 at eq
      omega
  exact (attached q qm ends.1).imp id
    (fun free k kept same => free k kept (same.trans (congrArg (· % 2) ends.2)))

theorem RayChainPartition.exists_child_order_from_prefix
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainPartition first x columns count)
    {blocks : Blocks first xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (interval : JunctionInterval word.length short.length) (start : interval.start = 0)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (attached : ∀ p ∈ blocks.columns idx, p.val = short.length →
      (∀ q ∈ blocks.columns idx, q ≠ p →
        InsideTunnel (coordinateInterval localOrder.order.coord q)
          (coordinateInterval localOrder.order.coord p)) ∨
      (∀ j : Fin word.length, RetainedCut (chain.part child) j → j.val % 2 ≠ short.length % 2)) :
    Nonempty (chain.ChildOrder height child) := by
  obtain ⟨out, _⟩ := chain.sections.exists_child_order_from_prefix_with_coordinates interval start letters
    image overlaps levels localOrder attached
  exact ⟨⟨out.order,out.contains,out.exposed⟩⟩

/-- Order a terminal ceiling's child by transporting its order in
the shorter prefix. A terminal port that encloses the child already
exposes both its walls for reattachment. -/
theorem RayChainPartition.exists_child_order_from_terminal_prefix
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainPartition first x columns count)
    {blocks : Blocks first xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (_length : short.length + 1 = word.length)
    (interval : JunctionInterval word.length short.length) (start : interval.start = 0)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (enclosed : ∀ p ∈ blocks.columns idx, p.val = short.length → ∀ q ∈ blocks.columns idx, q ≠ p →
      InsideTunnel (coordinateInterval localOrder.order.coord q)
        (coordinateInterval localOrder.order.coord p)) :
    Nonempty (chain.ChildOrder height child) :=
  chain.exists_child_order_from_prefix interval start letters image overlaps levels localOrder
    (fun p pm last => Or.inl (enclosed p pm last))

/-- A lower component of a deleted final run inherits a child
order from the shorter checked word. The attaching port is exposed
when it is highest or the child retains no links on the attaching side. -/
theorem RayChainPartition.exists_child_order_of_maximal_final_run_with_enclosure
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {count : Nat}
    (chain : RayChainPartition first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (root : Segment (pre ++ [r])) (run : root.run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (p : Gap (RayDiagram.word (pre ++ [r]))) (under : (Segment.ofColumn whole p).Within root)
    (nonroot : (Segment.ofColumn whole p).height < root.height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (attached : ∀ p ∈ chain.part child, p.val = (RayDiagram.word pre).length →
      (∀ q ∈ chain.part child, q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, RetainedCut (chain.part child) j →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    ∃ out : chain.ChildOrder height child,
      ∀ u ∈ chain.part child,
        (∀ q ∈ chain.part child, q ≠ u → height (gapRun _ q) < height (gapRun _ u)) →
        ∀ q ∈ chain.part child, q ≠ u →
          InsideTunnel (coordinateInterval out.order.coord q) (coordinateInterval out.order.coord u) := by
  let long := RayDiagram.word (pre ++ [r])
  let short := RayDiagram.word pre
  obtain ⟨xs, hs, ord, inj, valid, drawing, related, stations, sameChild⟩ :=
    CeilingCut.exists_indexed_lower_components_of_maximal_final_run whole nonempty root run suffixTop
  have snoc := List.dropLast_append_getLast nonempty
  have wordRead := word_snoc_run pre.dropLast (pre.getLast nonempty) r
  rw [snoc] at wordRead
  have length : short.length < long.length := by
    change (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length
    rw [wordRead]
    simp [List.length_append]
  let interval : JunctionInterval long.length short.length := ⟨0, by omega⟩
  have start : interval.start = 0 := rfl
  have letters : interval.letters long.get = short.get := by
    funext j
    have before : j.val < short.length := j.isLt
    have index : (interval.junction j).val = j.val := Nat.zero_add _
    apply Option.some.inj
    calc
      some (interval.letters long.get j) = long[(interval.junction j).val]? :=
        (List.getElem?_eq_getElem (interval.junction j).isLt).symm
      _ = short[j.val]? := by
        rw [index]
        change (RayDiagram.word (pre ++ [r]))[j.val]? = (RayDiagram.word pre)[j.val]?
        rw [wordRead, List.append_assoc, List.getElem?_append_left before]
      _ = some (short.get j) := List.getElem?_eq_getElem before
  have rootPositive : 0 < root.height := Nat.zero_lt_of_lt nonroot
  have retained (q : Gap long) (qm : q ∈ chain.part child) : q.val ≤ short.length := by
    have below := ((component q).mp qm).2.1
    have survives : (Segment.ofColumn whole q).run ∈ pre := by
      rcases List.mem_append.mp (Segment.ofColumn whole q).runMem with keep | last
      · exact keep
      · have atR := List.mem_singleton.mp last
        have same : (Segment.ofColumn whole q).height = root.height := by
          change (Segment.ofColumn whole q).run.height = root.run.height
          rw [atR, run]
        omega
    exact Segment.column_index_le_of_run_mem_prefix (drawing ▸ valid) whole length.le q survives
  have pm : p ∈ chain.part child := (component p).mpr (ConnectedBelow.refl (by omega))
  let rep : Gap short := ⟨p.val, Nat.lt_succ_of_le (retained p pm)⟩
  obtain ⟨smallerBlocks, top⟩ := exists_blocks first ord inj stations valid
  let index := smallerBlocks.index rep
  have members (q : Gap short) :
      q ∈ smallerBlocks.columns index ↔ interval.gap q ∈ chain.part child := by
    rw [smallerBlocks.mem_columns, top, sameChild rep q p (interval.gap q) rfl (Nat.zero_add _).symm under]
    exact (component (interval.gap q)).symm
  have image : (smallerBlocks.columns index).map interval.gapEmbedding = chain.part child := by
    ext q
    constructor
    · intro mem
      obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp mem
      exact (members u).mp um
    · intro mem
      let u : Gap short := ⟨q.val, Nat.lt_succ_of_le (retained q mem)⟩
      have eq : interval.gap u = q := Fin.ext (Nat.zero_add _)
      exact Finset.mem_map.mpr ⟨u, (members u).mpr (eq.symm ▸ mem), eq⟩
  have box {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      let t := cast (congrArg Segment eq) s
      t.height = s.height ∧ t.left = s.left ∧ t.right = s.right := by
    cases eq
    exact ⟨rfl, rfl, rfl⟩
  have geometry (q : Gap short) :
      height (gapRun long (interval.gap q)) = hs (gapRun short q) ∧
      x (gapLeft long (interval.gap q)) = xs (gapLeft short q) ∧
      x (gapRight long (interval.gap q)) = xs (gapRight short q) := by
    have same := related q (interval.gap q) (Nat.zero_add _).symm
    have old := CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn (interval.gap q)
    have castSmall := box drawing (gapSegment ord inj q)
    have castLarge := box drawn (gapSegment order injective (interval.gap q))
    have ht := (congrArg Segment.height (old.trans same.symm))
    have lt := (congrArg Segment.left (old.trans same.symm))
    have rt := (congrArg Segment.right (old.trans same.symm))
    change _ = (cast (congrArg Segment drawing) (gapSegment ord inj q)).height at ht
    change _ = (cast (congrArg Segment drawing) (gapSegment ord inj q)).left at lt
    change _ = (cast (congrArg Segment drawing) (gapSegment ord inj q)).right at rt
    refine ⟨?_, castLarge.2.1.symm.trans (lt.trans castSmall.2.1),
      castLarge.2.2.symm.trans (rt.trans castSmall.2.2)⟩
    have heights := castLarge.1.symm.trans (ht.trans castSmall.1)
    simpa only [Segment.height, gapSegment_height] using heights
  obtain ⟨result, outer, _⟩ := shorter first xs hs ord inj stations valid smallerBlocks top index
  have atHighest (u : Gap short) (um : u ∈ smallerBlocks.columns index)
      (highest : ∀ q ∈ chain.part child, q ≠ interval.gap u →
        height (gapRun long q) < height (gapRun long (interval.gap u))) :
      ∀ q ∈ smallerBlocks.columns index, q ≠ u →
        InsideTunnel (coordinateInterval result.order.coord q) (coordinateInterval result.order.coord u) := by
    intro v vm ne
    have greatest {q : Gap short} (qm : q ∈ smallerBlocks.columns index) (different : q ≠ u) :
        hs (gapRun short q) < hs (gapRun short u) := by
      rw [← (geometry q).1, ← (geometry u).1]
      exact highest (interval.gap q) ((members q).mp qm)
        (fun eq => different (interval.gapEmbedding.injective eq))
    have roof := smallerBlocks.highest_gap_eq_top_root valid top um greatest
    exact outer vm um ne (roof.symm ▸ (topComponent valid (gapSegment ord inj u)).property)
  have overlaps (p q : Gap short) (ov : GapOverlap x (interval.gap p) (interval.gap q)) :
      GapOverlap xs p q := by
    unfold GapOverlap at ov ⊢
    rw [← (geometry p).2.1, ← (geometry q).2.1, ← (geometry p).2.2, ← (geometry q).2.2]
    exact ov
  obtain ⟨out,coordinates⟩ := chain.sections.exists_child_order_from_prefix_with_coordinates
    interval start letters image overlaps (fun q => (geometry q).1) result (by
      intro u um ul
      have tail : (interval.gap u).val = short.length := by
        change 0 + u.val = short.length
        rw [Nat.zero_add, ul]
      exact (attached (interval.gap u) ((members u).mp um) tail).imp (atHighest u um) id)
  refine ⟨⟨out.order,out.contains,out.exposed⟩,?_⟩
  intro u um high q qm ne
  obtain ⟨p,pm,up⟩ := Finset.mem_map.mp (image.symm ▸ um)
  obtain ⟨r,rm,qr⟩ := Finset.mem_map.mp (image.symm ▸ qm)
  change interval.gap p = u at up
  change interval.gap r = q at qr
  subst u
  subst q
  change InsideTunnel (coordinateInterval out.order.coord (interval.gap r))
    (coordinateInterval out.order.coord (interval.gap p))
  rw [coordinates r rm,coordinates p pm]
  exact atHighest p pm high r rm (fun h => ne (congrArg interval.gap h))

/-- Transport a child order from the shorter prefix of a maximal final run. -/
theorem RayChainPartition.exists_child_order_of_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {count : Nat}
    (chain : RayChainPartition first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (root : Segment (pre ++ [r])) (run : root.run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (p : Gap (RayDiagram.word (pre ++ [r]))) (under : (Segment.ofColumn whole p).Within root)
    (nonroot : (Segment.ofColumn whole p).height < root.height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (attached : ∀ p ∈ chain.part child, p.val = (RayDiagram.word pre).length →
      (∀ q ∈ chain.part child, q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, RetainedCut (chain.part child) j →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (chain.ChildOrder height child) := by
  obtain ⟨out,_⟩ := chain.exists_child_order_of_maximal_final_run_with_enclosure order injective
    drawn whole nonempty root run suffixTop p under nonroot component attached shorter
  exact ⟨out⟩

/-- A lower component of a deleted terminal ceiling inherits a child
order from the shorter checked word. The reattachment port can be
exposed when it is the highest gap of that child. -/
theorem RayChainPartition.exists_child_order_of_top_terminal_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {count : Nat}
    (chain : RayChainPartition first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (root : Segment (pre ++ [r])) (run : root.run = r) (maximal : root.IsTop)
    (_terminal : Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length) = root)
    (p : Gap (RayDiagram.word (pre ++ [r]))) (under : (Segment.ofColumn whole p).Within root)
    (nonroot : (Segment.ofColumn whole p).height < root.height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (attached : ∀ p ∈ chain.part child, p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      ∀ q ∈ chain.part child, q ≠ p →
      height (gapRun _ q) < height (gapRun _ p))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (chain.ChildOrder height child) := by
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : (RayDiagram.word pre).length + 1 = (RayDiagram.word (pre ++ [r])).length := by
    rw [wordRead]
    simp
  exact chain.exists_child_order_of_maximal_final_run order injective drawn whole nonempty root run
    (CeilingCut.maximal_unmarked_final_run unmarked root run maximal) p under nonroot component
    (fun q qm last => Or.inl (attached q qm ((congrArg (· + 1) last).trans length))) shorter

/-- Identify a child below a ceiling by a column representative and
overlap connectivity at the ceiling's lower height cut. -/
theorem RayChainSections.lower_component_columns
    {runs : List Run} {first : Bool}
    {x : WordPoint (RayDiagram.word runs) → Nat}
    {height : RunIndex (RayDiagram.word runs) → Nat}
    {g : Gap (RayDiagram.word runs)}
    {columns : Finset (Gap (RayDiagram.word runs))} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : RayChainSections first x columns n) (k : Fin (n + 1))
    (drawn : drawWord x height = runs) (whole : check runs = true)
    (lower : LowerComponent (gapSegment order injective g))
    (under : lower.val.ofBelowHeight.Within (gapSegment order injective g))
    (owns : ∀ q, q ∈ chain.part k ↔ (gapSegment order injective q).Within lower.val.ofBelowHeight) :
    ∃ p : Gap (RayDiagram.word runs),
      (Segment.ofColumn whole p).Within (Segment.ofColumn whole g) ∧
      (Segment.ofColumn whole p).height < (Segment.ofColumn whole g).height ∧
      ∀ q, q ∈ chain.part k ↔ ConnectedBelow ((Segment.ofColumn whole g).height - 1)
        (Segment.ofColumn whole p) (Segment.ofColumn whole q) := by
  let seg := gapSegment order injective
  let roof := Segment.ofColumn whole g
  have castGap (q : Gap (RayDiagram.word runs)) :
      cast (congrArg Segment drawn) (seg q) = Segment.ofColumn whole q := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn q]
    congr 1
  have carry {rs ts : List Run} (eq : rs = ts) (u v : Segment rs) :
      u.Within v ↔ (cast (congrArg Segment eq) u).Within (cast (congrArg Segment eq) v) := by
    cases eq
    rfl
  have carryBelow {rs ts : List Run} (eq : rs = ts) (h : Nat) (u v : Segment rs) :
      u.ConnectedBelow h v ↔
        (cast (congrArg Segment eq) u).ConnectedBelow h (cast (congrArg Segment eq) v) := by
    cases eq
    rfl
  have heights (q : Gap (RayDiagram.word runs)) :
      (seg q).height = (Segment.ofColumn whole q).height := by
    have unchanged {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment eq) s).height = s.height := by cases eq; rfl
    exact (unchanged drawn (seg q)).symm.trans (congrArg Segment.height (castGap q))
  obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
  change seg p = lower.val.ofBelowHeight at atP
  have low : (seg p).height < (seg g).height := by
    rw [atP]
    exact (mem_belowHeight.mp lower.val.runMem).2
  have underRoof : (Segment.ofColumn whole p).Within roof := by
    rw [← castGap p, show roof = _ from (castGap g).symm, ← carry drawn]
    exact atP ▸ under
  have component (q : Gap (RayDiagram.word runs)) :
      q ∈ chain.part k ↔
        ConnectedBelow (roof.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q) := by
    rw [owns, ← castGap p, ← castGap q, ← carryBelow drawn, ← heights g]
    change (seg q).Within lower.val.ofBelowHeight ↔
      (seg p).ConnectedBelow ((seg g).height - 1) (seg q)
    rw [atP]
    constructor
    · exact fun h => h.symm.mono (Nat.le_pred_of_lt ((mem_belowHeight.mp lower.val.runMem).2))
    · intro path
      have strict : (seg g).height - 1 < (seg g).height := by omega
      have lowered := path.toBelowHeight strict
      simpa only [within_ofBelowHeight_iff, ofBelowHeight_toBelowHeight, toBelowHeight_ofBelowHeight] using
        (within_ofBelowHeight_iff.mpr (lower.property.contains_connected lowered))
  exact ⟨p, underRoof, (heights p) ▸ (heights g ▸ low), component⟩

theorem RayChainPartition.lower_component_columns
    {runs : List Run} {first : Bool}
    {x : WordPoint (RayDiagram.word runs) → Nat}
    {height : RunIndex (RayDiagram.word runs) → Nat}
    {g : Gap (RayDiagram.word runs)}
    {columns : Finset (Gap (RayDiagram.word runs))} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : RayChainPartition first x columns n) (k : Fin (n + 1))
    (drawn : drawWord x height = runs) (whole : check runs = true)
    (lower : LowerComponent (gapSegment order injective g))
    (under : lower.val.ofBelowHeight.Within (gapSegment order injective g))
    (owns : ∀ q, q ∈ chain.part k ↔ (gapSegment order injective q).Within lower.val.ofBelowHeight) :
    ∃ p : Gap (RayDiagram.word runs),
      (Segment.ofColumn whole p).Within (Segment.ofColumn whole g) ∧
      (Segment.ofColumn whole p).height < (Segment.ofColumn whole g).height ∧
      ∀ q, q ∈ chain.part k ↔ ConnectedBelow ((Segment.ofColumn whole g).height - 1)
        (Segment.ofColumn whole p) (Segment.ofColumn whole q) :=
  chain.sections.lower_component_columns k drawn whole lower under owns

/-- A lower component inherits its wall order from the shorter
prefix after deleting a maximal final run. -/
theorem RayChainPartition.exists_child_order_from_lower_component
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : RayChainPartition first x columns n) (k : Fin (n + 1))
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (run : (Segment.ofColumn whole g).run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (lower : LowerComponent (gapSegment order injective g))
    (under : lower.val.ofBelowHeight.Within (gapSegment order injective g))
    (owns : ∀ q, q ∈ chain.part k ↔ (gapSegment order injective q).Within lower.val.ofBelowHeight)
    (attached : ∀ p ∈ chain.part k, p.val = (RayDiagram.word pre).length →
      (∀ q ∈ chain.part k, q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, RetainedCut (chain.part k) j →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (chain.ChildOrder height k) := by
  obtain ⟨p, underRoof, low, component⟩ := chain.lower_component_columns k drawn whole lower under owns
  exact chain.exists_child_order_of_maximal_final_run order injective drawn whole nonempty
    (Segment.ofColumn whole g) run suffixTop p underRoof low component attached shorter

/-- The children of a maximal final run inherit their
orders from its shorter prefix when the attaching port is highest
or its child retains no links on the attaching side. -/
theorem CeilingSideChain.exists_child_orders_of_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    {cut : CeilingCut x g} {b : Bool} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CeilingSideChain order injective cut b n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (run : (Segment.ofColumn whole g).run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word pre).length →
      (∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, chain.Owns k j.castSucc → chain.Owns k j.succ →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) := by
  suffices localOrders : ∀ k : Fin (n + 1),
      Nonempty ((chain.partition first phase stations checked alternates).ChildOrder height k) from
    ⟨fun k => Classical.choice (localOrders k)⟩
  intro k
  let lower := (chain.component k).lower
  have own (q : Gap (RayDiagram.word (pre ++ [r]))) :
      q ∈ (chain.partition first phase stations checked alternates).part k ↔ chain.Owns k q :=
    chain.mem_partition_part first phase stations checked alternates
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective g) := by
    obtain ⟨p, pAt⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.columns := chain.mem_columns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [pAt]
      exact Within.refl _⟩
    exact pAt ▸ ((chain.mem_columns_iff_within_side checked).mp pm).2.1
  refine (chain.partition first phase stations checked alternates).exists_child_order_from_lower_component k
    drawn whole nonempty run suffixTop lower under own ?_ shorter
  intro p pm last
  rcases attached k p ((own p).mp pm) last with highest | free
  · exact Or.inl (fun q qm ne => highest q ((own q).mp qm) ne)
  · exact Or.inr (fun j kept => free j ((own _).mp kept.1) ((own _).mp kept.2))

/-- The children of a covered maximal final run inherit their
orders from its shorter prefix when the attaching port is highest
or its child retains no links on the attaching side. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_child_orders_of_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CoveredCeilingChain order injective g n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (run : (Segment.ofColumn whole g).run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (opposite : ∀ j k : Fin n, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word pre).length →
      (∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, chain.Owns k j.castSucc → chain.Owns k j.succ →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (∀ k, (chain.partition first stations checked opposite).ChildOrder height k) := by
  suffices localOrders : ∀ k : Fin (n + 1),
      Nonempty ((chain.partition first stations checked opposite).ChildOrder height k) from
    ⟨fun k => Classical.choice (localOrders k)⟩
  intro k
  let lower := (chain.component k).val
  have own (q : Gap (RayDiagram.word (pre ++ [r]))) :
      q ∈ (chain.partition first stations checked opposite).part k ↔ chain.Owns k q :=
    chain.mem_partition_part stations checked opposite
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective g) := by
    obtain ⟨p, pAt⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.lowerColumns := chain.mem_lowerColumns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [pAt]
      exact Within.refl _⟩
    exact pAt ▸ ((chain.mem_lowerColumns_iff_within checked).mp pm).2
  refine (chain.partition first stations checked opposite).exists_child_order_from_lower_component k
    drawn whole nonempty run suffixTop lower under own ?_ shorter
  intro p pm last
  rcases attached k p ((own p).mp pm) last with highest | free
  · exact Or.inl (fun q qm ne => highest q ((own q).mp qm) ne)
  · exact Or.inr (fun j kept => free j ((own _).mp kept.1) ((own _).mp kept.2))

/-- The children of an uncovered terminal ceiling inherit their
orders from its shorter prefix when the attaching port is highest
in its child. -/
theorem CeilingSideChain.exists_child_orders_of_terminal_prefix
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {g : Gap (RayDiagram.word (pre ++ [r]))} (_terminal : g = Fin.last _)
    {cut : CeilingCut x g} {b : Bool} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CeilingSideChain order injective cut b n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (run : (Segment.ofColumn whole g).run = r) (maximal : (Segment.ofColumn whole g).IsTop)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (attached : ∀ k p, chain.Owns k p → p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      ∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) := by
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : (RayDiagram.word pre).length + 1 = (RayDiagram.word (pre ++ [r])).length := by
    rw [wordRead]
    simp
  exact chain.exists_child_orders_of_maximal_final_run stations checked drawn whole nonempty run
    (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) phase alternates
    (fun k p pm last => Or.inl (attached k p pm ((congrArg (· + 1) last).trans length))) shorter

/-- Reattach an uncovered ceiling on a final run to the nonempty side of its
cut after obtaining the child orders from the shorter prefix. -/
theorem Blocks.hasCheckedComponentOrder_of_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])),
      blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun _ p) < height (gapRun _ g))
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (run : (Segment.ofColumn whole g).run = r)
    (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    {n : Nat} (chain : CeilingSideChain order injective cut (goingRight (RayDiagram.word (pre ++ [r])) g.val) n)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (ends : cut.EndPorts chain blocks i phase)
    (attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word pre).length →
      (∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, chain.Owns k j.castSucc → chain.Owns k j.succ →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (compatible : cut.PortsCompatible blocks i height)
    (opposite : ∀ {j k : Fin (RayDiagram.word (pre ++ [r])).length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn _ j) = i → blocks.index (leftTunnelColumn _ k) = i →
      j.val % 2 ≠ k.val % 2)
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_final_run stations checked
    drawn whole nonempty run suffixTop phase alternates attached shorter
  have prefixChecked := check_prefix_of_maximal_final_run whole nonempty suffixTop
  have wordRead := word_snoc_run pre.dropLast (pre.getLast nonempty) r
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : (RayDiagram.word pre).length ≤ (RayDiagram.word (pre ++ [r])).length := by
    rw [wordRead]
    simp
  have absent : r ∉ pre := by
    intro mem
    have heights := heights_nodup_of_check whole
    rw [List.map_append, List.nodup_append] at heights
    exact heights.2.2 _ (List.mem_map_of_mem mem) _ (by simp) rfl
  have gAfter : (RayDiagram.word pre).length < g.val := by
    by_contra! before
    let j : Gap (RayDiagram.word pre) := ⟨g.val, Nat.lt_succ_of_le before⟩
    have eq := Segment.ofColumn_ofPrefix prefixChecked whole j g rfl
    have kept : (Segment.ofColumn whole g).run ∈ pre :=
      congrArg Segment.run eq ▸ (Segment.ofColumn prefixChecked j).runMem
    exact absent (run ▸ kept)
  have heights (p : Gap (RayDiagram.word (pre ++ [r]))) :
      (Segment.ofColumn whole p).height = height (gapRun _ p) := by
    rw [← gapSegment_height order injective]
    have eq : cast (congrArg Segment drawn) (gapSegment order injective p) = Segment.ofColumn whole p := by
      rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn p]
      congr 1
    have castHeight {rs ts : List Run} (read : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment read) s).height = s.height := by
      cases read
      rfl
    exact (congrArg (fun s : Segment (pre ++ [r]) => s.height) eq).symm.trans
      (castHeight drawn _)
  have retained (p : Gap (RayDiagram.word (pre ++ [r]))) (mem : p ∈ blocks.columns i) (ne : p ≠ g) :
      p.val ≤ (RayDiagram.word pre).length := by
    have low := highest p mem ne
    have survives : (Segment.ofColumn whole p).run ∈ pre := by
      rcases List.mem_append.mp (Segment.ofColumn whole p).runMem with keep | last
      · exact keep
      · have same : (Segment.ofColumn whole p).height = (Segment.ofColumn whole g).height := by
          change (Segment.ofColumn whole p).run.height = (Segment.ofColumn whole g).run.height
          rw [List.mem_singleton.mp last, run]
        rw [← heights p, ← heights g, same] at low
        exact (lt_irrefl _ low).elim
    exact Segment.column_index_le_of_run_mem_prefix prefixChecked whole length p survives
  have side (b : Bool) :
      Nonempty (CeilingCut.SideWallOrder blocks g height (cut.sideColumns blocks i b)) := by
    by_cases present : b = goingRight (RayDiagram.word (pre ++ [r])) g.val
    · subst b
      exact cut.exists_side_wall_order_of_chain checked stations top gm highest
        phase chain alternates children ends
    · apply Nonempty.intro ∘ CeilingCut.SideWallOrder.of_empty
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p, mem⟩
      have location := cut.side_columns_before_after order mem
      have after : g.val < p.val := by simpa [present] using location
      obtain ⟨inBlock, different, _⟩ := cut.mem_sideColumns.mp mem
      exact (gAfter.trans_le after.le).not_ge (retained p inBlock different)
  let sides (b : Bool) := Classical.choice (side b)
  obtain ⟨result, _, enclosed⟩ := cut.exists_local_wall_order_preserving_sides order gm highest
    (fun b => (sides b).order) (fun b => (sides b).nested) (fun b => (sides b).free)
    compatible
  exact blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest _) result enclosed opposite

/-- Reattach an uncovered terminal ceiling to the nonempty side of its
cut after obtaining the child orders from the shorter prefix. -/
theorem Blocks.hasCheckedComponentOrder_of_terminal_prefix
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])),
      blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap (RayDiagram.word (pre ++ [r]))} (_terminal : g = Fin.last _)
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun _ p) < height (gapRun _ g))
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (run : (Segment.ofColumn whole g).run = r) (maximal : (Segment.ofColumn whole g).IsTop)
    {n : Nat} (chain : CeilingSideChain order injective cut (goingRight (RayDiagram.word (pre ++ [r])) g.val) n)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (ends : cut.EndPorts chain blocks i phase)
    (attached : ∀ k p, chain.Owns k p → p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      ∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p))
    (compatible : cut.PortsCompatible blocks i height)
    (opposite : ∀ {j k : Fin (RayDiagram.word (pre ++ [r])).length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn _ j) = i → blocks.index (leftTunnelColumn _ k) = i →
      j.val % 2 ≠ k.val % 2)
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : (RayDiagram.word (pre ++ [r])).length = (RayDiagram.word pre).length + 1 := by
    rw [wordRead]
    simp
  exact blocks.hasCheckedComponentOrder_of_maximal_final_run order injective stations checked
    top cut gm highest drawn whole nonempty run
    (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) chain phase alternates ends
    (fun k p own atEnd => Or.inl (attached k p own (by omega))) compatible opposite shorter

/-- An uncovered terminal ceiling whose lower chain can be reattached
once each child has been ordered in the shorter prefix. -/
structure Blocks.TerminalPrefixCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  ceiling : Gap word
  terminal : ceiling = Fin.last word.length
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  unmarked : last.marks = []
  atRun : (gapSegment order injective ceiling).run = last
  contacts : Nat
  phase : Nat
  chain : CeilingSideChain order injective cut (goingRight word ceiling.val) contacts
  alternates : ∀ k : Fin contacts, (chain.ray k).val.val % 2 = (phase + k.val) % 2
  ends : cut.EndPorts chain blocks i phase
  attached : ∀ k p, chain.Owns k p → p.val + 1 = word.length →
    ∀ q, chain.Owns k q → q ≠ p → height (gapRun word q) < height (gapRun word p)
  compatible : cut.PortsCompatible blocks i height
  opposite : ∀ {j k : Fin word.length},
    blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
    j.val % 2 ≠ k.val % 2

/-- An uncovered ceiling on a maximal final run whose lower chain can be reattached
once each child has been ordered in the shorter prefix. -/
structure Blocks.FinalRunPrefixCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  maximalLast : ∀ s : Segment (prefixRuns ++ [last]), s.run = last → s.IsTop
  atRun : (gapSegment order injective ceiling).run = last
  contacts : Nat
  phase : Nat
  chain : CeilingSideChain order injective cut (goingRight word ceiling.val) contacts
  alternates : ∀ k : Fin contacts, (chain.ray k).val.val % 2 = (phase + k.val) % 2
  ends : cut.EndPorts chain blocks i phase
  attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word prefixRuns).length →
    (∀ q, chain.Owns k q → q ≠ p → height (gapRun word q) < height (gapRun word p)) ∨
    (∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      j.val % 2 ≠ (RayDiagram.word prefixRuns).length % 2)
  compatible : cut.PortsCompatible blocks i height
  opposite : ∀ {j k : Fin word.length},
    blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
    j.val % 2 ≠ k.val % 2

/-- A final-run ceiling starting at the attaching turn admits a prefix
certificate from spanning interior children, an outer child with no cuts,
and aligned exterior interfaces. -/
theorem Blocks.exists_final_run_certificate_of_cut_free_end
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {pre : List Run} {r : Run} (drawing : drawWord x height = pre ++ [r])
    (nonempty : pre ≠ [])
    (maximalLast : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    {g : Gap word} (atRun : (gapSegment order injective g).run = r)
    (start : g.val = (RayDiagram.word pre).length + 1)
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {n : Nat} (chain : CeilingSideChain order injective cut (goingRight word g.val) n)
    (spans : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p : Gap word,
      x (gapLeft word p) = (chain.component k).spanLeft ∧
        x (gapRight word p) = (chain.component k).spanRight)
    (outerCutFree : ∀ j : Fin word.length,
      let k : Fin (n + 1) := if goingRight word g.val then 0 else Fin.last n
      ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ shape : blocks.FinalRunPrefixCeiling i order injective, shape.prefixRuns = pre := by
  obtain ⟨phase, alternates, ends⟩ := blocks.phase_and_end_ports order injective stations checked top cut gm highest
    chain spans outerCutFree leftInterface rightInterface
  refine ⟨⟨g, cut, gm, highest, pre, r, drawing, nonempty, maximalLast, atRun, n, phase, chain,
    alternates, ends, ?_, cut.portsCompatible_of_aligned_interfaces order injective stations checked
      highest leftInterface rightInterface, ?_⟩, rfl⟩
  · intro k p own last
    right
    have bound := g.isLt
    let j : Fin word.length := ⟨(RayDiagram.word pre).length, by omega⟩
    have jp : p = j.castSucc := Fin.ext last
    have jg : g = j.succ := Fin.ext start
    have cm := chain.mem_columns.mpr ⟨k, own⟩
    have pm := chain.columns_eq_sideColumns cut checked top gm highest ▸ cm
    have ending := ends j pm (Or.inl jp) (Or.inl (Or.inr jg))
    let outer : Fin (n + 1) := if goingRight word g.val then 0 else Fin.last n
    have outerOwn : chain.Owns outer p := by
      change (if goingRight word g.val then _ else _) at ending
      split at ending <;> rename_i dir
      all_goals simpa only [outer, dir, Bool.false_eq_true, ↓reduceIte] using ending.1
    have atOuter := ((chain.index_eq_iff_owns checked cm).mpr own).symm.trans
      ((chain.index_eq_iff_owns checked cm).mpr outerOwn)
    subst k
    intro l lm rm _
    exact outerCutFree l ⟨lm, rm⟩
  · intro j k jCross kCross enters exits
    exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
      (leftInterface jCross enters) (rightInterface kCross exits)

/-- The terminal certificate reduces its child orders to strictly
shorter words. -/
theorem Blocks.hasCheckedComponentOrder_of_terminal_certificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.TerminalPrefixCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, terminal, cut, gm, highest, pre, r, drawn, nonempty, unmarked, atRun,
    n, phase, chain, alternates, ends, attached, compatible, opposite⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have rootEq := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have rootTop : (gapSegment order injective g).IsTop :=
    rootEq.symm ▸ (topComponent checked (gapSegment order injective g)).property
  have original := CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g
  have correspondence : cast (congrArg Segment drawn) (gapSegment order injective g) = Segment.ofColumn whole g := by
    rw [original]
    congr 1
  have transport {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      s.IsTop → let t := cast (congrArg Segment eq) s; t.IsTop ∧ t.run = s.run := by
    cases eq
    exact fun h => ⟨h, rfl⟩
  have preserved := transport drawn _ rootTop
  rw [correspondence] at preserved
  have shorter : (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length := by
    have words := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
    rw [List.dropLast_append_getLast nonempty] at words
    rw [words, List.length_append]
    exact Nat.lt_succ_self _
  exact blocks.hasCheckedComponentOrder_of_terminal_prefix order injective stations checked top terminal
    cut gm highest drawn whole nonempty unmarked (preserved.2.trans atRun) preserved.1
    chain phase alternates ends attached compatible opposite (smaller _ shorter)

/-- Reassemble a maximal final run using the component orders of
its retained prefix. -/
theorem Blocks.hasCheckedComponentOrder_of_final_run_prefix_orders
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.FinalRunPrefixCeiling i order injective)
    (shorter : CheckedComponentOrders (RayDiagram.word shape.prefixRuns)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, cut, gm, highest, pre, r, drawn, nonempty, maximalLast, atRun,
    n, phase, chain, alternates, ends, attached, compatible, opposite⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have original := CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g
  have correspondence : cast (congrArg Segment drawn) (gapSegment order injective g) = Segment.ofColumn whole g := by
    rw [original]
    congr 1
  have transport {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
  have atLast : (Segment.ofColumn whole g).run = r :=
    (congrArg Segment.run correspondence).symm.trans ((transport drawn _).trans atRun)
  exact blocks.hasCheckedComponentOrder_of_maximal_final_run order injective stations checked top
    cut gm highest drawn whole nonempty atLast maximalLast
    chain phase alternates ends attached compatible opposite shorter

/-- The component at a maximal final run reduces to the strictly
shorter prefix in the word-length induction. -/
theorem Blocks.hasCheckedComponentOrder_of_final_run_certificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.FinalRunPrefixCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_final_run_prefix_orders stations checked top shape
  apply smaller
  have words := word_snoc_run shape.prefixRuns.dropLast (shape.prefixRuns.getLast shape.nonempty) shape.last
  rw [List.dropLast_append_getLast shape.nonempty] at words
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word shape.drawing)
  calc
    (RayDiagram.word shape.prefixRuns).length < (RayDiagram.word (shape.prefixRuns ++ [shape.last])).length := by
      rw [words]
      simp [List.length_append]
    _ = word.length := congrArg List.length read.symm

/-- A covered ceiling on a maximal final run whose lower orders can be
inherited from the checked prefix. -/
structure Blocks.CoveredFinalRunPrefixCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  ceiling : Gap word
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  maximalLast : ∀ s : Segment (prefixRuns ++ [last]), s.run = last → s.IsTop
  atRun : (gapSegment order injective ceiling).run = last
  contacts : Nat
  chain : CoveredCeilingChain order injective ceiling contacts
  covered : GapCovered x height ceiling
  columns : blocks.columns i = insert ceiling chain.lowerColumns
  opposite : ∀ j k : Fin contacts, j.val + 1 = k.val →
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2
  turns : ∀ j, IncidentCut chain.lowerColumns ceiling j → 0 < contacts →
    (x (markerPoint j) = x (gapLeft word ceiling) →
      x (gapRight word (portColumn ceiling j)) = (chain.component 0).val.val.spanRight) ∧
    (x (markerPoint j) = x (gapRight word ceiling) →
      x (gapLeft word (portColumn ceiling j)) = (chain.component (Fin.last contacts)).val.val.spanLeft)
  exterior : blocks.LowerPortsSpan chain i
  attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word prefixRuns).length →
    (∀ q, chain.Owns k q → q ≠ p → height (gapRun word q) < height (gapRun word p)) ∨
    (∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      j.val % 2 ≠ (RayDiagram.word prefixRuns).length % 2)

/-- Cut-free end children supply the attaching walls of a covered
final ceiling. Spanning interior gaps fix the two sides of each
interior child, even when that child retains ray links. -/
theorem Blocks.exists_covered_final_run_certificate_of_cut_free_ends
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)} {g : Gap word}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {pre : List Run} {last : Run} (drawing : drawWord x height = pre ++ [last]) (nonempty : pre ≠ [])
    (maximalLast : ∀ s : Segment (pre ++ [last]), s.run = last → s.IsTop)
    (atRun : (gapSegment order injective g).run = last)
    (atStart : g.val = (RayDiagram.word pre).length + 1)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g →
      height (gapRun word p) < height (gapRun word g))
    {n : Nat} (chain : CoveredCeilingChain order injective g n)
    (covered : GapCovered x height g) (contacts : 0 < n)
    (interior : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p, chain.Spans k p)
    (noEndCuts : ∀ k : Fin (n + 1), (k = 0 ∨ k = Fin.last n) →
      ∀ j : Fin word.length, ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j →
      portColumn g j ≠ 0 ∧ portColumn g j ≠ Fin.last word.length)
    (exterior : blocks.LowerPortsNonterminal chain i) :
    ∃ shape : blocks.CoveredFinalRunPrefixCeiling i order injective, shape.prefixRuns = pre := by
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (fun {_} => highest)
  have opposite := chain.opposite_contacts_of_spanning_children stations checked (by
    intro j k next
    have bound : j.succ.val < n := by change j.val + 1 < n; rw [next]; exact k.isLt
    obtain ⟨p, _, lo, hi⟩ := interior j.succ (Nat.succ_pos j.val) bound
    exact ⟨p, lo, hi⟩)
  refine ⟨⟨g, pre, last, drawing, nonempty, maximalLast, atRun, n, chain, covered, columns,
    opposite, ?_, blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns
      contacts noEndCuts exterior, ?_⟩, rfl⟩
  · intro j incident pos
    obtain ⟨start, finish⟩ := turnPorts j incident
    exact chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts
      incident pos start finish
  · intro k p own atPrefix
    let j : Fin word.length := ⟨p.val, by have bound := g.isLt; omega⟩
    have left : j.castSucc = p := Fin.ext rfl
    have right : j.succ = g := Fin.ext (by change p.val + 1 = g.val; omega)
    have incident : IncidentCut chain.lowerColumns g j :=
      Or.inr ⟨right, left.symm ▸ chain.mem_lowerColumns.mpr ⟨k, own⟩⟩
    have atPort : portColumn g j = p := by
      have distinct : j.castSucc ≠ g := fun same => by
        have eq := congrArg Fin.val same
        change p.val = g.val at eq
        omega
      rw [portColumn, ite_eq_right distinct, left]
    have endChild := chain.incident_turn_port_at_end stations checked incident
    have atEnd : k = 0 ∨ k = Fin.last n := endChild.imp
      (fun h => chain.owns_unique checked own (atPort ▸ h.1))
      (fun h => chain.owns_unique checked own (atPort ▸ h.1))
    exact Or.inr (fun j left right => (noEndCuts k atEnd j ⟨left, right⟩).elim)

/-- A covered final ceiling uses prefix orders for the children under
its entire span. The balance condition assembles their contact rays. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_final_run_prefix_orders
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CoveredFinalRunPrefixCeiling i order injective)
    (shorter : CheckedComponentOrders (RayDiagram.word shape.prefixRuns)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, pre, r, drawn, nonempty, maximalLast, atRun, n, chain, covered, columns,
    opposite, turns, exterior, attached⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have correspondence : cast (congrArg Segment drawn) (gapSegment order injective g) = Segment.ofColumn whole g := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g]
    congr 1
  have preserves {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
  have last : (Segment.ofColumn whole g).run = r :=
    (congrArg Segment.run correspondence).symm.trans ((preserves drawn _).trans atRun)
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_final_run stations checked drawn whole
    nonempty last maximalLast opposite attached shorter
  exact blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling top
    ⟨g, n, chain, covered, columns, opposite, turns, exterior, children⟩

/-- The covered final-run certificate reduces the child's orders
to the strictly shorter prefix in the word-length induction. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_final_run_certificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CoveredFinalRunPrefixCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by

  apply blocks.hasCheckedComponentOrder_of_covered_final_run_prefix_orders stations checked top shape
  apply smaller
  have words := word_snoc_run shape.prefixRuns.dropLast (shape.prefixRuns.getLast shape.nonempty) shape.last
  rw [List.dropLast_append_getLast shape.nonempty] at words
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word shape.drawing)
  calc
    (RayDiagram.word shape.prefixRuns).length < (RayDiagram.word (shape.prefixRuns ++ [shape.last])).length := by
      rw [words]
      simp [List.length_append]
    _ = word.length := congrArg List.length read.symm

/-- A component must be assembled directly only if none of the
available ceiling constructions applies. -/
structure Blocks.NoCeilingAssemblyCertificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) : Prop where
  singleRun : ¬ blocks.HasCeilingOverSingleLowerRun height i
  spanning : ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked)
  aligned : ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked)
  cutFree : ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective)
  chain : ¬ Nonempty (blocks.UncoveredChainCeiling i order injective stations checked)
  terminal : ¬ Nonempty (blocks.TerminalPrefixCeiling i order injective)
  finalRun : ¬ Nonempty (blocks.FinalRunPrefixCeiling i order injective)
  coveredRun : ¬ Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective)
  separatedPorts : ¬ Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i)

/-- Apply the known constructors before handing a component to the
word-length induction's remaining case. -/
theorem Blocks.hasCheckedComponentOrder_of_ceiling_cases
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (ih : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short)
    (remaining : ¬ blocks.InternalTurns i →
      blocks.NoCeilingAssemblyCertificate i order injective stations checked →
      blocks.HasCheckedComponentOrder order injective i) :
    blocks.HasCheckedComponentOrder order injective i := by
  by_cases turns : blocks.InternalTurns i
  · exact blocks.hasCheckedComponentOrder_of_internal_turns order injective stations checked top turns
  by_cases oneRun : blocks.HasCeilingOverSingleLowerRun height i
  · exact blocks.hasCheckedComponentOrder_of_single_lower_run order injective stations checked top oneRun
  by_cases covered : Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked)
  · obtain ⟨shape⟩ := covered
    exact blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling top shape
  by_cases aligned : Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked)
  · obtain ⟨shape⟩ := aligned
    exact blocks.hasCheckedComponentOrder_of_aligned_covered_ceiling top shape
  by_cases cutFree : Nonempty (blocks.CutFreeUncoveredCeiling i order injective)
  · obtain ⟨shape⟩ := cutFree
    exact blocks.hasCheckedComponentOrder_of_cut_free_uncovered_ceiling stations checked top shape
  by_cases chain : Nonempty (blocks.UncoveredChainCeiling i order injective stations checked)
  · obtain ⟨shape⟩ := chain
    exact blocks.hasCheckedComponentOrder_of_uncovered_chain_ceiling top shape
  by_cases terminal : Nonempty (blocks.TerminalPrefixCeiling i order injective)
  · obtain ⟨shape⟩ := terminal
    exact blocks.hasCheckedComponentOrder_of_terminal_certificate stations checked top shape ih
  by_cases finalRun : Nonempty (blocks.FinalRunPrefixCeiling i order injective)
  · obtain ⟨shape⟩ := finalRun
    exact blocks.hasCheckedComponentOrder_of_final_run_certificate stations checked top shape ih
  by_cases coveredRun : Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective)
  · obtain ⟨shape⟩ := coveredRun
    exact blocks.hasCheckedComponentOrder_of_covered_final_run_certificate stations checked top shape ih
  by_cases ceiling : Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i)
  · obtain ⟨c⟩ := ceiling
    exact c.cut.assemble_of_shorter_component_orders_with_ordered_ports order injective stations checked top
      c.member c.highest c.nonterminal c.shareSide c.lowerPorts ih
  · exact remaining turns ⟨oneRun,covered,aligned,cutFree,chain,terminal,finalRun,coveredRun,ceiling⟩

/-- The induction needs only components with retained rays that
have no single lower run, chain certificate, or suitable cut
through an uncovered maximum. -/
theorem checkedComponentOrders_of_remaining
    (remaining : ∀ (word : List Junction) first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height)
      (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
      (checked : check (drawWord x height) = true) (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ i, ¬ blocks.InternalTurns i →
        ¬ blocks.HasCeilingOverSingleLowerRun height i →
        ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective _stations checked) →
        ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective _stations checked) →
        ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredChainCeiling i order injective _stations checked) →
        ¬ Nonempty (blocks.TerminalPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.FinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i) →
        (∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) →
        blocks.HasCheckedComponentOrder order injective i) :
    ∀ word, CheckedComponentOrders word := by
  intro word
  induction word using (measure (fun word : List Junction => word.length)).wf.induction with
  | h word ih =>
    intro first x height order injective stations checked blocks top i
    apply blocks.hasCheckedComponentOrder_of_ceiling_cases i order injective stations checked top ih
    rintro turns ⟨oneRun,covered,aligned,cutFree,chain,terminal,finalRun,coveredRun,ceiling⟩
    exact remaining word first x height order injective stations checked blocks top i
      turns oneRun covered aligned cutFree chain terminal finalRun coveredRun ceiling ih

/-- Component orders for a checked drawing with a spanning unmarked
last run supply a stack whose final tunnel encloses every earlier one. -/
theorem exists_enclosing_layout_of_spanning_final_run
    {pre : List Run} {last : Run} (first : Bool) (nonempty : pre ≠ [])
    (valid : check (pre ++ [last]) = true) (unmarked : last.marks = [])
    (span : ∀ s ∈ pre, s.height < last.height ∧ last.left ≤ s.left ∧ s.right ≤ last.right)
    (orders : CheckedComponentOrders (RayDiagram.word (pre ++ [last]))) :
    let w := RayDiagram.word (pre ++ [last])
    ∃ layout : TunnelWallOrder first w.get, ∀ p ≠ Fin.last w.length,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank (Fin.last w.length)) := by
  intro w
  let g := Fin.last w.length
  have length : g.val = (RayDiagram.word pre).length + 1 := by
    have read := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) last unmarked
    rw [List.dropLast_append_getLast nonempty] at read
    change (RayDiagram.word (pre ++ [last])).length = (RayDiagram.word pre).length + 1
    rw [read, List.length_append, List.length_singleton]
  let root := Segment.ofColumn valid g
  have rootRun : root.run = last := (Segment.ofColumn_first_of_final_run nonempty valid g length).1
  have rootBounds : (root.left, root.right) = (last.left, last.right) := by
    have mem := root.segmentMem
    rw [rootRun] at mem
    have only : last.segments = [(last.left,last.right)] := by
      simp only [Run.segments, Run.forward, Run.points, unmarked, List.map_nil,
        Run.left, Run.right, Nat.min_def, Nat.max_def]
      split <;> simp_all <;> omega
    rw [only] at mem
    exact List.mem_singleton.mp mem
  have under (s : Segment (pre ++ [last])) : s.Within root := by
    have ordered := List.all_eq_true.mp (ordered_of_check valid) s.run s.runMem
    have width := s.run.segment_lt ordered s.segmentMem
    obtain ⟨p,q⟩ := s.run.segment_endpoints_mem s.segmentMem
    have lo := (s.run.point_between_edges ordered p).1
    have hi := (s.run.point_between_edges ordered q).2
    have limits : s.height ≤ last.height ∧ last.left ≤ s.left ∧ s.right ≤ last.right := by
      rcases List.mem_append.mp s.runMem with older | atLast
      · have ⟨h,l,r⟩ := span s.run older
        exact ⟨h.le, l.trans lo, hi.trans r⟩
      · have same := List.mem_singleton.mp atLast
        have le : s.height ≤ last.height := by simp [Segment.height, same]
        rw [same] at lo hi
        exact ⟨le, lo, hi⟩
    have lower : s.height ≤ root.height := by simpa only [Segment.height, rootRun] using limits.1
    apply Within.of_overlap lower
    exact ⟨width.trans_le (limits.2.2.trans_eq (congrArg Prod.snd rootBounds).symm),
      ((congrArg Prod.fst rootBounds).trans_le limits.2.1).trans_lt width⟩
  obtain ⟨x,height,order,injective,stations,drawing⟩ := exists_indexed_drawing_of_check valid
  have checked : check (drawWord x height) = true := drawing.symm ▸ valid
  let seg := gapSegment order injective
  have mapped (p : Gap w) : cast (congrArg Segment drawing) (seg p) = Segment.ofColumn valid p := by
    have result := CeilingCut.cast_gapSegment_eq_ofColumn order injective valid drawing p
    simpa only [Fin.cast_eq_self] using result
  have foldUnder (p : Gap w) : (seg p).Within (seg g) := by
    have castWithin {left right : List Run} (eq : left = right) (a b : Segment left)
        (within : (cast (congrArg Segment eq) a).Within (cast (congrArg Segment eq) b)) :
        a.Within b := by subst right; exact within
    apply castWithin drawing
    rw [mapped p, mapped g]
    exact under _
  have maximal : (seg g).IsTop := by
    intro s within
    obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 s
    exact within.antisymm checked (foldUnder p)
  obtain ⟨blocks, top⟩ := exists_blocks first order injective stations checked
  let i := blocks.index g
  have rootEq : (topComponent checked (seg g)).val = seg g :=
    (maximal _ (within_topComponent checked (seg g))).symm
  have all (p : Gap w) : p ∈ blocks.columns i := by
    have within : (seg p).Within (topComponent checked (seg g)).val := by
      rw [rootEq]
      exact foldUnder p
    exact blocks.mem_columns.mpr (((top p g).mpr (topComponent_eq_of_within checked within)).symm)
  obtain ⟨result, encloses, _⟩ := orders first x height order injective stations checked blocks top i
  obtain ⟨layout, compare⟩ := result.order.complete all
  refine ⟨layout, fun p ne => ?_⟩
  have inside := encloses (all p) (all g) ne maximal
  exact ⟨(compare (all g) (all p)).mpr inside.1,(compare (all p) (all g)).mpr inside.2⟩

/-- Under component-order soundness for the one-letter extension,
an extreme diagram endpoint supplies exposed terminal stack walls. -/
theorem terminal_page_exposed_of_extreme_finish {pre : List Run} {r : Run}
    (first : Bool) (valid : check (pre ++ [r]) = true)
    (extreme : ∀ s ∈ pre, if r.forward then s.right < r.finish else r.finish < s.left)
    (orders : CheckedComponentOrders (RayDiagram.word (pre ++ [r]) ++ [.west])) :
    ∃ layout : TunnelWallOrder first (RayDiagram.word (pre ++ [r])).get, layout.TerminalPageExposed := by
  obtain ⟨before,last,checked,read,unmarked,span⟩ := check_append_spanning_west_of_extreme_finish valid extreme
  have nonempty : before ≠ [] := by
    rintro rfl
    have length := congrArg List.length read
    simp [RayDiagram.word, unmarked] at length
  have existsLayout := exists_enclosing_layout_of_spanning_final_run first nonempty checked unmarked span
    (read.symm ▸ orders)
  let w := RayDiagram.word (pre ++ [r])
  have transport (long : List Junction) (eq : long = w ++ [.west])
      (witness : ∃ layout : TunnelWallOrder first long.get, ∀ p ≠ Fin.last long.length,
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank (Fin.last long.length))) :
      ∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed := by
    subst long
    obtain ⟨layout, encloses⟩ := witness
    apply layout.exists_prefix_with_terminal_page (v := []) (j := .west)
    intro p bound
    have lastGap : Fin.last (w ++ [Junction.west]).length =
        (⟨w.length + 1, by simp⟩ : Fin ((w ++ [Junction.west]).length + 1)) := Fin.ext (by simp)
    rw [← lastGap]
    exact encloses p (fun eq => by
      have atLast := congrArg Fin.val eq
      simp at atLast
      omega)
  exact transport _ read existsLayout

/-- The component-order property on a word suffices for soundness of
the cached gluing search on that word. -/
theorem solveWordCached_sound_of_checkedComponentOrders {word : List Junction}
    (orders : CheckedComponentOrders word) (accepted : solveWordCached word = true) :
    FlatFoldable (Assignment.fromJunctions false word.get) := by
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram word).mp accepted
  obtain ⟨blocks, top⟩ := exists_blocks false order injective stations checked
  have components := orders false x height order injective stations checked blocks top
  choose result properties using components
  obtain ⟨layout, _⟩ := blocks.exists_layout_of_local_wall_orders injective result (by
    intro j k parity jCross kCross face
    exact (properties (blocks.index (rightTunnelColumn word j))).2 parity jCross kCross rfl face.symm)
  exact (flatFoldable_iff_tunnelWallOrder false word.get).mpr ⟨layout⟩

/-- Component orders certify the public decision procedure for
mountain–valley-labeled two-row maps. -/
theorem solveAssignment_sound_of_checkedComponentOrders
    (orders : ∀ word, CheckedComponentOrders word) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_iff_word.mpr (fun w => solveWordCached_sound_of_checkedComponentOrders (orders w))

end MapFolding.ComponentAssembly
