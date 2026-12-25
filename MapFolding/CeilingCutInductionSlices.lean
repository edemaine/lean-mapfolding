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

end CeilingCut

end MapFolding.ComponentAssembly
