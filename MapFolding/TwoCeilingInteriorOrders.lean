import MapFolding.TwoCeilingExteriorData

/-! Overlap nesting and port exposure survive the transport of the
clipped interior order to its original interval. -/

namespace MapFolding.RayDiagram.TurnShortcutWords

open ComponentAssembly GluingCandidate DiagramSeparator TunnelInsertion StackAssembly

private theorem gap_span {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (p : Gap w) :
    min (x p.castSucc) (x p.succ) = x (gapLeft w p) ∧
      max (x p.castSucc) (x p.succ) = x (gapRight w p) := by
  have width := order.gaps p
  cases dir : goingRight w p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at width ⊢ <;> omega

/-- The selected caps supply exposure on the page opposite the
incident interior links. -/
def InteriorPortsExposed {w short : List Junction} (shape : TurnShortcutWords w short)
    (caps : ReturnCaps) {first : Bool}
    (out : PartialWallOrder first w.get shape.interiorInterval.columns) : Prop :=
  ∀ tag : Bool,
    (caps ≠ .none → out.Exposed ((shape.before.length + 1) % 2) (tag, shape.leftPort)) ∧
    (caps = .both → out.Exposed ((shape.before.length + 1) % 2) (tag, shape.rightPort))

/-- Transfer nesting from the clipped interior to the original columns.
When the local order exposes its endpoints, this preserves exposure. -/
theorem exists_transferred_interior_order
    {w short : List Junction} {full inside : List Run} (shape : TurnShortcutWords w short)
    (core : word inside = shape.excursion) (lo hi : Nat)
    (data : ∀ p : Gap (word inside),
      (columnData inside)[p.val]? =
        ((columnData full)[shape.before.length + p.val]?).map (clipColumnDatum lo hi))
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (drawing : WordDrawingOrder x h) (drawn : drawWord x h = full)
    (ordered : inside.all Run.wellOrdered = true)
    {caps : ReturnCaps}
    (orders : ∀ phase : Bool,
      ∃ (nonempty : inside ≠ []) (layout : TunnelWallOrder phase (word inside).get),
        caps.Exposes layout ∧ RespectsTraversalNesting layout nonempty)
    (first : Bool) :
    ∃ out : PartialWallOrder first w.get shape.interiorInterval.columns,
      (∀ p : Wall w.length, p.2 ∈ shape.interiorInterval.columns → out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q : Gap w, p ∈ shape.interiorInterval.columns → q ∈ shape.interiorInterval.columns →
        h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      shape.InteriorPortsExposed caps out := by
  let v := word inside
  have len : v.length = shape.excursion.length := congrArg List.length core
  let interval : JunctionInterval w.length v.length :=
    ⟨shape.before.length, by rw [len]; exact shape.interiorInterval.fits⟩
  have sameColumns : interval.columns = shape.interiorInterval.columns := by
    ext p
    rw [JunctionInterval.mem_columns, JunctionInterval.mem_columns]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.cast (congrArg (· + 1) len), Fin.ext rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.cast (congrArg (· + 1) len.symm), Fin.ext rfl⟩
  have letters : interval.letters w.get = v.get := by
    funext j
    let k := interval.junction j
    have index : k.val = shape.before.length + j.val := rfl
    have read := congrArg (fun ws : List Junction => ws[k.val]?) shape.originalRead
    rw [← core, List.append_assoc, List.getElem?_append_right (by omega : shape.before.length ≤ k.val),
      show k.val - shape.before.length = j.val by omega, List.getElem?_append_left j.isLt,
      List.getElem?_eq_getElem k.isLt, List.getElem?_eq_getElem j.isLt, Option.some.injEq] at read
    exact read
  let phase := tunnelPhase first w.get (interval.gap 0)
  obtain ⟨nonempty, base, exposed, nesting⟩ := orders phase
  let localSeg := Segment.ofTraversal nonempty
  let clamp (u : Nat) := min hi (max lo u)
  have localData (p : Gap v) :
      (localSeg p).height = h (gapRun w (interval.gap p)) ∧
      (localSeg p).traversalEndpoints.1 = clamp (x (interval.gap p).castSucc) ∧
      (localSeg p).traversalEndpoints.2 = clamp (x (interval.gap p).succ) := by
    have same := data p
    have atIndex : (interval.gap p).val = shape.before.length + p.val := rfl
    have old := congrArg (fun rs => (columnData rs)[(interval.gap p).val]?) drawn
    rw [← atIndex, ← old, columnDataAtGap drawing] at same
    unfold columnData at same
    simp only [Segment.height, Segment.all_traversalData] at same
    change (inside.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·)))[p.val]? = _ at same
    rw [Segment.traversalData_atColumn nonempty p] at same
    have equal := Prod.mk.inj (Option.some.inj same)
    exact ⟨equal.1, congrArg Prod.fst equal.2, congrArg Prod.snd equal.2⟩
  have span (p : Gap v) :
      (localSeg p).left = clamp (x (gapLeft w (interval.gap p))) ∧
      (localSeg p).right = clamp (x (gapRight w (interval.gap p))) := by
    obtain ⟨oldLeft, oldRight⟩ := gap_span drawing (interval.gap p)
    obtain ⟨newLeft, newRight⟩ := Segment.traversalEndpoints_extrema_of_ordered ordered (localSeg p)
    obtain ⟨_, left, right⟩ := localData p
    rw [← oldLeft, ← oldRight, ← newLeft, ← newRight, left, right]
    unfold clamp
    constructor <;> omega
  have clippedNest (p q : Gap v) (lt : h (gapRun w (interval.gap p)) < h (gapRun w (interval.gap q)))
      (ov : GapOverlap x (interval.gap p) (interval.gap q)) :
      InsideTunnel (wallInterval base.wallRank p) (wallInterval base.wallRank q) := by
    have pWidth := (localSeg p).run.segment_lt
      (List.all_eq_true.mp ordered _ (localSeg p).runMem) (localSeg p).segmentMem
    have qWidth := (localSeg q).run.segment_lt
      (List.all_eq_true.mp ordered _ (localSeg q).runMem) (localSeg q).segmentMem
    have pSpan := span p
    have qSpan := span q
    apply nesting p q (by rwa [(localData p).1, (localData q).1])
    change (localSeg p).left < (localSeg q).right ∧ (localSeg q).left < (localSeg p).right
    have firstWidth : (localSeg p).left < (localSeg p).right := pWidth
    have lastWidth : (localSeg q).left < (localSeg q).right := qWidth
    rw [pSpan.1, pSpan.2] at firstWidth
    rw [qSpan.1, qSpan.2] at lastWidth
    rw [pSpan.1, pSpan.2, qSpan.1, qSpan.2]
    unfold GapOverlap at ov
    dsimp only [clamp] at firstWidth lastWidth ⊢
    omega
  obtain ⟨layout, exposed, localNest⟩ :
      ∃ layout : TunnelWallOrder phase (interval.letters w.get),
        caps.Exposes layout ∧
        ∀ p q : Gap v,
          h (gapRun w (interval.gap p)) < h (gapRun w (interval.gap q)) →
          GapOverlap x (interval.gap p) (interval.gap q) →
          InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q) := by
    rw [letters]
    exact ⟨base, exposed, clippedNest⟩
  let piece := PartialWallOrder.restrict layout Finset.univ
  obtain ⟨out, coords, free⟩ := interval.exists_transferred_partial_wall_order_for_side piece
  change ∃ out : PartialWallOrder first w.get shape.interiorInterval.columns, _
  unfold InteriorPortsExposed
  rw [← sameColumns]
  refine ⟨out, ?_, ?_, ?_⟩
  · rintro ⟨tag, p⟩ kept
    obtain ⟨q, rfl⟩ := interval.mem_columns.mp kept
    change out.coord (interval.wall (tag, q)) < _
    rw [coords _ (Finset.mem_univ _)]
    change (layout.wallRank (tag, q)).val < 2 * (w.length + 1)
    have top := (layout.wallRank (tag, q)).isLt
    have fits := interval.fits
    omega
  · intro p q pm qm lt ov
    obtain ⟨i, rfl⟩ := interval.mem_columns.mp pm
    obtain ⟨j, rfl⟩ := interval.mem_columns.mp qm
    unfold coordinateInterval
    change InsideTunnel (out.coord (interval.wall (false, i)), out.coord (interval.wall (true, i)))
      (out.coord (interval.wall (false, j)), out.coord (interval.wall (true, j)))
    simp only [coords _ (Finset.mem_univ _)]
    exact localNest i j lt ov
  · intro tag
    have odd : v.length % 2 = 1 := len ▸ shape.oddLength
    have left : interval.gap 0 = shape.leftPort := Fin.ext rfl
    have right : interval.gap (Fin.last v.length) = shape.rightPort :=
      Fin.ext (congrArg (shape.before.length + ·) len)
    constructor
    · intro cappedInterior
      have startFree : piece.Exposed (1 % 2) (tag, 0) := fun j _ page b => exposed.1 cappedInterior j page tag b
      have start := free 1 (tag, 0) (Finset.mem_univ _) startFree
      change out.Exposed ((shape.before.length + 1) % 2) (tag, interval.gap 0) at start
      rwa [left] at start
    · intro cappedInterior
      have endFree : piece.Exposed (1 % 2) (tag, Fin.last v.length) :=
        fun j _ page b => exposed.2 cappedInterior j (by rw [odd]; exact page) tag b
      have finish := free 1 (tag, Fin.last v.length) (Finset.mem_univ _) endFree
      change out.Exposed ((shape.before.length + 1) % 2) (tag, interval.gap (Fin.last v.length)) at finish
      rwa [right] at finish

/-- An exposed interior order for the clipped columns lifts their
height-ordered overlaps and their exposed ports to the original word. -/
theorem exists_interior_order_of_clipped_data
    {w short : List Junction} {full inside : List Run} (shape : TurnShortcutWords w short)
    (core : word inside = shape.excursion) (lo hi : Nat)
    (data : ∀ p : Gap (word inside),
      (columnData inside)[p.val]? =
        ((columnData full)[shape.before.length + p.val]?).map (clipColumnDatum lo hi))
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (drawing : WordDrawingOrder x h) (drawn : drawWord x h = full)
    (ordered : inside.all Run.wellOrdered = true)
    (orders : ∀ phase : Bool,
      ∃ (nonempty : inside ≠ []) (layout : TunnelWallOrder phase (word inside).get),
        layout.InitialPageExposed ∧ layout.TerminalPageExposed ∧ RespectsTraversalNesting layout nonempty)
    (first : Bool) :
    ∃ out : PartialWallOrder first w.get shape.interiorInterval.columns,
      (∀ p : Wall w.length, p.2 ∈ shape.interiorInterval.columns → out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q : Gap w, p ∈ shape.interiorInterval.columns → q ∈ shape.interiorInterval.columns →
        h (gapRun w p) < h (gapRun w q) → GapOverlap x p q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ tag : Bool, out.Exposed ((shape.before.length + 1) % 2) (tag, shape.leftPort) ∧
        out.Exposed ((shape.before.length + 1) % 2) (tag, shape.rightPort) := by
  obtain ⟨out, bounded, nested, exposed⟩ :=
    shape.exists_transferred_interior_order core lo hi data drawing drawn ordered
      (caps := .both) (fun phase => by
        obtain ⟨ne, ordered, initial, terminal, nesting⟩ := orders phase
        exact ⟨ne, ordered, ⟨fun _ => initial, fun _ => terminal⟩, nesting⟩) first
  exact ⟨out, bounded, nested, fun tag => ⟨(exposed tag).1 (by decide), (exposed tag).2 rfl⟩⟩

end MapFolding.RayDiagram.TurnShortcutWords
