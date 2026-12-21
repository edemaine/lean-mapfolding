import MapFolding.SeparatedCeilingStrips
import MapFolding.SublevelWallOrder

/-! Independently assemble all the strips below an uncovered ceiling. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelWallOrder TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool} {g : Gap word} {n : Nat}

theorem exists_lower_order_of_uncovered_strips
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    (strips : SeparatedCeilingStrips order injective g n)
    (parity : ∀ A : CeilingContact (gapSegment order injective g), A.val.val.ofBelowHeight.SpanSidesOpposite)
    (sublevels : ∀ A : CeilingContact (gapSegment order injective g),
      SublevelWallOrder order injective first A.val.val.ofBelowHeight)
    (portSide : ∀ i {j p t}, ¬ RetainedCut (strictLowerColumns order injective g) j →
      GapIncident p j → (strips.chain i).Owns t p →
      (∃ k : Fin (strips.contacts i), ((strips.chain i).ray k).val.val % 2 = j.val % 2) →
      ((strips.chain i).NeedsStart ∧ t = 0 ∧ j.val % 2 = ((strips.chain i).phase + 1) % 2) ∨
      ((strips.chain i).NeedsFinish ∧ t = Fin.last (strips.contacts i) ∧
        j.val % 2 = ((strips.chain i).phase + strips.contacts i) % 2)) :
    ∃ walls : PartialWallOrder first word.get (strictLowerColumns order injective g),
      (∀ {p q}, p ∈ strictLowerColumns order injective g → q ∈ strictLowerColumns order injective g →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q)) ∧
      (∀ {j p}, ¬ RetainedCut (strictLowerColumns order injective g) j → GapIncident p j →
        p ∈ strictLowerColumns order injective g → ∀ a, walls.Exposed (j.val % 2) (a, p)) ∧
      ∀ A : CeilingContact (gapSegment order injective g),
        SameComparisons (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight)
          walls.coord (sublevels A).walls.coord := by
  classical
  let lower := strictLowerColumns order injective g
  let parts (i) := (strips.chain i).lowerColumns
  obtain ⟨index, member, overlap, separate⟩ := strips.partition checked
  have localOrders (i) : ∃ layout : PartialWallOrder first word.get (parts i),
      (∀ {p q}, p ∈ parts i → q ∈ parts i → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval layout.coord p) (coordinateInterval layout.coord q)) ∧
      (∀ {j p}, ¬ RetainedCut (parts i) j → GapIncident p j → p ∈ parts i →
        ∀ a, layout.Exposed (j.val % 2) (a, p)) ∧
      ∀ t, SameComparisons (sublevelColumns (order := order) (injective := injective)
        ((strips.chain i).component t).val.val.ofBelowHeight)
        layout.coord (sublevels ((strips.chain i).component t)).walls.coord := by
    let chain := strips.chain i
    let opposite := chain.opposite_contacts_of_child_span_parity (fun t => parity (chain.component t))
    let partition := chain.partition first stations checked opposite
    have children (t) : ∃ child : partition.ChildOrder height t,
        child.order.coord = (sublevels (chain.component t)).walls.coord :=
      (sublevels (chain.component t)).toChildOrder partition t
        (fun _ => chain.mem_partition_part stations checked opposite)
    choose orderAt coords using children
    obtain ⟨layout, nested, compare, left, right, inherit⟩ :=
      chain.exists_lower_wall_order_of_end_order stations checked
        (chain.exists_order_of_uncovered first uncovered) opposite orderAt
    refine ⟨layout, nested, ?_, ?_⟩
    · intro j p leaves inc pm a
      have indexP := (member i p).mp pm
      have globalLeaves : ¬ RetainedCut lower j := by
        intro kept
        have same := separate j kept
        have side : index j.castSucc = i ∧ index j.succ = i := by
          rcases inc with rfl | rfl
          · exact ⟨indexP.2, same.symm.trans indexP.2⟩
          · exact ⟨same.trans indexP.2, indexP.2⟩
        exact leaves ⟨(member i _).mpr ⟨kept.1, side.1⟩, (member i _).mpr ⟨kept.2, side.2⟩⟩
      obtain ⟨t, owns⟩ := chain.mem_lowerColumns.mp pm
      have exposed (u) (own : chain.Owns u p) : (orderAt u).order.Exposed (j.val % 2) (a, p) :=
        (orderAt u).exposed j
          (fun kept => leaves ⟨(partition.mem_part.mp kept.1).1, (partition.mem_part.mp kept.2).1⟩)
          ((chain.mem_partition_part stations checked opposite).mpr own) inc a
      by_cases used : ∃ k : Fin (strips.contacts i), ((strips.chain i).ray k).val.val % 2 = j.val % 2
      swap
      · exact inherit t owns (j.val % 2) (exposed t owns) (fun k side => used ⟨k, side⟩)
      rcases portSide i globalLeaves inc owns used with ⟨need, rfl, side⟩ | ⟨need, rfl, side⟩
      · rw [side]
        exact left need owns (side ▸ exposed 0 owns)
      · rw [side]
        exact right need owns (side ▸ exposed _ owns)
    · intro t p q pm qm
      rw [← coords t]
      exact compare t ((chain.mem_partition_part stations checked opposite).mpr (mem_sublevelColumns.mp pm))
        ((chain.mem_partition_part stations checked opposite).mpr (mem_sublevelColumns.mp qm))
  choose orders contains exposed compare using localOrders
  obtain ⟨walls, nested, transfer, free⟩ :=
    assemble_separated_strips order injective index parts member (fun {_ _} => overlap) separate orders
      (fun i {_ _} => contains i) (fun i j leaves {_} mem inc => exposed i leaves inc mem)
  refine ⟨walls, nested, ?_, ?_⟩
  · intro j p leaves inc pm a
    have memberPart := (member (index p) p).mpr ⟨pm, rfl⟩
    have leavesPart : ¬ RetainedCut (parts (index p)) j := fun kept =>
      leaves ⟨((member _ _).mp kept.1).1, ((member _ _).mp kept.2).1⟩
    exact free (index p) memberPart _ (exposed (index p) leavesPart inc memberPart a)
  · intro A p q pm qm
    obtain ⟨i, t, rfl⟩ := strips.covers A
    have memberP := (strips.chain i).mem_lowerColumns.mpr ⟨t, mem_sublevelColumns.mp pm⟩
    have memberQ := (strips.chain i).mem_lowerColumns.mpr ⟨t, mem_sublevelColumns.mp qm⟩
    exact (transfer i memberP memberQ).trans (compare i t pm qm)

end MapFolding.ComponentAssembly
