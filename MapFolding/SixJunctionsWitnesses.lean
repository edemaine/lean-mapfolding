import MapFolding.FiveJunctions
import MapFolding.PeakStack
import MapFolding.RayReflection
import MapFolding.SixJunctionsClassify

/-! Positive folding and ray-diagram witnesses for six-junction valley cores. -/

namespace MapFolding.GluingCandidate

open List

namespace SixJunctionsInternal

private structure FoldingWitness where
  walls : Array (Nat × Nat)
  runs : List RayDiagram.Run

private def FoldingWitness.word (w : FoldingWitness) : List Junction :=
  RayDiagram.word w.runs

private def FoldingWitness.stack (w : FoldingWitness) : Ranking (w.word.length + 1) :=
  rankingOfWallPairs w.word.get (fun i => w.walls[i.val]?.getD (0, 0))

private def FoldingWitness.checked (w : FoldingWitness) : Bool :=
  RayDiagram.check w.runs && checkStack (Assignment.fromJunctions false w.word.get) w.stack

-- One representative under traversal reversal and exchanging north and south.
private def witnesses1 : List FoldingWitness := [
  -- NEENWN
  ⟨#[(5, 6), (7, 12), (8, 11), (9, 10), (1, 2), (0, 3), (4, 13)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 7, 0, [(6, .north)]⟩, ⟨7, 0, 3, [(1, .north)]⟩]⟩,
  -- NEENWS
  ⟨#[(5, 6), (7, 12), (8, 11), (9, 10), (3, 4), (2, 13), (0, 1)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 7, 0, [(6, .north)]⟩, ⟨7, 0, 3, [(1, .south)]⟩]⟩,
  -- NEESWN
  ⟨#[(1, 2), (3, 8), (4, 7), (5, 6), (9, 10), (0, 11), (12, 13)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 7, 0, [(6, .south)]⟩, ⟨7, 0, 3, [(1, .north)]⟩]⟩,
  -- NEESWS
  ⟨#[(0, 1), (2, 13), (3, 12), (5, 6), (9, 10), (8, 11), (4, 7)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 7, 0, [(6, .south)]⟩, ⟨7, 0, 3, [(1, .south)]⟩]⟩,
  -- NEEWEN
  ⟨#[(5, 6), (7, 12), (8, 11), (9, 10), (0, 13), (3, 4), (1, 2)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 4, []⟩, ⟨0, 2, 3, [(1, .north)]⟩]⟩,
  -- NEEWES
  ⟨#[(4, 5), (7, 12), (8, 11), (9, 10), (0, 13), (1, 2), (3, 6)],
    [⟨2, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 4, []⟩, ⟨0, 3, 3, [(1, .south)]⟩]⟩,
  -- NEEWNN
  ⟨#[(4, 5), (6, 11), (7, 10), (8, 9), (3, 12), (0, 1), (2, 13)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 3, [(2, .north), (1, .north)]⟩]⟩]

private def witnesses2 : List FoldingWitness := [
  -- NEEWNS
  ⟨#[(5, 6), (7, 12), (8, 11), (9, 10), (4, 13), (2, 3), (0, 1)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 3, [(2, .north), (1, .south)]⟩]⟩,
  -- NEEWSN
  ⟨#[(1, 2), (3, 8), (4, 7), (5, 6), (0, 9), (10, 11), (12, 13)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 3, [(2, .south), (1, .north)]⟩]⟩,
  -- NEEWSS
  ⟨#[(2, 3), (4, 9), (5, 8), (6, 7), (1, 10), (12, 13), (0, 11)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 3, [(2, .south), (1, .south)]⟩]⟩,
  -- NEEWWN
  ⟨#[(4, 5), (6, 11), (7, 10), (8, 9), (3, 12), (2, 13), (0, 1)],
    [⟨0, 3, 2, [(1, .north)]⟩, ⟨3, 2, 1, []⟩, ⟨2, 5, 0, []⟩, ⟨5, 4, 3, []⟩, ⟨4, 7, 4, [(6, .north)]⟩]⟩,
  -- NEEWWS
  ⟨#[(0, 1), (2, 13), (3, 12), (6, 7), (5, 8), (4, 9), (10, 11)],
    [⟨0, 3, 2, [(1, .north)]⟩, ⟨3, 2, 1, []⟩, ⟨2, 5, 0, []⟩, ⟨5, 4, 3, []⟩, ⟨4, 7, 4, [(6, .south)]⟩]⟩,
  -- NENNWN
  ⟨#[(3, 6), (7, 10), (8, 9), (4, 5), (11, 12), (2, 13), (0, 1)],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .north)]⟩, ⟨0, 6, 2, [(5, .north)]⟩]⟩,
  -- NENNWS
  ⟨#[(1, 4), (5, 8), (6, 7), (2, 3), (9, 10), (0, 11), (12, 13)],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .north)]⟩, ⟨0, 6, 2, [(5, .south)]⟩]⟩]

private def witnesses3 : List FoldingWitness := [
  -- NENSWN
  ⟨#[(5, 8), (9, 12), (10, 11), (6, 7), (3, 4), (2, 13), (0, 1)],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .south)]⟩, ⟨0, 6, 2, [(5, .north)]⟩]⟩,
  -- NENSWS
  ⟨#[(5, 8), (9, 12), (10, 11), (6, 7), (1, 2), (0, 3), (4, 13)],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .south)]⟩, ⟨0, 6, 2, [(5, .south)]⟩]⟩,
  -- NENWEN
  ⟨#[(3, 8), (9, 12), (10, 11), (6, 7), (0, 13), (1, 2), (4, 5)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 3, []⟩, ⟨6, 4, 2, [(5, .north)]⟩]⟩,
  -- NENWES
  ⟨#[(5, 8), (9, 12), (10, 11), (6, 7), (0, 13), (3, 4), (1, 2)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 3, []⟩, ⟨6, 4, 2, [(5, .south)]⟩]⟩,
  -- NENWNN
  ⟨#[(1, 6), (9, 12), (10, 11), (2, 5), (0, 7), (8, 13), (3, 4)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 2, [(4, .north), (5, .north)]⟩]⟩,
  -- NENWNS
  ⟨#[(1, 4), (5, 8), (6, 7), (2, 3), (0, 9), (10, 11), (12, 13)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 2, [(4, .north), (5, .south)]⟩]⟩,
  -- NENWSN
  ⟨#[(5, 8), (9, 12), (10, 11), (6, 7), (4, 13), (2, 3), (0, 1)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 2, [(4, .south), (5, .north)]⟩]⟩]

private def witnesses4 : List FoldingWitness := [
  -- NENWSS
  ⟨#[(4, 7), (8, 11), (9, 10), (5, 6), (3, 12), (0, 1), (2, 13)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 2, [(4, .south), (5, .south)]⟩]⟩,
  -- NEWWEN
  ⟨#[(1, 2), (4, 13), (7, 10), (6, 11), (5, 12), (8, 9), (0, 3)],
    [⟨0, 5, 4, [(1, .north)]⟩, ⟨5, 3, 1, []⟩, ⟨3, 4, 2, []⟩, ⟨4, 2, 3, []⟩, ⟨2, 7, 0, [(6, .north)]⟩]⟩,
  -- NEWWES
  ⟨#[(0, 1), (2, 13), (9, 10), (8, 11), (3, 12), (4, 5), (6, 7)],
    [⟨0, 5, 4, [(1, .north)]⟩, ⟨5, 3, 1, []⟩, ⟨3, 4, 2, []⟩, ⟨4, 2, 3, []⟩, ⟨2, 7, 0, [(6, .south)]⟩]⟩,
  -- NEWWNN
  ⟨#[(0, 5), (6, 13), (9, 10), (8, 11), (7, 12), (1, 2), (3, 4)],
    [⟨0, 7, 3, [(1, .north)]⟩, ⟨7, 5, 0, []⟩, ⟨5, 6, 1, []⟩, ⟨6, 2, 2, [(4, .north), (3, .north)]⟩]⟩,
  -- NEWWNS
  ⟨#[(0, 5), (6, 13), (9, 10), (8, 11), (7, 12), (3, 4), (1, 2)],
    [⟨0, 7, 3, [(1, .north)]⟩, ⟨7, 5, 0, []⟩, ⟨5, 6, 1, []⟩, ⟨6, 2, 2, [(4, .north), (3, .south)]⟩]⟩,
  -- NEWWSN
  ⟨#[(0, 1), (2, 13), (5, 6), (4, 7), (3, 8), (9, 10), (11, 12)],
    [⟨0, 7, 3, [(1, .north)]⟩, ⟨7, 5, 0, []⟩, ⟨5, 6, 1, []⟩, ⟨6, 2, 2, [(4, .south), (3, .north)]⟩]⟩,
  -- NEWWSS
  ⟨#[(0, 1), (2, 13), (5, 6), (4, 9), (3, 10), (11, 12), (7, 8)],
    [⟨0, 7, 3, [(1, .north)]⟩, ⟨7, 5, 0, []⟩, ⟨5, 6, 1, []⟩, ⟨6, 2, 2, [(4, .south), (3, .south)]⟩]⟩]

private def witnesses : List FoldingWitness :=
  witnesses1 ++ witnesses2 ++ witnesses3 ++ witnesses4

private theorem positiveBaseWords_eq : witnesses.map FoldingWitness.word = positiveBaseWords := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem witnesses1_checked : witnesses1.all FoldingWitness.checked = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem witnesses2_checked : witnesses2.all FoldingWitness.checked = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem witnesses3_checked : witnesses3.all FoldingWitness.checked = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem witnesses4_checked : witnesses4.all FoldingWitness.checked = true := by decide +kernel

private theorem witnesses_checked : witnesses.all FoldingWitness.checked = true := by
  simp only [witnesses, List.all_append, witnesses1_checked, witnesses2_checked,
    witnesses3_checked, witnesses4_checked, Bool.and_self]

private theorem base_witness_correct {c : FoldingWitness} (mem : c ∈ witnesses) :
    solveWordCached c.word = true ∧ FlatFoldable (Assignment.fromJunctions false c.word.get) := by
  obtain ⟨diagram, stack⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp witnesses_checked c mem)
  exact ⟨(AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨c.runs, rfl, diagram⟩,
    ⟨c.stack, (checkStack_iff _ _).mp stack⟩⟩

theorem witness_correct {w : List Junction} (mem : w ∈ positives) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions false w.get) := by
  have mem' : w ∈ witnesses.map FoldingWitness.word ++
      witnesses.map (reflectWord ∘ FoldingWitness.word) := by
    simpa only [positives, ← positiveBaseWords_eq, List.map_map] using mem
  rcases List.mem_append.mp mem' with direct | reflected
  · obtain ⟨c, inTable, rfl⟩ := List.mem_map.mp direct
    exact base_witness_correct inTable
  · obtain ⟨c, inTable, rfl⟩ := List.mem_map.mp reflected
    obtain ⟨accepted, folded⟩ := base_witness_correct inTable
    exact ⟨(solveWordCached_reflectWord c.word).trans accepted,
      (flatFoldable_iff_reflectWord false c.word).mp folded⟩

end SixJunctionsInternal

end MapFolding.GluingCandidate
