import MapFolding.FastSearch
import MapFolding.NenwsGluing
import MapFolding.Horn

/-! Run the gluing recurrence on the four rows in the guide. The theorem
`nenws_gluing` lifts this witness to the full table at opening 4. -/

open MapFolding MapFolding.GluingCandidate MapFolding.NenwsGluing

/-- The four rows in the guide force acceptance in every model, even
before considering the other candidates at opening 4. -/
example : HiddenTree.Horn.Entails (selectedOracles nenwsCandidates) .accept :=
  (HiddenTree.Horn.hasSolution_iff_entails_accept _).mp nenwsCandidates_checked

def main : IO Unit := do
  let mv := Assignment.fromJunctions false nenwsWord.get
  unless mv.junctions == some nenwsWord && checkStack mv nenwsRanking do
    throw <| IO.userError "The crease labels and layer order disagree."
  unless RayDiagram.word nenwsDiagram == nenwsWord && RayDiagram.check nenwsDiagram do
    throw <| IO.userError "The drawing failed its word or geometry check."
  let core := Preprocess.core nenwsWord
  let summary := Preprocess.scan core
  unless core == nenwsWord && summary.valley && !summary.adjacent do
    throw <| IO.userError "Expected NENWS to reach the gluing search."
  let counts := (List.finRange (core.length + 2)).map fun e => (Prepared.all core e).length
  IO.println s!"NENWS candidate counts by opening {counts}"
  unless nenwsCandidates.size == 4 && HiddenTree.solve (selectedOracles nenwsCandidates) do
    throw <| IO.userError "The four selected rows do not form a solution."
  IO.println "NENWS passes the stack, drawing and four-row gluing checks."

  -- With one column the full table is small enough to run both versions.
  for seam in [false, true] do
    let single : Assignment 1 := ⟨fun _ => seam, fun _ _ => false⟩
    let work := solveAssignmentWork single
    unless solveAssignment single && work.ret && solveAssignmentFast single &&
        work.time ≤ 4000000020 do
      throw <| IO.userError "One-column decision or cost bound failed."
    IO.println s!"One column, seam {seam}, full search accepted in {work.time} units."
