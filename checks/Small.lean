import MapFolding.FastCost

open MapFolding MapFolding.GluingCandidate

/-- Low bits give the seam from left to right. The remaining bits give
the vertical creases in the upper row and then in the lower row. -/
def assignmentOfBits (n bits : Nat) : Assignment (n + 1) :=
  ⟨fun j => bits.testBit j.val, fun i j => bits.testBit (n + 1 + i.val * n + j.val)⟩

/-- Write the accepted assignments to stdout for comparison with the
independent enumeration of stacks in check_small.py. -/
def main : IO Unit := do
  for n in [:5] do
    let mut count := 0
    let mut maxCost := 0
    for code in [:(2 ^ (3 * n + 1) : Nat)] do
      let a := assignmentOfBits n code
      let b := solveAssignmentFast a
      let work := solveAssignmentFastWork a
      unless work.ret == b && work.time ≤ 65 * n + 12 do
        throw <| IO.userError s!"mismatch for n={n}, assignment={code}"
      maxCost := max maxCost work.time
      if b then
        IO.println s!"{n + 1} {code}"
        count := count + 1
    IO.eprintln s!"{n + 1} columns: {count} accepted, max {maxCost} units"
