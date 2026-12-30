-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.TransferEast
import MapFolding.ThreeRows.TransferWest
import MapFolding.ThreeRows.Endpoints

set_option autoImplicit true

namespace ThreeRows.Transmission

theorem all_moves : AllMoves := by
  intro d e
  cases d <;> cases e
  · exact ⟨no_eastXX,no_westXX⟩
  · exact ⟨no_eastXY,no_westXY⟩
  · exact ⟨no_eastXZ,no_westXZ⟩
  · exact ⟨no_eastYX,no_westYX⟩
  · exact ⟨no_eastYY,no_westYY⟩
  · exact ⟨no_eastYZ,no_westYZ⟩
  · exact ⟨no_eastZX,no_westZX⟩
  · exact ⟨no_eastZY,no_westZY⟩
  · exact ⟨no_eastZZ,no_westZZ⟩

/-- The ranks in the finite window restrictions and the two sets of end
paths suffice to recover a valid strip order, for any number of passes
and tests. Atlas imposes the raw hinges but no registration hypotheses. -/
theorem project_order {f : Program} {a : Readings} (h : Atlas f a) (B : Boundary f a) :
    FeasibleReading f (read a) :=
  project h B all_moves

end ThreeRows.Transmission
