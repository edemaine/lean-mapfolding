-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridReduction
import MapFolding.ThreeRows.SeamImage

set_option autoImplicit true

/-! The reduction in the original three-row input model. -/
namespace ThreeRows
open Columns Stamps Encoding

variable {t l : Nat}

/-- Width of the MV assignment produced from a formula, reserving a test
for each of the two signs of every variable. -/
def ncols (φ : Formula t l) := columns (program φ)

/-- The output contains one Boolean per internal edge. -/
def reduce (φ : Formula t l) : ThreeRowOriginal.Assignment (ncols φ) :=
  assignment (program φ)

theorem size_bound (φ : Formula t l) :
    (10*t + 1 + 14*l) * (28 + 28*(3*t+l+1)) ≤ ncols φ ∧
    ncols φ ≤ (10*t + 1 + 14*l) * (28 + 30*(3*t+l+1)) :=
  column_bounds (program φ)

theorem positive_width (φ : Formula t l) : 0 < ncols φ :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (size_bound φ).1

/-- Correctness, for every formula. Neither the extraction of a strip
from a stack nor the lifting of a solution assumes any registration,
external order tests or bound on the allowed folds. -/
theorem three_row_reduction (φ : Formula t l) :
    Satisfiable φ ↔ ∃ below, ThreeRowOriginal.ValidStack (reduce φ) below :=
  (grid_reduction φ).trans (static_equivalence (program φ))

/-- Equivalently, use the repository's bounded-rank verifier. -/
theorem three_row_certificate (φ : Formula t l) :
    Satisfiable φ ↔ ∃ rank, ThreeRowOriginal.check (reduce φ) rank = true :=
  (three_row_reduction φ).trans (ThreeRowOriginal.exists_rank_iff_validStack _).symm

/-- Every order on the physical map transmits a feasible strip order
with prescribed parity at every row and column of every interior guard. -/
theorem seam_order {f : Transmission.Program} {o : Face f → Face f → Prop}
    (ok : ThreeRowOriginal.ValidStack (assignment f) o) :
    ∃ r, Transmission.FeasibleReading f r ∧ Seams.Carries f o r :=
  Seams.from_order (fun {_} h => Frames.atlas h) ok

/-- The transmitted permutations are exactly the feasible ones. -/
theorem seam_image (f : Transmission.Program) (r : Rank) :
    Transmission.FeasibleReading f r ↔
      ∃ o, ThreeRowOriginal.ValidStack (assignment f) o ∧ Seams.Carries f o r :=
  Seams.image (fun {_} h => Frames.atlas h) r

end ThreeRows
