import MapFolding.Common.ThreeRows
import MapFolding.Complexity.BoundedTime
import MapFolding.Complexity.TapeTime
import MapFolding.ThreeRows.UniformReduction
import MapFolding.Common.Write
import MapFolding.Complexity.Hardness

/-! Transfer the three-row construction to the shared rectangular encoding.
We use the uniform expressions for width and individual labels, so the
printer writes our row-major layout directly. -/

namespace ThreeRows.Bounded
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime MapFolding
open ThreeRows.Source ThreeRows.Physical

private def ctx : Data Triples.Input := ⟨id, fun _ _ => 0⟩

private theorem width_poly (ht : TapePoly) :
    ComputableInPolyTime (fun s : Triples.Input => ncols (rename s)) Triples.encInput encUnary :=
  calc_poly ht ctx id' (fun _ => const 0) ctx.ncols

private theorem labels_poly (ht : TapePoly) (len : Triples.Input → Nat)
    (hlen : ComputableInPolyTime len Triples.encInput encUnary)
    (bit : Triples.Input → Nat → Bool)
    (hb : Test ctx.more.state (fun p => bit p.1 p.2 = true)) :
    ComputableInPolyTime (fun s => (List.range (len s)).map (bit s))
      Triples.encInput (encList encBool) := by
  have hr : ∀ i, ComputableInPolyTime (fun p => ctx.more.reg p i)
      (encProd Triples.encInput encUnary) encUnary := by
    intro i
    cases i with
    | zero => exact snd _ _
    | succ i => exact const 0
  have h := calc_poly ht ctx.more (fst Triples.encInput encUnary) hr hb
  have hbit : ComputableInPolyTime (fun p : Triples.Input × Nat => bit p.1 p.2)
      (encProd Triples.encInput encUnary) encBool := by
    apply (unary_beq h (const 1)).of_enc_eq
    intro p
    apply congrArg encBool
    apply Bool.eq_iff_iff.mpr
    simp
  exact mapWith hbit id' (range.comp hlen)

/-- Compile literal triples to a width and the complete list of crease labels. -/
def grid (s : Triples.Input) : Common.Input :=
  Common.writeGrid (Common.ofThreeRows (reduce (rename s)))

theorem grid_correct (s : Triples.Input) : Triples.satisfiable s ↔ Common.language 3 (grid s) := by
  rw [grid, Common.language_writeGrid (by decide) (positive_width (rename s)),
    ← Common.threeRows_iff, ← three_row_reduction]
  exact rename_iff s

theorem grid_poly :
    ComputableInPolyTime grid Triples.encInput Common.encInput := by
  have ht : TapePoly := formulaTape_poly
  let n (s : Triples.Input) := ncols (rename s)
  let a (s : Triples.Input) := reduce (rename s)
  have j := Calc.index ctx.state
  have w := ctx.ncols.up
  have v := w.sub (Calc.k _ 1)
  have hs := labels_poly ht (fun s => 2 * n s) (unary_mul' (const 2) (width_poly ht))
    (fun s k => southBit (a s) (k / n s) (k % n s))
    (ctx.more.southBit (j.div w) (j.mod w))
  have he := labels_poly ht (fun s => 3 * (n s - 1))
    (unary_mul' (const 3) (unary_sub' (width_poly ht) (const 1)))
    (fun s k => eastBit (a s) (k / (n s - 1)) (k % (n s - 1)))
    (ctx.more.eastBit (j.div v) (j.mod v))
  apply ((width_poly ht).prod ((listAppend encBool).comp (hs.prod he))).of_enc_eq
  intro s
  apply congrArg Common.encInput
  exact Common.writeGrid_eq_range (Common.ofThreeRows (a s)) (southBit (a s)) (eastBit (a s))
    (by intro i k; rw [southBit, dite_eq_left ⟨i.isLt, k.isLt⟩]; rfl)
    (by intro i k; rw [eastBit, dite_eq_left ⟨i.isLt, k.isLt⟩]; rfl)

/-- Fixed-height assigned map folding is NP-complete from height three on. -/
theorem mapFolding_npComplete {m : Nat} (hm : 3 ≤ m) :
    NPComplete Common.encInput {x | Common.language m x} :=
  Common.npComplete_of_triples hm grid grid_correct grid_poly

end ThreeRows.Bounded
