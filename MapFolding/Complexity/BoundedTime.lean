import MapFolding.ThreeRows.FormulaTape
import MapFolding.Complexity.Triples
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Interpret the fixed expressions of the three-row proof on multi-tape
machines. Registers and loop indices are unary. The sparse variable names
stay binary inside the formula tape. -/

namespace ThreeRows.Bounded
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime MapFolding

def TapePoly : Prop := ∀ f : Nat,
  ComputableInPolyTime (fun p : Triples.Input × Nat × Nat × Nat =>
    formulaTape p.1 f p.2.1 p.2.2.1 p.2.2.2)
    (encProd Triples.encInput (encProd encUnary (encProd encUnary encUnary))) encUnary

private theorem sum_length (g : Nat → Nat) (n : Nat) :
    ((List.range n).flatMap fun i => List.replicate (g i) false).length = Columns.sums g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Columns.sums]

variable {X : Type} {enc : X ↪ List Bool}

private theorem op_poly (op : Op) {a b : X → Nat}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => op.act (a x) (b x)) enc encUnary := by
  cases op with
  | add => exact unary_add' ha hb
  | sub => exact unary_sub' ha hb
  | mul => exact unary_mul' ha hb
  | div => exact unary_div' ha hb
  | mod => exact unary_mod' ha hb
  | eq =>
    simpa [Op.act] using ite' (encMid := encUnary) (unary_beq ha hb) (const 1) (const 0)
  | lt =>
    simpa [Op.act] using ite' (encMid := encUnary) (unary_lt' ha hb) (const 1) (const 0)

theorem code_poly (ht : TapePoly) (c : Code) (d : Data X)
    (hs : ComputableInPolyTime d.src enc Triples.encInput)
    (hr : ∀ i, ComputableInPolyTime (fun x => d.reg x i) enc encUnary) :
    ComputableInPolyTime (fun x => c.val (d.state x)) enc encUnary := by
  induction c generalizing X with
  | lit n => exact const n
  | reg i => exact hr i
  | read f a b c ha hb hc =>
    exact (ht f).comp (hs.prod ((ha d hs hr).prod ((hb d hs hr).prod (hc d hs hr))))
  | op f a b ha hb => exact op_poly f (ha d hs hr) (hb d hs hr)
  | branch t a b ht' ha hb =>
    simpa only [Code.val, beq_iff_eq] using
      ite' (unary_beq (ht' d hs hr) (const 0)) (hb d hs hr) (ha d hs hr)
  | sum n body hn ih =>
    have hbody := ih d.more (hs.comp (fst enc encUnary)) (by
      intro i
      cases i with
      | zero => exact snd enc encUnary
      | succ i => exact (hr i).comp (fst enc encUnary))
    let g (x : X) (i : Nat) := body.val ((d.state x).push i)
    have h : ComputableInPolyTime (fun x =>
        (List.range (n.val (d.state x))).flatMap fun i => List.replicate (g x i) false)
        enc (encList encBool) :=
      flatMapWithInput (range.comp (hn d hs hr)) (replicate hbody (const false))
    simpa only [sum_length, Code.val, g] using length_list' h

theorem calc_poly (ht : TapePoly) (d : Data X)
    (hs : ComputableInPolyTime d.src enc Triples.encInput)
    (hr : ∀ i, ComputableInPolyTime (fun x => d.reg x i) enc encUnary)
    {u : X → Nat} (hu : Calc d.state u) : ComputableInPolyTime u enc encUnary := by
  obtain ⟨c, hc⟩ := hu
  rw [← funext hc]
  exact code_poly ht c d hs hr

end ThreeRows.Bounded
