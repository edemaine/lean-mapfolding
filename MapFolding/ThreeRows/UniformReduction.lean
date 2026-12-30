-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.BoundedDirection
import MapFolding.ThreeRows.ThreeRowReduction

set_option autoImplicit true

/-! Bounded expressions for individual crease labels. The multitape
reduction in MapFolding.Complexity.ThreeRowTime uses them directly. -/
namespace ThreeRows.Bounded
open Source Encoding Transmission Columns Lift Physical

def localMountain (f : Program) (r c r' c' p : Nat) :=
  ((r+c)%2 == 0) == direction f (localCell f r c) (localCell f r' c') p

variable {X : Type} (d : Data X) {r c r' c' p : X → Nat}

theorem Data.label (hr : Calc d.state r) (hc : Calc d.state c)
    (hr' : Calc d.state r') (hc' : Calc d.state c') (hp : Calc d.state p) :
    Test d.state (fun x => localMountain (d.p x) (r x) (c x) (r' x) (c' x) (p x) = true) := by
  have a := d.arrow (d.localAddress hr hc) (d.localAddress hr' hc') hp
  apply ((((hr.add hc).mod (Calc.k _ 2)).eq (Calc.k _ 0)).iff a).congr
  intro x
  have eq (i : Nat) (b : Bool) : (i = 0 ↔ b = true) ↔ ((i == 0) == b) = true := by
    cases b <;> simp
  exact eq _ _

theorem Data.eastBit (hr : Calc d.state r) (hc : Calc d.state c) :
    Test d.state (fun x => Physical.eastBit (assignment (d.p x)) (r x) (c x) = true) := by
  have bound := (hr.lt (Calc.k _ 3)).and (hc.lt (d.ncols.sub (Calc.k _ 1)))
  have lab := d.label hr hc hr (hc.add (Calc.k _ 1)) (hc.mod (Calc.k _ 2))
  apply bound.cases lab (Test.const _ False)
  · intro x h
    simp only [Physical.eastBit,dite_eq_left h,assignment,mountain,natural,even,arrowBit,
      atFace,east_page,localMountain]
  · intro x h
    simp [Physical.eastBit,h]

theorem Data.southBit (hr : Calc d.state r) (hc : Calc d.state c) :
    Test d.state (fun x => Physical.southBit (assignment (d.p x)) (r x) (c x) = true) := by
  have bound := (hr.lt (Calc.k _ 2)).and (hc.lt d.ncols)
  have lab := d.label hr hc (hr.add (Calc.k _ 1)) hc ((Calc.k _ 2).add hr)
  apply bound.cases lab (Test.const _ False)
  · intro x h
    simp only [Physical.southBit,dite_eq_left h,assignment,mountain,natural,even,arrowBit,
      atFace,Fin.val_succ,south_page h.1,localMountain]
    rfl
  · intro x h
    simp [Physical.southBit,h]

end ThreeRows.Bounded
