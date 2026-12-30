import MapFolding.Complexity.TwoRows
import MapFolding.Complexity.GridOrder

/-!
# Polynomial-time junction decoding and even-vertex rejection for two-row maps

This module defines the framed Boolean-pair encoding `MapFolding.Common.encJunction` for
`MapFolding.Junction` and proves that `MapFolding.Common.twoRowsCNF` is computable in polynomial
time from `encInput` to `encCNF` assuming only that `wordCNF` is computable in polynomial time
from `encList encJunction` to `encCNF`.

Although `Assignment.junctions` is specified via `List.mapM`, we independently implement and
certify true polynomial-time decoding over `List.range (x.1 - 1)`:
* `vertexOdd` and `allVerticesOdd` check local parity (rejecting even vertices) using `List.all`
  over `List.range (x.1 - 1)` and `List.getD`;
* `vertexJunction` and `decodeJunctions` compute the `Junction` word via `List.map` over
  `List.range (x.1 - 1)` and `List.getD`;
* `MapFolding.Complexity.shapeOk 2` preserves malformed-input rejection (zero width or wrong label
  count), returning the empty satisfiable CNF `[]` on every malformed or locally inadmissible input.
-/

namespace MapFolding.Common

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Encoding `MapFolding.Junction` via a pair of `Bool` -/

/-- Canonical encoding of a compass `Junction` as a pair of Booleans. -/
def junctionToPair : Junction → Bool × Bool
  | .north => (false, false)
  | .south => (false, true)
  | .east => (true, false)
  | .west => (true, true)

/-- Inverse of `junctionToPair`. -/
def junctionOfPair : Bool × Bool → Junction
  | (false, false) => .north
  | (false, true) => .south
  | (true, false) => .east
  | (true, true) => .west

@[simp]
theorem junctionOfPair_toPair (j : Junction) : junctionOfPair (junctionToPair j) = j := by
  cases j <;> rfl

@[simp]
theorem junctionToPair_ofPair (p : Bool × Bool) : junctionToPair (junctionOfPair p) = p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem junctionToPair_injective : Function.Injective junctionToPair :=
  Function.LeftInverse.injective junctionOfPair_toPair

/-- Framed encoding of `MapFolding.Junction` via `encProd encBool encBool`. -/
def encJunction : Junction ↪ List Bool :=
  (⟨junctionToPair, junctionToPair_injective⟩ : Junction ↪ Bool × Bool).trans
    (encProd encBool encBool)

@[simp]
theorem encJunction_apply (j : Junction) :
    encJunction j = encProd encBool encBool (junctionToPair j) :=
  rfl

@[fun_prop]
theorem computableInPolyTime_junctionToPair :
    ComputableInPolyTime junctionToPair encJunction (encProd encBool encBool) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_junctionOfPair :
    ComputableInPolyTime junctionOfPair (encProd encBool encBool) encJunction :=
  ComputableInPolyTime.of_eq fun p => by
    simp only [encJunction_apply, junctionToPair_ofPair]

/-! ### 2. Explicit `List.range` / `List.getD` decoding and parity check -/

/-- The four crease labels incident to interior vertex `j` of a two-row `Input`,
read directly via `List.getD`. -/
def vertexLabels (x : Input) (j : Nat) : IncidentLabels where
  north := x.2.getD (x.1 + j) false
  south := x.2.getD (x.1 + (x.1 - 1) + j) false
  east := x.2.getD (j + 1) false
  west := x.2.getD j false

/-- Local Maekawa parity check at interior vertex `j` of a two-row `Input`. -/
def vertexOdd (x : Input) (j : Nat) : Bool :=
  (vertexLabels x j).odd

/-- Default-total junction direction at interior vertex `j` of a two-row `Input`.
Agrees with `(vertexLabels x j).junction` whenever `vertexOdd x j = true`. -/
def vertexJunction (x : Input) (j : Nat) : Junction :=
  let lbl := vertexLabels x j
  if lbl.north == lbl.west then
    if lbl.south == lbl.west then .east else .south
  else if lbl.south == lbl.west then .north else .west

/-- Executable check that every interior vertex `0 ≤ j < x.1 - 1` has odd parity. -/
def allVerticesOdd (x : Input) : Bool :=
  (List.range (x.1 - 1)).all (vertexOdd x)

/-- Executable total decoder producing the `Junction` word of length `x.1 - 1`. -/
def decodeJunctions (x : Input) : List Junction :=
  (List.range (x.1 - 1)).map (vertexJunction x)

/-- Combined shape and local-parity admissibility test for two-row inputs. -/
def twoRowsInputOk (x : Input) : Bool :=
  Complexity.shapeOk 2 x && allVerticesOdd x

/-- Explicit polynomial-time form of `twoRowsCNF`. -/
def twoRowsCNFExplicit (x : Input) : CNF Nat :=
  if twoRowsInputOk x then wordCNF (decodeJunctions x) else []

/-! ### 3. Equivalence with `Assignment.junctions` and `twoRowsCNF` -/

private theorem map_val_finRange (k : Nat) :
    (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem option_mapM_eq_ite {α β : Type*} (l : List α)
    (f : α → Option β) (p : α → Bool) (g : α → β)
    (hSome : ∀ a ∈ l, p a = true → f a = some (g a))
    (hNone : ∀ a ∈ l, p a = false → f a = none) :
    l.mapM f = if l.all p then some (l.map g) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have htl := ih
      (fun b hb => hSome b (List.mem_cons_of_mem _ hb))
      (fun b hb => hNone b (List.mem_cons_of_mem _ hb))
    cases hp : p a with
    | false =>
      have hfa : f a = none := hNone a (List.mem_cons_self ..) hp
      simp [List.mapM_cons, hfa, hp]
    | true =>
      have hfa : f a = some (g a) := hSome a (List.mem_cons_self ..) hp
      simp only [List.mapM_cons, hfa, htl, List.all_cons, hp, Bool.true_and, List.map_cons]
      cases l.all p <;> rfl

theorem toTwoRows_readGrid_incident_eq {n : Nat} (bits : List Bool) (j : Fin n) :
    (toTwoRows (readGrid 2 (n + 1, bits))).incident j = vertexLabels (n + 1, bits) j.val := by
  simp [MapFolding.Assignment.incident, toTwoRows, readGrid, vertexLabels,
    List.getD_eq_getElem?_getD]

theorem vertexLabels_junction_eq_some {x : Input} {j : Nat} (hodd : vertexOdd x j = true) :
    (vertexLabels x j).junction = some (vertexJunction x j) := by
  unfold vertexOdd at hodd
  unfold IncidentLabels.junction vertexJunction
  simp only [hodd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

theorem vertexLabels_junction_eq_none {x : Input} {j : Nat} (hodd : vertexOdd x j = false) :
    (vertexLabels x j).junction = none := by
  unfold vertexOdd at hodd
  unfold IncidentLabels.junction
  simp [hodd]

theorem toTwoRows_readGrid_junctions_eq (n : Nat) (bits : List Bool) :
    (toTwoRows (readGrid 2 (n + 1, bits))).junctions =
      if allVerticesOdd (n + 1, bits) then some (decodeJunctions (n + 1, bits)) else none := by
  unfold MapFolding.Assignment.junctions allVerticesOdd decodeJunctions
  simp only [Nat.add_sub_cancel]
  have hall : (List.finRange n).all (fun j => vertexOdd (n + 1, bits) j.val) =
      (List.range n).all (vertexOdd (n + 1, bits)) := by
    rw [← map_val_finRange n, List.all_map]
    rfl
  have hmap : (List.finRange n).map (fun j => vertexJunction (n + 1, bits) j.val) =
      (List.range n).map (vertexJunction (n + 1, bits)) := by
    rw [← map_val_finRange n, List.map_map]
    rfl
  rw [← hall, ← hmap]
  exact option_mapM_eq_ite (List.finRange n)
    (fun j => ((toTwoRows (readGrid 2 (n + 1, bits))).incident j).junction)
    (fun j => vertexOdd (n + 1, bits) j.val)
    (fun j => vertexJunction (n + 1, bits) j.val)
    (fun j _ hodd => by
      rw [toTwoRows_readGrid_incident_eq]
      exact vertexLabels_junction_eq_some hodd)
    (fun j _ hodd => by
      rw [toTwoRows_readGrid_incident_eq]
      exact vertexLabels_junction_eq_none hodd)

theorem toTwoRows_readGrid_junctions_eq_some_of_allVerticesOdd {n : Nat} {bits : List Bool}
    (hodd : allVerticesOdd (n + 1, bits) = true) :
    (toTwoRows (readGrid 2 (n + 1, bits))).junctions = some (decodeJunctions (n + 1, bits)) := by
  rw [toTwoRows_readGrid_junctions_eq, hodd]
  rfl

theorem toTwoRows_readGrid_junctions_eq_none_of_not_allVerticesOdd {n : Nat} {bits : List Bool}
    (heven : allVerticesOdd (n + 1, bits) = false) :
    (toTwoRows (readGrid 2 (n + 1, bits))).junctions = none := by
  rw [toTwoRows_readGrid_junctions_eq, heven]
  rfl

theorem allVerticesOdd_eq_true_iff (n : Nat) (bits : List Bool) :
    allVerticesOdd (n + 1, bits) = true ↔
      ∃ w, (toTwoRows (readGrid 2 (n + 1, bits))).junctions = some w := by
  rw [toTwoRows_readGrid_junctions_eq]
  cases allVerticesOdd (n + 1, bits) <;> simp

theorem twoRowsCNF_eq_explicit (x : Input) : twoRowsCNF x = twoRowsCNFExplicit x := by
  rcases x with ⟨_ | n, bits⟩
  · simp [twoRowsCNF, twoRowsCNFExplicit, twoRowsInputOk, Complexity.shapeOk]
  · unfold twoRowsCNF twoRowsCNFExplicit twoRowsInputOk
    by_cases hlen : bits.length = labelCount 2 (n + 1)
    · have hshape : Complexity.shapeOk 2 (n + 1, bits) = true :=
        (Complexity.shapeOk_eq_true_iff 2 (n + 1, bits)).mpr
          ⟨by decide, Nat.zero_lt_succ n, hlen⟩
      simp only [hlen, hshape, ↓reduceIte, Bool.true_and, toTwoRows_readGrid_junctions_eq]
      cases allVerticesOdd (n + 1, bits) <;> rfl
    · have hshape : Complexity.shapeOk 2 (n + 1, bits) = false := by
        cases hs : Complexity.shapeOk 2 (n + 1, bits)
        · rfl
        · exact absurd ((Complexity.shapeOk_eq_true_iff 2 (n + 1, bits)).mp hs).2.2 hlen
      simp [hlen, hshape]

theorem twoRowsCNF_eq_nil_of_not_twoRowsInputOk {x : Input} (h : twoRowsInputOk x = false) :
    twoRowsCNF x = [] := by
  rw [twoRowsCNF_eq_explicit, twoRowsCNFExplicit, h]
  rfl

/-! ### 4. Polynomial-time computability of decoding, parity check, and `twoRowsCNF` -/

private theorem computableInPolyTime_bool_xor {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x ^^ g x) enc encBool :=
  (ComputableInPolyTime.bne hf hg).of_enc_eq fun x => by
    cases f x <;> cases g x <;> rfl

private theorem computableInPolyTime_vertexNorth :
    ComputableInPolyTime (fun p : Input × Nat => (vertexLabels p.1 p.2).north)
      (encProd encInput encUnary) encBool := by
  unfold vertexLabels
  have hx := fst encInput encUnary
  have hn := Complexity.computableInPolyTime_input_fst.comp hx
  have hbits := Complexity.computableInPolyTime_input_snd.comp hx
  have hj := snd encInput encUnary
  exact listGetDWithInput hbits (unary_add' hn hj) false

private theorem computableInPolyTime_vertexSouth :
    ComputableInPolyTime (fun p : Input × Nat => (vertexLabels p.1 p.2).south)
      (encProd encInput encUnary) encBool := by
  unfold vertexLabels
  have hx := fst encInput encUnary
  have hn := Complexity.computableInPolyTime_input_fst.comp hx
  have hbits := Complexity.computableInPolyTime_input_snd.comp hx
  have hj := snd encInput encUnary
  exact listGetDWithInput hbits
    (unary_add' (unary_add' hn (unary_sub' hn (const 1))) hj) false

private theorem computableInPolyTime_vertexEast :
    ComputableInPolyTime (fun p : Input × Nat => (vertexLabels p.1 p.2).east)
      (encProd encInput encUnary) encBool := by
  unfold vertexLabels
  have hx := fst encInput encUnary
  have hbits := Complexity.computableInPolyTime_input_snd.comp hx
  have hj := snd encInput encUnary
  exact listGetDWithInput hbits (unary_add' hj (const 1)) false

private theorem computableInPolyTime_vertexWest :
    ComputableInPolyTime (fun p : Input × Nat => (vertexLabels p.1 p.2).west)
      (encProd encInput encUnary) encBool := by
  unfold vertexLabels
  have hx := fst encInput encUnary
  have hbits := Complexity.computableInPolyTime_input_snd.comp hx
  have hj := snd encInput encUnary
  exact listGetDWithInput hbits hj false

@[fun_prop]
theorem computableInPolyTime_vertexOdd :
    ComputableInPolyTime (fun p : Input × Nat => vertexOdd p.1 p.2)
      (encProd encInput encUnary) encBool := by
  unfold vertexOdd IncidentLabels.odd
  exact computableInPolyTime_bool_xor
    (computableInPolyTime_bool_xor computableInPolyTime_vertexNorth
      computableInPolyTime_vertexSouth)
    (computableInPolyTime_bool_xor computableInPolyTime_vertexEast
      computableInPolyTime_vertexWest)

@[fun_prop]
theorem computableInPolyTime_vertexJunction :
    ComputableInPolyTime (fun p : Input × Nat => vertexJunction p.1 p.2)
      (encProd encInput encUnary) encJunction := by
  unfold vertexJunction
  have hnw := ComputableInPolyTime.beq computableInPolyTime_vertexNorth
    computableInPolyTime_vertexWest
  have hsw := ComputableInPolyTime.beq computableInPolyTime_vertexSouth
    computableInPolyTime_vertexWest
  exact ite' hnw
    (ite' hsw (const Junction.east) (const Junction.south))
    (ite' hsw (const Junction.north) (const Junction.west))

@[fun_prop]
theorem computableInPolyTime_allVerticesOdd :
    ComputableInPolyTime allVerticesOdd encInput encBool := by
  unfold allVerticesOdd
  exact allWith computableInPolyTime_vertexOdd id'
    (range.comp (unary_sub' Complexity.computableInPolyTime_input_fst (const 1)))

@[fun_prop]
theorem computableInPolyTime_decodeJunctions :
    ComputableInPolyTime decodeJunctions encInput (encList encJunction) := by
  unfold decodeJunctions
  exact listTabulate (unary_sub' Complexity.computableInPolyTime_input_fst (const 1))
    computableInPolyTime_vertexJunction

@[fun_prop]
theorem computableInPolyTime_twoRowsInputOk :
    ComputableInPolyTime twoRowsInputOk encInput encBool := by
  unfold twoRowsInputOk
  exact bool_and.comp
    ((Complexity.computableInPolyTime_shapeOk 2).prod computableInPolyTime_allVerticesOdd)

/-- Assuming only that `wordCNF` is computable in polynomial time from `encList encJunction` to
`encCNF`, the full two-row compiler `twoRowsCNF` (including shape validation, even-vertex
rejection, and junction decoding) is computable in polynomial time from `encInput` to `encCNF`. -/
theorem computableInPolyTime_twoRowsCNF_of_wordCNF
    (hword : ComputableInPolyTime wordCNF (encList encJunction) encCNF) :
    ComputableInPolyTime twoRowsCNF encInput encCNF := by
  have hexp : ComputableInPolyTime twoRowsCNFExplicit encInput encCNF := by
    unfold twoRowsCNFExplicit
    exact ite' computableInPolyTime_twoRowsInputOk
      (hword.comp computableInPolyTime_decodeJunctions)
      (const ([] : CNF Nat))
  exact hexp.of_enc_eq fun x => congrArg encCNF (twoRowsCNF_eq_explicit x)

/-- Conditional `P` membership for two-row map folding, reducing the complexity obligation
to polynomial-time computability of `wordCNF`. -/
theorem twoRows_mem_P_of_wordCNF
    (hword : ComputableInPolyTime wordCNF (encList encJunction) encCNF) :
    {x | language 2 x} ∈ P encInput :=
  twoRows_mem_P_of_compiler (computableInPolyTime_twoRowsCNF_of_wordCNF hword)

end MapFolding.Common
