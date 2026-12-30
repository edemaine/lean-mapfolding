import MapFolding.RayMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-time ray encoding, signed unary arithmetic, `balance`, and `annotate`

This module defines polynomial-time encodings for `MapFolding.RayMatching.Ray` and signed
unary integers (`encRay` via `encBool` with `north = true`, and `encSigned` via
`(x.toNat, (-x).toNat)` under `encProd encUnary encUnary`), and certifies:
* integer addition, negation, and subtraction under `encSigned`;
* `balance : List Ray → Int` from `encList encRay` to `encSigned` via `List.countP`;
* `annotate : Int → List Ray → List (Int × Ray)` from `encProd encSigned (encList encRay)`
  to `encList (encProd encSigned encRay)` via `List.map` over `List.range` using `balance`
  of each `List.take` and `List.getD`.
-/

namespace MapFolding.RayMatching

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Ray encoding via `encBool` (`north = true`) -/

/-- Encode a ray as a Boolean (`north = true`, `south = false`). -/
def rayToBool : Ray → Bool
  | .north => true
  | .south => false

/-- Decode a Boolean back to a `Ray`. -/
def rayOfBool : Bool → Ray
  | true => .north
  | false => .south

@[simp]
theorem rayOfBool_toBool (r : Ray) : rayOfBool (rayToBool r) = r := by
  cases r <;> rfl

@[simp]
theorem rayToBool_ofBool (b : Bool) : rayToBool (rayOfBool b) = b := by
  cases b <;> rfl

theorem rayToBool_injective : Function.Injective rayToBool :=
  Function.LeftInverse.injective rayOfBool_toBool

/-- Encoding of `Ray` via `encBool` (`north = true`, `south = false`). -/
def encRay : Ray ↪ List Bool :=
  (⟨rayToBool, rayToBool_injective⟩ : Ray ↪ Bool).trans encBool

@[simp]
theorem encRay_apply (r : Ray) : encRay r = encBool (rayToBool r) := rfl

@[fun_prop]
theorem computableInPolyTime_rayToBool :
    ComputableInPolyTime rayToBool encRay encBool :=
  of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_rayOfBool :
    ComputableInPolyTime rayOfBool encBool encRay :=
  of_eq fun b => by simp only [encRay_apply, rayToBool_ofBool]

/-! ### 2. Signed unary integer encoding via `(x.toNat, (-x).toNat)` -/

/-- Split an integer into its nonnegative and nonpositive unary magnitudes `(x.toNat, (-x).toNat)`. -/
def signedToPair (x : Int) : Nat × Nat :=
  (x.toNat, (-x).toNat)

/-- Reconstruct an integer as the difference of two natural magnitudes. -/
def signedOfPair (p : Nat × Nat) : Int :=
  (p.1 : Int) - (p.2 : Int)

@[simp]
theorem signedOfPair_toPair (x : Int) : signedOfPair (signedToPair x) = x := by
  simp only [signedOfPair, signedToPair]
  omega

theorem signedToPair_injective : Function.Injective signedToPair :=
  Function.LeftInverse.injective signedOfPair_toPair

/-- Unary-pair encoding of `Int` via `(x.toNat, (-x).toNat)` under `encProd encUnary encUnary`. -/
def encSigned : Int ↪ List Bool :=
  (⟨signedToPair, signedToPair_injective⟩ : Int ↪ Nat × Nat).trans
    (encProd encUnary encUnary)

@[simp]
theorem encSigned_apply (x : Int) :
    encSigned x = encProd encUnary encUnary (x.toNat, (-x).toNat) := rfl

@[fun_prop]
theorem computableInPolyTime_signedToPair :
    ComputableInPolyTime signedToPair encSigned (encProd encUnary encUnary) :=
  of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_signedOfPair :
    ComputableInPolyTime signedOfPair (encProd encUnary encUnary) encSigned := by
  have hnorm : ComputableInPolyTime (fun p : Nat × Nat => (p.1 - p.2, p.2 - p.1))
      (encProd encUnary encUnary) (encProd encUnary encUnary) :=
    unary_sub.prod (unary_sub.comp ((snd encUnary encUnary).prod (fst encUnary encUnary)))
  exact hnorm.of_enc_eq fun p => by
    simp only [encSigned_apply, signedOfPair]
    congr 1
    apply Prod.ext <;> omega

/-! ### 3. Integer addition, negation, and subtraction under `encSigned` -/

/-- Negation on `Int` is computable in polynomial time under `encSigned`. -/
@[fun_prop]
theorem computableInPolyTime_int_neg :
    ComputableInPolyTime (fun x : Int => -x) encSigned encSigned := by
  have hswap : ComputableInPolyTime (fun x : Int => ((-x).toNat, x.toNat))
      encSigned (encProd encUnary encUnary) :=
    computableInPolyTime_signedToPair.snd'.prod computableInPolyTime_signedToPair.fst'
  exact hswap.of_enc_eq fun x => by
    simp only [encSigned_apply, Int.neg_neg]

/-- Addition on `Int` is computable in polynomial time under `encSigned`. -/
@[fun_prop]
theorem computableInPolyTime_int_add :
    ComputableInPolyTime (fun p : Int × Int => p.1 + p.2)
      (encProd encSigned encSigned) encSigned := by
  have hx := computableInPolyTime_signedToPair.comp (fst encSigned encSigned)
  have hy := computableInPolyTime_signedToPair.comp (snd encSigned encSigned)
  have hpos := unary_add' hx.fst' hy.fst'
  have hneg := unary_add' hx.snd' hy.snd'
  exact (computableInPolyTime_signedOfPair.comp (hpos.prod hneg)).of_enc_eq fun p => by
    congr 1
    simp only [Function.comp_apply, signedOfPair, signedToPair]
    omega

/-- Subtraction on `Int` is computable in polynomial time under `encSigned`. -/
@[fun_prop]
theorem computableInPolyTime_int_sub :
    ComputableInPolyTime (fun p : Int × Int => p.1 - p.2)
      (encProd encSigned encSigned) encSigned := by
  have h := computableInPolyTime_int_add.comp
    ((fst encSigned encSigned).prod
      (computableInPolyTime_int_neg.comp (snd encSigned encSigned)))
  exact h.of_enc_eq fun _ => rfl

/-- Add two computed integers encoded under `encSigned`. -/
@[fun_prop]
theorem computableInPolyTime_int_add' {α : Type} {encIn : α ↪ List Bool}
    {left right : α → Int}
    (hleft : ComputableInPolyTime left encIn encSigned)
    (hright : ComputableInPolyTime right encIn encSigned) :
    ComputableInPolyTime (fun a => left a + right a) encIn encSigned :=
  computableInPolyTime_int_add.comp (hleft.prod hright)

/-- Subtract two computed integers encoded under `encSigned`. -/
@[fun_prop]
theorem computableInPolyTime_int_sub' {α : Type} {encIn : α ↪ List Bool}
    {left right : α → Int}
    (hleft : ComputableInPolyTime left encIn encSigned)
    (hright : ComputableInPolyTime right encIn encSigned) :
    ComputableInPolyTime (fun a => left a - right a) encIn encSigned :=
  computableInPolyTime_int_sub.comp (hleft.prod hright)

/-! ### 4. Polynomial-time computability of `balance` via `List.countP` -/

/-- `balance` equals the number of north rays minus the number of south rays. -/
theorem balance_eq_countP (rs : List Ray) :
    balance rs =
      (rs.countP (fun r => r == .north) : Int) - (rs.countP (fun r => r == .south) : Int) := by
  induction rs with
  | nil => simp [balance]
  | cons r rs ih =>
    have hns : (Ray.north == Ray.south) = false := rfl
    have hsn : (Ray.south == Ray.north) = false := rfl
    cases r <;> simp only [balance, Ray.turn, List.countP_cons, beq_self_eq_true,
      hns, hsn, ↓reduceIte, Bool.false_eq_true, ih] <;> omega

/-- `balance` is computable in polynomial time from `encList encRay` to `encSigned`. -/
@[fun_prop]
theorem computableInPolyTime_balance :
    ComputableInPolyTime balance (encList encRay) encSigned := by
  have hisNorth : ComputableInPolyTime (fun r : Ray => r == .north) encRay encBool :=
    of_eq fun r => by cases r <;> rfl
  have hisSouth : ComputableInPolyTime (fun r : Ray => r == .south) encRay encBool :=
    (bool_not.comp computableInPolyTime_rayToBool).of_enc_eq fun r => by cases r <;> rfl
  have hnorth : ComputableInPolyTime (fun rs : List Ray => rs.countP (fun r => r == .north))
      (encList encRay) encUnary :=
    countPWithInput id' (hisNorth.comp (snd (encList encRay) encRay))
  have hsouth : ComputableInPolyTime (fun rs : List Ray => rs.countP (fun r => r == .south))
      (encList encRay) encUnary :=
    countPWithInput id' (hisSouth.comp (snd (encList encRay) encRay))
  exact (computableInPolyTime_signedOfPair.comp (hnorth.prod hsouth)).of_enc_eq fun rs =>
    congrArg encSigned (balance_eq_countP rs)

/-! ### 5. Polynomial-time computability of `annotate` via `List.range`, `List.take`, and `List.getD` -/

/-- `annotate` maps each index `i < rs.length` to `(start + balance (rs.take i), rs.getD i .north)`. -/
theorem annotate_eq_map_range (start : Int) (rs : List Ray) :
    annotate start rs =
      (List.range rs.length).map fun i => (start + balance (rs.take i), rs.getD i .north) := by
  induction rs generalizing start with
  | nil => simp [annotate]
  | cons r rs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [annotate, List.take_zero, balance, Int.add_zero, List.getD_cons_zero]
    congr 1
    rw [ih (start + r.turn)]
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, List.take_succ_cons, balance, List.getD_cons_succ]
    congr 1
    omega

/-- `annotate` is computable in polynomial time from `encProd encSigned (encList encRay)`
to `encList (encProd encSigned encRay)`. -/
@[fun_prop]
theorem computableInPolyTime_annotate :
    ComputableInPolyTime (fun p : Int × List Ray => annotate p.1 p.2)
      (encProd encSigned (encList encRay)) (encList (encProd encSigned encRay)) := by
  let encIn := encProd encSigned (encList encRay)
  have hlen : ComputableInPolyTime (fun p : Int × List Ray => p.2.length) encIn encUnary :=
    length_list' (snd encSigned (encList encRay))
  have hrange : ComputableInPolyTime (fun p : Int × List Ray => List.range p.2.length)
      encIn (encList encUnary) :=
    range.comp hlen
  have hp : ComputableInPolyTime (fun q : (Int × List Ray) × Nat => q.1)
      (encProd encIn encUnary) encIn :=
    fst encIn encUnary
  have hi : ComputableInPolyTime (fun q : (Int × List Ray) × Nat => q.2)
      (encProd encIn encUnary) encUnary :=
    snd encIn encUnary
  have hstart : ComputableInPolyTime (fun q : (Int × List Ray) × Nat => q.1.1)
      (encProd encIn encUnary) encSigned :=
    hp.fst'
  have hrs : ComputableInPolyTime (fun q : (Int × List Ray) × Nat => q.1.2)
      (encProd encIn encUnary) (encList encRay) :=
    hp.snd'
  have htake : ComputableInPolyTime (fun q : (Int × List Ray) × Nat => q.1.2.take q.2)
      (encProd encIn encUnary) (encList encRay) :=
    listTakeWithInput hrs hi
  have hpos : ComputableInPolyTime
      (fun q : (Int × List Ray) × Nat => q.1.1 + balance (q.1.2.take q.2))
      (encProd encIn encUnary) encSigned :=
    computableInPolyTime_int_add' hstart (computableInPolyTime_balance.comp htake)
  have hray : ComputableInPolyTime (fun q : (Int × List Ray) × Nat => q.1.2.getD q.2 .north)
      (encProd encIn encUnary) encRay :=
    listGetDWithInput hrs hi .north
  have hbody : ComputableInPolyTime
      (fun q : (Int × List Ray) × Nat =>
        (q.1.1 + balance (q.1.2.take q.2), q.1.2.getD q.2 .north))
      (encProd encIn encUnary) (encProd encSigned encRay) :=
    hpos.prod hray
  exact (mapWithInput hrange hbody).of_enc_eq fun p =>
    congrArg (encList (encProd encSigned encRay)) (annotate_eq_map_range p.1 p.2)

end MapFolding.RayMatching
