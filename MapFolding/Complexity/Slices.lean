import MapFolding.Complexity.Stations
import MapFolding.Complexity.Rays

/-!
# Polynomial-time run slices and boundary slices

In namespace `MapFolding.GluingCandidate`, this module defines total raw versions of
`runSlice` and `boundarySlice` from `MapFolding.GluingOracle` avoiding `Fin` and `Option`
in the computational interface, proves exact agreement on all valid inputs, and certifies
polynomial-time computability in `Turing.MultiTapeTM.ComputableInPolyTime`:

* `rawMapToRay`, decoding a `List Junction` into `Bool × List Ray` in agreement with
  `List.mapM toRay`, together with reusable polynomial-time certificates for `rawMapToRay`
  and `List.reverse`;
* `rawRunSlice`, returning `(isSome, getD [])` for `runSlice`;
* `rawGap`, encoding `Option (Fin (n + 1))` as `(g.isSome, (g.map Fin.val).getD 0)`;
* `rawBoundarySlice`, returning `(isSome, inner.isSome, inner.getD [])` for `boundarySlice`,
  where `inner := (boundarySlice w left right).getD none`.
-/

namespace MapFolding.GluingCandidate

open Turing.MultiTapeTM ComputableInPolyTime RayMatching

/-! ### 1. Raw definitions -/

/-- Test whether a junction decodes to a ray (`north` or `south`). -/
def isRayJunction (j : Junction) : Bool :=
  (toRay j).isSome

/-- Total ray decoder agreeing with `toRay` on `north` and `south`, defaulting to `north`. -/
def junctionToRay (j : Junction) : Ray :=
  (toRay j).getD .north

/-- Total raw version of `List.mapM toRay`, returning `(isSome, getD [])`. -/
def rawMapToRay (l : List Junction) : Bool × List Ray :=
  if l.all isRayJunction then
    (true, l.map junctionToRay)
  else
    (false, [])

/-- Total raw `Nat`-indexed version of `runSlice`, returning `(isSome, getD [])`. -/
def rawRunSlice (w : List Junction) (left right : Nat) : Bool × List Ray :=
  let first := min left right
  let last := max left right
  let lr := goingRight w first
  if (if lr then decide (left ≤ right) else decide (right ≤ left)) then
    let decoded := rawMapToRay ((w.drop first).take (last - first))
    if decoded.1 then
      (true, if lr then decoded.2 else decoded.2.reverse)
    else
      (false, [])
  else
    (false, [])

/-- Raw encoding of an optional finite gap `Option (Fin (n + 1))` as `(isSome, val.getD 0)`. -/
def rawGap {n : Nat} (g : Option (Fin (n + 1))) : Bool × Nat :=
  (g.isSome, (g.map Fin.val).getD 0)

/-- Total raw version of `boundarySlice`, returning `(res.isSome, inner.isSome, inner.getD [])`
where `inner := res.getD none`. -/
def rawBoundarySlice (w : List Junction) (left right : Bool × Nat) : Bool × Bool × List Ray :=
  if left.1 && right.1 then
    let slice := rawRunSlice w left.2 right.2
    (slice.1, slice.1, slice.2)
  else if !left.1 && !right.1 then
    (true, false, [])
  else
    (false, false, [])

/-! ### 2. Agreement lemmas -/

@[simp]
theorem rawGap_none {n : Nat} : rawGap (n := n) none = (false, 0) := rfl

@[simp]
theorem rawGap_some {n : Nat} (g : Fin (n + 1)) : rawGap (some g) = (true, g.val) := rfl

theorem rawMapToRay_eq (l : List Junction) :
    rawMapToRay l = ((l.mapM toRay).isSome, (l.mapM toRay).getD []) := by
  induction l with
  | nil => rfl
  | cons j rest ih =>
    cases hrest : rest.mapM toRay with
    | none =>
      have hall : rest.all isRayJunction = false := by
        have hfst := congrArg Prod.fst ih
        rw [hrest] at hfst
        unfold rawMapToRay at hfst
        cases h : rest.all isRayJunction <;> simp [h] at hfst ⊢
      cases j <;> simp [rawMapToRay, isRayJunction, toRay, hall, hrest]
    | some rs =>
      have hall : rest.all isRayJunction = true := by
        have hfst := congrArg Prod.fst ih
        rw [hrest] at hfst
        unfold rawMapToRay at hfst
        cases h : rest.all isRayJunction <;> simp [h] at hfst ⊢
      have hmap : rest.map junctionToRay = rs := by
        have hsnd := congrArg Prod.snd ih
        rw [hrest] at hsnd
        unfold rawMapToRay at hsnd
        simpa [hall] using hsnd
      cases j <;> simp [rawMapToRay, isRayJunction, junctionToRay, toRay, hall, hmap, hrest]

theorem rawMapToRay_fst_eq (l : List Junction) :
    (rawMapToRay l).1 = (l.mapM toRay).isSome :=
  congrArg Prod.fst (rawMapToRay_eq l)

theorem rawMapToRay_snd_eq (l : List Junction) :
    (rawMapToRay l).2 = (l.mapM toRay).getD [] :=
  congrArg Prod.snd (rawMapToRay_eq l)

theorem rawMapToRay_eq_of_some {l : List Junction} {rs : List Ray}
    (h : l.mapM toRay = some rs) :
    rawMapToRay l = (true, rs) := by
  rw [rawMapToRay_eq, h]
  rfl

theorem rawMapToRay_eq_of_none {l : List Junction}
    (h : l.mapM toRay = none) :
    rawMapToRay l = (false, []) := by
  rw [rawMapToRay_eq, h]
  rfl

theorem rawRunSlice_eq (w : List Junction) (left right : Fin (w.length + 1)) :
    rawRunSlice w left.val right.val =
      ((runSlice w left right).isSome, (runSlice w left right).getD []) := by
  unfold rawRunSlice runSlice
  dsimp only
  have hcond :
      (if goingRight w (min left.val right.val) then decide (left.val ≤ right.val)
        else decide (right.val ≤ left.val)) =
      decide (if goingRight w (min left.val right.val) then left.val ≤ right.val
        else right.val ≤ left.val) := by
    cases goingRight w (min left.val right.val) <;> rfl
  rw [hcond]
  by_cases hord : if goingRight w (min left.val right.val) then left.val ≤ right.val
      else right.val ≤ left.val
  · simp only [hord, decide_true, ↓reduceIte]
    rw [rawMapToRay_eq]
    cases hdec : ((w.drop (min left.val right.val)).take
        (max left.val right.val - min left.val right.val)).mapM toRay with
    | none => simp
    | some rs => simp
  · simp only [hord, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem rawRunSlice_fst_eq (w : List Junction) (left right : Fin (w.length + 1)) :
    (rawRunSlice w left.val right.val).1 = (runSlice w left right).isSome :=
  congrArg Prod.fst (rawRunSlice_eq w left right)

theorem rawRunSlice_snd_eq (w : List Junction) (left right : Fin (w.length + 1)) :
    (rawRunSlice w left.val right.val).2 = (runSlice w left right).getD [] :=
  congrArg Prod.snd (rawRunSlice_eq w left right)

theorem rawRunSlice_eq_of_some {w : List Junction} {left right : Fin (w.length + 1)}
    {rs : List Ray} (h : runSlice w left right = some rs) :
    rawRunSlice w left.val right.val = (true, rs) := by
  rw [rawRunSlice_eq, h]
  rfl

theorem rawRunSlice_eq_of_none {w : List Junction} {left right : Fin (w.length + 1)}
    (h : runSlice w left right = none) :
    rawRunSlice w left.val right.val = (false, []) := by
  rw [rawRunSlice_eq, h]
  rfl

theorem rawBoundarySlice_eq (w : List Junction)
    (left right : Option (Fin (w.length + 1))) :
    rawBoundarySlice w (rawGap left) (rawGap right) =
      ((boundarySlice w left right).isSome,
        ((boundarySlice w left right).getD none).isSome,
        ((boundarySlice w left right).getD none).getD []) := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some b => rfl
  | some a =>
    cases right with
    | none => rfl
    | some b =>
      simp only [rawGap_some, rawBoundarySlice, boundarySlice, Bool.and_self, ↓reduceIte]
      rw [rawRunSlice_eq w a b]
      cases runSlice w a b with
      | none => rfl
      | some rs => rfl

theorem rawBoundarySlice_fst_eq (w : List Junction)
    (left right : Option (Fin (w.length + 1))) :
    (rawBoundarySlice w (rawGap left) (rawGap right)).1 =
      (boundarySlice w left right).isSome :=
  congrArg Prod.fst (rawBoundarySlice_eq w left right)

theorem rawBoundarySlice_snd_fst_eq (w : List Junction)
    (left right : Option (Fin (w.length + 1))) :
    (rawBoundarySlice w (rawGap left) (rawGap right)).2.1 =
      ((boundarySlice w left right).getD none).isSome :=
  congrArg (fun t => t.2.1) (rawBoundarySlice_eq w left right)

theorem rawBoundarySlice_snd_snd_eq (w : List Junction)
    (left right : Option (Fin (w.length + 1))) :
    (rawBoundarySlice w (rawGap left) (rawGap right)).2.2 =
      ((boundarySlice w left right).getD none).getD [] :=
  congrArg (fun t => t.2.2) (rawBoundarySlice_eq w left right)

theorem rawBoundarySlice_eq_of_none {w : List Junction}
    {left right : Option (Fin (w.length + 1))}
    (h : boundarySlice w left right = none) :
    rawBoundarySlice w (rawGap left) (rawGap right) = (false, false, []) := by
  rw [rawBoundarySlice_eq, h]
  rfl

theorem rawBoundarySlice_eq_of_some_none {w : List Junction}
    {left right : Option (Fin (w.length + 1))}
    (h : boundarySlice w left right = some none) :
    rawBoundarySlice w (rawGap left) (rawGap right) = (true, false, []) := by
  rw [rawBoundarySlice_eq, h]
  rfl

theorem rawBoundarySlice_eq_of_some_some {w : List Junction}
    {left right : Option (Fin (w.length + 1))} {rs : List Ray}
    (h : boundarySlice w left right = some (some rs)) :
    rawBoundarySlice w (rawGap left) (rawGap right) = (true, true, rs) := by
  rw [rawBoundarySlice_eq, h]
  rfl

/-! ### 3. Polynomial-time computability -/

/-- Reversing a computed framed list is polynomial-time over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_listReverse' {X α : Type} {encX : X ↪ List Bool}
    {encA : α ↪ List Bool} {l : X → List α}
    (hl : ComputableInPolyTime l encX (encList encA)) :
    ComputableInPolyTime (fun x => (l x).reverse) encX (encList encA) :=
  (listReverse encA).comp hl

/-- Reversing a computed ray list is polynomial-time over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_rayListReverse' {X : Type} {encX : X ↪ List Bool}
    {l : X → List Ray}
    (hl : ComputableInPolyTime l encX (encList encRay)) :
    ComputableInPolyTime (fun x => (l x).reverse) encX (encList encRay) :=
  computableInPolyTime_listReverse' hl

/-- Testing whether a junction is a ray (`north` or `south`) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isRayJunction :
    ComputableInPolyTime isRayJunction Common.encJunction encBool :=
  (bool_not.comp ((fst encBool encBool).comp Common.computableInPolyTime_junctionToPair)).of_enc_eq
    fun j => by cases j <;> rfl

/-- Total decoding of a junction to a ray (defaulting turns to `north`) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_junctionToRay :
    ComputableInPolyTime junctionToRay Common.encJunction encRay :=
  (ite' (ComputableInPolyTime.beq id' (const Junction.south))
    (const Ray.south) (const Ray.north)).of_enc_eq fun j => by cases j <;> rfl

/-- Converting a computed list of junctions into a ray list via `rawMapToRay` is polynomial-time
over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_rawMapToRay' {X : Type} {encX : X ↪ List Bool}
    {l : X → List Junction}
    (hl : ComputableInPolyTime l encX (encList Common.encJunction)) :
    ComputableInPolyTime (fun x => rawMapToRay (l x)) encX (encProd encBool (encList encRay)) := by
  unfold rawMapToRay
  have hall : ComputableInPolyTime (fun x => (l x).all isRayJunction) encX encBool :=
    allWithInput hl (computableInPolyTime_isRayJunction.comp (snd encX Common.encJunction))
  have hmap : ComputableInPolyTime (fun x => (l x).map junctionToRay) encX (encList encRay) :=
    mapWithInput hl (computableInPolyTime_junctionToRay.comp (snd encX Common.encJunction))
  exact ite' hall ((const true).prod hmap) (const (false, ([] : List Ray)))

/-- Converting a list of junctions into a ray list via `rawMapToRay` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_rawMapToRay :
    ComputableInPolyTime rawMapToRay
      (encList Common.encJunction) (encProd encBool (encList encRay)) :=
  computableInPolyTime_rawMapToRay' id'

/-- `rawRunSlice` is computable in polynomial time over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_rawRunSlice' {X : Type} {encX : X ↪ List Bool}
    {w : X → List Junction} {left right : X → Nat}
    (hw : ComputableInPolyTime w encX (encList Common.encJunction))
    (hleft : ComputableInPolyTime left encX encUnary)
    (hright : ComputableInPolyTime right encX encUnary) :
    ComputableInPolyTime (fun x => rawRunSlice (w x) (left x) (right x))
      encX (encProd encBool (encList encRay)) := by
  unfold rawRunSlice
  have hfirst : ComputableInPolyTime (fun x => min (left x) (right x)) encX encUnary :=
    unary_min.comp (hleft.prod hright)
  have hlast : ComputableInPolyTime (fun x => max (left x) (right x)) encX encUnary :=
    unary_max.comp (hleft.prod hright)
  have hlr : ComputableInPolyTime (fun x => goingRight (w x) (min (left x) (right x)))
      encX encBool :=
    computableInPolyTime_goingRight.comp (hw.prod hfirst)
  have hord : ComputableInPolyTime
      (fun x => if goingRight (w x) (min (left x) (right x)) then decide (left x ≤ right x)
        else decide (right x ≤ left x)) encX encBool :=
    ite' hlr (unary_le' hleft hright) (unary_le' hright hleft)
  have hslice : ComputableInPolyTime
      (fun x => ((w x).drop (min (left x) (right x))).take
        (max (left x) (right x) - min (left x) (right x)))
      encX (encList Common.encJunction) :=
    listTakeWithInput (listDropWithInput hw hfirst) (unary_sub' hlast hfirst)
  have hdec := computableInPolyTime_rawMapToRay' hslice
  have hrays : ComputableInPolyTime
      (fun x => if goingRight (w x) (min (left x) (right x)) then
          (rawMapToRay (((w x).drop (min (left x) (right x))).take
            (max (left x) (right x) - min (left x) (right x)))).2
        else
          (rawMapToRay (((w x).drop (min (left x) (right x))).take
            (max (left x) (right x) - min (left x) (right x)))).2.reverse)
      encX (encList encRay) :=
    ite' hlr hdec.snd' (computableInPolyTime_rayListReverse' hdec.snd')
  exact ite' hord
    (ite' hdec.fst' ((const true).prod hrays) (const (false, ([] : List Ray))))
    (const (false, ([] : List Ray)))

/-- `rawRunSlice` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawRunSlice :
    ComputableInPolyTime (fun p : List Junction × Nat × Nat => rawRunSlice p.1 p.2.1 p.2.2)
      (encProd (encList Common.encJunction) (encProd encUnary encUnary))
      (encProd encBool (encList encRay)) :=
  let enc := encProd (encList Common.encJunction) (encProd encUnary encUnary)
  let h := id' (encIn := enc)
  computableInPolyTime_rawRunSlice' h.fst' h.snd'.fst' h.snd'.snd'

/-- `rawBoundarySlice` is computable in polynomial time over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_rawBoundarySlice' {X : Type} {encX : X ↪ List Bool}
    {w : X → List Junction} {left right : X → Bool × Nat}
    (hw : ComputableInPolyTime w encX (encList Common.encJunction))
    (hleft : ComputableInPolyTime left encX (encProd encBool encUnary))
    (hright : ComputableInPolyTime right encX (encProd encBool encUnary)) :
    ComputableInPolyTime (fun x => rawBoundarySlice (w x) (left x) (right x))
      encX (encProd encBool (encProd encBool (encList encRay))) := by
  unfold rawBoundarySlice
  have hboth := bool_and' hleft.fst' hright.fst'
  have hneither := bool_and' (bool_not.comp hleft.fst') (bool_not.comp hright.fst')
  have hrun := computableInPolyTime_rawRunSlice' hw hleft.snd' hright.snd'
  exact ite' hboth
    (hrun.fst'.prod (hrun.fst'.prod hrun.snd'))
    (ite' hneither
      (const (true, false, ([] : List Ray)))
      (const (false, false, ([] : List Ray))))

/-- `rawBoundarySlice` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawBoundarySlice :
    ComputableInPolyTime
      (fun p : List Junction × (Bool × Nat) × (Bool × Nat) =>
        rawBoundarySlice p.1 p.2.1 p.2.2)
      (encProd (encList Common.encJunction)
        (encProd (encProd encBool encUnary) (encProd encBool encUnary)))
      (encProd encBool (encProd encBool (encList encRay))) :=
  let enc := encProd (encList Common.encJunction)
    (encProd (encProd encBool encUnary) (encProd encBool encUnary))
  let h := id' (encIn := enc)
  computableInPolyTime_rawBoundarySlice' h.fst' h.snd'.fst' h.snd'.snd'

end MapFolding.GluingCandidate
