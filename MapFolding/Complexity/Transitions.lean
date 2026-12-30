import MapFolding.Complexity.Rays
import MapFolding.Complexity.Sublist
import MapFolding.GapTransition

/-!
# Polynomial-time ray matching and gap transitions

This module defines the binary encoding `encGapState` for `MapFolding.RayMatching.GapState`
via `(covered, net) : Bool × Int` under `encProd encBool encSigned`, certifies its
constructor, projections, `GapState.append`, and `GapState.valid` in `ComputableInPolyTime`,
and combines `computableInPolyTime_annotate`, `computableInPolyTime_balance`, and
`MapFolding.Complexity.isSublist_poly` to certify:
* `RayMatching.check`;
* `exposedTransition`;
* `checkFiniteTransition`;
* `checkFiniteAtEnd`.
-/

namespace MapFolding.RayMatching

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. `GapState` encoding, constructor, projections, `append`, and `valid` -/

/-- Split a `GapState` into its `(covered, net)` pair. -/
def gapStateToPair (s : GapState) : Bool × Int :=
  (s.covered, s.net)

/-- Reconstruct a `GapState` from its `(covered, net)` pair. -/
def gapStateOfPair (p : Bool × Int) : GapState :=
  ⟨p.1, p.2⟩

@[simp]
theorem gapStateOfPair_toPair (s : GapState) : gapStateOfPair (gapStateToPair s) = s := rfl

@[simp]
theorem gapStateToPair_ofPair (p : Bool × Int) : gapStateToPair (gapStateOfPair p) = p := rfl

theorem gapStateToPair_injective : Function.Injective gapStateToPair :=
  Function.LeftInverse.injective gapStateOfPair_toPair

/-- Encoding of `GapState` via `(covered, net) : Bool × Int` under `encProd encBool encSigned`. -/
def encGapState : GapState ↪ List Bool :=
  (⟨gapStateToPair, gapStateToPair_injective⟩ : GapState ↪ Bool × Int).trans
    (encProd encBool encSigned)

@[simp]
theorem encGapState_apply (s : GapState) :
    encGapState s = encProd encBool encSigned (s.covered, s.net) := rfl

@[fun_prop]
theorem computableInPolyTime_gapStateToPair :
    ComputableInPolyTime gapStateToPair encGapState (encProd encBool encSigned) :=
  of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_gapStateOfPair :
    ComputableInPolyTime gapStateOfPair (encProd encBool encSigned) encGapState :=
  of_eq fun _ => rfl

/-- The `GapState.mk` constructor is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gapState_mk :
    ComputableInPolyTime (fun p : Bool × Int => GapState.mk p.1 p.2)
      (encProd encBool encSigned) encGapState :=
  computableInPolyTime_gapStateOfPair

/-- Curried polynomial-time `GapState.mk` constructor over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_gapState_mk' {X : Type} {encX : X ↪ List Bool}
    {covered : X → Bool} {net : X → Int}
    (hcov : ComputableInPolyTime covered encX encBool)
    (hnet : ComputableInPolyTime net encX encSigned) :
    ComputableInPolyTime (fun x => GapState.mk (covered x) (net x)) encX encGapState :=
  computableInPolyTime_gapState_mk.comp (hcov.prod hnet)

/-- The `GapState.covered` projection is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gapState_covered :
    ComputableInPolyTime GapState.covered encGapState encBool :=
  (fst encBool encSigned).comp computableInPolyTime_gapStateToPair

/-- Curried polynomial-time `GapState.covered` projection over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_gapState_covered' {X : Type} {encX : X ↪ List Bool}
    {s : X → GapState}
    (hs : ComputableInPolyTime s encX encGapState) :
    ComputableInPolyTime (fun x => (s x).covered) encX encBool :=
  computableInPolyTime_gapState_covered.comp hs

/-- The `GapState.net` projection is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gapState_net :
    ComputableInPolyTime GapState.net encGapState encSigned :=
  (snd encBool encSigned).comp computableInPolyTime_gapStateToPair

/-- Curried polynomial-time `GapState.net` projection over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_gapState_net' {X : Type} {encX : X ↪ List Bool}
    {s : X → GapState}
    (hs : ComputableInPolyTime s encX encGapState) :
    ComputableInPolyTime (fun x => (s x).net) encX encSigned :=
  computableInPolyTime_gapState_net.comp hs

/-- Curried polynomial-time `GapState.append` over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_gapState_append' {X : Type} {encX : X ↪ List Bool}
    {s piece : X → GapState}
    (hs : ComputableInPolyTime s encX encGapState)
    (hpiece : ComputableInPolyTime piece encX encGapState) :
    ComputableInPolyTime (fun x => (s x).append (piece x)) encX encGapState :=
  computableInPolyTime_gapState_mk'
    (bool_and' (computableInPolyTime_gapState_covered' hs)
      (computableInPolyTime_gapState_covered' hpiece))
    (computableInPolyTime_int_add' (computableInPolyTime_gapState_net' hs)
      (computableInPolyTime_gapState_net' hpiece))

/-- `GapState.append` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gapState_append :
    ComputableInPolyTime (fun p : GapState × GapState => p.1.append p.2)
      (encProd encGapState encGapState) encGapState :=
  computableInPolyTime_gapState_append' (fst encGapState encGapState) (snd encGapState encGapState)

/-- `GapState.valid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gapState_valid :
    ComputableInPolyTime GapState.valid encGapState encBool :=
  bool_or'
    (bool_not.comp computableInPolyTime_gapState_covered)
    (ComputableInPolyTime.beq computableInPolyTime_gapState_net (const (0 : Int)))

/-- Curried polynomial-time `GapState.valid` over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_gapState_valid' {X : Type} {encX : X ↪ List Bool}
    {s : X → GapState}
    (hs : ComputableInPolyTime s encX encGapState) :
    ComputableInPolyTime (fun x => (s x).valid) encX encBool :=
  computableInPolyTime_gapState_valid.comp hs

/-! ### 2. Polynomial-time `RayMatching.check` -/

/-- Curried polynomial-time `RayMatching.check` over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_check' {X : Type} {encX : X ↪ List Bool}
    {left right : X → Int} {top bottom : X → List Ray}
    (hleft : ComputableInPolyTime left encX encSigned)
    (hright : ComputableInPolyTime right encX encSigned)
    (htop : ComputableInPolyTime top encX (encList encRay))
    (hbottom : ComputableInPolyTime bottom encX (encList encRay)) :
    ComputableInPolyTime (fun x => check (left x) (right x) (top x) (bottom x)) encX encBool := by
  have hAnnTop : ComputableInPolyTime (fun x => annotate (left x) (top x))
      encX (encList (encProd encSigned encRay)) :=
    computableInPolyTime_annotate.comp (hleft.prod htop)
  have hAnnBot : ComputableInPolyTime (fun x => annotate 0 (bottom x))
      encX (encList (encProd encSigned encRay)) :=
    computableInPolyTime_annotate.comp ((const (0 : Int)).prod hbottom)
  have hSub : ComputableInPolyTime
      (fun x => (annotate (left x) (top x)).isSublist (annotate 0 (bottom x))) encX encBool :=
    (MapFolding.Complexity.isSublist_poly (encProd encSigned encRay)).comp (hAnnTop.prod hAnnBot)
  have hBalBot : ComputableInPolyTime (fun x => balance (bottom x)) encX encSigned :=
    computableInPolyTime_balance.comp hbottom
  have hBalTop : ComputableInPolyTime (fun x => balance (top x)) encX encSigned :=
    computableInPolyTime_balance.comp htop
  have hTotal : ComputableInPolyTime (fun x => left x + balance (top x) + right x) encX encSigned :=
    computableInPolyTime_int_add' (computableInPolyTime_int_add' hleft hBalTop) hright
  exact bool_and' hSub (hBalBot.decide_eq' hTotal)

/-- `RayMatching.check` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_check :
    ComputableInPolyTime
      (fun p : Int × Int × List Ray × List Ray => check p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encSigned (encProd encSigned (encProd (encList encRay) (encList encRay))))
      encBool :=
  let enc := encProd encSigned (encProd encSigned (encProd (encList encRay) (encList encRay)))
  let h := id' (encIn := enc)
  computableInPolyTime_check' h.fst' h.snd'.fst' h.snd'.snd'.fst' h.snd'.snd'.snd'

/-! ### 3. Polynomial-time `exposedTransition`, `checkFiniteTransition`, and `checkFiniteAtEnd` -/

/-- Curried polynomial-time `exposedTransition` over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_exposedTransition' {X : Type} {encX : X ↪ List Bool}
    {before : X → GapState} {top : X → List Ray}
    (hbefore : ComputableInPolyTime before encX encGapState)
    (htop : ComputableInPolyTime top encX (encList encRay)) :
    ComputableInPolyTime (fun x => exposedTransition (before x) (top x)) encX encGapState := by
  have hempty : ComputableInPolyTime (fun x => (top x).isEmpty) encX encBool :=
    (listIsEmpty' encRay).comp htop
  have hpiece : ComputableInPolyTime (fun _ : X => (⟨false, 0⟩ : GapState)) encX encGapState :=
    const (⟨false, 0⟩ : GapState)
  exact ite' hempty (computableInPolyTime_gapState_append' hbefore hpiece) hpiece

/-- `exposedTransition` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_exposedTransition :
    ComputableInPolyTime (fun p : GapState × List Ray => exposedTransition p.1 p.2)
      (encProd encGapState (encList encRay)) encGapState :=
  computableInPolyTime_exposedTransition'
    (fst encGapState (encList encRay)) (snd encGapState (encList encRay))

/-- Express `checkFiniteTransition` using `List.isEmpty` rather than pattern matching on `top`. -/
theorem checkFiniteTransition_eq_ite (before after : GapState) (top bottom : List Ray) :
    checkFiniteTransition before after top bottom =
      if top.isEmpty then
        decide (after = before.append ⟨true, balance bottom⟩)
      else
        let firstGap := balance bottom - balance top - after.net
        after.covered && (before.append ⟨true, firstGap⟩).valid &&
          check firstGap after.net top bottom := by
  cases top <;> rfl

/-- Curried polynomial-time `checkFiniteTransition` over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_checkFiniteTransition' {X : Type} {encX : X ↪ List Bool}
    {before after : X → GapState} {top bottom : X → List Ray}
    (hbefore : ComputableInPolyTime before encX encGapState)
    (hafter : ComputableInPolyTime after encX encGapState)
    (htop : ComputableInPolyTime top encX (encList encRay))
    (hbottom : ComputableInPolyTime bottom encX (encList encRay)) :
    ComputableInPolyTime
      (fun x => checkFiniteTransition (before x) (after x) (top x) (bottom x))
      encX encBool := by
  have hempty : ComputableInPolyTime (fun x => (top x).isEmpty) encX encBool :=
    (listIsEmpty' encRay).comp htop
  have hBalBot : ComputableInPolyTime (fun x => balance (bottom x)) encX encSigned :=
    computableInPolyTime_balance.comp hbottom
  have hBalTop : ComputableInPolyTime (fun x => balance (top x)) encX encSigned :=
    computableInPolyTime_balance.comp htop
  have hThen : ComputableInPolyTime
      (fun x => decide (after x = (before x).append ⟨true, balance (bottom x)⟩)) encX encBool :=
    hafter.decide_eq'
      (computableInPolyTime_gapState_append' hbefore
        (computableInPolyTime_gapState_mk' (const true) hBalBot))
  have hAfterCov : ComputableInPolyTime (fun x => (after x).covered) encX encBool :=
    computableInPolyTime_gapState_covered' hafter
  have hAfterNet : ComputableInPolyTime (fun x => (after x).net) encX encSigned :=
    computableInPolyTime_gapState_net' hafter
  have hFirstGap : ComputableInPolyTime
      (fun x => balance (bottom x) - balance (top x) - (after x).net) encX encSigned :=
    computableInPolyTime_int_sub' (computableInPolyTime_int_sub' hBalBot hBalTop) hAfterNet
  have hValidFirst : ComputableInPolyTime
      (fun x => ((before x).append ⟨true, balance (bottom x) - balance (top x) - (after x).net⟩).valid)
      encX encBool :=
    computableInPolyTime_gapState_valid'
      (computableInPolyTime_gapState_append' hbefore
        (computableInPolyTime_gapState_mk' (const true) hFirstGap))
  have hCheck : ComputableInPolyTime
      (fun x => check (balance (bottom x) - balance (top x) - (after x).net)
        (after x).net (top x) (bottom x)) encX encBool :=
    computableInPolyTime_check' hFirstGap hAfterNet htop hbottom
  have hElse := bool_and' (bool_and' hAfterCov hValidFirst) hCheck
  exact (ite' hempty hThen hElse).of_enc_eq fun x =>
    congrArg encBool (checkFiniteTransition_eq_ite (before x) (after x) (top x) (bottom x))

/-- `checkFiniteTransition` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkFiniteTransition :
    ComputableInPolyTime
      (fun p : GapState × GapState × List Ray × List Ray =>
        checkFiniteTransition p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encGapState (encProd encGapState (encProd (encList encRay) (encList encRay))))
      encBool :=
  let enc := encProd encGapState (encProd encGapState (encProd (encList encRay) (encList encRay)))
  let h := id' (encIn := enc)
  computableInPolyTime_checkFiniteTransition' h.fst' h.snd'.fst' h.snd'.snd'.fst' h.snd'.snd'.snd'

/-- Express `checkFiniteAtEnd` using `List.isEmpty` rather than pattern matching on `top`. -/
theorem checkFiniteAtEnd_eq_ite (before : GapState) (top bottom : List Ray) :
    checkFiniteAtEnd before top bottom =
      if top.isEmpty then
        (before.append ⟨true, balance bottom⟩).valid
      else
        checkFiniteTransition before ⟨true, 0⟩ top bottom := by
  cases top <;> rfl

/-- Curried polynomial-time `checkFiniteAtEnd` over an arbitrary encoded input. -/
@[fun_prop]
theorem computableInPolyTime_checkFiniteAtEnd' {X : Type} {encX : X ↪ List Bool}
    {before : X → GapState} {top bottom : X → List Ray}
    (hbefore : ComputableInPolyTime before encX encGapState)
    (htop : ComputableInPolyTime top encX (encList encRay))
    (hbottom : ComputableInPolyTime bottom encX (encList encRay)) :
    ComputableInPolyTime (fun x => checkFiniteAtEnd (before x) (top x) (bottom x)) encX encBool := by
  have hempty : ComputableInPolyTime (fun x => (top x).isEmpty) encX encBool :=
    (listIsEmpty' encRay).comp htop
  have hBalBot : ComputableInPolyTime (fun x => balance (bottom x)) encX encSigned :=
    computableInPolyTime_balance.comp hbottom
  have hThen : ComputableInPolyTime
      (fun x => ((before x).append ⟨true, balance (bottom x)⟩).valid) encX encBool :=
    computableInPolyTime_gapState_valid'
      (computableInPolyTime_gapState_append' hbefore
        (computableInPolyTime_gapState_mk' (const true) hBalBot))
  have hElse : ComputableInPolyTime
      (fun x => checkFiniteTransition (before x) ⟨true, 0⟩ (top x) (bottom x)) encX encBool :=
    computableInPolyTime_checkFiniteTransition' hbefore (const (⟨true, 0⟩ : GapState)) htop hbottom
  exact (ite' hempty hThen hElse).of_enc_eq fun x =>
    congrArg encBool (checkFiniteAtEnd_eq_ite (before x) (top x) (bottom x))

/-- `checkFiniteAtEnd` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkFiniteAtEnd :
    ComputableInPolyTime
      (fun p : GapState × List Ray × List Ray => checkFiniteAtEnd p.1 p.2.1 p.2.2)
      (encProd encGapState (encProd (encList encRay) (encList encRay)))
      encBool :=
  let enc := encProd encGapState (encProd (encList encRay) (encList encRay))
  let h := id' (encIn := enc)
  computableInPolyTime_checkFiniteAtEnd' h.fst' h.snd'.fst' h.snd'.snd'

end MapFolding.RayMatching
