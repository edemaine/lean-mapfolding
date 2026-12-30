import MapFolding.Complexity.MouthData
import MapFolding.Complexity.Slices
import MapFolding.Complexity.Transitions

/-!
# Polynomial-time facing strip check

Total raw version of `checkFacingWithCoverage` operating on `MouthData` and
`Bool × GapState`, together with exact agreement (`rawFacing_eq`) and a
curried polynomial-time computability certificate (`rawFacing_poly`).
-/

namespace MapFolding.GluingCandidate

open RayMatching Turing.MultiTapeTM ComputableInPolyTime

/-- Total raw version of `checkFacingWithCoverage` on `MouthData` and encoded endpoint states. -/
def rawFacing (w : List Junction) (left right : MouthData) (before after : Bool × GapState) :
    Bool :=
  if left.1 && !right.1 then
    let top := rawBoundarySlice w left.2.1 right.2.1
    let bottom := rawBoundarySlice w left.2.2 right.2.2
    if top.1 && bottom.1 then
      let start := if before.1 then before.2 else GapState.initial
      if top.2.1 then
        if bottom.2.1 then
          if after.1 then
            checkFiniteTransition start after.2 top.2.2 bottom.2.2
          else
            checkFiniteAtEnd start top.2.2 bottom.2.2
        else
          let finish := exposedTransition start top.2.2
          if after.1 then
            decide (finish = after.2)
          else
            finish.valid
      else
        true
    else
      false
  else
    false

/-- `rawFacing` agrees exactly with `checkFacingWithCoverage` on encoded mouths and endpoints. -/
theorem rawFacing_eq (w : List Junction) (a b : Mouth w.length) (s t : Option GapState) :
    rawFacing w (mouthData a) (mouthData b) (endData s) (endData t) =
      checkFacingWithCoverage w a b s t := by
  have hstart : (if (endData s).1 then (endData s).2 else GapState.initial) =
      s.getD GapState.initial := by
    cases s <;> rfl
  rcases a with ⟨ar, au, al, ao⟩
  rcases b with ⟨br, bu, bl, bo⟩
  dsimp only [rawFacing, checkFacingWithCoverage, readStrip, mouthData]
  cases ar <;> cases br
  · rfl
  · rfl
  · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    have htop : rawBoundarySlice w (gapData au) (gapData bu) =
        ((boundarySlice w au bu).isSome,
          ((boundarySlice w au bu).getD none).isSome,
          ((boundarySlice w au bu).getD none).getD []) :=
      rawBoundarySlice_eq w au bu
    have hbot : rawBoundarySlice w (gapData al) (gapData bl) =
        ((boundarySlice w al bl).isSome,
          ((boundarySlice w al bl).getD none).isSome,
          ((boundarySlice w al bl).getD none).getD []) :=
      rawBoundarySlice_eq w al bl
    simp only [htop, hbot]
    cases boundarySlice w au bu with
    | none => rfl
    | some topOpt =>
      cases boundarySlice w al bl with
      | none => rfl
      | some botOpt =>
        simp only [Option.isSome_some, Option.getD_some, Bool.and_self, ↓reduceIte, hstart]
        cases topOpt with
        | none => rfl
        | some top =>
          cases botOpt with
          | none =>
            cases t <;> rfl
          | some bottom =>
            cases t <;> rfl
  · rfl

/-- `rawFacing` is computable in polynomial time over an arbitrary encoded input. -/
theorem rawFacing_poly {X : Type} {ex : X ↪ List Bool}
    {w : X → List Junction} {left right : X → MouthData} {before after : X → Bool × GapState}
    (hw : ComputableInPolyTime w ex (encList Common.encJunction))
    (hleft : ComputableInPolyTime left ex encMouthData)
    (hright : ComputableInPolyTime right ex encMouthData)
    (hbefore : ComputableInPolyTime before ex encEndData)
    (hafter : ComputableInPolyTime after ex encEndData) :
    ComputableInPolyTime
      (fun x => rawFacing (w x) (left x) (right x) (before x) (after x))
      ex encBool := by
  unfold rawFacing
  have hdir := bool_and' hleft.fst' (bool_not.comp hright.fst')
  have htop := computableInPolyTime_rawBoundarySlice' hw hleft.snd'.fst' hright.snd'.fst'
  have hbot := computableInPolyTime_rawBoundarySlice' hw hleft.snd'.snd' hright.snd'.snd'
  have hvalid := bool_and' htop.fst' hbot.fst'
  have hstart := ite' hbefore.fst' hbefore.snd' (const GapState.initial)
  have hfin := ite' hafter.fst'
    (computableInPolyTime_checkFiniteTransition' hstart hafter.snd' htop.snd'.snd' hbot.snd'.snd')
    (computableInPolyTime_checkFiniteAtEnd' hstart htop.snd'.snd' hbot.snd'.snd')
  have hfinish := computableInPolyTime_exposedTransition' hstart htop.snd'.snd'
  have hexp := ite' hafter.fst'
    (hfinish.decide_eq' hafter.snd')
    (computableInPolyTime_gapState_valid' hfinish)
  have hbody := ite' htop.snd'.fst' (ite' hbot.snd'.fst' hfin hexp) (const true)
  exact ite' hdir (ite' hvalid hbody (const false)) (const false)

end MapFolding.GluingCandidate
