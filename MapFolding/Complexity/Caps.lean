import MapFolding.Complexity.Facing
import MapFolding.Complexity.Mouths
import MapFolding.Complexity.RunEnds

/-! Cap tests for a finite turn, an exterior contact, and the opening slit. -/

namespace MapFolding.GluingCandidate
open RayMatching Turing.MultiTapeTM ComputableInPolyTime Common

def closedTip (w : List Junction) (v : RawState) (p : Nat) : Bool :=
  let m := rawMouth w v p
  let c := rawFiniteCap w m.2
  let g := rawEndpoint w v p
  m.1 && c.1 &&
    if m.2.1 then rawFacing w m.2 c.2 g (endData none)
    else rawFacing w c.2 m.2 (endData none) g

def openingTip (x : Opening) (v : RawState) (p : Nat) : Bool :=
  let a := rawIncident x.1 x.2
  let m := rawMouth x.1 v p
  let g := rawEndpoint x.1 v p
  let slit : MouthData := (true,(true,a.2.2.2),(false,0))
  a.1 && a.2.1 && m.1 && !m.2.2.2.1 &&
    rawFacing x.1 slit m.2 (endData none) g

def outsideTip (x : Opening) (v : RawState) (p : Nat) : Bool :=
  !(wallGap x.1.length v.1.2.1).1 && !(wallGap x.1.length v.1.2.2.1).1 &&
    (p == 2 || (p == 1 && v.1.1 == x.2))

def capTest (x : Opening) (v : RawState) (i : Nat) : Bool :=
  let p := sidePort x v i
  closedTip x.1 v p || outsideTip x v p || openingTip x v p

variable {w : List Junction} {e : Fin (w.length + 2)}

theorem closedTip_eq (v : Prepared w e) (p : Port) :
    closedTip w (rawState v) (portCode p) = checkFiniteCap w v.state p := by
  simp only [closedTip, rawMouth_eq, rawEndpoint_eq, checkFiniteCap]
  cases mouth w v.state.gluing p with
  | none => rfl
  | some m =>
    simp only [optMouth, Option.map_some, Option.getD_some, Option.isSome_some, Bool.true_and,
      rawFiniteCap_eq]
    cases finiteCap w m with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.getD_some, Option.isSome_some, Bool.true_and,
        rawFacing_eq]
      rfl

theorem openingTip_eq (v : Prepared w e) (p : Port) :
    openingTip (w,e.val) (rawState v) (portCode p) = checkOpeningStrip w e v.state p := by
  simp only [openingTip, rawIncident_eq, rawMouth_eq, rawEndpoint_eq, checkOpeningStrip]
  cases incidentGaps w e with
  | none => rfl
  | some a =>
    rcases a with ⟨_|_,up,lo⟩
    · rfl
    cases mouth w v.state.gluing p with
    | none => rfl
    | some tip =>
      have h := rawFacing_eq w ⟨true,some lo,none,0⟩ tip none (endpointState v.state p)
      change (!tip.lower.isSome && _) = (tip.lower.isNone && _)
      rw [← h]
      cases tip.lower <;> rfl

theorem outsideTip_eq (v : Prepared w e) (p : Port) :
    outsideTip (w,e.val) (rawState v) (portCode p) =
      (v.state.gluing.topGap.isNone && v.state.gluing.bottomGap.isNone &&
        (p == .opposite || (p == .lower && v.state.gluing.station == e))) := by
  simp only [outsideTip, rawState, rawCandidate, wallGap_top, wallGap_bottom,
    gapData, Prepared.state]
  cases p <;> cases v.candidate.gluing.topGap <;> cases v.candidate.gluing.bottomGap <;> rfl

theorem capTest_eq (v : Prepared w e) (p : Fin 3) :
    capTest (w,e.val) (rawState v) p.val = localCaps v p := by
  simp only [capTest, sidePort_eq, closedTip_eq, openingTip_eq, outsideTip_eq]
  rfl

variable {X : Type} {ex : X ↪ List Bool} {x : X → Opening} {v : X → RawState}
  {p : X → Nat}

theorem closedTip_poly {word : X → List Junction}
    (hw : ComputableInPolyTime word ex (encList encJunction))
    (hv : ComputableInPolyTime v ex encState) (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun z => closedTip (word z) (v z) (p z)) ex encBool := by
  have m := rawMouth_poly hw hv hp
  have c := rawFiniteCap_poly hw m.snd'
  have g := rawEndpoint_poly hw hv hp
  have ok := bool_and.comp (m.fst'.prod c.fst')
  exact bool_and.comp (ok.prod (ite' m.snd'.fst'
    (rawFacing_poly hw m.snd' c.snd' g (const (endData none)))
    (rawFacing_poly hw c.snd' m.snd' (const (endData none)) g)))

theorem openingTip_poly (hx : ComputableInPolyTime x ex encOpening)
    (hv : ComputableInPolyTime v ex encState) (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun z => openingTip (x z) (v z) (p z)) ex encBool := by
  have a := rawIncident_poly hx.fst' hx.snd'
  have m := rawMouth_poly hx.fst' hv hp
  have g := rawEndpoint_poly hx.fst' hv hp
  have yes := const (encIn := ex) (encOut := encBool) true
  have slit := yes.prod ((yes.prod a.snd'.snd'.snd').prod
    (const (encOut := encGapData) (false,0)))
  have atOpening := bool_and.comp (a.fst'.prod a.snd'.fst')
  have valid := bool_and.comp (atOpening.prod m.fst')
  have ok := bool_and.comp (valid.prod (bool_not.comp m.snd'.snd'.snd'.fst'))
  exact bool_and.comp (ok.prod (rawFacing_poly hx.fst' slit m.snd' (const (endData none)) g))

theorem outsideTip_poly (hx : ComputableInPolyTime x ex encOpening)
    (hv : ComputableInPolyTime v ex encState) (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun z => outsideTip (x z) (v z) (p z)) ex encBool := by
  have n := length_list' hx.fst'
  have t := bool_not.comp (wallGap_poly n hv.fst'.snd'.fst').fst'
  have b := bool_not.comp (wallGap_poly n hv.fst'.snd'.snd'.fst').fst'
  have lower := bool_and.comp ((unary_beq hp (const 1)).prod (unary_beq hv.fst'.fst' hx.snd'))
  have yes := bool_or.comp ((unary_beq hp (const 2)).prod lower)
  exact bool_and.comp ((bool_and.comp (t.prod b)).prod yes)

theorem capTest_poly :
    ComputableInPolyTime (fun z : Opening × RawState × Nat => capTest z.1 z.2.1 z.2.2)
      (encProd encOpening (encProd encState encUnary)) encBool := by
  have x := fst encOpening (encProd encState encUnary)
  have vp := snd encOpening (encProd encState encUnary)
  have v := vp.fst'
  have p := sidePort_poly x v vp.snd'
  have first := bool_or.comp ((closedTip_poly x.fst' v p).prod (outsideTip_poly x v p))
  exact bool_or.comp (first.prod (openingTip_poly x v p))

end MapFolding.GluingCandidate
