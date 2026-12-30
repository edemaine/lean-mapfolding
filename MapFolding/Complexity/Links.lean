import MapFolding.Complexity.Mouths
import MapFolding.Complexity.Facing

/-! The joining-edge test checks the order of exterior contacts and
matches the rays in the physical left-to-right direction. -/

namespace MapFolding.GluingCandidate
open Turing.MultiTapeTM ComputableInPolyTime Common

def orderedRanks (w : List Junction) (v u : RawState) (p : Nat) :=
  let i := rawRank w v
  let j := rawRank w u
  let m := rawMouth w v p
  if i.1 && j.1 && m.1 then
    if m.2.1 then decide (i.2 < j.2) else decide (j.2 < i.2)
  else true

def matchedPorts (w : List Junction) (v u : RawState) (p q : Nat) :=
  let a := rawMouth w v p
  let b := rawMouth w u q
  let l := rawEndpoint w v p
  let r := rawEndpoint w u q
  a.1 && b.1 &&
    (if a.2.1 then rawFacing w a.2 b.2 l r else rawFacing w b.2 a.2 r l)

def linkTest (z : PairInput) : Bool :=
  let x := z.1
  let v := z.2.1
  let u := z.2.2
  let i := sideOf x v u
  let j := sideOf x u v
  let p := sidePort x v i
  let q := sidePort x u j
  decide (i < 3) && decide (j < 3) && orderedRanks x.1 v u p && matchedPorts x.1 v u p q

variable {w : List Junction} {e : Fin (w.length + 2)}

theorem orderedRanks_eq (v u : Prepared w e) (p : Port) :
    orderedRanks w (rawState v) (rawState u) (portCode p) =
      match v.candidate.rank?, u.candidate.rank?, mouth w v.state.gluing p with
      | some i, some j, some m => if m.rightward then decide (i < j) else decide (j < i)
      | _, _, _ => true := by
  simp only [orderedRanks, rawRank_eq, rawMouth_eq]
  cases v.candidate.rank? <;> cases u.candidate.rank? <;> cases mouth w v.state.gluing p <;> rfl

theorem matchedPorts_eq (v u : Prepared w e) (p q : Port) :
    matchedPorts w (rawState v) (rawState u) (portCode p) (portCode q) =
      checkPortsWithCoverage w v.state u.state p q := by
  simp only [matchedPorts, rawEndpoint_eq, rawMouth_eq, checkPortsWithCoverage]
  cases mouth w v.state.gluing p <;> cases mouth w u.state.gluing q <;> try rfl
  simp only [optMouth, Option.isSome_some, Option.map_some, Option.getD_some,
    Bool.true_and, rawFacing_eq]
  rfl

theorem linkTest_eq {n : Nat} (c : Fin n → Prepared w e) (i j : Fin n) :
    linkTest ((w,e.val),rawState (c i),rawState (c j)) = edge c i j := by
  simp only [linkTest, sideOf_eq c, edge]
  cases (separation c).portOf i j with
  | none => rfl
  | some p =>
    cases (separation c).portOf j i with
    | none => simp [Rules.encodePort]
    | some q =>
      have valid (r : Fin 3) : decide (Rules.encodePort (some r) < 3) = true :=
        decide_eq_true r.isLt
      rw [valid p, valid q, Bool.true_and, Bool.true_and]
      simp only [Rules.encodePort, sidePort_eq, orderedRanks_eq, matchedPorts_eq]
      rfl

variable {X : Type} {ex : X ↪ List Bool} {word : X → List Junction} {v u : X → RawState}
  {p q : X → Nat}

theorem orderedRanks_poly (hw : ComputableInPolyTime word ex (encList encJunction))
    (hv : ComputableInPolyTime v ex encState) (hu : ComputableInPolyTime u ex encState)
    (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun z => orderedRanks (word z) (v z) (u z) (p z)) ex encBool := by
  have i := rawRank_poly hw hv
  have j := rawRank_poly hw hu
  have m := rawMouth_poly hw hv hp
  have valid := bool_and.comp ((bool_and.comp (i.fst'.prod j.fst')).prod m.fst')
  exact ite' valid (ite' m.snd'.fst' (unary_lt' i.snd' j.snd') (unary_lt' j.snd' i.snd'))
    (const true)

theorem matchedPorts_poly (hw : ComputableInPolyTime word ex (encList encJunction))
    (hv : ComputableInPolyTime v ex encState) (hu : ComputableInPolyTime u ex encState)
    (hp : ComputableInPolyTime p ex encUnary) (hq : ComputableInPolyTime q ex encUnary) :
    ComputableInPolyTime (fun z => matchedPorts (word z) (v z) (u z) (p z) (q z)) ex encBool := by
  have a := rawMouth_poly hw hv hp
  have b := rawMouth_poly hw hu hq
  have l := rawEndpoint_poly hw hv hp
  have r := rawEndpoint_poly hw hu hq
  have ok := bool_and.comp (a.fst'.prod b.fst')
  exact bool_and.comp (ok.prod (ite' a.snd'.fst'
    (rawFacing_poly hw a.snd' b.snd' l r) (rawFacing_poly hw b.snd' a.snd' r l)))

theorem linkTest_poly : ComputableInPolyTime linkTest encPairInput encBool := by
  have x := fst encOpening (encProd encState encState)
  have vu := snd encOpening (encProd encState encState)
  have v := vu.fst'
  have u := vu.snd'
  have i := sideOf_poly x v u
  have j := sideOf_poly x u v
  have p := sidePort_poly x v i
  have q := sidePort_poly x u j
  have ok := bool_and.comp ((unary_lt' i (const 3)).prod (unary_lt' j (const 3)))
  have first := bool_and.comp (ok.prod (orderedRanks_poly x.fst' v u p))
  exact bool_and.comp (first.prod (matchedPorts_poly x.fst' v u p q))

end MapFolding.GluingCandidate
