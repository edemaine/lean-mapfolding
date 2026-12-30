import MapFolding.Complexity.MouthData

/-!
# Polynomial-time run-end scans and finite cap closure

In namespace `MapFolding.GluingCandidate`, this module defines raw `Nat`-indexed
versions `rawRunEnd` and `rawFiniteCap` of `runEnd` and `finiteCap` from
`MapFolding.GluingOracle`, proves exact agreement on all valid inputs, and
certifies polynomial-time computability in `Turing.MultiTapeTM.ComputableInPolyTime`.
-/

namespace MapFolding.GluingCandidate

open RayMatching Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Raw definitions -/

/-- Test whether a junction is a ray (`north` or `south`). -/
def isRay (j : Junction) : Bool :=
  (j == .north) || (j == .south)

/-- Length of the longest leading run of ray junctions, computed by counting
indices whose prefix consists solely of rays. -/
def rayPrefixLen (l : List Junction) : Nat :=
  (List.range l.length).countP fun i => (l.take (i + 1)).all isRay

/-- Raw `Nat`-indexed version of `runEnd`, returning `(station, gap)`. -/
def rawRunEnd (w : List Junction) (gap : Nat) (rightward : Bool) : Nat × Nat :=
  if rightward == goingRight w gap then
    let ahead := rayPrefixLen (w.drop gap)
    (gap + ahead + 1, gap + ahead)
  else
    let ahead := rayPrefixLen (w.take gap).reverse
    let i := gap - ahead
    (i, i)

/-- Raw version of `finiteCap`, returning `(isSome, mouthData)` in agreement
with `optMouth (finiteCap w m)`. -/
def rawFiniteCap (w : List Junction) (m : MouthData) : Bool × MouthData :=
  let noneRes : Bool × MouthData := (false, (false, (false, 0), (false, 0)))
  if m.2.1.1 && m.2.2.1 then
    let u := rawRunEnd w m.2.1.2 m.1
    let l := rawRunEnd w m.2.2.2 m.1
    if u.1 == l.1 then
      let station := u.1
      let j := w.getD (station - 1) .north
      let correctTurn :=
        if j == .east then u.2 + 1 == station && l.2 == station
        else if j == .west then l.2 + 1 == station && u.2 == station
        else false
      if correctTurn then (true, (!m.1, (true, u.2), (true, l.2)))
      else noneRes
    else noneRes
  else noneRes

/-! ### 2. Correctness lemmas -/

private theorem isRay_eq (j : Junction) : isRay j = (toRay j).isSome := by
  cases j <;> rfl

private theorem countP_range_take_all {α : Type*} (p : α → Bool) (l : List α) :
    (List.range l.length).countP (fun i => (l.take (i + 1)).all p) = (l.takeWhile p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [Nat.succ_eq_add_one, List.take_succ_cons, List.take_zero, List.all_cons,
      List.all_nil, Bool.and_true, Function.comp_def, List.takeWhile_cons]
    cases hp : p a
    · simp
    · simp only [Bool.true_and, ↓reduceIte, List.length_cons]
      rw [ih]

theorem rayPrefixLen_eq (l : List Junction) :
    rayPrefixLen l = (l.takeWhile (fun j => (toRay j).isSome)).length := by
  have hfun : isRay = fun j => (toRay j).isSome := funext isRay_eq
  rw [rayPrefixLen, hfun]
  exact countP_range_take_all (fun j => (toRay j).isSome) l

theorem rawRunEnd_eq (w : List Junction) (gap : Fin (w.length + 1)) (rightward : Bool) :
    rawRunEnd w gap.val rightward =
      ((runEnd w gap rightward).station.val, (runEnd w gap rightward).gap.val) := by
  unfold rawRunEnd runEnd
  by_cases h : rightward = goingRight w gap.val
  · simp [h, rayPrefixLen_eq]
  · simp [h, rayPrefixLen_eq]

theorem rawFiniteCap_eq (w : List Junction) (m : Mouth w.length) :
    rawFiniteCap w (mouthData m) = optMouth (finiteCap w m) := by
  cases hup : m.upper with
  | none =>
    simp [rawFiniteCap, mouthData, gapData, optMouth, finiteCap, hup]
  | some upper =>
    cases hlo : m.lower with
    | none =>
      simp [rawFiniteCap, mouthData, gapData, optMouth, finiteCap, hup, hlo]
    | some lower =>
      simp only [rawFiniteCap, mouthData, gapData, hup, hlo, Option.isSome_some,
        Option.map_some, Option.getD_some, Bool.and_self, ↓reduceIte,
        rawRunEnd_eq w upper m.rightward, rawRunEnd_eq w lower m.rightward,
        finiteCap, Option.bind_eq_bind, Option.bind_some]
      set u := runEnd w upper m.rightward
      set l := runEnd w lower m.rightward
      by_cases hst : u.station = l.station
      · simp only [hst, beq_self_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
        cases htok : w[l.station.val - 1]? with
        | none =>
          simp [optMouth]
        | some j =>
          cases j
          · simp [optMouth]
          · simp [optMouth]
          · cases (u.gap.val + 1 == l.station.val && l.gap.val == l.station.val) <;>
              simp [optMouth, mouthData, gapData]
          · cases (l.gap.val + 1 == l.station.val && u.gap.val == l.station.val) <;>
              simp [optMouth, mouthData, gapData]
      · have hval : u.station.val ≠ l.station.val := fun hv => hst (Fin.ext hv)
        simp [hst, hval, optMouth]

/-! ### 3. Polynomial-time computability -/

theorem isRay_poly :
    ComputableInPolyTime isRay Common.encJunction encBool :=
  bool_or' (ComputableInPolyTime.beq id' (const Junction.north))
    (ComputableInPolyTime.beq id' (const Junction.south))

theorem rayPrefixLen_poly {X : Type} {ex : X ↪ List Bool} {l : X → List Junction}
    (hl : ComputableInPolyTime l ex (encList Common.encJunction)) :
    ComputableInPolyTime (fun x => rayPrefixLen (l x)) ex encUnary := by
  unfold rayPrefixLen
  have hrange : ComputableInPolyTime (fun x => List.range (l x).length) ex (encList encUnary) :=
    range.comp (length_list' hl)
  have hx := fst ex encUnary
  have hi := snd ex encUnary
  have htake : ComputableInPolyTime (fun p : X × Nat => (l p.1).take (p.2 + 1))
      (encProd ex encUnary) (encList Common.encJunction) :=
    listTakeWithInput (hl.comp hx) (unary_add' hi (const 1))
  have hall : ComputableInPolyTime (fun p : X × Nat => ((l p.1).take (p.2 + 1)).all isRay)
      (encProd ex encUnary) encBool :=
    allWithInput htake (isRay_poly.comp (snd (encProd ex encUnary) Common.encJunction))
  exact countPWithInput hrange hall

theorem rawRunEnd_poly {X : Type} {ex : X ↪ List Bool}
    {w : X → List Junction} {gap : X → Nat} {rightward : X → Bool}
    (hw : ComputableInPolyTime w ex (encList Common.encJunction))
    (hg : ComputableInPolyTime gap ex encUnary)
    (hr : ComputableInPolyTime rightward ex encBool) :
    ComputableInPolyTime (fun x => rawRunEnd (w x) (gap x) (rightward x))
      ex (encProd encUnary encUnary) := by
  unfold rawRunEnd
  have hgr := computableInPolyTime_goingRight.comp (hw.prod hg)
  have hdir := ComputableInPolyTime.beq hr hgr
  have haheadFwd := rayPrefixLen_poly (listDropWithInput hw hg)
  have hsum := unary_add' hg haheadFwd
  have hfwd := (unary_add' hsum (const 1)).prod hsum
  have haheadBack := rayPrefixLen_poly
    ((listReverse Common.encJunction).comp (listTakeWithInput hw hg))
  have hi := unary_sub' hg haheadBack
  have hback := hi.prod hi
  exact ite' hdir hfwd hback

theorem rawFiniteCap_poly {X : Type} {ex : X ↪ List Bool}
    {w : X → List Junction} {m : X → MouthData}
    (hw : ComputableInPolyTime w ex (encList Common.encJunction))
    (hm : ComputableInPolyTime m ex encMouthData) :
    ComputableInPolyTime (fun x => rawFiniteCap (w x) (m x))
      ex (encProd encBool encMouthData) := by
  unfold rawFiniteCap
  have hm' : ComputableInPolyTime m ex
      (encProd encBool (encProd (encProd encBool encUnary) (encProd encBool encUnary))) := hm
  have hdir := hm'.fst'
  have hup := hm'.snd'.fst'
  have hlo := hm'.snd'.snd'
  have hboth := bool_and' hup.fst' hlo.fst'
  have hu := rawRunEnd_poly hw hup.snd' hdir
  have hl := rawRunEnd_poly hw hlo.snd' hdir
  have hst := hu.fst'
  have hsame := unary_beq hst hl.fst'
  have hj := (computableInPolyTime_junctionGetD .north).comp (hw.prod (unary_sub' hst (const 1)))
  have heastCond := bool_and'
    (unary_beq (unary_add' hu.snd' (const 1)) hst)
    (unary_beq hl.snd' hst)
  have hwestCond := bool_and'
    (unary_beq (unary_add' hl.snd' (const 1)) hst)
    (unary_beq hu.snd' hst)
  have hturn := ite' (ComputableInPolyTime.beq hj (const Junction.east)) heastCond
    (ite' (ComputableInPolyTime.beq hj (const Junction.west)) hwestCond (const false))
  have hnone : ComputableInPolyTime
      (fun _ : X => (false, (false, (false, 0), (false, 0))))
      ex (encProd encBool encMouthData) :=
    const (false, (false, (false, 0), (false, 0)))
  have hres : ComputableInPolyTime
      (fun x => (true, (!(m x).1, (true, (rawRunEnd (w x) (m x).2.1.2 (m x).1).2),
        (true, (rawRunEnd (w x) (m x).2.2.2 (m x).1).2))))
      ex (encProd encBool encMouthData) :=
    (const true).prod ((bool_not.comp hdir).prod
      (((const true).prod hu.snd').prod ((const true).prod hl.snd')))
  exact ite' hboth (ite' hsame (ite' hturn hres hnone) hnone) hnone

end MapFolding.GluingCandidate
