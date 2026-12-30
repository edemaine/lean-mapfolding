import MapFolding.Complexity.Candidates
import MapFolding.Complexity.Stations

/-! Boundary coordinates for a raw cut, including the two unbounded
contacts. A failed computation leaves an ignored coordinate triple. -/

namespace MapFolding.GluingCandidate
open Turing.MultiTapeTM ComputableInPolyTime Common

def gapPosition (w : List Junction) (o p : Nat) (top : Bool) : Nat :=
  let dir := goingRight w p
  rotated (4 * (w.length + 1)) o
    (onFace w.length (2*p+1) (if top then !dir else dir))

def coordinates (x : Opening) (g : RawCandidate) : Bool × Nat × Nat × Nat :=
  let w := x.1
  let n := w.length
  let o := rawStationOnBoundary w x.2
  let s := rawOpenStation w x.2 g.1
  let t := g.2.1
  let b := g.2.2.1
  let hi := !(decide (t < n+1))
  let lo := !(decide (b < n+1))
  let i := t - (n+1)
  let j := b - (n+1)
  let period := 4 * (n+1)
  let upper := period + 2 * (n+2) - i
  let lower := period + 1 + j
  let root := g.1 == x.2
  let ok := if root then hi && lo && i == 0 && j == 0
    else !((hi && i == 0) || (lo && j == 0) || (hi && lo && i != j))
  (o.1 && s.1 && ok, s.2,
    if root || hi then upper else gapPosition w o.2 t true,
    if root then 0 else if lo then lower else gapPosition w o.2 b false)

def asContacts (data : Bool × Nat × Nat × Nat) : Option OpenCut :=
  if data.1 then some ⟨data.2.1, data.2.2.1, data.2.2.2⟩ else none

private theorem top_eq {n : Nat} (g : ExteriorCandidate n) :
    g.gluing.topGap = if h : g.top.val < n+1 then some ⟨g.top.val,h⟩ else none := by
  have val : g.gluing.top.val = min g.top.val (n+1) := rfl
  unfold topGap
  split <;> split <;> simp_all <;> omega

private theorem bottom_eq {n : Nat} (g : ExteriorCandidate n) :
    g.gluing.bottomGap = if h : g.bottom.val < n+1 then some ⟨g.bottom.val,h⟩ else none := by
  have val : g.gluing.bottom.val = min g.bottom.val (n+1) := rfl
  unfold bottomGap
  split <;> split <;> simp_all <;> omega

theorem coordinates_correct (w : List Junction) (e : Fin (w.length+2))
    (g : ExteriorCandidate w.length) :
    asContacts (coordinates (w,e.val) (rawCandidate g)) =
      ExteriorCandidate.openContacts w e g := by
  simp only [asContacts, coordinates, rawCandidate, rawStationOnBoundary_eq, rawOpenStation_eq,
    ExteriorCandidate.openContacts, top_eq, bottom_eq]
  cases stationOnBoundary w e with
  | none => rfl
  | some o =>
    cases openStation w e g.station with
    | none => rfl
    | some s =>
      by_cases root : g.station = e
      · by_cases ht : g.top.val < w.length+1 <;> by_cases hb : g.bottom.val < w.length+1 <;>
          simp [root, ht, hb]
        rfl
      · have ne : g.station.val ≠ e.val := fun h => root (Fin.ext h)
        by_cases ht : g.top.val < w.length+1 <;> by_cases hb : g.bottom.val < w.length+1 <;>
          simp [root, ne, ht, hb, gapPosition] <;> try rfl
        have swap (a b : Nat) (r : Option OpenCut) :
            (if (¬a = 0 ∧ ¬b = 0) ∧ a = b then r else none) =
              (if (a = 0 ∨ b = 0) ∨ ¬a = b then none else r) := by
          split <;> split <;> first | rfl | omega
        exact swap (g.top.val - (w.length+1)) (g.bottom.val - (w.length+1)) _

theorem gapPosition_poly {X : Type} {ex : X ↪ List Bool} {w : X → List Junction} {o p : X → Nat}
    (hw : ComputableInPolyTime w ex (encList encJunction))
    (ho : ComputableInPolyTime o ex encUnary) (hp : ComputableInPolyTime p ex encUnary)
    (top : Bool) : ComputableInPolyTime (fun x => gapPosition (w x) (o x) (p x) top)
      ex encUnary := by
  have hn := length_list' hw
  have hperiod := unary_mul' (const 4) (unary_add' hn (const 1))
  have hdir := computableInPolyTime_goingRight.comp (hw.prod hp)
  have hf := computableInPolyTime_onFace.comp (hn.prod
    ((unary_add' (unary_mul' (const 2) hp) (const 1)).prod
      (ite' (const (encOut := encBool) top) (bool_not.comp hdir) hdir)))
  exact computableInPolyTime_rotated.comp (hperiod.prod (ho.prod hf))

theorem coordinates_poly :
    ComputableInPolyTime (fun p : Opening × RawCandidate => coordinates p.1 p.2)
      (encProd encOpening encCandidate)
      (encProd encBool (encProd encUnary (encProd encUnary encUnary))) := by
  have hx := fst encOpening encCandidate
  have hg := snd encOpening encCandidate
  have hw := hx.fst'
  have hn := length_list' hw
  have ho := computableInPolyTime_rawStationOnBoundary.comp hx
  have hs := computableInPolyTime_rawOpenStation.comp (hw.prod (hx.snd'.prod hg.fst'))
  have ht := hg.snd'.fst'
  have hb := hg.snd'.snd'.fst'
  have hn1 := unary_add' hn (const 1)
  have hi := bool_not.comp (unary_lt' ht hn1)
  have lo := bool_not.comp (unary_lt' hb hn1)
  have i := unary_sub' ht hn1
  have j := unary_sub' hb hn1
  have period := unary_mul' (const 4) hn1
  have upper := unary_sub' (unary_add' period
    (unary_mul' (const 2) (unary_add' hn (const 2)))) i
  have lower := unary_add' (unary_add' period (const 1)) j
  have root := unary_beq hg.fst' hx.snd'
  have zi := unary_beq i (const 0)
  have zj := unary_beq j (const 0)
  have both := bool_and.comp (hi.prod lo)
  have okRoot := bool_and.comp ((bool_and.comp (both.prod zi)).prod zj)
  have bad := bool_or.comp ((bool_and.comp (hi.prod zi)).prod (bool_and.comp (lo.prod zj)))
  have badRank := bool_and.comp (both.prod (bool_not.comp (unary_beq i j)))
  have ok := ite' root okRoot (bool_not.comp (bool_or.comp (bad.prod badRank)))
  have valid := bool_and.comp ((bool_and.comp (ho.fst'.prod hs.fst')).prod ok)
  have up := ite' (bool_or.comp (root.prod hi)) upper (gapPosition_poly hw ho.snd' ht true)
  have down := ite' root (const 0) (ite' lo lower (gapPosition_poly hw ho.snd' hb false))
  exact valid.prod (hs.snd'.prod (up.prod down))

end MapFolding.GluingCandidate
