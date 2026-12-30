import MapFolding.Complexity.Accounts
import MapFolding.Complexity.Prepare
import MapFolding.Complexity.Local

/-! Assemble the `Tests` record of `Local.lean` from raw cap and link tests,
and derive polynomial-time computability of `Common.wordCNF`. -/

namespace MapFolding.GluingCandidate
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-- Raw vertex-level port check: every port is either active in the mask or passes `cap`. -/
def rawVertexOK (cap : Opening → RawState → Nat → Bool) (x : Opening) (s : RawState) : Bool :=
  (maskBit s.2.2 0 || cap x s 0) &&
  (maskBit s.2.2 1 || cap x s 1) &&
  (maskBit s.2.2 2 || cap x s 2)

/-- Assemble the four local tests from raw cap and link tests. -/
def assembleTests (cap : Opening → RawState → Nat → Bool) (link : PairInput → Bool) : Tests where
  keep := keepCut
  sep p := sideOf p.1 p.2.1 p.2.2
  root p :=
    p.2.1.1 == p.1.2 &&
    rawStationFacesRight p.1.1 p.1.2 &&
    rawVertexOK cap p.1 p.2 &&
    rawCovers p.1 p.2 (sorted p.1 p.2)
  join p :=
    rawVertexOK cap p.1 p.2.1 &&
    rawVertexOK cap p.1 p.2.2 &&
    link p &&
    rawAccounts p.1 (sorted p.1 p.2.1) (sorted p.1 p.2.2) p.2.2
      (sideOf p.1 p.2.1 p.2.2) (sideOf p.1 p.2.2 p.2.1)

/-! ### Polynomial-time computability -/

theorem rawVertexOK_poly {cap : Opening → RawState → Nat → Bool}
    (hcap : ComputableInPolyTime (fun z : Opening × RawState × Nat => cap z.1 z.2.1 z.2.2)
      (encProd encOpening (encProd encState encUnary)) encBool)
    {X : Type} {ex : X ↪ List Bool} {x : X → Opening} {s : X → RawState}
    (hx : ComputableInPolyTime x ex encOpening)
    (hs : ComputableInPolyTime s ex encState) :
    ComputableInPolyTime (fun y => rawVertexOK cap (x y) (s y)) ex encBool := by
  have portOK (k : Nat) :
      ComputableInPolyTime (fun y => maskBit (s y).2.2 k || cap (x y) (s y) k) ex encBool :=
    bool_or.comp
      ((maskBit_poly hs.snd'.snd' (const k)).prod
        (hcap.comp (hx.prod (hs.prod (const k)))))
  exact bool_and.comp ((bool_and.comp ((portOK 0).prod (portOK 1))).prod (portOK 2))

theorem assembleTests_poly {cap : Opening → RawState → Nat → Bool} {link : PairInput → Bool}
    (hcap : ComputableInPolyTime (fun z : Opening × RawState × Nat => cap z.1 z.2.1 z.2.2)
      (encProd encOpening (encProd encState encUnary)) encBool)
    (hlink : ComputableInPolyTime link encPairInput encBool) :
    (assembleTests cap link).Poly where
  keep := keepCut_poly
  sep := by
    have hx := fst encOpening (encProd encState encState)
    have huv := snd encOpening (encProd encState encState)
    exact sideOf_poly hx huv.fst' huv.snd'
  root := by
    have hx := fst encOpening encState
    have hs := snd encOpening encState
    have hst := unary_beq hs.fst'.fst' hx.snd'
    have hright := computableInPolyTime_rawStationFacesRight.comp hx
    have hok := rawVertexOK_poly hcap hx hs
    have hcov := rawCovers_poly hx hs (sorted_poly hx hs)
    exact bool_and.comp
      ((bool_and.comp ((bool_and.comp (hst.prod hright)).prod hok)).prod hcov)
  join := by
    have hx := fst encOpening (encProd encState encState)
    have huv := snd encOpening (encProd encState encState)
    have hv := huv.fst'
    have hu := huv.snd'
    have hokv := rawVertexOK_poly hcap hx hv
    have hoku := rawVertexOK_poly hcap hx hu
    have hacc := rawAccounts_poly hx (sorted_poly hx hv) (sorted_poly hx hu) hu
      (sideOf_poly hx hv hu) (sideOf_poly hx hu hv)
    exact bool_and.comp
      ((bool_and.comp ((bool_and.comp (hokv.prod hoku)).prod hlink)).prod hacc)

/-! ### Correctness -/

theorem rawVertexOK_eq {cap : Opening → RawState → Nat → Bool}
    {w : List Junction} {e : Fin (w.length + 2)}
    (hcap : ∀ (v : Prepared w e) (p : Fin 3),
      cap (w, e.val) (rawState v) p.val = localCaps v p)
    (v : Prepared w e) :
    rawVertexOK cap (w, e.val) (rawState v) =
      (List.finRange 3).all fun p => v.active p || localCaps v p := by
  have hfin : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin]
  simp only [rawVertexOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
  have h0 : maskBit (rawState v).2.2 0 = v.active 0 := maskBit_eq v.mask.val 0
  have h1 : maskBit (rawState v).2.2 1 = v.active 1 := maskBit_eq v.mask.val 1
  have h2 : maskBit (rawState v).2.2 2 = v.active 2 := maskBit_eq v.mask.val 2
  have hc0 : cap (w, e.val) (rawState v) 0 = localCaps v 0 := hcap v 0
  have hc1 : cap (w, e.val) (rawState v) 1 = localCaps v 1 := hcap v 1
  have hc2 : cap (w, e.val) (rawState v) 2 = localCaps v 2 := hcap v 2
  rw [h0, h1, h2, hc0, hc1, hc2]

theorem assembleTests_correct {cap : Opening → RawState → Nat → Bool} {link : PairInput → Bool}
    {w : List Junction} {e : Fin (w.length + 2)}
    (hcap : ∀ (v : Prepared w e) (p : Fin 3),
      cap (w, e.val) (rawState v) p.val = localCaps v p)
    (hlink : ∀ {n : Nat} (c : Fin n → Prepared w e) (i j : Fin n),
      link ((w, e.val), rawState (c i), rawState (c j)) = edge c i j) :
    (assembleTests cap link).Correct w e where
  keep := keepCut_eq
  sep i j := sideOf_eq (Prepared.all w e).get i j
  root i := by
    let v := (Prepared.all w e).get i
    change ((v.candidate.station.val == e.val) &&
      rawStationFacesRight w e.val &&
      rawVertexOK cap (w, e.val) (rawState v) &&
      rawCovers (w, e.val) (rawState v) (sorted (w, e.val) (rawState v))) =
      ((v.state.gluing.station == e) &&
      stationFacesRight w e &&
      (List.finRange 3).all (fun p => v.active p || localCaps v p) &&
      (stationEntries w e).all (accountsFrom v none))
    have hst : (v.candidate.station.val == e.val) = (v.state.gluing.station == e) := by
      apply Bool.eq_iff_iff.mpr
      simp [Prepared.state, ExteriorCandidate.gluing, Fin.ext_iff]
    rw [hst, rawStationFacesRight_eq, rawVertexOK_eq hcap, sorted_eq, rawCovers_eq]
  join i j := by
    let c := (Prepared.all w e).get
    change (rawVertexOK cap (w, e.val) (rawState (c i)) &&
      rawVertexOK cap (w, e.val) (rawState (c j)) &&
      link ((w, e.val), rawState (c i), rawState (c j)) &&
      rawAccounts (w, e.val)
        (sorted (w, e.val) (rawState (c i))) (sorted (w, e.val) (rawState (c j)))
        (rawState (c j))
        (sideOf (w, e.val) (rawState (c i)) (rawState (c j)))
        (sideOf (w, e.val) (rawState (c j)) (rawState (c i)))) =
      (((List.finRange 3).all fun p => (c i).active p || localCaps (c i) p) &&
      ((List.finRange 3).all fun p => (c j).active p || localCaps (c j) p) &&
      edge c i j &&
      edgeAccounts c
        (BoundaryCut.StationCounts.build ((stationEntries w e).map Prod.snd)) i j)
    rw [rawVertexOK_eq hcap (c i), rawVertexOK_eq hcap (c j), hlink c i j,
      sorted_eq (c i), sorted_eq (c j), sideOf_eq c i j, sideOf_eq c j i, rawAccounts_eq c i j]

/-! ### Main theorem -/

theorem wordCNF_of_cap_link
    (cap : Opening → RawState → Nat → Bool) (link : PairInput → Bool)
    (hcap_poly : ComputableInPolyTime (fun z : Opening × RawState × Nat => cap z.1 z.2.1 z.2.2)
      (encProd encOpening (encProd encState encUnary)) encBool)
    (hlink_poly : ComputableInPolyTime link encPairInput encBool)
    (hcap_eq : ∀ {w : List Junction} {e : Fin (w.length + 2)} (v : Prepared w e) (p : Fin 3),
      cap (w, e.val) (rawState v) p.val = localCaps v p)
    (hlink_eq : ∀ {w : List Junction} {e : Fin (w.length + 2)} {n : Nat}
      (c : Fin n → Prepared w e) (i j : Fin n),
      link ((w, e.val), rawState (c i), rawState (c j)) = edge c i j) :
    ComputableInPolyTime Common.wordCNF (encList Common.encJunction) encCNF :=
  Common.wordCNF_poly_of_oracle (assembleTests cap link).oracle
    (assembleTests_poly hcap_poly hlink_poly).oracle_poly
    fun _ _ => (assembleTests_correct hcap_eq hlink_eq).agrees

end MapFolding.GluingCandidate
