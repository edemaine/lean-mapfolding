import MapFolding.Complexity.Combine
import MapFolding.Complexity.Candidates

/-! From tests of individual cuts to the polynomial-time decision procedure.
The opening and the natural coordinates of at most two cuts are the only
inputs to any test. -/

namespace MapFolding.Common
open Cslib.Complexity Turing.MultiTapeTM

/-- The only data needed to emit the complete formula are the candidate
count and the four local tests at a single opening. Out-of-range indices
are never queried by the reduction. -/
theorem wordCNF_poly_of_oracle
    (r : Rules.RawOracle (List Junction × Nat))
    (poly : r.PolyTime (encProd (encList encJunction) encUnary))
    (agree : ∀ w : List Junction, ∀ e : Fin (w.length + 2),
      r.Agrees (w, e.val) (GluingCandidate.hornOracles w e)) :
    ComputableInPolyTime wordCNF (encList encJunction) encCNF := by
  unfold wordCNF
  refine Blocks.computableInPolyTime_combine
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_list encJunction)
      (ComputableInPolyTime.const 2))
    (Rules.computableInPolyTime_rawRefutationCNF r poly) ?_
  exact fun w e => Rules.rawRefutationCNF_eq (agree w e)

end MapFolding.Common

namespace MapFolding.GluingCandidate
open Common Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

def maskBit (mask p : Nat) : Bool :=
  mask / (if p == 0 then 1 else if p == 1 then 2 else 4) % 2 == 1

theorem maskBit_eq (mask : Nat) (p : Fin 3) :
    maskBit mask p.val = mask.testBit p.val := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> simp [maskBit]

theorem maskBit_poly {X : Type} {ex : X ↪ List Bool} {m p : X → Nat}
    (hm : ComputableInPolyTime m ex encUnary) (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun x => maskBit (m x) (p x)) ex encBool :=
  unary_beq (unary_mod' (unary_div' hm
    (ite' (unary_beq hp (const 0)) (const 1)
      (ite' (unary_beq hp (const 1)) (const 2) (const 4)))) (const 2)) (const 1)

abbrev CutInput := Opening × RawState
abbrev PairInput := Opening × RawState × RawState
def encCutInput := encProd encOpening encState
def encPairInput := encProd encOpening (encProd encState encState)

structure Tests where
  keep : Opening → RawCandidate → Bool
  sep : PairInput → Nat
  root : CutInput → Bool
  join : PairInput → Bool

structure Tests.Poly (t : Tests) : Prop where
  keep : ComputableInPolyTime (fun p : Opening × RawCandidate => t.keep p.1 p.2)
    (encProd encOpening encCandidate) encBool
  sep : ComputableInPolyTime t.sep encPairInput encUnary
  root : ComputableInPolyTime t.root encCutInput encBool
  join : ComputableInPolyTime t.join encPairInput encBool

def stateAt (t : Tests) (x : Opening) (i : Nat) : RawState :=
  (states t.keep x).getD i ((0,0,0,0),false,0)

def Tests.oracle (t : Tests) : Rules.RawOracle Opening where
  n x := (states t.keep x).length
  active x i p := maskBit (stateAt t x i).2.2 p
  separate x i j := t.sep (x, stateAt t x i, stateAt t x j)
  rootOK x i := t.root (x, stateAt t x i)
  edgeGuard x i j _ := t.join (x, stateAt t x i, stateAt t x j)

theorem Tests.Poly.stateAt_poly {t : Tests} (h : t.Poly)
    {X : Type} {ex : X ↪ List Bool} {x : X → Opening} {i : X → Nat}
    (hx : ComputableInPolyTime x ex encOpening) (hi : ComputableInPolyTime i ex encUnary) :
    ComputableInPolyTime (fun y => stateAt t (x y) (i y)) ex encState :=
  listGetDWithInput ((states_poly h.keep).comp hx) hi _

theorem Tests.Poly.oracle_poly {t : Tests} (h : t.Poly) : t.oracle.PolyTime encOpening := by
  have x := fst encOpening (encProd encUnary encUnary)
  have ij := snd encOpening (encProd encUnary encUnary)
  have a := h.stateAt_poly x ij.fst'
  have b := h.stateAt_poly x ij.snd'
  refine ⟨length_list' (states_poly h.keep), maskBit_poly a.snd'.snd' ij.snd',
    h.sep.comp (x.prod (a.prod b)), ?_, ?_⟩
  · have y := fst encOpening encUnary
    exact h.root.comp (y.prod (h.stateAt_poly y (snd encOpening encUnary)))
  · have y := fst encOpening (encProd encUnary (encProd encUnary encUnary))
    have ijq := snd encOpening (encProd encUnary (encProd encUnary encUnary))
    exact h.join.comp (y.prod ((h.stateAt_poly y ijq.fst').prod
      (h.stateAt_poly y ijq.snd'.fst')))

variable {w : List Junction} {e : Fin (w.length + 2)}

def localCaps (v : Prepared w e) (p : Fin 3) := checkCap w e v.state (v.port p)

def indexed (w : List Junction) (e : Fin (w.length + 2)) :=
  let entries := stationEntries w e
  oraclesFromTables w e (Prepared.all w e).get entries
    (BoundaryCut.StationCounts.build (entries.map Prod.snd)) localCaps

abbrev atIndex (i : Fin (Prepared.all w e).length) := rawState ((Prepared.all w e).get i)

structure Tests.Correct (t : Tests) (w : List Junction) (e : Fin (w.length + 2)) : Prop where
  keep : ∀ g, t.keep (w,e.val) (rawCandidate g) =
    (Prepared.withMask w e g false 0).isSome
  sep : ∀ i j, t.sep ((w,e.val), atIndex i, atIndex j) =
    Rules.encodePort ((indexed w e).separate i j)
  root : ∀ i, t.root ((w,e.val), atIndex i) = (indexed w e).rootOK i
  join : ∀ i j, t.join ((w,e.val), atIndex i, atIndex j) = (indexed w e).openEdge i j

theorem Tests.Correct.agrees {t : Tests} (h : t.Correct w e) :
    t.oracle.Agrees (w,e.val) (hornOracles w e) := by
  have get (i : Fin (Prepared.all w e).length) : stateAt t (w,e.val) i.val = atIndex i := by
    simp only [stateAt, states_eq h.keep, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
      Option.getD_some, atIndex, List.get_eq_getElem]
  have eq : hornOracles w e = indexed w e := searchOracles_eq_fromTables w e localCaps
  constructor
  · exact (congrArg List.length (states_eq h.keep)).trans (List.length_map _)
  · intro i p
    simp only [Tests.oracle, get i, maskBit_eq, eq]
    rfl
  · intro i j
    simp only [Tests.oracle, get i, get j, eq, h.sep]
  · intro i
    simp only [Tests.oracle, get i, eq, h.root]
  · intro i j q
    rw [horn_edgeGuard, eq]
    simp only [Tests.oracle, get i, get j, h.join]

theorem Tests.mem_P (t : Tests) (poly : t.Poly) (correct : ∀ w e, t.Correct w e) :
    {x | language 2 x} ∈ P Common.encInput :=
  twoRows_mem_P_of_wordCNF (wordCNF_poly_of_oracle t.oracle poly.oracle_poly
    fun w e => (correct w e).agrees)

end MapFolding.GluingCandidate
