import MapFolding.StripCost
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Init.Data.Vector.OfFn

/-! Tabulating the strip test. Its inputs are the four wall gaps and
the two coverage states. Station labels and exterior ranks do not enter
the test after the mouths have been read. -/

namespace MapFolding.GluingCandidate

open Cslib.Algorithms.Lean RayMatching

private abbrev MouthCode (n : Nat) := Fin ((n + 2) * (n + 2))
private abbrev StateCode (n : Nat) := Fin ((2 * n + 1) * 2 + 1)

private def mouthCode {n : Nat} (m : Mouth n) : MouthCode n :=
  finProdFinEquiv ((finSuccEquiv (n + 1)).symm m.upper, (finSuccEquiv (n + 1)).symm m.lower)

private def mouthAt {n : Nat} (rightward : Bool) (code : MouthCode n) : Mouth n :=
  let ends := finProdFinEquiv.symm code
  ⟨rightward, finSuccEquiv (n + 1) ends.1, finSuccEquiv (n + 1) ends.2, 0⟩

@[simp] private theorem mouthAt_code {n : Nat} (direction : Bool) (m : Mouth n) :
    mouthAt direction (mouthCode m) = {m with rightward := direction, offset := 0} := by
  simp [mouthAt, mouthCode]

private def stateCode {n : Nat} (v : CandidateState n) : Port → StateCode n
  | .lower => (finSuccEquiv ((2 * n + 1) * 2)).symm none
  | .upper | .opposite => (finSuccEquiv ((2 * n + 1) * 2)).symm
      (some (finProdFinEquiv (v.gluing.offset, finTwoEquiv.symm v.covered)))

private def stateAt {n : Nat} (code : StateCode n) : Option GapState :=
  (finSuccEquiv ((2 * n + 1) * 2) code).map fun z =>
    let fields : Fin (2 * n + 1) × Fin 2 := finProdFinEquiv.symm z
    ⟨finTwoEquiv fields.2, (fields.1.val : Int) - n⟩

@[simp] private theorem stateAt_code {n : Nat} (v : CandidateState n) (p : Port) :
    stateAt (stateCode v p) = endpointState v p := by
  cases p <;> simp only [stateAt, stateCode, endpointState, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Option.map_some, Option.map_none, GluingCandidate.difference]

/-- The number of entries in the strip cache. -/
def facingCells (n : Nat) : Nat :=
  (((n + 2) * (n + 2)) * ((n + 2) * (n + 2))) * (((2 * n + 1) * 2 + 1) * ((2 * n + 1) * 2 + 1))

private def facingIndex (n : Nat) :
    (MouthCode n × MouthCode n) × (StateCode n × StateCode n) ≃ Fin (facingCells n) :=
  (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- An array joining the finite-key wall data to the Boolean transition
test. Only right-facing left mouths and left-facing right mouths are
tabulated. -/
abbrev FacingCache (n : Nat) := Vector Bool (facingCells n)

private def facingAt (word : List Junction) (i : Fin (facingCells word.length)) : Bool :=
  let (mouths, states) := (facingIndex word.length).symm i
  checkFacingWithCoverage word (mouthAt true mouths.1) (mouthAt false mouths.2)
    (stateAt states.1) (stateAt states.2)

def buildFacingCache (word : List Junction) : FacingCache word.length := Vector.ofFn (facingAt word)

/-- Look up the strip with the coverage states supplied by its two
candidate ports. Wrong-facing mouths fail immediately. -/
def cachedFacing {n : Nat} (cache : FacingCache n) (left right : Mouth n)
    (v u : CandidateState n) (p q : Port) : Bool :=
  if left.rightward && !right.rightward then
    let i := facingIndex n ((mouthCode left, mouthCode right), (stateCode v p, stateCode u q))
    cache[i.val]'i.isLt
  else false

theorem cachedFacing_eq (word : List Junction) (left right : Mouth word.length)
    (v u : CandidateState word.length) (p q : Port) :
    cachedFacing (buildFacingCache word) left right v u p q =
      checkFacingWithCoverage word left right (endpointState v p) (endpointState u q) := by
  cases a : left.rightward <;> cases b : right.rightward <;>
    simp [cachedFacing, buildFacingCache, facingAt, a, b, checkFacingWithCoverage, readStrip]

/-- Check the mouths read for an edge, in physical left-to-right order. -/
def cachedPorts {n : Nat} (cache : FacingCache n) (a b : Option (Mouth n))
    (v u : CandidateState n) (p q : Port) : Bool :=
  match a, b with
  | some l, some r =>
    if l.rightward then cachedFacing cache l r v u p q
    else cachedFacing cache r l u v q p
  | _, _ => false

theorem cachedPorts_eq (word : List Junction)
    (v u : CandidateState word.length) (p q : Port) :
    cachedPorts (buildFacingCache word) (mouth word v.gluing p) (mouth word u.gluing q) v u p q =
      checkPortsWithCoverage word v u p q := by
  cases l : mouth word v.gluing p <;> cases r : mouth word u.gluing q <;>
    simp [cachedPorts, checkPortsWithCoverage, l, r, cachedFacing_eq]

private theorem vectorWork_ret {α : Type} {n : Nat} (f : Fin n → TimeM Nat α) :
    (Vector.ofFnM f).ret = Vector.ofFn (fun i => (f i).ret) := by
  induction n with
  | zero => simp [Vector.ofFnM_zero]
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFn_succ]
    simp only [TimeM.ret_bind, TimeM.ret_pure, ih]
    rfl

private theorem vectorWork_bound {α : Type} {n : Nat} (f : Fin n → TimeM Nat α) (budget : Nat)
    (bound : ∀ i, (f i).time ≤ budget) : (Vector.ofFnM f).time ≤ n * budget := by
  induction n with
  | zero => simp [Vector.ofFnM_zero]
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (ih _ (fun i => bound i.castSucc)) (bound (Fin.last n))

/-- Tabulate the metered entries of an array. Besides the entry work,
charge iteration and a write for each table slot. -/
def tabulateWork {α : Type} {n : Nat} (f : Fin n → TimeM Nat α) : TimeM Nat (Vector α n) := do
  TimeM.tick (4 * n)
  Vector.ofFnM f

@[simp] theorem tabulateWork_ret {α : Type} {n : Nat} (f : Fin n → TimeM Nat α) :
    (tabulateWork f).ret = Vector.ofFn (fun i => (f i).ret) := vectorWork_ret f

theorem tabulateWork_bound {α : Type} {n : Nat} (f : Fin n → TimeM Nat α) (budget : Nat)
    (bound : ∀ i, (f i).time ≤ budget) : (tabulateWork f).time ≤ n * (budget + 4) := by
  have costs := vectorWork_bound f budget bound
  simp only [tabulateWork, TimeM.time_bind, TimeM.time_tick, Nat.mul_add]
  rw [Nat.mul_comm n 4]
  omega

private def facingAtWork (word : List Junction) (i : Fin (facingCells word.length)) : TimeM Nat Bool := do
  -- Decode the six indices, including both signed coverage states.
  TimeM.tick (64 * (word.length + 1))
  let (mouths, states) := (facingIndex word.length).symm i
  checkFacingWork word (mouthAt true mouths.1) (mouthAt false mouths.2)
    (stateAt states.1) (stateAt states.2)

def buildFacingCacheWork (word : List Junction) : TimeM Nat (FacingCache word.length) :=
  tabulateWork (facingAtWork word)

@[simp] theorem buildFacingCacheWork_ret (word : List Junction) :
    (buildFacingCacheWork word).ret = buildFacingCache word := by
  rw [buildFacingCacheWork, tabulateWork_ret, buildFacingCache]
  congr 1
  funext i
  cases code : (facingIndex word.length).symm i
  simp [facingAtWork, facingAt, code]

/-- There are at most `256 * (n + 1)^6` cells, each filled by one linear
strip check. -/
theorem buildFacingCacheWork_bound (word : List Junction) :
    (buildFacingCacheWork word).time ≤ 28672 * (word.length + 1) ^ 7 := by
  let n := word.length
  have gaps : n + 2 ≤ 2 * (n + 1) := by omega
  have states : (2 * n + 1) * 2 + 1 ≤ 4 * (n + 1) := by omega
  have cells : facingCells n ≤ 256 * (n + 1) ^ 6 := by
    calc
      facingCells n ≤ (((2 * (n + 1)) * (2 * (n + 1))) * ((2 * (n + 1)) * (2 * (n + 1)))) *
          ((4 * (n + 1)) * (4 * (n + 1))) := by unfold facingCells; gcongr
      _ = _ := by ring
  have perCell (i : Fin (facingCells n)) : (facingAtWork word i).time ≤ 108 * (n + 1) := by
    rcases code : (facingIndex word.length).symm i with ⟨mouths, states⟩
    have strip := checkFacingWork_bound word (mouthAt true mouths.1) (mouthAt false mouths.2)
      (stateAt states.1) (stateAt states.2)
    simp [facingAtWork, code]
    dsimp only [n]
    omega
  calc
    (buildFacingCacheWork word).time ≤ facingCells n * (108 * (n + 1) + 4) :=
      tabulateWork_bound (facingAtWork word) _ perCell
    _ ≤ (256 * (n + 1) ^ 6) * (112 * (n + 1)) := Nat.mul_le_mul cells (by omega)
    _ = _ := by dsimp [n]; ring

end MapFolding.GluingCandidate
