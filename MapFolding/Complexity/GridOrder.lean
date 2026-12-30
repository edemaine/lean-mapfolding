import MapFolding.Common.Encoding
import MapFolding.Complexity.Order
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Polynomial-time reduction from fixed-height grid inputs to `OrderProblem`

For each fixed grid height `m`, this module proves that the conversion
`x : Common.Input ↦ OrderInstance.ofGrid (Common.readGrid m x)` is computable in polynomial time
from `Common.encInput` to `encOrderInstance`, and combines it with polynomial-time shape checks
and `orderProblem_mem_NP` to establish `{x | Common.language m x} ∈ Cslib.Complexity.NP Common.encInput`.
-/

namespace MapFolding.Complexity

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Syntactic list forms for `OrderInstance.ofGrid (Common.readGrid m x)` -/

/-- Directed crease produced by horizontal segment `(i, j)` of `Common.readGrid m x`. -/
def horizCrease (x : Common.Input) (i j : Nat) : DirectedCrease :=
  let first := i * x.1 + j
  let second := (i + 1) * x.1 + j
  let fb := (x.2.getD first false == decide ((i + j) % 2 = 0))
  { lower := if fb then first else second
    upper := if fb then second else first
    side := if i % 2 = 0 then 1 else 0 }

/-- Directed crease produced by vertical segment `(i, j)` of `Common.readGrid m x`. -/
def vertCrease (m : Nat) (x : Common.Input) (i j : Nat) : DirectedCrease :=
  let first := i * x.1 + j
  let second := i * x.1 + (j + 1)
  let idx := (m - 1) * x.1 + i * (x.1 - 1) + j
  let fb := (x.2.getD idx false == decide ((i + j) % 2 = 0))
  { lower := if fb then first else second
    upper := if fb then second else first
    side := if decide (j % 2 = 0) then 3 else 2 }

/-- Explicit list of horizontal directed creases of `Common.readGrid m x`. -/
def horizCreases (m : Nat) (x : Common.Input) : List DirectedCrease :=
  (List.range (m - 1)).flatMap fun i =>
    (List.range x.1).map fun j => horizCrease x i j

/-- Explicit list of vertical directed creases of `Common.readGrid m x`. -/
def vertCreases (m : Nat) (x : Common.Input) : List DirectedCrease :=
  (List.range m).flatMap fun i =>
    (List.range (x.1 - 1)).map fun j => vertCrease m x i j

/-- Explicit syntactic form of `OrderInstance.ofGrid (Common.readGrid m x)`. -/
def gridOrderExplicit (m : Nat) (x : Common.Input) : OrderInstance where
  cells := List.range (m * x.1)
  creases := horizCreases m x ++ vertCreases m x

private theorem map_val_finRange (k : Nat) :
    (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem map_finRange_eq_map_range {α : Type*} (k : Nat) (f : Nat → α) :
    (List.finRange k).map (fun i => f i.val) = (List.range k).map f := by
  rw [← map_val_finRange k, List.map_map]
  rfl

private theorem flatMap_finRange_eq_flatMap_range {α : Type*} (k : Nat) (f : Nat → List α) :
    (List.finRange k).flatMap (fun i => f i.val) = (List.range k).flatMap f := by
  rw [← map_val_finRange k, List.flatMap_map]

private theorem flatMap_range_map_add (m n : Nat) :
    ((List.range m).flatMap fun i => (List.range n).map fun j => i * n + j) =
      List.range (m * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton,
      Nat.add_one_mul, List.range_add]

theorem cells_ofGrid_eq (m n : Nat) :
    (Common.cells m n).map (cellToNat (m := m) (n := n)) = List.range (m * n) := by
  simp only [Common.cells, List.map_flatMap, List.map_map, Function.comp_def, cellToNat]
  trans ((List.finRange m).flatMap fun i => (List.range n).map fun j => i.val * n + j)
  · congr 1
    funext i
    exact map_finRange_eq_map_range n (fun j => i.val * n + j)
  · rw [flatMap_finRange_eq_flatMap_range m (fun i => (List.range n).map fun j => i * n + j)]
    exact flatMap_range_map_add m n

private theorem crease_horizontal_eq (m : Nat) (x : Common.Input)
    (i : Fin (m - 1)) (j : Fin x.1) :
    ({ lower := cellToNat (Common.lower (Common.readGrid m x) (.horizontal i j))
       upper := cellToNat (Common.upper (Common.readGrid m x) (.horizontal i j))
       side := sideToNat (Common.Segment.horizontal (m := m) (n := x.1) i j).side } :
        DirectedCrease) =
      horizCrease x i.val j.val := by
  have hfb : Common.firstBelow (Common.readGrid m x) (.horizontal i j) =
      (x.2.getD (i.val * x.1 + j.val) false == decide ((i.val + j.val) % 2 = 0)) := by
    rw [List.getD_eq_getElem?_getD]; rfl
  apply DirectedCrease.ext
  · simp only [horizCrease, Common.lower, hfb]
    cases (x.2.getD (i.val * x.1 + j.val) false == decide ((i.val + j.val) % 2 = 0)) <;>
      rfl
  · simp only [horizCrease, Common.upper, hfb]
    cases (x.2.getD (i.val * x.1 + j.val) false == decide ((i.val + j.val) % 2 = 0)) <;>
      rfl
  · simp only [horizCrease, Common.Segment.side]
    split_ifs <;> rfl

private theorem crease_vertical_eq (m : Nat) (x : Common.Input)
    (i : Fin m) (j : Fin (x.1 - 1)) :
    ({ lower := cellToNat (Common.lower (Common.readGrid m x) (.vertical i j))
       upper := cellToNat (Common.upper (Common.readGrid m x) (.vertical i j))
       side := sideToNat (Common.Segment.vertical (m := m) (n := x.1) i j).side } :
        DirectedCrease) =
      vertCrease m x i.val j.val := by
  have hfb : Common.firstBelow (Common.readGrid m x) (.vertical i j) =
      (x.2.getD ((m - 1) * x.1 + i.val * (x.1 - 1) + j.val) false ==
        decide ((i.val + j.val) % 2 = 0)) := by
    rw [List.getD_eq_getElem?_getD]; rfl
  apply DirectedCrease.ext
  · simp only [vertCrease, Common.lower, hfb]
    cases (x.2.getD ((m - 1) * x.1 + i.val * (x.1 - 1) + j.val) false ==
        decide ((i.val + j.val) % 2 = 0)) <;>
      rfl
  · simp only [vertCrease, Common.upper, hfb]
    cases (x.2.getD ((m - 1) * x.1 + i.val * (x.1 - 1) + j.val) false ==
        decide ((i.val + j.val) % 2 = 0)) <;>
      rfl
  · simp only [vertCrease, Common.Segment.side]
    by_cases hp : j.val % 2 = 0 <;> simp [hp, sideToNat]

theorem ofGrid_readGrid_eq (m : Nat) (x : Common.Input) :
    OrderInstance.ofGrid (Common.readGrid m x) = gridOrderExplicit m x := by
  apply OrderInstance.ext
  · exact cells_ofGrid_eq m x.1
  · simp only [OrderInstance.ofGrid, gridOrderExplicit, Common.segments, List.map_append]
    congr 1
    · simp only [Common.cells, List.map_flatMap, List.map_map, Function.comp_def,
        crease_horizontal_eq]
      trans ((List.finRange (m - 1)).flatMap fun i =>
          (List.range x.1).map fun j => horizCrease x i.val j)
      · congr 1
        funext i
        exact map_finRange_eq_map_range x.1 (fun j => horizCrease x i.val j)
      · exact flatMap_finRange_eq_flatMap_range (m - 1)
          (fun i => (List.range x.1).map fun j => horizCrease x i j)
    · simp only [Common.cells, List.map_flatMap, List.map_map, Function.comp_def,
        crease_vertical_eq]
      trans ((List.finRange m).flatMap fun i =>
          (List.range (x.1 - 1)).map fun j => vertCrease m x i.val j)
      · congr 1
        funext i
        exact map_finRange_eq_map_range (x.1 - 1) (fun j => vertCrease m x i.val j)
      · exact flatMap_finRange_eq_flatMap_range m
          (fun i => (List.range (x.1 - 1)).map fun j => vertCrease m x i j)

/-! ### 2. Polynomial-time computability of `OrderInstance.ofGrid ∘ Common.readGrid m` -/

@[fun_prop]
theorem computableInPolyTime_input_fst :
    ComputableInPolyTime (fun x : Common.Input => x.1) Common.encInput encUnary :=
  fst encUnary (encList encBool)

@[fun_prop]
theorem computableInPolyTime_input_snd :
    ComputableInPolyTime (fun x : Common.Input => x.2) Common.encInput (encList encBool) :=
  snd encUnary (encList encBool)

theorem computableInPolyTime_gridCells (m : Nat) :
    ComputableInPolyTime (fun x : Common.Input => List.range (m * x.1))
      Common.encInput (encList encNat) :=
  reencodeList
    (range.comp (unary_mul' (const m) computableInPolyTime_input_fst))
    unary_to_binary

theorem computableInPolyTime_horizCrease (i : Nat) :
    ComputableInPolyTime (fun p : Common.Input × Nat => horizCrease p.1 i p.2)
      (encProd Common.encInput encUnary) encDirectedCrease := by
  unfold horizCrease
  have hx : ComputableInPolyTime (fun p : Common.Input × Nat => p.1)
      (encProd Common.encInput encUnary) Common.encInput :=
    fst Common.encInput encUnary
  have hn : ComputableInPolyTime (fun p : Common.Input × Nat => p.1.1)
      (encProd Common.encInput encUnary) encUnary :=
    computableInPolyTime_input_fst.comp hx
  have hbits : ComputableInPolyTime (fun p : Common.Input × Nat => p.1.2)
      (encProd Common.encInput encUnary) (encList encBool) :=
    computableInPolyTime_input_snd.comp hx
  have hj : ComputableInPolyTime (fun p : Common.Input × Nat => p.2)
      (encProd Common.encInput encUnary) encUnary :=
    snd Common.encInput encUnary
  have hfirst : ComputableInPolyTime (fun p : Common.Input × Nat => i * p.1.1 + p.2)
      (encProd Common.encInput encUnary) encUnary :=
    unary_add' (unary_mul' (const i) hn) hj
  have hsecond : ComputableInPolyTime (fun p : Common.Input × Nat => (i + 1) * p.1.1 + p.2)
      (encProd Common.encInput encUnary) encUnary :=
    unary_add' (unary_mul' (const (i + 1)) hn) hj
  have hbit : ComputableInPolyTime (fun p : Common.Input × Nat =>
      p.1.2.getD (i * p.1.1 + p.2) false)
      (encProd Common.encInput encUnary) encBool :=
    listGetDWithInput hbits hfirst false
  have hpar : ComputableInPolyTime (fun p : Common.Input × Nat => decide ((i + p.2) % 2 = 0))
      (encProd Common.encInput encUnary) encBool :=
    decide_eq' (unary_mod' (unary_add' (const i) hj) (const 2)) (const 0)
  have hfb : ComputableInPolyTime (fun p : Common.Input × Nat =>
      (p.1.2.getD (i * p.1.1 + p.2) false == decide ((i + p.2) % 2 = 0)))
      (encProd Common.encInput encUnary) encBool :=
    ComputableInPolyTime.beq hbit hpar
  have hlower := unary_to_binary.comp (ite' hfb hfirst hsecond)
  have hupper := unary_to_binary.comp (ite' hfb hsecond hfirst)
  have hside : ComputableInPolyTime (fun _ : Common.Input × Nat => if i % 2 = 0 then 1 else 0)
      (encProd Common.encInput encUnary) encNat :=
    const (if i % 2 = 0 then 1 else 0)
  exact encDirectedCrease_mk_polyTime hlower hupper hside

theorem computableInPolyTime_horizCreases (m : Nat) :
    ComputableInPolyTime (horizCreases m) Common.encInput (encList encDirectedCrease) := by
  unfold horizCreases
  refine flatMapConst (List.range (m - 1)) fun i _ => ?_
  exact listTabulate computableInPolyTime_input_fst (computableInPolyTime_horizCrease i)

theorem computableInPolyTime_vertCrease (m i : Nat) :
    ComputableInPolyTime (fun p : Common.Input × Nat => vertCrease m p.1 i p.2)
      (encProd Common.encInput encUnary) encDirectedCrease := by
  unfold vertCrease
  have hx : ComputableInPolyTime (fun p : Common.Input × Nat => p.1)
      (encProd Common.encInput encUnary) Common.encInput :=
    fst Common.encInput encUnary
  have hn : ComputableInPolyTime (fun p : Common.Input × Nat => p.1.1)
      (encProd Common.encInput encUnary) encUnary :=
    computableInPolyTime_input_fst.comp hx
  have hbits : ComputableInPolyTime (fun p : Common.Input × Nat => p.1.2)
      (encProd Common.encInput encUnary) (encList encBool) :=
    computableInPolyTime_input_snd.comp hx
  have hj : ComputableInPolyTime (fun p : Common.Input × Nat => p.2)
      (encProd Common.encInput encUnary) encUnary :=
    snd Common.encInput encUnary
  have hfirst : ComputableInPolyTime (fun p : Common.Input × Nat => i * p.1.1 + p.2)
      (encProd Common.encInput encUnary) encUnary :=
    unary_add' (unary_mul' (const i) hn) hj
  have hsecond : ComputableInPolyTime (fun p : Common.Input × Nat => i * p.1.1 + (p.2 + 1))
      (encProd Common.encInput encUnary) encUnary :=
    unary_add' (unary_mul' (const i) hn) (unary_add' hj (const 1))
  have hidx : ComputableInPolyTime (fun p : Common.Input × Nat =>
      (m - 1) * p.1.1 + i * (p.1.1 - 1) + p.2)
      (encProd Common.encInput encUnary) encUnary :=
    unary_add'
      (unary_add' (unary_mul' (const (m - 1)) hn)
        (unary_mul' (const i) (unary_sub' hn (const 1))))
      hj
  have hbit : ComputableInPolyTime (fun p : Common.Input × Nat =>
      p.1.2.getD ((m - 1) * p.1.1 + i * (p.1.1 - 1) + p.2) false)
      (encProd Common.encInput encUnary) encBool :=
    listGetDWithInput hbits hidx false
  have hpar : ComputableInPolyTime (fun p : Common.Input × Nat => decide ((i + p.2) % 2 = 0))
      (encProd Common.encInput encUnary) encBool :=
    decide_eq' (unary_mod' (unary_add' (const i) hj) (const 2)) (const 0)
  have hfb : ComputableInPolyTime (fun p : Common.Input × Nat =>
      (p.1.2.getD ((m - 1) * p.1.1 + i * (p.1.1 - 1) + p.2) false ==
        decide ((i + p.2) % 2 = 0)))
      (encProd Common.encInput encUnary) encBool :=
    ComputableInPolyTime.beq hbit hpar
  have hlower := unary_to_binary.comp (ite' hfb hfirst hsecond)
  have hupper := unary_to_binary.comp (ite' hfb hsecond hfirst)
  have hside : ComputableInPolyTime (fun p : Common.Input × Nat =>
      if decide (p.2 % 2 = 0) then 3 else 2)
      (encProd Common.encInput encUnary) encNat :=
    ite' (decide_eq' (unary_mod' hj (const 2)) (const 0)) (const 3) (const 2)
  exact encDirectedCrease_mk_polyTime hlower hupper hside

theorem computableInPolyTime_vertCreases (m : Nat) :
    ComputableInPolyTime (vertCreases m) Common.encInput (encList encDirectedCrease) := by
  unfold vertCreases
  refine flatMapConst (List.range m) fun i _ => ?_
  exact listTabulate (unary_sub' computableInPolyTime_input_fst (const 1))
    (computableInPolyTime_vertCrease m i)

theorem computableInPolyTime_gridOrderExplicit (m : Nat) :
    ComputableInPolyTime (gridOrderExplicit m) Common.encInput encOrderInstance := by
  unfold gridOrderExplicit
  exact encOrderInstance_mk_polyTime (computableInPolyTime_gridCells m)
    ((listAppend encDirectedCrease).comp
      ((computableInPolyTime_horizCreases m).prod (computableInPolyTime_vertCreases m)))

/-- For each fixed grid height `m`, converting `x : Common.Input` to
`OrderInstance.ofGrid (Common.readGrid m x)` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ofGrid_readGrid (m : Nat) :
    ComputableInPolyTime (fun x : Common.Input => OrderInstance.ofGrid (Common.readGrid m x))
      Common.encInput encOrderInstance :=
  (computableInPolyTime_gridOrderExplicit m).of_enc_eq fun x =>
    congrArg encOrderInstance (ofGrid_readGrid_eq m x)

/-! ### 3. Shape checks and NP membership of `Common.language m` -/

/-- Executable check for the well-formed input shape constraints of `Common.language m`. -/
def shapeOk (m : Nat) (x : Common.Input) : Bool :=
  decide (0 < m) && decide (0 < x.1) && decide (x.2.length = Common.labelCount m x.1)

theorem shapeOk_eq_true_iff (m : Nat) (x : Common.Input) :
    shapeOk m x = true ↔ 0 < m ∧ 0 < x.1 ∧ x.2.length = Common.labelCount m x.1 := by
  simp [shapeOk, and_assoc]

@[fun_prop]
theorem computableInPolyTime_labelCount (m : Nat) :
    ComputableInPolyTime (fun x : Common.Input => Common.labelCount m x.1)
      Common.encInput encUnary := by
  unfold Common.labelCount
  exact unary_add'
    (unary_mul' (const (m - 1)) computableInPolyTime_input_fst)
    (unary_mul' (const m) (unary_sub' computableInPolyTime_input_fst (const 1)))

@[fun_prop]
theorem computableInPolyTime_shapeOk (m : Nat) :
    ComputableInPolyTime (shapeOk m) Common.encInput encBool := by
  unfold shapeOk
  have h1 : ComputableInPolyTime (fun _ : Common.Input => decide (0 < m))
      Common.encInput encBool := const (decide (0 < m))
  have h2 : ComputableInPolyTime (fun x : Common.Input => decide (0 < x.1))
      Common.encInput encBool := unary_lt' (const 0) computableInPolyTime_input_fst
  have h3 : ComputableInPolyTime
      (fun x : Common.Input => decide (x.2.length = Common.labelCount m x.1))
      Common.encInput encBool :=
    decide_eq' (length_list' computableInPolyTime_input_snd) (computableInPolyTime_labelCount m)
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)

/-- A canonical non-foldable `OrderInstance`, used as the target for malformed grid inputs. -/
def invalidOrderInstance : OrderInstance where
  cells := []
  creases := [{ lower := 0, upper := 0, side := 0 }]

theorem not_foldable_invalidOrderInstance : ¬ invalidOrderInstance.Foldable := by
  rintro ⟨_, hwf, _⟩
  exact List.not_mem_nil (hwf _ (List.mem_cons_self ..)).1

/-- Polynomial-time many-one reduction from `Common.language m` to `OrderProblem`. -/
def gridToOrder (m : Nat) (x : Common.Input) : OrderInstance :=
  if shapeOk m x then OrderInstance.ofGrid (Common.readGrid m x) else invalidOrderInstance

@[fun_prop]
theorem computableInPolyTime_gridToOrder (m : Nat) :
    ComputableInPolyTime (gridToOrder m) Common.encInput encOrderInstance := by
  unfold gridToOrder
  exact ite' (computableInPolyTime_shapeOk m) (computableInPolyTime_ofGrid_readGrid m)
    (const invalidOrderInstance)

theorem language_iff_foldable_gridToOrder (m : Nat) (x : Common.Input) :
    x ∈ {y | Common.language m y} ↔ (gridToOrder m x).Foldable := by
  change Common.language m x ↔ (gridToOrder m x).Foldable
  unfold Common.language gridToOrder
  cases h : shapeOk m x with
  | false =>
    have hns : ¬ (0 < m ∧ 0 < x.1 ∧ x.2.length = Common.labelCount m x.1) := by
      rw [← shapeOk_eq_true_iff, h]
      decide
    simp only [Bool.false_eq_true, ↓reduceIte, not_foldable_invalidOrderInstance, iff_false]
    rintro ⟨hm, hn, hlen, _⟩
    exact hns ⟨hm, hn, hlen⟩
  | true =>
    have ⟨hm, hn, hlen⟩ := (shapeOk_eq_true_iff m x).mp h
    simp [hm, hn, hlen, OrderInstance.foldable_ofGrid_iff]

/-- For each fixed height `m`, `{x | Common.language m x}` reduces in polynomial time to
`OrderProblem`. -/
theorem language_polyTimeReducible_orderProblem (m : Nat) :
    PolyTimeReducible Common.encInput encOrderInstance {x | Common.language m x} OrderProblem :=
  ⟨gridToOrder m, computableInPolyTime_gridToOrder m, language_iff_foldable_gridToOrder m⟩

/-- For each fixed height `m`, flat foldability of `m`-row rectangular crease patterns belongs
to `Cslib.Complexity.NP Common.encInput`. -/
theorem language_mem_NP (m : Nat) :
    {x | Common.language m x} ∈ NP Common.encInput :=
  mem_NP_of_polyTime_toOrderInstance (gridToOrder m)
    (computableInPolyTime_gridToOrder m)
    (language_iff_foldable_gridToOrder m)

end MapFolding.Complexity
