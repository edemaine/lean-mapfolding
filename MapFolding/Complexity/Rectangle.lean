import MapFolding.Complexity.GridOrder

/-!
# Uniform NP membership and NP-completeness for rectangular map folding

This module generalizes `MapFolding.Complexity.GridOrder` from fixed grid height `m`
to uniform rectangular instances `p = (m, (n, bits)) : MapFolding.Common.Rectangle`
with both height `m` and width `n` encoded in unary (`encRectangle = encProd encUnary encInput`).

We prove:
* `MapFolding.Complexity.computableInPolyTime_rectangle_gridToOrder`: the conversion
  `fun p : Common.Rectangle => gridToOrder p.1 p.2` is computable in polynomial time
  from `Common.encRectangle` to `encOrderInstance`;
* `MapFolding.Common.rectangle_mem_NP`: `rectangleLanguage ∈ NP encRectangle`;
* `MapFolding.Common.rectangle_npComplete_of_threeRows`: uniform `NP`-completeness
  from three-row `NP`-hardness via the trivial fixed-height `3` inclusion.
-/

namespace MapFolding.Common

open Cslib.Complexity Turing.MultiTapeTM

/-- A uniform rectangular map-folding instance `(m, (n, bits))` with both height `m`
and width `n` supplied as inputs. -/
abbrev Rectangle := Nat × Input

/-- Both dimensions are unary, so the grid size is polynomial even on malformed instances. -/
def encRectangle : Rectangle ↪ List Bool := encProd encUnary encInput

/-- Uniform flat-foldability language for rectangular crease patterns with variable height. -/
def rectangleLanguage : Set Rectangle := {p | language p.1 p.2}

end MapFolding.Common

namespace MapFolding.Complexity

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev RectIdx := (Common.Rectangle × Nat) × Nat

private def encRectIdx : RectIdx ↪ List Bool :=
  encProd (encProd Common.encRectangle encUnary) encUnary

private theorem computableInPolyTime_directedCrease_of_idx
    {γ : Type} {encIn : γ ↪ List Bool}
    {bits : γ → List Bool} {i j first second idx side : γ → Nat}
    (hbits : ComputableInPolyTime bits encIn (encList encBool))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hfirst : ComputableInPolyTime first encIn encUnary)
    (hsecond : ComputableInPolyTime second encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hside : ComputableInPolyTime side encIn encNat) :
    ComputableInPolyTime
      (fun q =>
        let fb := (bits q).getD (idx q) false == decide ((i q + j q) % 2 = 0)
        ({ lower := if fb then first q else second q
           upper := if fb then second q else first q
           side := side q } : DirectedCrease))
      encIn encDirectedCrease := by
  have hbit := listGetDWithInput hbits hidx false
  have hpar := decide_eq' (unary_mod' (unary_add' hi hj) (const 2)) (const 0)
  have hfb := ComputableInPolyTime.beq hbit hpar
  exact encDirectedCrease_mk_polyTime
    (unary_to_binary.comp (ite' hfb hfirst hsecond))
    (unary_to_binary.comp (ite' hfb hsecond hfirst))
    hside

@[fun_prop]
theorem computableInPolyTime_rectangle_height :
    ComputableInPolyTime (fun p : Common.Rectangle => p.1) Common.encRectangle encUnary :=
  fst encUnary Common.encInput

@[fun_prop]
theorem computableInPolyTime_rectangle_input :
    ComputableInPolyTime (fun p : Common.Rectangle => p.2) Common.encRectangle Common.encInput :=
  snd encUnary Common.encInput

private theorem computableInPolyTime_rectIdx_m :
    ComputableInPolyTime (fun q : RectIdx => q.1.1.1) encRectIdx encUnary :=
  computableInPolyTime_rectangle_height.comp
    ((fst Common.encRectangle encUnary).comp (fst (encProd Common.encRectangle encUnary) encUnary))

private theorem computableInPolyTime_rectIdx_n :
    ComputableInPolyTime (fun q : RectIdx => q.1.1.2.1) encRectIdx encUnary :=
  computableInPolyTime_input_fst.comp
    (computableInPolyTime_rectangle_input.comp
      ((fst Common.encRectangle encUnary).comp
        (fst (encProd Common.encRectangle encUnary) encUnary)))

private theorem computableInPolyTime_rectIdx_bits :
    ComputableInPolyTime (fun q : RectIdx => q.1.1.2.2) encRectIdx (encList encBool) :=
  computableInPolyTime_input_snd.comp
    (computableInPolyTime_rectangle_input.comp
      ((fst Common.encRectangle encUnary).comp
        (fst (encProd Common.encRectangle encUnary) encUnary)))

private theorem computableInPolyTime_rectIdx_i :
    ComputableInPolyTime (fun q : RectIdx => q.1.2) encRectIdx encUnary :=
  (snd Common.encRectangle encUnary).comp (fst (encProd Common.encRectangle encUnary) encUnary)

private theorem computableInPolyTime_rectIdx_j :
    ComputableInPolyTime (fun q : RectIdx => q.2) encRectIdx encUnary :=
  snd (encProd Common.encRectangle encUnary) encUnary

private theorem computableInPolyTime_horizCrease_rect :
    ComputableInPolyTime (fun q : RectIdx => horizCrease q.1.1.2 q.1.2 q.2)
      encRectIdx encDirectedCrease := by
  unfold horizCrease
  have hn := computableInPolyTime_rectIdx_n
  have hi := computableInPolyTime_rectIdx_i
  have hj := computableInPolyTime_rectIdx_j
  have hfirst := unary_add' (unary_mul' hi hn) hj
  have hsecond := unary_add' (unary_mul' (unary_add' hi (const 1)) hn) hj
  have hside0 : ComputableInPolyTime
      (fun q : RectIdx => if decide (q.1.2 % 2 = 0) then 1 else 0) encRectIdx encNat :=
    ite' (decide_eq' (unary_mod' hi (const 2)) (const 0)) (const 1) (const 0)
  have hside : ComputableInPolyTime (fun q : RectIdx => if q.1.2 % 2 = 0 then 1 else 0)
      encRectIdx encNat :=
    hside0.of_enc_eq fun q => by by_cases h : q.1.2 % 2 = 0 <;> simp [h]
  exact computableInPolyTime_directedCrease_of_idx
    computableInPolyTime_rectIdx_bits hi hj hfirst hsecond hfirst hside

private theorem computableInPolyTime_vertCrease_rect :
    ComputableInPolyTime (fun q : RectIdx => vertCrease q.1.1.1 q.1.1.2 q.1.2 q.2)
      encRectIdx encDirectedCrease := by
  unfold vertCrease
  have hm := computableInPolyTime_rectIdx_m
  have hn := computableInPolyTime_rectIdx_n
  have hi := computableInPolyTime_rectIdx_i
  have hj := computableInPolyTime_rectIdx_j
  have hfirst := unary_add' (unary_mul' hi hn) hj
  have hsecond := unary_add' (unary_mul' hi hn) (unary_add' hj (const 1))
  have hidx := unary_add'
    (unary_add' (unary_mul' (unary_sub' hm (const 1)) hn)
      (unary_mul' hi (unary_sub' hn (const 1))))
    hj
  have hside : ComputableInPolyTime
      (fun q : RectIdx => if decide (q.2 % 2 = 0) then 3 else 2) encRectIdx encNat :=
    ite' (decide_eq' (unary_mod' hj (const 2)) (const 0)) (const 3) (const 2)
  exact computableInPolyTime_directedCrease_of_idx
    computableInPolyTime_rectIdx_bits hi hj hfirst hsecond hidx hside

theorem computableInPolyTime_rectangle_horizCreases :
    ComputableInPolyTime (fun p : Common.Rectangle => horizCreases p.1 p.2)
      Common.encRectangle (encList encDirectedCrease) := by
  unfold horizCreases
  have hrows : ComputableInPolyTime (fun p : Common.Rectangle => List.range (p.1 - 1))
      Common.encRectangle (encList encUnary) :=
    range.comp (unary_sub' computableInPolyTime_rectangle_height (const 1))
  have hn : ComputableInPolyTime (fun q : Common.Rectangle × Nat => q.1.2.1)
      (encProd Common.encRectangle encUnary) encUnary :=
    computableInPolyTime_input_fst.comp
      (computableInPolyTime_rectangle_input.comp (fst Common.encRectangle encUnary))
  exact flatMapWithInput hrows (listTabulate hn computableInPolyTime_horizCrease_rect)

theorem computableInPolyTime_rectangle_vertCreases :
    ComputableInPolyTime (fun p : Common.Rectangle => vertCreases p.1 p.2)
      Common.encRectangle (encList encDirectedCrease) := by
  unfold vertCreases
  have hrows : ComputableInPolyTime (fun p : Common.Rectangle => List.range p.1)
      Common.encRectangle (encList encUnary) :=
    range.comp computableInPolyTime_rectangle_height
  have hn : ComputableInPolyTime (fun q : Common.Rectangle × Nat => q.1.2.1)
      (encProd Common.encRectangle encUnary) encUnary :=
    computableInPolyTime_input_fst.comp
      (computableInPolyTime_rectangle_input.comp (fst Common.encRectangle encUnary))
  exact flatMapWithInput hrows
    (listTabulate (unary_sub' hn (const 1)) computableInPolyTime_vertCrease_rect)

theorem computableInPolyTime_rectangle_gridOrderExplicit :
    ComputableInPolyTime (fun p : Common.Rectangle => gridOrderExplicit p.1 p.2)
      Common.encRectangle encOrderInstance := by
  unfold gridOrderExplicit
  have hn := computableInPolyTime_input_fst.comp computableInPolyTime_rectangle_input
  have hcells := reencodeList
    (range.comp (unary_mul' computableInPolyTime_rectangle_height hn))
    unary_to_binary
  exact encOrderInstance_mk_polyTime hcells
    ((listAppend encDirectedCrease).comp
      (computableInPolyTime_rectangle_horizCreases.prod
        computableInPolyTime_rectangle_vertCreases))

@[fun_prop]
theorem computableInPolyTime_rectangle_ofGrid_readGrid :
    ComputableInPolyTime (fun p : Common.Rectangle => OrderInstance.ofGrid (Common.readGrid p.1 p.2))
      Common.encRectangle encOrderInstance :=
  computableInPolyTime_rectangle_gridOrderExplicit.of_enc_eq fun p =>
    congrArg encOrderInstance (ofGrid_readGrid_eq p.1 p.2)

@[fun_prop]
theorem computableInPolyTime_rectangle_shapeOk :
    ComputableInPolyTime (fun p : Common.Rectangle => shapeOk p.1 p.2)
      Common.encRectangle encBool := by
  unfold shapeOk Common.labelCount
  have hm := computableInPolyTime_rectangle_height
  have hn := computableInPolyTime_input_fst.comp computableInPolyTime_rectangle_input
  have hbits := computableInPolyTime_input_snd.comp computableInPolyTime_rectangle_input
  have hcount := unary_add'
    (unary_mul' (unary_sub' hm (const 1)) hn)
    (unary_mul' hm (unary_sub' hn (const 1)))
  have h1 := unary_lt' (const 0) hm
  have h2 := unary_lt' (const 0) hn
  have h3 := decide_eq' (length_list' hbits) hcount
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)

@[fun_prop]
theorem computableInPolyTime_rectangle_gridToOrder :
    ComputableInPolyTime (fun p : Common.Rectangle => gridToOrder p.1 p.2)
      Common.encRectangle encOrderInstance := by
  unfold gridToOrder
  exact ite' computableInPolyTime_rectangle_shapeOk
    computableInPolyTime_rectangle_ofGrid_readGrid
    (const invalidOrderInstance)

theorem rectangleLanguage_polyTimeReducible_orderProblem :
    PolyTimeReducible Common.encRectangle encOrderInstance Common.rectangleLanguage OrderProblem :=
  ⟨fun p => gridToOrder p.1 p.2, computableInPolyTime_rectangle_gridToOrder,
    fun p => language_iff_foldable_gridToOrder p.1 p.2⟩

end MapFolding.Complexity

namespace MapFolding.Common

open Cslib.Complexity Turing.MultiTapeTM

/-- Uniform flat foldability of rectangular crease patterns (with both height and width as
unary inputs) belongs to `Cslib.Complexity.NP encRectangle`. -/
theorem rectangle_mem_NP : rectangleLanguage ∈ NP encRectangle :=
  MapFolding.Complexity.mem_NP_of_polyTime_toOrderInstance
    (fun p : Rectangle => MapFolding.Complexity.gridToOrder p.1 p.2)
    MapFolding.Complexity.computableInPolyTime_rectangle_gridToOrder
    (fun p => MapFolding.Complexity.language_iff_foldable_gridToOrder p.1 p.2)

/-- Fixed-height `m` reduces trivially to uniform rectangular map folding by prepending `m`. -/
theorem polyTimeReducible_language_rectangle (m : Nat) :
    PolyTimeReducible encInput encRectangle {x | language m x} rectangleLanguage :=
  ⟨fun x => (m, x), (ComputableInPolyTime.const m).prod ComputableInPolyTime.id',
    fun _ => Iff.rfl⟩

/-- Uniform rectangular map folding is `NP`-complete given `NP`-hardness of three-row folding. -/
theorem rectangle_npComplete_of_threeRows
    (hard : NPHard encInput {x | language 3 x}) :
    NPComplete encRectangle rectangleLanguage :=
  ⟨rectangle_mem_NP, hard.trans (polyTimeReducible_language_rectangle 3)⟩

end MapFolding.Common
