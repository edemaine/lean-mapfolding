import MapFolding.Complexity.Blocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-time computability of `MapFolding.Blocks.combine`

This module certifies `MapFolding.Blocks.combine` in `Turing.MultiTapeTM.ComputableInPolyTime`:
given an input type `X` encoded by `encX`, a unary-computable block count `k : X → Nat`, and a
polynomial-time block generator `g : X × Nat → CNF Nat` producing unary-labeled CNF formulas
(`encCNFOver encUnary`, definitionally `encList (encList (encProd encUnary encBool))`) that agrees
with `f : (x : X) → Fin (k x) → CNF Nat` on every valid index `i : Fin (k x)`, the combined
formula `fun x => Blocks.combine (f x)` is computable in polynomial time into `encCNF`.

Each block's variable labels are paired with the block index in unary via `unary_pair` and then
converted to the standard binary CNF encoding `encCNF` via `unary_to_binary`.
-/

namespace MapFolding.Blocks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem map_val_finRange (k : Nat) :
    (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem clause_relabel_comp {U V W : Type*} (g : V → W) (f : U → V) (c : Clause U) :
    (c.relabel f).relabel g = c.relabel (g ∘ f) := by
  simp only [Clause.relabel, List.map_map]
  rfl

private theorem cnf_relabel_comp {U V W : Type*} (g : V → W) (f : U → V) (φ : CNF U) :
    (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  simp only [CNF.relabel, List.map_map]
  congr 1
  funext c
  exact clause_relabel_comp g f c

/-- Rewrite `Blocks.combine f` as a `List.range` flatMap relabeling each block by `Nat.pair i`. -/
theorem combine_eq_flatMap_range {k : Nat} (f : Fin k → CNF Nat) (g : Nat → CNF Nat)
    (hfg : ∀ i : Fin k, g i.val = f i) :
    combine f = (List.range k).flatMap fun i => (g i).relabel (Nat.pair i) := by
  unfold combine tagged CNF.relabel
  rw [List.map_flatMap]
  trans ((List.finRange k).flatMap fun i => (g i.val).relabel (Nat.pair i.val))
  · congr 1
    funext i
    change ((f i).relabel (i, ·)).relabel code = (g i.val).relabel (Nat.pair i.val)
    rw [cnf_relabel_comp, ← hfg i]
    rfl
  · rw [← map_val_finRange k, List.flatMap_map]
    rfl

/-- Convert a CNF formula from unary variable labels (`encCNFOver encUnary`) to the standard
binary variable encoding (`encCNF`). -/
@[fun_prop]
theorem computableInPolyTime_cnf_unary_to_binary :
    ComputableInPolyTime (fun φ : CNF Nat => φ) (encCNFOver encUnary) encCNF :=
  (CNF.computableInPolyTime_relabel unary_to_binary).of_enc_eq fun φ => by
    change encCNF φ = encCNF (φ.relabel id)
    rw [CNF.relabel_id]

/-- Relabel a unary-encoded clause by `Nat.pair i`, keeping variable labels in unary. -/
@[fun_prop]
theorem computableInPolyTime_clause_relabel_pair_unary :
    ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (Nat.pair p.1))
      (encProd encUnary (encClause encUnary)) (encClause encUnary) := by
  have hlist : ComputableInPolyTime (fun p : Nat × Clause Nat => p.2)
      (encProd encUnary (encClause encUnary)) (encList (encProd encUnary encBool)) :=
    snd encUnary (encClause encUnary)
  have houter := fst (encProd encUnary (encClause encUnary)) (encProd encUnary encBool)
  have hlit := snd (encProd encUnary (encClause encUnary)) (encProd encUnary encBool)
  have hbody : ComputableInPolyTime
      (fun q : (Nat × Clause Nat) × Literal Nat => (Nat.pair q.1.1 q.2.1, q.2.2))
      (encProd (encProd encUnary (encClause encUnary)) (encProd encUnary encBool))
      (encProd encUnary encBool) :=
    (unary_pair.comp (houter.fst'.prod hlit.fst')).prod hlit.snd'
  exact mapWithInput hlist hbody

/-- Relabel a unary-encoded CNF formula by `Nat.pair i`, keeping variable labels in unary. -/
@[fun_prop]
theorem computableInPolyTime_cnf_relabel_pair_unary :
    ComputableInPolyTime (fun p : Nat × CNF Nat => p.2.relabel (Nat.pair p.1))
      (encProd encUnary (encCNFOver encUnary)) (encCNFOver encUnary) := by
  have hlist : ComputableInPolyTime (fun p : Nat × CNF Nat => p.2)
      (encProd encUnary (encCNFOver encUnary)) (encList (encClause encUnary)) :=
    snd encUnary (encCNFOver encUnary)
  have houter := fst (encProd encUnary (encCNFOver encUnary)) (encClause encUnary)
  have hclause := snd (encProd encUnary (encCNFOver encUnary)) (encClause encUnary)
  have hbody : ComputableInPolyTime
      (fun q : (Nat × CNF Nat) × Clause Nat => q.2.relabel (Nat.pair q.1.1))
      (encProd (encProd encUnary (encCNFOver encUnary)) (encClause encUnary))
      (encClause encUnary) :=
    computableInPolyTime_clause_relabel_pair_unary.comp (houter.fst'.prod hclause)
  exact mapWithInput hlist hbody

/-- Relabel a unary-encoded CNF formula by `Nat.pair i` in unary arithmetic, then convert variable
labels to the standard binary encoding `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_cnf_relabel_pair :
    ComputableInPolyTime (fun p : Nat × CNF Nat => p.2.relabel (Nat.pair p.1))
      (encProd encUnary (encCNFOver encUnary)) encCNF :=
  computableInPolyTime_cnf_unary_to_binary.comp computableInPolyTime_cnf_relabel_pair_unary

/-- Combining a unary-bounded family of unary-encoded CNF blocks via `Blocks.combine` is
polynomial-time into `encCNFOver encUnary`, using unary pairing arithmetic. -/
theorem computableInPolyTime_combine_unary {X : Type} {encX : X ↪ List Bool}
    {k : X → Nat} {f : (x : X) → Fin (k x) → CNF Nat} {g : X × Nat → CNF Nat}
    (hk : ComputableInPolyTime k encX encUnary)
    (hg : ComputableInPolyTime g (encProd encX encUnary) (encCNFOver encUnary))
    (hfg : ∀ (x : X) (i : Fin (k x)), g (x, i.val) = f x i) :
    ComputableInPolyTime (fun x => combine (f x)) encX (encCNFOver encUnary) := by
  have hrange : ComputableInPolyTime (fun x => List.range (k x)) encX (encList encUnary) :=
    range.comp hk
  have hblock : ComputableInPolyTime (fun p : X × Nat => (g p).relabel (Nat.pair p.2))
      (encProd encX encUnary) (encCNFOver encUnary) :=
    computableInPolyTime_cnf_relabel_pair_unary.comp ((snd encX encUnary).prod hg)
  exact (flatMapWithInput hrange hblock).of_enc_eq fun x =>
    congrArg (encCNFOver encUnary) (combine_eq_flatMap_range (f x) (fun i => g (x, i)) (hfg x))

/-- Combining a unary-bounded family of unary-encoded CNF blocks via `Blocks.combine` is
polynomial-time into the standard binary CNF encoding `encCNF`. -/
theorem computableInPolyTime_combine {X : Type} {encX : X ↪ List Bool}
    {k : X → Nat} {f : (x : X) → Fin (k x) → CNF Nat} {g : X × Nat → CNF Nat}
    (hk : ComputableInPolyTime k encX encUnary)
    (hg : ComputableInPolyTime g (encProd encX encUnary) (encCNFOver encUnary))
    (hfg : ∀ (x : X) (i : Fin (k x)), g (x, i.val) = f x i) :
    ComputableInPolyTime (fun x => combine (f x)) encX encCNF :=
  computableInPolyTime_cnf_unary_to_binary.comp
    (computableInPolyTime_combine_unary hk hg hfg)

end MapFolding.Blocks
