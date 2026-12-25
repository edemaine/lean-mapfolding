import MapFolding.StackCore
import CslibFrontier.Logics.Propositional.CNF.Dimacs
import CslibFrontier.Logics.Propositional.CNF.LRATKernel
import Std.Tactic.BVDecide.LRAT.Parser

/-! Check an LRAT refutation of a DIMACS core. For stack problems check
that the core follows from the stack conditions. For other problems
check that it is a sublist of the generated formula. -/

namespace MapFolding

open Cslib.Logic.PL

open Lean Meta Elab Tactic
open Std.Tactic.BVDecide.LRAT (Action IntAction)
private def certificateExpr (actions : Array IntAction) : Expr :=
  let ty := mkApp2 (mkConst ``Action [0, 0]) (toTypeExpr (Array Int)) (mkConst ``Nat)
  let ctor (name : Name) := mkApp2 (mkConst name [0, 0]) (toTypeExpr (Array Int)) (mkConst ``Nat)
  let encodeAction (action : IntAction) : Expr := match action with
    | .addEmpty id hints => mkApp2 (ctor ``Action.addEmpty) (toExpr id) (toExpr hints)
    | .addRup id cl hints => mkApp3 (ctor ``Action.addRup) (toExpr id) (toExpr cl) (toExpr hints)
    | .addRat id cl pivot hints more =>
      mkApp5 (ctor ``Action.addRat) (toExpr id) (toExpr cl) (toExpr pivot) (toExpr hints) (toExpr more)
    | .del ids => mkApp (ctor ``Action.del) (toExpr ids)
  let xs := actions.toList.foldr (fun act rest => mkApp3 (mkConst ``List.cons [0]) ty (encodeAction act) rest)
    (mkApp (mkConst ``List.nil [0]) ty)
  mkApp2 (mkConst ``List.toArray [0]) ty xs

private theorem unsat_of_sublist {small large : CNF Nat} (included : small.Sublist large)
    (refuted : ¬ small.Satisfiable) : ¬ large.Satisfiable := by
  rintro ⟨v, yes⟩
  exact refuted ⟨v, List.all_eq_true.mpr fun c cm => List.all_eq_true.mp yes c (included.subset cm)⟩

def refuteCNFFile (path : String) : TacticM Unit := do
  let source : System.FilePath := ← getFileName
  let file := source.parent.getD "." / path
  let g ← getMainGoal
  g.withContext do
    let target ← g.getType
    let_expr Not sat := target | throwError "Expected a negated satisfiability goal"
    let_expr CNF.Satisfiable _ cnf := sat | throwError "Expected CNF.Satisfiable"
    let coreText ← IO.FS.readFile (file.addExtension "cnf")
    let core ← match CNF.ofDIMACS coreText with
      | .ok formula => pure formula
      | .error err => throwError "Invalid CNF core: {err}"
    let coreExpr := toExpr ((core : List (List (Nat × Bool))))
    -- Avoid expanding all transitivity clauses just to locate the ones
    -- used by a small refutation. Both routes produce a kernel proof.
    let (condition, transfer) ←
      if cnf.isAppOfArity ``GluingCandidate.DiagramSAT.stackProblem 2 then do
        let mv := cnf.appArg!
        let ok ← mkAppM ``StackCore.check #[mv, coreExpr]
        pure (← mkEq ok (toExpr true), ``StackCore.refute)
      else
        pure (← mkAppM ``List.Sublist #[coreExpr, cnf], ``unsat_of_sublist)
    let included ← mkConst <$> withOptions (Elab.async.set · false)
      (mkAuxLemma [] condition (← mkDecideProof condition))
    let bytes ← IO.FS.readBinFile (file.addExtension "lrat")
    let proof ← match Std.Tactic.BVDecide.LRAT.parseLRATProof bytes with
      | .ok cert => pure cert
      | .error err => throwError "Invalid LRAT proof: {err}"
    let cert := certificateExpr proof
    let checked ← mkAppM ``CNF.checkLRATKernel #[coreExpr, cert]
    let equality ← mkEq checked (toExpr true)
    let h ← mkConst <$> withOptions (Elab.async.set · false)
      (mkAuxLemma [] equality (← mkDecideProof equality))
    let rewrite ← mkAppM ``CNF.checkLRATKernel_eq_checkLRATRat #[coreExpr, cert]
    let verified ← mkEqTrans (← mkEqSymm rewrite) h
    let refuted ← mkAppM ``CNF.not_satisfiable_of_checkLRATRat #[verified]
    g.assign (← mkAppM transfer #[included, refuted])
  replaceMainGoal []

elab "refute_cnf_file " path:str : tactic => refuteCNFFile path.getString

end MapFolding
