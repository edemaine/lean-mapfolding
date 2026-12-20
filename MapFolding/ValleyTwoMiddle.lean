import MapFolding.ValleyArrangement
import CslibFrontier.Logics.Propositional.CNF.Dimacs
import CslibFrontier.Logics.Propositional.CNF.LRATKernel
import Std.Tactic.BVDecide.LRAT.Parser

/-! For valleys with two middle rays, cap each outer run at three rays
by taking a factor. Each resulting turn pattern has one symbolic
wall-order formula, with the ray labels read from the wall order.
The included LRAT certificates refute these formulas when both matches
fail. Lean checks each refuted core is a sublist of its generated formula. -/

namespace MapFolding.GluingCandidate

open StackAssembly RayMatching Cslib.Logic.PL

private def twoRayValleySkeleton (l r : Nat) : List Junction :=
  List.replicate l .north ++ [.east, .north, .north, .west] ++ List.replicate r .north

/-- Each atom compares two distinct or coincident walls. -/
private abbrev WallAtom (n : Nat) := Wall n × Wall n

private def positions (n : Nat) : List (Wall n) :=
  (List.finRange (n + 1)).flatMap fun i => [(false,i),(true,i)]

private def codeWall (n : Nat) (p : Wall n) : Fin (2*(n+1)) :=
  ⟨2*p.2.val + p.1.toNat, by have := p.2.isLt; cases p.1 <;> simp at * <;> omega⟩

private theorem codeWall_injective (n : Nat) : Function.Injective (codeWall n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have s := congrArg Fin.val eq
  change 2*i.val + a.toNat = 2*j.val + b.toNat at s
  cases a <;> cases b <;> simp at s
  all_goals first | exact (Prod.ext rfl (Fin.ext (by omega))) | omega

private def codeAtom (n : Nat) (p : WallAtom n) : Fin ((2*(n+1))^2) :=
  ⟨(codeWall n p.1).val * (2*(n+1)) + (codeWall n p.2).val, by
    have a := Nat.mul_le_mul_right (2*(n+1)) (codeWall n p.1).isLt
    rw [Nat.succ_mul] at a
    have b := (codeWall n p.2).isLt
    simpa only [pow_two] using (show _ < 2*(n+1)*(2*(n+1)) by omega)⟩

private theorem codeAtom_injective (n : Nat) : Function.Injective (codeAtom n) := by
  let size := 2*(n+1)
  have positive : 0 < size := by dsimp [size]; omega
  have parts (p : WallAtom n) :
      (codeAtom n p).val / size = (codeWall n p.1).val ∧
        (codeAtom n p).val % size = (codeWall n p.2).val := by
    simp only [codeAtom, size]
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt (codeWall n p.2).isLt, Nat.zero_add]
    · simp [Nat.mod_eq_of_lt (codeWall n p.2).isLt]
  intro p q eq
  have a := parts p
  have b := parts q
  rw [eq] at a
  exact Prod.ext (codeWall_injective n (Fin.ext (a.1.symm.trans b.1)))
    (codeWall_injective n (Fin.ext (a.2.symm.trans b.2)))

private def wallLess {n : Nat} (p q : Wall n) : Proposition (Fin ((2*(n+1))^2)) :=
  .atom (codeAtom n (p,q))

private def andAll {α : Type} (xs : List (Proposition α)) : Proposition α :=
  xs.foldr Proposition.and ⊤

private theorem andAll_eval {α : Type} (xs : List (Proposition α)) (val : α → Prop) :
    (andAll xs).eval val ↔ ∀ p ∈ xs, p.eval val := by
  induction xs with
  | nil => simp [andAll, Proposition.eval]
  | cons p ps ih =>
    change p.eval val ∧ (andAll ps).eval val ↔ _
    rw [ih]
    simp

private def rankingVal {n : Nat} (rank : WallRanks n) (a : Fin ((2*(n+1))^2)) : Prop :=
  ∃ p q : Wall n, codeAtom n (p,q) = a ∧ rank p < rank q

private theorem wallLess_eval {n : Nat} (rank : WallRanks n) (p q : Wall n) :
    (wallLess p q).eval (rankingVal rank) ↔ rank p < rank q := by
  constructor
  · rintro ⟨r,s,eq,lt⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (codeAtom_injective n eq)
    exact lt
  · exact fun lt => ⟨p,q,rfl,lt⟩

private abbrev WallFormula (n : Nat) := Proposition (Fin ((2*(n+1))^2))

private def below {n : Nat} (i j : Fin (n+1)) : WallFormula n :=
  wallLess (true,i) (false,j)

private def inside {n : Nat} (i j : Fin (n+1)) : WallFormula n :=
  .and (wallLess (false,j) (false,i)) (wallLess (true,i) (true,j))

private def separated {n : Nat} (i j : Fin (n+1)) : WallFormula n :=
  .or (below i j) (below j i)

private def laminar {n : Nat} (i j : Fin (n+1)) : WallFormula n :=
  .or (below i j) (.or (below j i) (.or (inside i j) (inside j i)))

private theorem below_eval {n : Nat} (rank : WallRanks n) (i j : Fin (n+1)) :
    (below i j).eval (rankingVal rank) ↔ BelowTunnel (wallInterval rank i) (wallInterval rank j) :=
  wallLess_eval rank _ _

private theorem inside_eval {n : Nat} (rank : WallRanks n) (i j : Fin (n+1)) :
    (inside i j).eval (rankingVal rank) ↔ InsideTunnel (wallInterval rank i) (wallInterval rank j) := by
  exact and_congr (wallLess_eval rank _ _) (wallLess_eval rank _ _)

private def traceOrder {n : Nat} (a b c d : Wall n) : WallFormula n :=
  .and (wallLess a b) (.and (wallLess b c) (wallLess c d))

private def orderedEnds {n : Nat} (edge : Wall n × Wall n) : List (Wall n × Wall n) :=
  [edge, edge.swap]

private def disjointLinks {n : Nat} (u v : Wall n × Wall n) : WallFormula n :=
  andAll ((orderedEnds u).flatMap fun (a,b) => (orderedEnds v).map fun (c,d) =>
    .and (.neg (traceOrder a c b d)) (.neg (traceOrder c a d b)))

private theorem disjointLinks_eval {n : Nat} (rank : WallRanks n) (u v : Wall n × Wall n)
    (safe : ¬ linkCrosses (fun p => (rank p).val) u v) :
    (disjointLinks u v).eval (rankingVal rank) := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  simp only [disjointLinks, andAll_eval, List.mem_flatMap]
  rintro _ ⟨U, um, member⟩
  obtain ⟨V, vm, rfl⟩ := List.mem_map.mp member
  simp only [orderedEnds, Prod.swap, List.mem_cons, List.not_mem_nil, or_false] at um vm
  rcases um with rfl | rfl <;> rcases vm with rfl | rfl <;>
    simp only [traceOrder, Proposition.eval, wallLess_eval] <;>
    constructor <;> intro ⟨first, middle, last⟩ <;> apply safe <;>
    simp only [linkCrosses, Alternates] <;> omega

private def skeletonStep {n : Nat} (skeleton : Fin n → Junction) (j : Fin n) : WallFormula n :=
  match skeleton j with
  | .east => inside j.succ j.castSucc
  | .west => inside j.castSucc j.succ
  | _ => separated j.castSucc j.succ

private def skeletonFormula {n : Nat} (skeleton : Fin n → Junction) : WallFormula n :=
  let walls := positions n
  let cols := List.finRange (n+1)
  let cuts := List.finRange n
  let turns := cuts.map (skeletonStep skeleton)
  let order := cols.map (fun i => wallLess (false,i) (true,i))
  let trans := walls.flatMap fun a => walls.flatMap fun b => walls.map fun c =>
    .imp (.and (wallLess a b) (wallLess b c)) (wallLess a c)
  let total := walls.flatMap fun a => (walls.filter (· != a)).map fun b => .or (wallLess a b) (wallLess b a)
  let irrefl := walls.map fun a => .neg (wallLess a a)
  let lam := cols.flatMap fun i => (cols.filter (· != i)).map (laminar i)
  let uncrossed := cuts.flatMap fun j => (cuts.filter fun k => j < k && j.val%2 == k.val%2).flatMap fun k =>
    [false,true].flatMap fun a => [false,true].map fun b => disjointLinks (link skeleton j a) (link skeleton k b)
  andAll (turns ++ order ++ trans ++ total ++ irrefl ++ lam ++ uncrossed)

private theorem skeletonFormula_eval {n : Nat} {first : Bool} {skeleton word : Fin n → Junction}
    (layout : TunnelWallOrder first word)
    (kinds : ∀ j, word j = skeleton j ∨
      ((word j).switchWalls = true ∧ (skeleton j).switchWalls = true)) :
    (skeletonFormula skeleton).eval (rankingVal layout.wallRank) := by
  have switches (j : Fin n) : (word j).switchWalls = (skeleton j).switchWalls := by
    rcases kinds j with eq | ⟨a,b⟩
    · rw [eq]
    · exact a.trans b.symm
  simp only [skeletonFormula, andAll_eval, List.mem_append]
  intro p mem
  rcases mem with ((((((step | ordered) | tr) | total) | refl) | seam) | links)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp step
    have st := layout.step j
    rcases kinds j with same | ⟨ray, targetRay⟩
    · rw [same] at st
      cases junction : skeleton j <;>
        cases phase : tunnelPhase first word j.castSucc <;>
        simp only [skeletonStep, junction, phase, TunnelStep, separated, Proposition.eval, below_eval,
          inside_eval, Bool.false_eq_true, ↓reduceIte] at st ⊢
      all_goals first | exact st | exact Or.inl st | exact Or.inr st
    · cases actual : word j <;> cases target : skeleton j <;>
        simp only [actual, target, Junction.switchWalls, Bool.false_eq_true] at ray targetRay
      all_goals
        cases phase : tunnelPhase first word j.castSucc <;>
          simp only [skeletonStep, actual, target, phase, TunnelStep, separated, Proposition.eval, below_eval,
            Bool.false_eq_true, ↓reduceIte] at st ⊢
      all_goals first | exact Or.inl st | exact Or.inr st
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ordered
    exact (wallLess_eval _ _ _).mpr (layout.ordered i)
  · obtain ⟨a,_,more⟩ := List.mem_flatMap.mp tr
    obtain ⟨b,_,last⟩ := List.mem_flatMap.mp more
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp last
    change (_ ∧ _ → _)
    rw [wallLess_eval, wallLess_eval, wallLess_eval]
    exact fun h => h.1.trans h.2
  · obtain ⟨a,_,more⟩ := List.mem_flatMap.mp total
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp more
    change _ ∨ _
    rw [wallLess_eval, wallLess_eval]
    have ne : b ≠ a := by
      have different := (List.mem_filter.mp bm).2
      simpa using different
    exact lt_or_gt_of_ne (fun eq => ne (layout.distinct eq.symm))
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp refl
    change ¬ _
    rw [wallLess_eval]
    exact lt_irrefl _
  · obtain ⟨i,_,more⟩ := List.mem_flatMap.mp seam
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp more
    have ne : j ≠ i := by simpa using (List.mem_filter.mp jm).2
    simpa only [laminar, Proposition.eval, inside_eval, below_eval, LaminarTunnels, sup_Prop_eq] using
      (layout.laminar (i := i) (j := j) ne.symm)
  · obtain ⟨j,_,more⟩ := List.mem_flatMap.mp links
    obtain ⟨k,km,more⟩ := List.mem_flatMap.mp more
    obtain ⟨a,_,more⟩ := List.mem_flatMap.mp more
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp more
    have side := (List.mem_filter.mp km).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at side
    have edges {j} a : link skeleton j a = link word j a := by
      simp only [link, switches j]
    exact disjointLinks_eval layout.wallRank _ _ (by
      simpa only [edges, linkCrosses, link, switches] using layout.links j k side.1.ne side.2 a b)

private def northLabel {n : Nat} (first : Bool) (skeleton : Fin n → Junction) (j : Fin n) : WallFormula n :=
  let orientation := below j.castSucc j.succ
  if tunnelPhase first skeleton j.castSucc then .neg orientation else orientation

private theorem northLabel_eval {n : Nat} {first : Bool} {skeleton word : Fin n → Junction}
    (layout : TunnelWallOrder first word)
    (switches : ∀ j, (word j).switchWalls = (skeleton j).switchWalls)
    (j : Fin n) (ray : (word j).switchWalls = true) :
    (northLabel first skeleton j).eval (rankingVal layout.wallRank) ↔ word j = .north := by
  have phase (p : Fin (n+1)) : tunnelPhase first word p = tunnelPhase first skeleton p := by
    induction p using Fin.induction with
    | zero => rfl
    | succ i ih => rw [tunnelPhase_succ, tunnelPhase_succ, switches i, ih]
  have motion := layout.step j
  cases read : word j <;> simp only [read, Junction.switchWalls, Bool.false_eq_true] at ray
  all_goals
    cases atPhase : tunnelPhase first word j.castSucc <;>
      simp only [northLabel, ← phase j.castSucc, atPhase, read, TunnelStep,
        Proposition.eval, below_eval, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, iff_true,
        iff_false] at motion ⊢
  all_goals first | exact motion | exact (fun h => h motion) | (
    have ord₁ := layout.ordered j.castSucc
    have ord₂ := layout.ordered j.succ
    intro incompatible
    unfold BelowTunnel wallInterval at motion incompatible
    omega)

private def labelAgreement {n : Nat} (skeleton : Fin n → Junction) (i j : Fin n) : WallFormula n :=
  let left := northLabel false skeleton i
  let right := northLabel false skeleton j
  .and (.imp left right) (.imp right left)

private theorem labelAgreement_eval {n : Nat} {skeleton word : Fin n → Junction}
    (layout : TunnelWallOrder false word)
    (switches : ∀ j, (word j).switchWalls = (skeleton j).switchWalls)
    {i j : Fin n} (a : (word i).switchWalls = true) (b : (word j).switchWalls = true) :
    (labelAgreement skeleton i j).eval (rankingVal layout.wallRank) ↔ word i = word j := by
  change ((_ → _) ∧ (_ → _)) ↔ _
  rw [northLabel_eval layout switches _ a, northLabel_eval layout switches _ b]
  cases readI : word i <;> cases readJ : word j <;>
    simp [readI, readJ, Junction.switchWalls] at a b ⊢

private def leftMatches (l r : Fin 3) : WallFormula (twoRayValleySkeleton (l.val+1) (r.val+1)).length :=
  let w := twoRayValleySkeleton (l.val+1) (r.val+1)
  let k (i : Nat) : Fin w.length := ⟨i % w.length, Nat.mod_lt _ (by simp [w, twoRayValleySkeleton])⟩
  let agrees i j := labelAgreement w.get (k i) (k j)
  if l.val = 0 then agrees 0 2
  else if l.val = 1 then .and (agrees 1 3) (agrees 0 4)
  else ⊥

private def rightMatches (l r : Fin 3) : WallFormula (twoRayValleySkeleton (l.val+1) (r.val+1)).length :=
  let w := twoRayValleySkeleton (l.val+1) (r.val+1)
  let k (i : Nat) : Fin w.length := ⟨i % w.length, Nat.mod_lt _ (by simp [w, twoRayValleySkeleton])⟩
  let agrees i j := labelAgreement w.get (k i) (k j)
  if r.val = 0 then agrees (l.val+5) (l.val+3)
  else if r.val = 1 then .and (agrees (l.val+5) (l.val+3)) (agrees (l.val+6) (l.val+2))
  else ⊥

private def twoMiddleMatcher (l r : Fin 3) : WallFormula (twoRayValleySkeleton (l.val+1) (r.val+1)).length :=
  .imp (skeletonFormula (twoRayValleySkeleton (l.val+1) (r.val+1)).get)
    (.or (leftMatches l r) (rightMatches l r))

private def cnfOr {V : Type} (a b : CNF V) : CNF V :=
  a.flatMap fun x => b.map (x ++ ·)

private theorem eval_cnfOr {V : Type} (a b : CNF V) (v : V → Bool) :
    (cnfOr a b).eval v = (a.eval v || b.eval v) := by
  have evalAll (f : CNF V) : f.eval v = true ↔ ∀ x ∈ f, x.eval v = true := List.all_eq_true
  by_cases left : a.eval v = true
  · simp only [left, Bool.true_or, cnfOr, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff]
    intro x xm y _
    rw [Clause.eval_append, ((evalAll _).mp left x xm), Bool.true_or]
  · have leftFalse : a.eval v = false := Bool.eq_false_iff.mpr left
    rw [leftFalse, Bool.false_or, Bool.eq_iff_iff]
    simp only [cnfOr, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, Clause.eval_append]
    have counter : ∃ x ∈ a, x.eval v = false := by
      simpa only [evalAll _, not_forall, exists_prop, Bool.not_eq_true] using left
    obtain ⟨p, pm, bad⟩ := counter
    constructor
    · intro all
      apply (evalAll _).mpr
      intro y ym
      simpa only [bad, Bool.false_or] using all p pm y ym
    · intro yes x _ y ym
      simp [((evalAll _).mp yes y ym)]

/-- Distribute disjunctions locally to obtain the clauses without
introducing variables for the short wall-order constraints. -/
private def directCNF {V : Type} : Proposition V → Bool → CNF V
  | .atom a, sign => [[(a,sign)]]
  | .falsum, sign => if sign then [[]] else []
  | .and a b, sign =>
    if sign then directCNF a true ++ directCNF b true
    else cnfOr (directCNF a false) (directCNF b false)
  | .or a b, sign =>
    if sign then cnfOr (directCNF a true) (directCNF b true)
    else directCNF a false ++ directCNF b false
  | .imp a b, sign =>
    if sign then cnfOr (directCNF a false) (directCNF b true)
    else directCNF a true ++ directCNF b false

private theorem eval_directCNF {V : Type} (p : Proposition V) (sign : Bool) (v : V → Bool) :
    (directCNF p sign).eval v = (p.eval v == sign) := by
  induction p generalizing sign with
  | atom a => cases sign <;> cases value : v a <;>
      simp [directCNF, Proposition.eval, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, value]
  | falsum => cases sign <;> rfl
  | and a b ia ib | or a b ia ib | imp a b ia ib =>
    cases sign <;>
      simp only [directCNF, Bool.false_eq_true, ↓reduceIte, eval_cnfOr, CNF.eval_append, ia, ib]
    all_goals cases ha : a.eval v <;> cases hb : b.eval v <;>
      simp [Proposition.eval, ha, hb] <;> rfl

private def twoMiddleProblem (l r : Fin 3) : CNF Nat :=
  (directCNF (twoMiddleMatcher l r) false).relabel Fin.val

private theorem twoMiddleProblem_unsat_of_certificate (l r : Fin 3)
    (h : ¬ (twoMiddleProblem l r).Satisfiable) (v : _ → Prop) :
    (twoMiddleMatcher l r).eval v := by
  apply Proposition.eval_prop_of_forall_eval_bool
  intro assignment
  by_contra bad
  have wrong : (twoMiddleMatcher l r).eval assignment = false := Bool.eq_false_iff.mpr bad
  apply h
  rw [twoMiddleProblem, CNF.satisfiable_relabel Fin.val_injective]
  exact ⟨assignment, by rw [eval_directCNF, wrong]; rfl⟩


open Lean Meta Elab Tactic
open Std.Tactic.BVDecide.LRAT (Action IntAction)
open Cslib.Algorithms.Lean in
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

private def refuteFile (path : String) : TacticM Unit := do
  let source : System.FilePath := ← getFileName
  let file := source.parent.getD "." / "Certificates" / "TwoMiddleValley" / path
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
    let subset ← mkAppM ``List.Sublist #[coreExpr, cnf]
    let included ← mkConst <$> withOptions (Elab.async.set · false)
      (mkAuxLemma [] subset (← mkDecideProof subset))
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
    g.assign (← mkAppM ``unsat_of_sublist #[included, refuted])
  replaceMainGoal []

elab "refute_file " path:str : tactic => refuteFile path.getString

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem twoMiddleProblem_unsat (l r : Fin 3) :
    ¬ (twoMiddleProblem l r).Satisfiable := by
  fin_cases l <;> fin_cases r
  · refute_file "1-1"
  · refute_file "1-2"
  · refute_file "1-3"
  · refute_file "2-1"
  · refute_file "2-2"
  · refute_file "2-3"
  · refute_file "3-1"
  · refute_file "3-2"
  · refute_file "3-3"


private def rayJunction (r : Ray) : Junction :=
  if r = .north then .north else .south

private theorem rayJunction_injective : Function.Injective rayJunction := by
  intro a b eq
  cases a <;> cases b <;> simp_all [rayJunction]

private theorem capped_two_middle_complete
    (refuted : ∀ l r : Fin 3, ¬ (twoMiddleProblem l r).Satisfiable)
    (left right : List Ray) (m₁ m₂ : Ray)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (leftBound : left.length ≤ 3) (rightBound : right.length ≤ 3) :
    let w := valleyLabels left ++ [.east] ++ valleyLabels [m₁,m₂] ++ [.west] ++ valleyLabels right
    FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true := by
  let w := valleyLabels left ++ [Junction.east] ++ valleyLabels [m₁,m₂] ++ [Junction.west] ++ valleyLabels right
  change FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true
  intro folded
  have leftPos := List.length_pos_of_ne_nil leftNonempty
  have rightPos := List.length_pos_of_ne_nil rightNonempty
  let l : Fin 3 := ⟨left.length-1, by omega⟩
  let r : Fin 3 := ⟨right.length-1, by omega⟩
  have sizeL : l.val + 1 = left.length := Nat.sub_add_cancel leftPos
  have sizeR : r.val + 1 = right.length := Nat.sub_add_cancel rightPos
  let sk := twoRayValleySkeleton (l.val+1) (r.val+1)
  let wash : Junction → Junction := fun j => if j.switchWalls then .north else j
  have washed (rs : List Ray) : (valleyLabels rs).map wash = List.replicate rs.length .north := by
    induction rs with
    | nil => rfl
    | cons a rest ih =>
      change wash (rayJunction a) :: (valleyLabels rest).map wash = _
      rw [ih]
      cases a <;> rfl
  have normalized : w.map wash = sk := by
    simp only [w, List.map_append, washed]
    simp [sk, twoRayValleySkeleton, wash, Junction.switchWalls, sizeL, sizeR, List.append_assoc]
  have len : w.length = sk.length := (List.length_map _).symm.trans (congrArg List.length normalized)
  let letters (j : Fin sk.length) := w.get (j.cast len.symm)
  have reindex {n k : Nat} (eq : n = k) (letters : Fin n → Junction)
      (old : FlatFoldable (Assignment.fromJunctions false letters)) :
      FlatFoldable (Assignment.fromJunctions false (fun p => letters (Fin.cast eq.symm p))) := by
    subst k
    exact old
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder false letters).mp (reindex len w.get folded)
  have kinds (j : Fin sk.length) : letters j = sk.get j ∨
      ((letters j).switchWalls = true ∧ (sk.get j).switchWalls = true) := by
    have read := congrArg (fun xs : List Junction => xs[j.val]?) normalized
    have bound : j.val < w.length := len.symm ▸ j.isLt
    rw [List.getElem?_map, List.getElem?_eq_getElem bound, List.getElem?_eq_getElem j.isLt] at read
    have same : wash (letters j) = sk.get j := Option.some.inj read
    change (if (letters j).switchWalls = true then Junction.north else letters j) = sk.get j at same
    by_cases ray : (letters j).switchWalls = true
    · rw [ite_eq_left ray] at same
      exact Or.inr ⟨ray, same ▸ rfl⟩
    · rw [ite_eq_right ray] at same
      exact Or.inl same
  have switches (j : Fin sk.length) : (letters j).switchWalls = (sk.get j).switchWalls := by
    rcases kinds j with same | ⟨a,b⟩
    · rw [same]
    · exact a.trans b.symm
  have chooseSide := twoMiddleProblem_unsat_of_certificate l r (refuted l r) (rankingVal layout.wallRank)
  have fit : (leftMatches l r).eval (rankingVal layout.wallRank) ∨
      (rightMatches l r).eval (rankingVal layout.wallRank) :=
    chooseSide (skeletonFormula_eval layout kinds)
  have positive : 0 < sk.length := by simp [sk, twoRayValleySkeleton]
  let idx (i : Nat) : Fin sk.length := ⟨i % sk.length, Nat.mod_lt _ positive⟩
  have reads {i : Nat} {a : Ray} (read : w[i]? = some (rayJunction a)) :
      letters (idx i) = rayJunction a := by
    have lt : i < w.length := (List.getElem?_eq_some_iff.mp read).1
    have iLt : i < sk.length := len ▸ lt
    have idxEq : (idx i).val = i := Nat.mod_eq_of_lt iLt
    have filtered := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans read)
    show w[((idx i).cast len.symm).val] = rayJunction a
    simpa only [Fin.val_cast, idxEq] using filtered
  have agrees {i j : Nat} {a b : Ray}
      (ai : w[i]? = some (rayJunction a)) (bj : w[j]? = some (rayJunction b))
      (claim : (labelAgreement sk.get (idx i) (idx j)).eval (rankingVal layout.wallRank)) : a = b := by
    have ray₁ : (letters (idx i)).switchWalls = true := by rw [reads ai]; cases a <;> rfl
    have ray₂ : (letters (idx j)).switchWalls = true := by rw [reads bj]; cases b <;> rfl
    exact rayJunction_injective ((reads ai).symm.trans
      (((labelAgreement_eval layout switches ray₁ ray₂).mp claim).trans (reads bj)))
  apply (solveWordCached_iff_arrangable_valley left [m₁,m₂] right leftNonempty rightNonempty).mpr
  rcases fit with leftFits | rightFits
  · left
    rcases left with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact (leftNonempty rfl).elim
    · change (labelAgreement sk.get (idx 0) (idx 2)).eval (rankingVal layout.wallRank) at leftFits
      have same : a = m₁ := agrees (i := 0) (j := 2) rfl rfl leftFits
      subst a
      exact ⟨balance [m₂], Arrangable.matchRay (gap := []) rfl (.done (by simp))⟩
    · change (labelAgreement sk.get (idx 1) (idx 3)).eval (rankingVal layout.wallRank) ∧
        (labelAgreement sk.get (idx 0) (idx 4)).eval (rankingVal layout.wallRank) at leftFits
      have firstMatch : b = m₁ := agrees (i := 1) (j := 3) rfl rfl leftFits.1
      have secondMatch : a = m₂ := agrees (i := 0) (j := 4) rfl rfl leftFits.2
      subst b
      subst a
      exact ⟨0, Arrangable.matchRay (gap := []) rfl (.matchRay (gap := []) rfl (.done rfl))⟩
    · have v : l.val ≠ 0 ∧ l.val ≠ 1 := by simp [l]
      simp [leftMatches, v.1, v.2, Proposition.eval] at leftFits
  · right
    have afterLeft (i : Nat) : w[(l.val+1+i)]? =
        ([Junction.east, rayJunction m₁, rayJunction m₂, Junction.west] ++ valleyLabels right)[i]? := by
      have length : (valleyLabels left).length = l.val+1 := by simp [valleyLabels, sizeL]
      have split : w = valleyLabels left ++
          ([Junction.east, rayJunction m₁, rayJunction m₂, Junction.west] ++ valleyLabels right) := by
        simp only [w, List.append_assoc]
        rfl
      rw [split, List.getElem?_append_right (by omega), length, Nat.add_sub_cancel_left]
    rcases right with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact (rightNonempty rfl).elim
    · change (labelAgreement sk.get (idx (l.val+5)) (idx (l.val+3))).eval (rankingVal layout.wallRank)
        at rightFits
      have same : a = m₂ :=
        agrees (i := l.val+5) (j := l.val+3) (afterLeft 4) (afterLeft 2) rightFits
      subst a
      exact ⟨balance [m₁], Arrangable.matchRay (gap := []) rfl (.done (by simp))⟩
    · change (labelAgreement sk.get (idx (l.val+5)) (idx (l.val+3))).eval (rankingVal layout.wallRank) ∧
        (labelAgreement sk.get (idx (l.val+6)) (idx (l.val+2))).eval (rankingVal layout.wallRank) at rightFits
      have firstMatch : a = m₂ :=
        agrees (i := l.val+5) (j := l.val+3) (afterLeft 4) (afterLeft 2) rightFits.1
      have secondMatch : b = m₁ :=
        agrees (i := l.val+6) (j := l.val+2) (afterLeft 5) (afterLeft 1) rightFits.2
      subst a
      subst b
      exact ⟨0, Arrangable.matchRay (gap := []) rfl (.matchRay (gap := []) rfl (.done rfl))⟩
    · have v : r.val ≠ 0 ∧ r.val ≠ 1 := by simp [r]
      simp [rightMatches, v.1, v.2, Proposition.eval] at rightFits


private theorem top_length_of_arrangable {a b : Int} {top bottom : List Ray}
    (h : Arrangable a b top bottom) : top.length ≤ bottom.length := by
  induction h with
  | done => simp
  | matchRay _ _ ih => simp only [List.length_cons, List.length_append]; omega

/-- Completeness for a valley with two middle rays. At most two rays of
either outer run can match them. Larger outer runs can thus be capped
at three rays by taking a factor in the static model. -/
theorem solveWordCached_complete_of_two_middle_rays
    (first : Bool) (left right : List Ray) (m₁ m₂ : Ray)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ []) :
    let w := valleyLabels left ++ [.east] ++ valleyLabels [m₁,m₂] ++ [.west] ++ valleyLabels right
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  let w := valleyLabels left ++ [Junction.east] ++ valleyLabels [m₁,m₂] ++ [Junction.west] ++ valleyLabels right
  change FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true
  intro folded
  let l := left.drop (left.length - 3)
  let r := right.take 3
  let core := valleyLabels l ++ [Junction.east] ++ valleyLabels [m₁,m₂] ++ [Junction.west] ++ valleyLabels r
  have leftPositive := List.length_pos_of_ne_nil leftNonempty
  have rightPositive := List.length_pos_of_ne_nil rightNonempty
  have shortL : l.length = min left.length 3 := by simp [l, List.length_drop]; omega
  have shortR : r.length = min right.length 3 := by simp [r, min_comm]
  have nonemptyL : l ≠ [] := by
    intro eq
    rw [eq, List.length_nil] at shortL
    omega
  have nonemptyR : r ≠ [] := by
    intro eq
    rw [eq, List.length_nil] at shortR
    omega
  have factor : w = valleyLabels (left.take (left.length - 3)) ++
      (core ++ valleyLabels (right.drop 3)) := by
    have leftParts := congrArg valleyLabels (List.take_append_drop (left.length - 3) left)
    have rightParts := congrArg valleyLabels (List.take_append_drop 3 right)
    have a : valleyLabels (left.take (left.length-3)) ++ valleyLabels l = valleyLabels left := by
      simpa only [valleyLabels, List.map_append, l] using leftParts
    have b : valleyLabels r ++ valleyLabels (right.drop 3) = valleyLabels right := by
      simpa only [valleyLabels, List.map_append, r] using rightParts
    simp only [w, core, ← List.append_assoc, a, ← b]
  have inside : FlatFoldable (Assignment.fromJunctions first core.get) :=
    flatFoldable_of_factor first _ core _ (factor ▸ folded)
  have small : solveWordCached core = true :=
    capped_two_middle_complete twoMiddleProblem_unsat l r m₁ m₂ nonemptyL nonemptyR
      (shortL ▸ min_le_right ..) (shortR ▸ min_le_right ..)
      ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first core.get)).mp inside)
  apply (solveWordCached_iff_arrangable_valley left [m₁,m₂] right leftNonempty rightNonempty).mpr
  rcases (solveWordCached_iff_arrangable_valley l [m₁,m₂] r nonemptyL nonemptyR).mp small with
    ⟨v, leftFits⟩ | ⟨v, rightFits⟩
  · have fitLen := top_length_of_arrangable leftFits
    rw [List.length_reverse, shortL] at fitLen
    have original : l = left := by
      have len : left.length - 3 = 0 := by simp only [List.length_cons, List.length_nil] at fitLen; omega
      simp [l, len]
    exact Or.inl ⟨v, original ▸ leftFits⟩
  · have fitLen := top_length_of_arrangable rightFits
    rw [shortR] at fitLen
    have original : r = right := by
      have len : right.length ≤ 3 := by simp only [List.length_reverse, List.length_cons, List.length_nil] at fitLen; omega
      exact List.take_of_length_le len
    exact Or.inr ⟨v, original ▸ rightFits⟩

/-- The cached solver decides flat foldability for a two-turn valley
with exactly two middle rays and nonempty outer ray runs. -/
theorem solveWordCached_iff_flatFoldable_of_two_middle_rays
    (first : Bool) (left right : List Ray) (m₁ m₂ : Ray)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ []) :
    let w := valleyLabels left ++ [.east] ++ valleyLabels [m₁,m₂] ++ [.west] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) :=
  ⟨solveWordCached_sound_of_valley first left [m₁,m₂] right leftNonempty rightNonempty,
    solveWordCached_complete_of_two_middle_rays first left right m₁ m₂ leftNonempty rightNonempty⟩

/-- A two-middle-ray valley that fails both matches is forbidden as
a contiguous factor of any static fold. -/
theorem not_flatFoldable_of_unarranged_two_middle_valley_factor
    {w : List Junction} (first : Bool) (left right : List Ray) (m₁ m₂ : Ray)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (factor : (valleyLabels left ++ [.east] ++ valleyLabels [m₁,m₂] ++ [.west] ++ valleyLabels right) <:+: w)
    (noLeft : ¬ ∃ v, Arrangable 0 v left.reverse [m₁,m₂])
    (noRight : ¬ ∃ v, Arrangable 0 v right [m₂,m₁]) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let core := valleyLabels left ++ [Junction.east] ++ valleyLabels [m₁,m₂] ++ [Junction.west] ++ valleyLabels right
  change core <:+: w at factor
  obtain ⟨pre, post, rfl⟩ := factor
  intro folded
  have associated : pre ++ core ++ post = pre ++ (core ++ post) := List.append_assoc ..
  have restricted := flatFoldable_of_factor first pre core post (associated ▸ folded)
  have accepted := solveWordCached_complete_of_two_middle_rays first left right m₁ m₂
    leftNonempty rightNonempty restricted
  rcases (solveWordCached_iff_arrangable_valley left [m₁,m₂] right leftNonempty rightNonempty).mp accepted with
    leftFits | rightFits
  · exact noLeft leftFits
  · exact noRight rightFits

end MapFolding.GluingCandidate
