import MapFolding.ValleyTwoMiddleFormula

/-! Cap each outer run at three rays by taking a factor. Each of the
nine possible lengths then has a checked LRAT certificate. -/

namespace MapFolding.GluingCandidate

open StackAssembly RayMatching Cslib.Logic.PL TwoMiddle

-- Read the comparison pairs used by the transitivity clauses. These
-- hints only select instances. The kernel still checks inclusion of
-- every clause of the core and the LRAT refutation itself.
open Lean Elab Term in
local elab "valley_transitivity% " path:str : term => do
  let source : System.FilePath := ← getFileName
  let file := (source.parent.getD "." / path.getString).addExtension "cnf"
  let .ok core := CNF.ofDIMACS (← IO.FS.readFile file)
    | throwError "Invalid DIMACS input"
  let hints := core.filterMap fun c => match c with
    | [(x,false),(y,false),(_,true)] => some (x,y)
    | _ => none
  return toExpr hints

local macro "refute_valley " path:str : tactic =>
  `(tactic| (refine ⟨valley_transitivity% $path, ?_⟩
             change ¬ (twoMiddleProblem _ _ _).Satisfiable
             refute_cnf_file $path))

section Certificates
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def Refuted (l r : Fin 3) : Prop :=
  ∃ hints, ¬ (twoMiddleProblem l r hints).Satisfiable

-- Separate declarations let the kernel release each reduction before
-- it checks the next length pair.
private theorem checked11 : Refuted 0 0 := by
  refute_valley "Certificates/TwoMiddleValley/1-1"

private theorem checked12 : Refuted 0 1 := by
  refute_valley "Certificates/TwoMiddleValley/1-2"

private theorem checked13 : Refuted 0 2 := by
  refute_valley "Certificates/TwoMiddleValley/1-3"

private theorem checked21 : Refuted 1 0 := by
  refute_valley "Certificates/TwoMiddleValley/2-1"

private theorem checked22 : Refuted 1 1 := by
  refute_valley "Certificates/TwoMiddleValley/2-2"

private theorem checked23 : Refuted 1 2 := by
  refute_valley "Certificates/TwoMiddleValley/2-3"

private theorem checked31 : Refuted 2 0 := by
  refute_valley "Certificates/TwoMiddleValley/3-1"

private theorem checked32 : Refuted 2 1 := by
  refute_valley "Certificates/TwoMiddleValley/3-2"

private theorem checked33 : Refuted 2 2 := by
  refute_valley "Certificates/TwoMiddleValley/3-3"

private theorem twoMiddleProblem_unsat (l r : Fin 3) : Refuted l r := by
  fin_cases l <;> fin_cases r
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked31
  · exact checked32
  · exact checked33

end Certificates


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
