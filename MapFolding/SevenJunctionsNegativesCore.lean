import MapFolding.IndexedDiagramSAT
import MapFolding.CertificateFile

/-! Shared helper for single-pass selection of indexed diagram SAT
constraints for seven-junction negative certificates. -/

namespace MapFolding.GluingCandidate.SevenJunctionsInternal

open List Cslib.Logic.PL

structure RejectedWitness where
  word : List Junction
  geometry : solveWordCached word = false
  stack : ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false word.get)).Satisfiable

def pickSorted {α : Type} (d : α) (k : Nat) : List α → List Nat → List α
  | [], is => is.map (fun _ => d)
  | _, [] => []
  | x :: xs, i :: is =>
    if k == i then x :: pickSorted d (k + 1) xs is
    else pickSorted d (k + 1) xs (i :: is)

private theorem pickSorted_eq_map {α : Type} (d : α) :
    ∀ (xs : List α) (k : Nat) (is : List Nat),
      (∀ i ∈ is, k ≤ i) →
      is.Pairwise (· < ·) →
      pickSorted d k xs is = is.map (fun i => xs[i - k]?.getD d)
  | [], _, is, _, _ => by
    simp only [pickSorted]
    apply List.map_congr_left
    intro i _
    rfl
  | _ :: _, _, [], _, _ => rfl
  | x :: xs, k, i :: is, h, pw => by
    have hi_ge : k ≤ i := h i (List.mem_cons_self ..)
    obtain ⟨h_lt_is, pw_is⟩ := List.pairwise_cons.mp pw
    by_cases eq : k = i
    · subst eq
      simp only [pickSorted, beq_self_eq_true, ↓reduceIte, List.map_cons, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      rw [pickSorted_eq_map d xs (k + 1) is]
      · congr 1
        apply List.map_congr_left
        intro j hj
        have hkj : k < j := h_lt_is j hj
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
      · intro j hj
        have hkj : k < j := h_lt_is j hj
        omega
      · exact pw_is
    · have hki : k < i := by omega
      have hbeq : (k == i) = false := beq_false_of_ne eq
      simp only [pickSorted, hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [pickSorted_eq_map d xs (k + 1) (i :: is)]
      · apply List.map_congr_left
        intro j hj
        have hkj : k < j := by
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact hki
          · exact hki.trans (h_lt_is j hj')
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · omega
        · have := h_lt_is j hj'; omega
      · exact pw

private theorem foldr_map_eq {α β : Type} (f : α → β → β) (g : Nat → α) (b : β) :
    ∀ is : List Nat, (is.map g).foldr f b = is.foldr (fun i rest => f (g i) rest) b
  | [] => rfl
  | _ :: is => by simp only [List.map_cons, List.foldr_cons, foldr_map_eq f g b is]

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

private theorem pairwise_of_isStrictlySorted : ∀ {is : List Nat},
    isStrictlySorted is = true → is.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    obtain ⟨hab, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hab' : a < b := of_decide_eq_true hab
    have pw := pairwise_of_isStrictlySorted hrest
    refine List.pairwise_cons.mpr ⟨?_, pw⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab'
    · exact hab'.trans ((List.pairwise_cons.mp pw).1 x hx')

def fastSelectedProblem (w : List Junction) (indices : List Nat) : CNF Nat :=
  ((pickSorted ⊤ 0 (DiagramSAT.numberedConjuncts w) indices).foldr
    Proposition.and ⊤).plaistedGreenbaumNumberedCNF

private theorem fastSelectedProblem_eq (w : List Junction) (indices : List Nat)
    (sorted : isStrictlySorted indices = true) :
    fastSelectedProblem w indices = DiagramSAT.selectedProblem w indices := by
  unfold fastSelectedProblem DiagramSAT.selectedProblem
  rw [pickSorted_eq_map ⊤ (DiagramSAT.numberedConjuncts w) 0 indices
    (fun _ _ => Nat.zero_le _) (pairwise_of_isStrictlySorted sorted)]
  simp only [Nat.sub_zero, foldr_map_eq]

theorem solveWordCached_eq_false_of_fastSelected_unsatisfiable {w : List Junction}
    (indices : List Nat) (sorted : isStrictlySorted indices = true)
    (refuted : ¬ (fastSelectedProblem w indices).Satisfiable) :
    solveWordCached w = false :=
  DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
    (by rw [← fastSelectedProblem_eq w indices sorted]; exact refuted)

end MapFolding.GluingCandidate.SevenJunctionsInternal
