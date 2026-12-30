import CslibFrontier.Computability.Complexity.Problems.HornSAT
import Mathlib.Data.Nat.Pairing

/-! Conjoin independent Horn formulas with disjoint variable names.
For folding, a block asserts failure at one opening. -/

namespace MapFolding.Blocks

open Cslib.Logic.PL

variable {k : Nat}

def tagged (f : Fin k → CNF Nat) : CNF (Fin k × Nat) :=
  (List.finRange k).flatMap fun i => (f i).relabel (i, ·)

def code (p : Fin k × Nat) := Nat.pair p.1.val p.2

theorem code_injective : Function.Injective (code (k := k)) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ eq
  have h := congrArg Nat.unpair eq
  simp [code] at h
  exact Prod.ext (Fin.ext h.1) h.2

def combine (f : Fin k → CNF Nat) : CNF Nat := (tagged f).relabel code

theorem satisfiable (f : Fin k → CNF Nat) :
    (combine f).Satisfiable ↔ ∀ i, (f i).Satisfiable := by
  rw [combine, CNF.satisfiable_relabel code_injective]
  simp only [tagged, CNF.Satisfiable, CNF.eval_flatMap_eq_true_iff, CNF.eval_relabel,
    List.mem_finRange, forall_const]
  constructor
  · rintro ⟨v, h⟩ i
    exact ⟨_, h i⟩
  · intro h
    choose σ hσ using h
    exact ⟨fun p => σ p.1 p.2, hσ⟩

private theorem relabel_horn {V W : Type} {φ : CNF V} (h : φ.IsHorn) (g : V → W) :
    (φ.relabel g).IsHorn := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simpa [Clause.IsHorn, Clause.relabel, List.filter_map, Function.comp_def] using h d hd

theorem isHorn {f : Fin k → CNF Nat} (h : ∀ i, (f i).IsHorn) :
    (combine f).IsHorn := by
  apply relabel_horn
  intro c hc
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
  exact relabel_horn (h i) (i, ·) c hi

theorem length_le {f : Fin k → CNF Nat} {B : Nat} (h : ∀ i, (f i).length ≤ B) :
    (combine f).length ≤ k * B := by
  suffices ∀ l : List (Fin k),
      (l.flatMap fun i => (f i).relabel (i, ·)).length ≤ l.length * B by
    simpa [combine, tagged, CNF.relabel] using this (List.finRange k)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (by simpa [CNF.relabel] using h i)

end MapFolding.Blocks
