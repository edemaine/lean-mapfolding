import MapFolding.Common.Encoding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-time one-row padding reduction

We prove that the one-row padding transformation `MapFolding.Common.pad r` on
encoded rectangular map-folding instances is computable in polynomial time under
`encInput = encProd encUnary (encList encBool)`.

Combining this with `pad_iff` yields polynomial-time many-one reductions
`language (r + 1) ≤ₚ language (r + 2)` and by induction
`language m₁ ≤ₚ language m₂` for all `1 ≤ m₁ ≤ m₂`, along with transfer lemmas
for `NPHard`, `NPComplete`, and `P`.
-/

namespace MapFolding.Common

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- One-row padding `pad r` is computable in polynomial time on `encInput`. -/
theorem computableInPolyTime_pad (r : Nat) :
    ComputableInPolyTime (pad r) encInput encInput := by
  unfold pad encInput
  have hfst : ComputableInPolyTime (fun x : Input => x.1)
      (encProd encUnary (encList encBool)) encUnary :=
    fst encUnary (encList encBool)
  have hsnd : ComputableInPolyTime (fun x : Input => x.2)
      (encProd encUnary (encList encBool)) (encList encBool) :=
    snd encUnary (encList encBool)
  have hrn : ComputableInPolyTime (fun x : Input => r * x.1)
      (encProd encUnary (encList encBool)) encUnary :=
    unary_mul' (const r) hfst
  have hrn1 : ComputableInPolyTime (fun x : Input => r * (x.1 - 1))
      (encProd encUnary (encList encBool)) encUnary :=
    unary_mul' (const r) (unary_sub' hfst (const 1))
  have hidx : ComputableInPolyTime (fun x : Input => r * x.1 + r * (x.1 - 1))
      (encProd encUnary (encList encBool)) encUnary :=
    unary_add' hrn hrn1
  have htake : ComputableInPolyTime (fun x : Input => x.2.take (r * x.1))
      (encProd encUnary (encList encBool)) (encList encBool) :=
    listTakeWithInput hsnd hrn
  have hrep : ComputableInPolyTime (fun x : Input => List.replicate x.1 false)
      (encProd encUnary (encList encBool)) (encList encBool) :=
    replicate hfst (const false)
  have hdrop1 : ComputableInPolyTime (fun x : Input => x.2.drop (r * x.1))
      (encProd encUnary (encList encBool)) (encList encBool) :=
    listDropWithInput hsnd hrn
  have hdrop2 : ComputableInPolyTime (fun x : Input => x.2.drop (r * x.1 + r * (x.1 - 1)))
      (encProd encUnary (encList encBool)) (encList encBool) :=
    listDropWithInput hsnd hidx
  have hmap : ComputableInPolyTime
      (fun x : Input => (x.2.drop (r * x.1 + r * (x.1 - 1))).map Bool.not)
      (encProd encUnary (encList encBool)) (encList encBool) :=
    (map bool_not).comp hdrop2
  have h12 : ComputableInPolyTime
      (fun x : Input => x.2.take (r * x.1) ++ List.replicate x.1 false)
      (encProd encUnary (encList encBool)) (encList encBool) :=
    (listAppend encBool).comp (htake.prod hrep)
  have h123 : ComputableInPolyTime
      (fun x : Input => x.2.take (r * x.1) ++ List.replicate x.1 false ++ x.2.drop (r * x.1))
      (encProd encUnary (encList encBool)) (encList encBool) :=
    (listAppend encBool).comp (h12.prod hdrop1)
  have h1234 : ComputableInPolyTime
      (fun x : Input =>
        x.2.take (r * x.1) ++ List.replicate x.1 false ++ x.2.drop (r * x.1) ++
          (x.2.drop (r * x.1 + r * (x.1 - 1))).map Bool.not)
      (encProd encUnary (encList encBool)) (encList encBool) :=
    (listAppend encBool).comp (h123.prod hmap)
  exact hfst.prod h1234

/-- One-row padding gives a polynomial-time many-one reduction from height `r + 1`
to height `r + 2`. -/
theorem polyTimeReducible_language_succ (r : Nat) :
    PolyTimeReducible encInput encInput {x | language (r + 1) x} {x | language (r + 2) x} :=
  ⟨pad r, computableInPolyTime_pad r, fun x => (pad_iff r x).symm⟩

/-- Repeated one-row padding reduces height `m₁` to any height `m₂ ≥ m₁ ≥ 1`
in polynomial time. -/
theorem polyTimeReducible_language_of_le {m₁ m₂ : Nat} (hm : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    PolyTimeReducible encInput encInput {x | language m₁ x} {x | language m₂ x} := by
  induction hle with
  | refl => exact PolyTimeReducible.refl encInput {x | language m₁ x}
  | @step k hk ih =>
    have hk1 : 1 ≤ k := Nat.le_trans hm hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    exact ih.trans (polyTimeReducible_language_succ r)

/-- `NP`-hardness lifts from height `r + 1` to height `r + 2`. -/
theorem npHard_language_succ {r : Nat}
    (h : NPHard encInput {x | language (r + 1) x}) :
    NPHard encInput {x | language (r + 2) x} :=
  h.trans (polyTimeReducible_language_succ r)

/-- `NP`-hardness lifts from height `m₁ ≥ 1` to every height `m₂ ≥ m₁`. -/
theorem npHard_language_of_le {m₁ m₂ : Nat} (hm : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    (h : NPHard encInput {x | language m₁ x}) :
    NPHard encInput {x | language m₂ x} :=
  h.trans (polyTimeReducible_language_of_le hm hle)

/-- General classification step for `NPComplete`: given `NP`-completeness at height
`r + 1` and `NP` membership at height `r + 2`, height `r + 2` is `NP`-complete. -/
theorem npComplete_language_succ {r : Nat}
    (h : NPComplete encInput {x | language (r + 1) x})
    (hNP : {x | language (r + 2) x} ∈ NP encInput) :
    NPComplete encInput {x | language (r + 2) x} :=
  ⟨hNP, npHard_language_succ h.2⟩

/-- General monotone `NP`-completeness transfer: given `NP`-completeness at height
`m₁ ≥ 1` and `NP` membership at height `m₂ ≥ m₁`, height `m₂` is `NP`-complete. -/
theorem npComplete_language_of_le {m₁ m₂ : Nat} (hm : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    (h : NPComplete encInput {x | language m₁ x})
    (hNP : {x | language m₂ x} ∈ NP encInput) :
    NPComplete encInput {x | language m₂ x} :=
  ⟨hNP, npHard_language_of_le hm hle h.2⟩

/-- Downward closure in `P`: if height `m₂` is in `P`, then every height
`1 ≤ m₁ ≤ m₂` is in `P`. -/
theorem mem_P_language_of_le {m₁ m₂ : Nat} (hm : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    (hP : {x | language m₂ x} ∈ P encInput) :
    {x | language m₁ x} ∈ P encInput :=
  (polyTimeReducible_language_of_le hm hle).mem_P hP

end MapFolding.Common
