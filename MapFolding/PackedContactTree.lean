import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! A finite forest of nested contacts. A visit pairs contacts on its
boundary. Away from their endpoints, any two visits cross one another
an even number of times in the containment order. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open Classical in
noncomputable def bit₂ (p : Prop) : ZMod 2 := if p then 1 else 0

theorem bit₂_true (p : Prop) (h : p) : bit₂ p = 1 := by simp [bit₂,h]
theorem bit₂_false (p : Prop) (h : ¬ p) : bit₂ p = 0 := by simp [bit₂,h]

/-- The order is strict, with the smaller contact first. -/
structure ContactTree (α : Type) where
  below : α → α → Prop
  irr : ∀ a, ¬ below a a
  trans : ∀ ⦃a b c⦄, below a b → below b c → below a c
  chain : ∀ ⦃a b c⦄, below a b → below a c → b ≠ c → below b c ∨ below c b
  mate : α → α → Prop
  rev : ∀ ⦃a b⦄, mate a b → mate b a
  diff : ∀ ⦃a b⦄, mate a b → a ≠ b
  unique : ∀ ⦃a b c⦄, mate a b → mate a c → b = c
  square : ∀ ⦃a b c d⦄, mate a b → mate c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    bit₂ (below a c) + bit₂ (below a d) = bit₂ (below b c) + bit₂ (below b d)

namespace ContactTree

variable {α : Type} (T : ContactTree α)

def under (a b : α) := a = b ∨ T.below a b
def child (c a : α) := T.below c a ∧ ∀ z, T.below c z → ¬ T.below z a
def branch (a : α) := ∃ b c, T.child b a ∧ T.child c a ∧ b ≠ c

noncomputable section

/-- Parities of the ancestors of the inner end of an edge. -/
def label (a : α) (P : α × α) : ZMod 2 :=
  bit₂ (T.mate P.1 P.2) * (bit₂ (T.under a P.1) + bit₂ (T.under a P.2))

/-- At the parent end the edge itself is omitted. -/
def above (a : α) (P : α × α) : ZMod 2 :=
  bit₂ (T.mate P.1 P.2) * (bit₂ (T.below a P.1) + bit₂ (T.below a P.2))

/-- Whether the visit leaves the strict interior of `a`. -/
def tip (a : α) (P : α × α) : ZMod 2 :=
  bit₂ (T.below P.1 a) + bit₂ (T.below P.2 a)

/-- Whether the visit leaves the entire subtree at `a`. -/
def arm (a : α) (P : α × α) : ZMod 2 :=
  bit₂ (T.under P.1 a) + bit₂ (T.under P.2 a)

open Classical in
def event [Fintype α] (a : α) (P Q : α × α) : ZMod 2 :=
  T.tip a P * T.tip a Q +
    ∑ c : α, if T.child c a then T.arm c P * T.arm c Q else 0

end

end ContactTree
end MapFolding.RayDiagram.Sweep.Packed
