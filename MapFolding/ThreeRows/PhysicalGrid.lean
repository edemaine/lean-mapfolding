-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.ThreeRowOriginal

set_option autoImplicit true

/-! Folded sides and the two families of crease labels accessed by the
shared rectangular encoding. -/

namespace ThreeRows.Physical
open ThreeRowOriginal

def side : Side → Nat
  | .right => 0
  | .left => 1
  | .bottom => 2
  | .top => 3

theorem side_inj {a b : Side} (h : side a = side b) : a = b := by
  cases a <;> cases b <;> simp_all [side]

def eastBit {n} (m : Assignment n) (r c : Nat) : Bool :=
  if h : r < 3 ∧ c < n-1 then m.verticalMountain (⟨r,h.1⟩,⟨c,h.2⟩) else false

def southBit {n} (m : Assignment n) (r c : Nat) : Bool :=
  if h : r < 2 ∧ c < n then m.horizontalMountain (⟨r,h.1⟩,⟨c,h.2⟩) else false

end ThreeRows.Physical
