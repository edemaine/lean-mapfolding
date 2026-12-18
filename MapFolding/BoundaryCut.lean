import MapFolding.HiddenTree

/-! Separation by the three arcs cut out on the doubled centerline.
Boundary positions increase around the circle from a fixed origin. -/

namespace MapFolding

/-- The boundary positions of a turn or endpoint and the two ends of its
gluing. The positions are stored in cyclic order starting at the origin. -/
structure BoundaryCut where
  first : Nat
  middle : Nat
  last : Nat
  first_lt_middle : first < middle
  middle_lt_last : middle < last

namespace BoundaryCut

/-- The closed boundary arc for a port. Port 2 passes through the origin. -/
def Arc (v : BoundaryCut) (p : Fin 3) (x : Nat) : Prop :=
  if p = 0 then v.first ≤ x ∧ x ≤ v.middle
  else if p = 1 then v.middle ≤ x ∧ x ≤ v.last
  else v.last ≤ x ∨ x ≤ v.first

instance (v : BoundaryCut) (p : Fin 3) (x : Nat) : Decidable (v.Arc p x) := by
  unfold Arc
  infer_instance

/-- Another candidate lies on the far side of a port when all three of
its boundary positions lie on the corresponding arc. -/
def InPort (v : BoundaryCut) (p : Fin 3) (u : BoundaryCut) : Prop :=
  v.Arc p u.first ∧ v.Arc p u.middle ∧ v.Arc p u.last

instance (v : BoundaryCut) (p : Fin 3) (u : BoundaryCut) : Decidable (v.InPort p u) := by
  unfold InPort
  infer_instance

theorem cases_port (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by
  have h := p.isLt
  change p.val < 3 at h
  have values : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by omega
  rcases values with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem not_in_own_port (v : BoundaryCut) (p : Fin 3) : ¬ v.InPort p v := by
  have h₁ := v.first_lt_middle
  have h₂ := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;> simp [InPort, Arc] <;> omega

theorem port_unique {v u : BoundaryCut} {p q : Fin 3}
    (hp : v.InPort p u) (hq : v.InPort q u) : p = q := by
  have hv₁ := v.first_lt_middle
  have hv₂ := v.middle_lt_last
  have hu₁ := u.first_lt_middle
  have hu₂ := u.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;>
    rcases cases_port q with rfl | rfl | rfl <;>
    simp_all [InPort, Arc] <;> omega

/-- If two cuts lie in each other's ports, every other arc at the second
cut is contained in the arc from the first cut to the second. -/
theorem arc_nested {v u : BoundaryCut} {p q r : Fin 3}
    (out : v.InPort p u) (back : u.InPort q v) (other : r ≠ q) {x : Nat}
    (inside : u.Arc r x) : v.Arc p x := by
  have hv₁ := v.first_lt_middle
  have hv₂ := v.middle_lt_last
  have hu₁ := u.first_lt_middle
  have hu₂ := u.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;>
    rcases cases_port q with rfl | rfl | rfl <;>
    rcases cases_port r with rfl | rfl | rfl <;>
    simp_all [InPort, Arc] <;> omega

/-- The open boundary arc excludes both ends of its cut. The station of a
neighbour must lie in this open arc. Its finite contacts may be on the boundary. -/
def Interior (v : BoundaryCut) (p : Fin 3) (x : Nat) : Prop :=
  if p = 0 then v.first < x ∧ x < v.middle
  else if p = 1 then v.middle < x ∧ x < v.last
  else v.last < x ∨ x < v.first

instance (v : BoundaryCut) (p : Fin 3) (x : Nat) : Decidable (v.Interior p x) := by
  unfold Interior
  infer_instance

theorem interior_port_unique {v : BoundaryCut} {p q : Fin 3} {x : Nat}
    (hp : v.Interior p x) (hq : v.Interior q x) : p = q := by
  have h₁ := v.first_lt_middle
  have h₂ := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;>
    rcases cases_port q with rfl | rfl | rfl <;>
    simp_all [Interior] <;> omega

/-- A point strictly inside one port cannot belong to another port,
even when the latter includes its own endpoints. -/
theorem interior_arc_port_unique {v : BoundaryCut} {p q : Fin 3} {x : Nat}
    (inside : v.Interior p x) (onArc : v.Arc q x) : p = q := by
  have first := v.first_lt_middle
  have last := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;>
    rcases cases_port q with rfl | rfl | rfl <;>
    simp_all [Interior, Arc] <;> omega

theorem not_interior_of_endpoint {v : BoundaryCut} {p : Fin 3} {x : Nat}
    (endpt : x = v.first ∨ x = v.middle ∨ x = v.last) :
    ¬ v.Interior p x := by
  have h₁ := v.first_lt_middle
  have h₂ := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;> simp [Interior] <;> omega

/-- Nesting respects strict interior membership as well as closed arcs. -/
theorem interior_nested {v u : BoundaryCut} {p q r : Fin 3}
    (out : v.InPort p u) (back : u.InPort q v) (other : r ≠ q) {x : Nat}
    (inside : u.Interior r x) : v.Interior p x := by
  have hv₁ := v.first_lt_middle
  have hv₂ := v.middle_lt_last
  have hu₁ := u.first_lt_middle
  have hu₂ := u.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;>
    rcases cases_port q with rfl | rfl | rfl <;>
    rcases cases_port r with rfl | rfl | rfl <;>
    simp_all [InPort, Arc, Interior] <;> omega

/-- Read the unique containing port of a candidate, if it has one. -/
def portOf (v u : BoundaryCut) : Option (Fin 3) :=
  if v.InPort 0 u then some 0
  else if v.InPort 1 u then some 1
  else if v.InPort 2 u then some 2
  else none

theorem portOf_eq_some {v u : BoundaryCut} {p : Fin 3} :
    v.portOf u = some p ↔ v.InPort p u := by
  unfold portOf
  by_cases h₀ : v.InPort 0 u
  · simp only [h₀, ↓reduceIte, Option.some.injEq]
    exact ⟨fun eq => eq ▸ h₀, port_unique h₀⟩
  by_cases h₁ : v.InPort 1 u
  · simp only [h₀, h₁, ↓reduceIte, Option.some.injEq]
    exact ⟨fun eq => eq ▸ h₁, port_unique h₁⟩
  by_cases h₂ : v.InPort 2 u
  · simp only [h₀, h₁, h₂, ↓reduceIte, Option.some.injEq]
    exact ⟨fun eq => eq ▸ h₂, port_unique h₂⟩
  · simp only [h₀, h₁, h₂, ↓reduceIte, reduceCtorEq, false_iff]
    rcases cases_port p with rfl | rfl | rfl <;> assumption

/-- The cyclic-arc separation oracle satisfies the nesting hypothesis of
the hidden-tree dynamic program. -/
def separation {vertices : Nat} (cut : Fin vertices → BoundaryCut) :
    HiddenTree.Separation vertices 3 where
  portOf v u := (cut v).portOf (cut u)
  noSelf v := by
    simp [portOf, not_in_own_port]
  nested out back other inside := by
    apply portOf_eq_some.mpr
    have arcs {x : Nat} := arc_nested (portOf_eq_some.mp out) (portOf_eq_some.mp back) other (x := x)
    obtain ⟨a, b, c⟩ := portOf_eq_some.mp inside
    exact ⟨arcs a, arcs b, arcs c⟩

/-- Separation with the neighbour station in the open arc. This prevents
two different choices of contacts for one station from supplying different
nodes of the same tree. -/
def stationSeparation {vertices : Nat} (cut : Fin vertices → BoundaryCut)
    (station : Fin vertices → Nat) : HiddenTree.Separation vertices 3 where
  portOf v u := ((cut v).portOf (cut u)).filter (fun p => decide ((cut v).Interior p (station u)))
  noSelf v := by simp [portOf, not_in_own_port]
  nested out back other inside := by
    simp only [Option.filter_eq_some_iff, decide_eq_true_eq, portOf_eq_some] at out back inside ⊢
    have region {x : Nat} := arc_nested out.1 back.1 other (x := x)
    exact ⟨⟨region inside.1.1, region inside.1.2.1, region inside.1.2.2⟩,
      interior_nested out.1 back.1 other inside.2⟩

theorem stationSeparation_eq_some {vertices : Nat} {cut : Fin vertices → BoundaryCut}
    {station : Fin vertices → Nat} {v u : Fin vertices} {p : Fin 3} :
    (stationSeparation cut station).portOf v u = some p ↔
      (cut v).InPort p (cut u) ∧ (cut v).Interior p (station u) := by
  simp [stationSeparation, Option.filter_eq_some_iff, portOf_eq_some]

private def countBefore (points : List Nat) (x : Nat) : Nat :=
  points.countP (fun p => p < x)

private theorem countBetween (points : List Nat) {a b : Nat} (order : a ≤ b) :
    countBefore points b - countBefore points a = points.countP (fun p => a ≤ p && p < b) := by
  have summed : countBefore points b = countBefore points a +
      points.countP (fun p => a ≤ p && p < b) := by
    induction points with
    | nil => rfl
    | cons p points ih =>
      simp only [countBefore, List.countP_cons] at ih ⊢
      by_cases lt : p < a
      · have h := Nat.lt_of_lt_of_le lt order
        simp [lt, h, Nat.not_le_of_gt lt, ih, Nat.add_assoc, Nat.add_comm]
      · have lo := Nat.le_of_not_lt lt
        by_cases hi : p < b
        · simp [lt, lo, hi, ih]; omega
        · simp [lt, lo, hi, ih]
  omega

private theorem countWrap (points : List Nat) {a b : Nat} (order : a ≤ b) :
    points.length - countBefore points (b + 1) + countBefore points a =
      points.countP (fun p => b < p || p < a) := by
  have summed : points.length + countBefore points a = countBefore points (b + 1) +
      points.countP (fun p => b < p || p < a) := by
    induction points with
    | nil => rfl
    | cons p points ih =>
      simp only [countBefore, List.countP_cons, List.length_cons] at ih ⊢
      by_cases left : p < a
      · have pBelow : p < b + 1 := by omega
        simp [left, pBelow] at ih ⊢
        omega
      · by_cases right : b < p
        · have beyond : ¬ p < b + 1 := by omega
          simp [left, right, beyond] at ih ⊢
          omega
        · have inside : p < b + 1 := by omega
          simp [left, right, inside] at ih ⊢
          omega
  have bound : countBefore points (b + 1) ≤ points.length := List.countP_le_length
  omega

/-- Store strict prefix counts of the stations on the boundary. A lookup
after the last stored coordinate returns the total number of stations. -/
structure StationCounts where
  prefixCounts : Array Nat
  total : Nat

def StationCounts.build (points : List Nat) : StationCounts :=
  let limit := points.foldl max 0
  ⟨((List.range (limit + 1)).map (countBefore points)).toArray, points.length⟩

def StationCounts.before (table : StationCounts) (x : Nat) : Nat :=
  table.prefixCounts[x]?.getD table.total

private theorem foldl_max_ge_acc (points : List Nat) (acc : Nat) : acc ≤ points.foldl max acc := by
  induction points generalizing acc with
  | nil => exact Nat.le_refl _
  | cons p points ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {points : List Nat} {p : Nat} (mem : p ∈ points) (acc : Nat) :
    p ≤ points.foldl max acc := by
  induction points generalizing acc with
  | nil => simp at mem
  | cons x points ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_acc points _)
    · exact ih mem _

theorem StationCounts.before_build (points : List Nat) (x : Nat) :
    (build points).before x = countBefore points x := by
  unfold build before
  by_cases range : x < points.foldl max 0 + 1
  · simp [range]
  · have all : (points.filter (fun p => decide (p < x))) = points := by
      apply List.filter_eq_self.mpr
      intro p mem
      have bound := foldl_max_ge_mem mem 0
      exact decide_eq_true (by omega)
    simp [range, countBefore, List.countP_eq_length_filter, all]

/-- Count stations strictly inside a port using two prefix lookups. -/
def StationCounts.interior (table : StationCounts) (v : BoundaryCut) (p : Fin 3) : Nat :=
  if p = 0 then table.before v.middle - table.before (v.first + 1)
  else if p = 1 then table.before v.last - table.before (v.middle + 1)
  else table.total - table.before (v.last + 1) + table.before v.first

theorem StationCounts.interior_build (points : List Nat) (v : BoundaryCut) (p : Fin 3) :
    (build points).interior v p = points.countP (fun x => decide (v.Interior p x)) := by
  rcases cases_port p with rfl | rfl | rfl
  · simp only [interior, Interior, ↓reduceIte, before_build]
    simpa [Nat.succ_le_iff] using countBetween points (Nat.succ_le_of_lt v.first_lt_middle)
  · simp only [interior, Interior, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, before_build]
    simpa [Nat.succ_le_iff] using countBetween points (Nat.succ_le_of_lt v.middle_lt_last)
  · simp only [interior, Interior, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, before_build]
    change points.length - _ + _ = _
    simpa using countWrap points (Nat.le_of_lt (Nat.lt_trans v.first_lt_middle v.middle_lt_last))

end BoundaryCut
end MapFolding
