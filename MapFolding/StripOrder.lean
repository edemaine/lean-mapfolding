import MapFolding.GluingSearch

/-! The two walls of a strip attach to consecutive points of the two
cuts on the doubled boundary. The intervening arcs control separation
and the station count on a tree edge. -/

namespace MapFolding

namespace BoundaryCut

/-- The two endpoint coordinates, in boundary traversal order, of a port. -/
def start (v : BoundaryCut) (p : Fin 3) : Nat :=
  if p = 0 then v.first else if p = 1 then v.middle else v.last

def stop (v : BoundaryCut) (p : Fin 3) : Nat :=
  if p = 0 then v.middle else if p = 1 then v.last else v.first

/-- Membership in the positively oriented boundary arc. Equal endpoints
give a singleton, as when two contacts occupy the same marker gap. -/
def CircArc (a b x : Nat) : Prop :=
  if a ≤ b then a ≤ x ∧ x ≤ b else a ≤ x ∨ x ≤ b

/-- Strict membership in the positively oriented boundary arc. -/
def CircInterior (a b x : Nat) : Prop :=
  if a ≤ b then a < x ∧ x < b else a < x ∨ x < b

theorem arc_endpoints (v : BoundaryCut) (p : Fin 3) (x : Nat) :
    v.Arc p x ↔ CircArc (v.start p) (v.stop p) x := by
  have fm := v.first_lt_middle
  have ml := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;> simp [Arc, start, stop, CircArc, fm.le, ml.le, not_le_of_gt (fm.trans ml)]

theorem interior_endpoints (v : BoundaryCut) (p : Fin 3) (x : Nat) :
    v.Interior p x ↔ CircInterior (v.start p) (v.stop p) x := by
  have fm := v.first_lt_middle
  have ml := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;> simp [Interior, start, stop, CircInterior, fm.le, ml.le, not_le_of_gt (fm.trans ml)]

theorem start_ne_stop (v : BoundaryCut) (p : Fin 3) : v.start p ≠ v.stop p := by
  have fm := v.first_lt_middle
  have ml := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;> simp [start, stop, ne_of_lt fm, ne_of_lt ml, ne_of_gt (fm.trans ml)]

/-- A point on a cut is one of the three endpoints of its boundary arcs. -/
def OnCut (v : BoundaryCut) (x : Nat) : Prop :=
  x = v.first ∨ x = v.middle ∨ x = v.last

theorem onCut_or_interior (v : BoundaryCut) (x : Nat) : v.OnCut x ∨ ∃ p, v.Interior p x := by
  have fm := v.first_lt_middle
  have ml := v.middle_lt_last
  by_cases first : x < v.first
  · exact Or.inr ⟨2, by simp [Interior, first]⟩
  by_cases last : v.last < x
  · exact Or.inr ⟨2, by simp [Interior, last]⟩
  by_cases on : v.OnCut x
  · exact Or.inl on
  · simp only [OnCut, not_or] at on
    by_cases mid : x < v.middle
    · exact Or.inr ⟨0, by simp [Interior, mid, show v.first < x by omega]⟩
    · exact Or.inr ⟨1, by simp [Interior, show v.middle < x by omega, show x < v.last by omega]⟩

/-- The third point of a cut is strictly inside the complementary arc of
a port. The other two points are its endpoints. -/
theorem onCut_cases {v : BoundaryCut} {p : Fin 3} {x : Nat} (on : v.OnCut x) :
    x = v.start p ∨ x = v.stop p ∨ CircInterior (v.stop p) (v.start p) x := by
  have fm := v.first_lt_middle
  have ml := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;> simp [OnCut, start, stop, CircInterior,
    (fm.trans ml).le, not_le_of_gt fm, not_le_of_gt ml] at on ⊢ <;> omega

theorem interior_not_onCut {v : BoundaryCut} {p : Fin 3} {x : Nat} (inside : v.Interior p x) :
    ¬ v.OnCut x := fun on => not_interior_of_endpoint on inside

/-- An arc at a different port lies in the closed complement of the
selected port. -/
theorem arc_in_complement {v : BoundaryCut} {p q : Fin 3} {z : Nat} (different : q ≠ p)
    (on : v.Arc q z) : CircArc (v.stop p) (v.start p) z := by
  have fm := v.first_lt_middle
  have ml := v.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;> rcases cases_port q with rfl | rfl | rfl <;>
    simp_all [Arc, start, stop, CircArc, (fm.trans ml).le, not_le_of_gt fm, not_le_of_gt ml] <;> omega

/-- In clockwise order one sees the beginning of the first wall, its end,
the beginning of the second wall, and its end. Contacts at opposite ends
of one wall can have equal coordinates. -/
def StripOrder (a b c d : Nat) : Prop :=
  (a ≤ b ∧ b < c ∧ c ≤ d) ∨ (b < c ∧ c ≤ d ∧ d < a) ∨
    (c ≤ d ∧ d < a ∧ a ≤ b) ∨ (d < a ∧ a ≤ b ∧ b < c)

/-- Empty wall intervals give the cyclic order. Cross-wall endpoints
remain distinct even when both contacts of one wall occupy the same gap. -/
theorem stripOrder_of_empty {a b c d : Nat}
    (parent : a ≠ d) (child : b ≠ c) (cross : a ≠ c)
    (first : ¬ CircInterior a b c) (second : ¬ CircInterior a b d)
    (third : ¬ CircInterior c d a) : StripOrder a b c d := by
  by_cases ab : a ≤ b <;> by_cases cd : c ≤ d <;>
    simp [CircInterior, ab, cd, StripOrder] at first second third ⊢ <;> omega

namespace StripOrder

variable {a b c d : Nat} (h : StripOrder a b c d)
include h

theorem flip : StripOrder c d a b := by
  rcases h with h | h | h | h <;> simp only [StripOrder] <;> omega

/-- Once the parent arc is fixed, the child endpoints have only one
order along that arc. -/
theorem not_swap_inner : ¬ StripOrder a c b d := by
  simp only [StripOrder] at h ⊢
  omega

/-- The overlap of the two open port arcs consists of the two open wall
intervals. A wall with coincident boundary codes has empty interior. -/
theorem wall_interiors {x : Nat} :
    CircInterior a d x ∧ CircInterior c b x ↔ CircInterior a b x ∨ CircInterior c d x := by
  rcases h with h | h | h | h <;>
    by_cases ab : a ≤ b <;> by_cases cd : c ≤ d <;>
    by_cases ad : a ≤ d <;> by_cases cb : c ≤ b <;>
    simp only [CircInterior, ab, cd, ad, cb, ↓reduceIte] <;> omega

/-- The two points at the child and the open arc between them are in
the parent's port. -/
theorem child_in_parent {x : Nat} (atChild : x = b ∨ x = c ∨ CircInterior b c x) :
    CircArc a d x := by
  rcases h with h | h | h | h <;>
    by_cases bc : b ≤ c <;> by_cases ad : a ≤ d <;>
    simp [CircArc, CircInterior, bc, ad] at atChild ⊢ <;> omega

/-- A point in the parent's port that is not on either wall or at the
child's port endpoints lies inside the child's complementary arc. -/
theorem inside_child {x : Nat} (atParent : CircInterior a d x)
    (first : ¬ CircInterior a b x) (second : ¬ CircInterior c d x)
    (hb : x ≠ b) (hc : x ≠ c) : CircInterior b c x := by
  rcases h with h | h | h | h <;>
    by_cases ab : a ≤ b <;> by_cases bc : b ≤ c <;> by_cases cd : c ≤ d <;>
    by_cases ad : a ≤ d <;> simp [CircInterior, ab, bc, cd, ad] at atParent first second ⊢ <;> omega

omit h in
theorem interior_not_reverse {x : Nat} (inside : CircInterior b c x) :
    ¬ CircInterior c b x := by
  by_cases bc : b ≤ c <;> by_cases cb : c ≤ b <;> simp [CircInterior, bc, cb] at inside ⊢ <;> omega

end StripOrder

/-- The endpoint order of two ports joined by the directed wall intervals
from the parent start to the child stop and from the child start to the
parent stop. -/
def JoinedByWalls (v : BoundaryCut) (p : Fin 3) (u : BoundaryCut) (q : Fin 3) : Prop :=
  StripOrder (v.start p) (u.stop q) (u.start q) (v.stop p)

namespace JoinedByWalls

variable {v u : BoundaryCut} {p q : Fin 3}

theorem symm (walls : v.JoinedByWalls p u q) : u.JoinedByWalls q v p := walls.flip

theorem child_on_arc (walls : v.JoinedByWalls p u q) {x : Nat} (on : u.OnCut x) : v.Arc p x := by
  apply (v.arc_endpoints p x).mpr
  apply StripOrder.child_in_parent walls
  rcases onCut_cases (p := q) on with start | stop | inner
  · exact Or.inr (Or.inl start)
  · exact Or.inl stop
  · exact Or.inr (Or.inr inner)

/-- Both cuts lie in each other's joined ports, allowing equal boundary
coordinates at either end of a wall. -/
theorem child_in_port (walls : v.JoinedByWalls p u q) : v.InPort p u :=
  ⟨walls.child_on_arc (Or.inl rfl), walls.child_on_arc (Or.inr (Or.inl rfl)),
    walls.child_on_arc (Or.inr (Or.inr rfl))⟩

/-- Mutual separation determines the cyclic order of the wall endpoints. -/
theorem of_mutual (out : v.InPort p u) (back : u.InPort q v) : v.JoinedByWalls p u q := by
  have vf := v.first_lt_middle
  have vm := v.middle_lt_last
  have uf := u.first_lt_middle
  have um := u.middle_lt_last
  rcases cases_port p with rfl | rfl | rfl <;> rcases cases_port q with rfl | rfl | rfl <;>
    simp [InPort, Arc, JoinedByWalls, StripOrder, start, stop] at out back ⊢ <;>
    omega

/-- Both wall interiors lie inside the facing port arcs. -/
theorem wall_interiors (walls : v.JoinedByWalls p u q) {x : Nat} :
    v.Interior p x ∧ u.Interior q x ↔
      CircInterior (v.start p) (u.stop q) x ∨ CircInterior (u.start q) (v.stop p) x := by
  rw [interior_endpoints, interior_endpoints]
  exact StripOrder.wall_interiors walls

theorem child_interior (walls : v.JoinedByWalls p u q) {x : Nat} (on : u.OnCut x)
    (neStart : x ≠ v.start p) (neStop : x ≠ v.stop p) : v.Interior p x := by
  have inside := (v.arc_endpoints p x).mp (walls.child_on_arc on)
  apply (v.interior_endpoints p x).mpr
  by_cases h : v.start p ≤ v.stop p <;>
    simp [CircArc, CircInterior, h] at inside ⊢ <;> omega

theorem start_onCut (u : BoundaryCut) (q : Fin 3) : u.OnCut (u.start q) := by
  rcases cases_port q with rfl | rfl | rfl <;> simp [start, OnCut]

theorem stop_onCut (u : BoundaryCut) (q : Fin 3) : u.OnCut (u.stop q) := by
  rcases cases_port q with rfl | rfl | rfl <;> simp [stop, OnCut]

/-- To check the cyclic order it suffices to exclude the cut points from
the interiors of the two directed walls. -/
theorem of_empty (cross : v.start p ≠ u.start q)
    (first : ∀ x, v.OnCut x ∨ u.OnCut x → ¬ CircInterior (v.start p) (u.stop q) x)
    (second : ∀ x, v.OnCut x ∨ u.OnCut x → ¬ CircInterior (u.start q) (v.stop p) x) :
    v.JoinedByWalls p u q :=
  stripOrder_of_empty (v.start_ne_stop p) (u.start_ne_stop q).symm cross
    (first (u.start q) (Or.inr (start_onCut u q)))
    (first (v.stop p) (Or.inl (stop_onCut v p)))
    (second (v.start p) (Or.inl (start_onCut v p)))

theorem child_interior_of_not_onCut (walls : v.JoinedByWalls p u q) {x : Nat}
    (on : u.OnCut x) (other : ¬ v.OnCut x) : v.Interior p x :=
  walls.child_interior on
    (fun h => other (h.symm ▸ start_onCut v p))
    (fun h => other (h.symm ▸ stop_onCut v p))

/-- The only points of a parent port that fail to proceed to the child
or one of its other ports are strictly inside the strip's two walls. -/
theorem on_child_or_interior (walls : v.JoinedByWalls p u q) {x : Nat} (atParent : v.Interior p x)
    (first : ¬ CircInterior (v.start p) (u.stop q) x)
    (second : ¬ CircInterior (u.start q) (v.stop p) x) :
    u.OnCut x ∨ ∃ r, r ≠ q ∧ u.Interior r x := by
  rcases u.onCut_or_interior x with on | ⟨r, inside⟩
  · exact Or.inl on
  · have notOn := interior_not_onCut inside
    have hb : x ≠ u.stop q := fun h => notOn (h.symm ▸ stop_onCut u q)
    have hc : x ≠ u.start q := fun h => notOn (h.symm ▸ start_onCut u q)
    have inner := StripOrder.inside_child walls ((v.interior_endpoints p x).mp atParent) first second hb hc
    refine Or.inr ⟨r, ?_, inside⟩
    intro eq
    subst r
    exact StripOrder.interior_not_reverse inner ((u.interior_endpoints q x).mp inside)

end JoinedByWalls

end BoundaryCut
namespace GluingCandidate

variable {word : List Junction} {exterior : Fin (word.length + 2)}

theorem Prepared.station_of_onCut (v : Prepared word exterior) {s : Fin (word.length + 2)} {x : Nat}
    (station : openStation word exterior s = some x) (on : v.cut.OnCut x) :
    s = v.candidate.station := by
  rcases (OpenCut.endpoints v.cut_eq).mp on with own | upper | lower
  · rw [own] at station
    exact openStation_injective station (ExteriorCandidate.openContacts_station_eq v.contacts_eq)
  · exact ((ExteriorCandidate.openContacts_ne_station v.contacts_eq station).1 upper).elim
  · exact ((ExteriorCandidate.openContacts_ne_station v.contacts_eq station).2 lower).elim

/-- The prepared port classifier reads the endpoints of the same arc
used by the separation oracle. -/
theorem Prepared.port_by_endpoints (v : Prepared word exterior) (p : Fin 3) :
    v.port p =
      if v.cut.start p == v.contacts.station || v.cut.stop p == v.contacts.station then
        if v.cut.start p == v.contacts.upper || v.cut.stop p == v.contacts.upper then .upper else .lower
      else .opposite := by
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;>
    simp [Prepared.port, BoundaryCut.start, BoundaryCut.stop]

/-- The upper and lower endpoints of a port's walls on an opened cut. -/
def OpenCut.portFeet (c : OpenCut) : Port → Nat × Nat
  | .upper => (c.upper, c.station)
  | .lower => (c.station, c.lower)
  | .opposite => (c.upper, c.lower)

/-- The cut point that does not bound the specified port. -/
def OpenCut.portOther (c : OpenCut) : Port → Nat
  | .upper => c.lower
  | .lower => c.upper
  | .opposite => c.station

theorem OpenCut.distinct_of_cut {c : OpenCut} {v : BoundaryCut} (h : c.boundaryCut = some v) :
    c.station ≠ c.upper ∧ c.station ≠ c.lower ∧ c.upper ≠ c.lower := by
  have f := (OpenCut.endpoints h).mp (Or.inl rfl : v.first = v.first ∨ _)
  have m := (OpenCut.endpoints h).mp (Or.inr (Or.inl rfl) : v.middle = v.first ∨ _)
  have l := (OpenCut.endpoints h).mp (Or.inr (Or.inr rfl) : v.last = v.first ∨ _)
  have fm := v.first_lt_middle
  have ml := v.middle_lt_last
  omega

/-- The two bounds of a prepared port are its upper and lower wall feet. -/
theorem Prepared.port_feet (v : Prepared word exterior) (p : Fin 3) :
    let feet := v.contacts.portFeet (v.port p)
    (v.cut.start p = feet.1 ∧ v.cut.stop p = feet.2) ∨
      (v.cut.start p = feet.2 ∧ v.cut.stop p = feet.1) := by
  obtain ⟨su, sl, ul⟩ := OpenCut.distinct_of_cut v.cut_eq
  have first := (OpenCut.endpoints v.cut_eq).mp (BoundaryCut.JoinedByWalls.start_onCut v.cut p)
  have second := (OpenCut.endpoints v.cut_eq).mp (BoundaryCut.JoinedByWalls.stop_onCut v.cut p)
  have unique := v.cut.start_ne_stop p
  rcases first with h₁ | h₁ | h₁ <;> rcases second with h₂ | h₂ | h₂
  all_goals
    first
    | exact (unique (h₁.trans h₂.symm)).elim
    | simp [v.port_by_endpoints, h₁, h₂, OpenCut.portFeet, su, su.symm, sl, sl.symm, ul, ul.symm]

/-- Given the physical wall order of a facing pair, the left mouth
and right mouth orient their arcs consistently. -/
theorem Prepared.port_orientation_iff (v u : Prepared word exterior) (p q : Fin 3)
    (joined : v.cut.JoinedByWalls p u.cut q)
    (physical : BoundaryCut.StripOrder (v.contacts.portFeet (v.port p)).2 (u.contacts.portFeet (u.port q)).2
      (u.contacts.portFeet (u.port q)).1 (v.contacts.portFeet (v.port p)).1) :
    v.cut.start p = (v.contacts.portFeet (v.port p)).2 ↔
      u.cut.start q = (u.contacts.portFeet (u.port q)).1 := by
  have vn := v.cut.start_ne_stop p
  have un := u.cut.start_ne_stop q
  have wallOrder := joined
  change BoundaryCut.StripOrder (v.cut.start p) (u.cut.stop q) (u.cut.start q) (v.cut.stop p) at wallOrder
  rcases v.port_feet p with ⟨vs, ve⟩ | ⟨vs, ve⟩ <;>
    rcases u.port_feet q with ⟨us, ue⟩ | ⟨us, ue⟩
  · rw [vs, ve, us, ue] at wallOrder
    simp only [BoundaryCut.StripOrder] at physical wallOrder
    omega
  · rw [vs, ve] at vn
    rw [us, ue] at un
    simp [vs, us, vn, un]
  · simp [vs, us]
  · rw [vs, ve, us, ue] at wallOrder
    exact (physical.not_swap_inner wallOrder).elim

/-- A cut is in rightward order when its station, upper contact, and
lower contact occur in that cyclic order. -/
def OpenCut.rightwardOrder (c : OpenCut) : Prop :=
  (c.station < c.upper ∧ c.upper < c.lower) ∨
    (c.upper < c.lower ∧ c.lower < c.station) ∨
    (c.lower < c.station ∧ c.station < c.upper)

/-- Each port's direction follows from the cyclic order of the cut.
The two incident ports point in the same direction as the incident runs. -/
theorem Prepared.port_directed (v : Prepared word exterior) (p : Fin 3) (right : Bool)
    (order : if right then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder) :
    let feet := v.contacts.portFeet (v.port p)
    let direction := if v.port p = .opposite then !right else right
    v.cut.start p = (if direction then feet.2 else feet.1) ∧
      v.cut.stop p = (if direction then feet.1 else feet.2) := by
  obtain ⟨su, sl, ul⟩ := OpenCut.distinct_of_cut v.cut_eq
  have position (x : Nat) (on : x = v.contacts.station ∨ x = v.contacts.upper ∨ x = v.contacts.lower) :
      x = v.cut.first ∨ x = v.cut.middle ∨ x = v.cut.last :=
    (OpenCut.endpoints v.cut_eq).mpr on
  have station := position _ (Or.inl rfl)
  have upper := position _ (Or.inr (Or.inl rfl))
  have lower := position _ (Or.inr (Or.inr rfl))
  have fm := v.cut.first_lt_middle
  have ml := v.cut.middle_lt_last
  have fl := fm.trans ml
  rcases station with hs | hs | hs <;> rcases upper with hu | hu | hu <;> rcases lower with hl | hl | hl
  all_goals try (exfalso; omega)
  all_goals
    cases right <;> simp [OpenCut.rightwardOrder, hs, hu, hl, fm, ml, fl,
      not_lt_of_ge fm.le, not_lt_of_ge ml.le, not_lt_of_ge fl.le] at order
  all_goals
    rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;>
      simp [v.port_by_endpoints, BoundaryCut.start, BoundaryCut.stop, OpenCut.portFeet,
        hs, hu, hl, fm.ne, fm.ne', ml.ne, ml.ne', fl.ne, fl.ne']

/-- An ordered port whose third point is outside the interval fixes the
cyclic order for all three ports of the cut. -/
theorem Prepared.rightwardOrder_of_feet (v : Prepared word exterior) (port : Port) (right : Bool)
    (ordered : let feet := v.contacts.portFeet port
      if (if port = .opposite then !right else right) then feet.2 < feet.1 else feet.1 < feet.2)
    (outside : v.contacts.portOther port ∉
      Set.uIoo (v.contacts.portFeet port).1 (v.contacts.portFeet port).2) :
    if right then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder := by
  obtain ⟨su, sl, ul⟩ := OpenCut.distinct_of_cut v.cut_eq
  cases port <;> cases right <;>
    simp [OpenCut.portFeet, OpenCut.portOther, OpenCut.rightwardOrder,
      Set.uIoo_eq_union] at ordered outside ⊢ <;> omega

private theorem Prepared.port_geometry (v : Prepared word exterior) (p : Fin 3) :
    (Set.uIoo (v.cut.start p) (v.cut.stop p) =
      Set.uIoo (v.contacts.portFeet (v.port p)).1 (v.contacts.portFeet (v.port p)).2) ∧
      v.contacts.portOther (v.port p) ≠ v.cut.start p ∧
      v.contacts.portOther (v.port p) ≠ v.cut.stop p := by
  obtain ⟨su, sl, ul⟩ := OpenCut.distinct_of_cut v.cut_eq
  have first := (OpenCut.endpoints v.cut_eq).mp (BoundaryCut.JoinedByWalls.start_onCut v.cut p)
  have second := (OpenCut.endpoints v.cut_eq).mp (BoundaryCut.JoinedByWalls.stop_onCut v.cut p)
  have ne := v.cut.start_ne_stop p
  rcases first with h₁ | h₁ | h₁ <;> rcases second with h₂ | h₂ | h₂
  all_goals
    first
    | exact (ne (h₁.trans h₂.symm)).elim
    | rw [v.port_by_endpoints, h₁, h₂]
      simp [OpenCut.portFeet, OpenCut.portOther, su, su.symm, sl, sl.symm, ul, ul.symm, Set.uIoo_comm]

/-- Each geometric port is represented by an arc of the prepared cut. -/
theorem Prepared.port_surjective (v : Prepared word exterior) : Function.Surjective v.port := by
  intro port
  let target := v.contacts.portOther port
  have on : v.cut.OnCut target := by
    apply (OpenCut.endpoints v.cut_eq).mpr
    cases port <;> simp [target, OpenCut.portOther]
  have choose : ∃ p, target ≠ v.cut.start p ∧ target ≠ v.cut.stop p := by
    have fm := v.cut.first_lt_middle
    have ml := v.cut.middle_lt_last
    rcases on with first | middle | last
    · exact ⟨1, by simp [BoundaryCut.start, first, ne_of_lt fm], by simp [BoundaryCut.stop, first, ne_of_lt (fm.trans ml)]⟩
    · exact ⟨2, by simp [BoundaryCut.start, middle, ne_of_lt ml], by simp [BoundaryCut.stop, middle, ne_of_gt fm]⟩
    · exact ⟨0, by simp [BoundaryCut.start, last, ne_of_gt (fm.trans ml)], by simp [BoundaryCut.stop, last, ne_of_gt ml]⟩
  obtain ⟨p, lo, hi⟩ := choose
  obtain ⟨_, otherLo, otherHi⟩ := v.port_geometry p
  have otherOn : v.cut.OnCut (v.contacts.portOther (v.port p)) := by
    apply (OpenCut.endpoints v.cut_eq).mpr
    cases v.port p <;> simp [OpenCut.portOther]
  have same : v.contacts.portOther (v.port p) = target := by
    rcases BoundaryCut.cases_port p with rfl | rfl | rfl
    all_goals
      simp [BoundaryCut.start, BoundaryCut.stop] at lo hi otherLo otherHi
      simp only [BoundaryCut.OnCut] at on otherOn
      omega
  obtain ⟨su, sl, ul⟩ := OpenCut.distinct_of_cut v.cut_eq
  refine ⟨p, ?_⟩
  change v.contacts.portOther (v.port p) = v.contacts.portOther port at same
  cases ha : v.port p <;> cases port <;> simp [OpenCut.portOther, ha, su, su.symm, sl, sl.symm, ul, ul.symm] at same ⊢

/-- A geometric port is represented by exactly one prepared arc. -/
theorem Prepared.port_injective (v : Prepared word exterior) : Function.Injective v.port := by
  intro p q same
  obtain ⟨_, pStart, pStop⟩ := v.port_geometry p
  obtain ⟨_, qStart, qStop⟩ := v.port_geometry q
  rw [← same] at qStart qStop
  have on : v.cut.OnCut (v.contacts.portOther (v.port p)) := by
    apply (OpenCut.endpoints v.cut_eq).mpr
    cases v.port p <;> simp [OpenCut.portOther]
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> rcases BoundaryCut.cases_port q with rfl | rfl | rfl
  all_goals first | rfl | (simp [BoundaryCut.start, BoundaryCut.stop, BoundaryCut.OnCut] at pStart pStop qStart qStop on; omega)

/-- If the third point is outside the interval between the two wall
feet, the prepared port uses that interval on the opened boundary. -/
theorem Prepared.interior_between_feet (v : Prepared word exterior) {p : Fin 3}
    (third : v.contacts.portOther (v.port p) ∉
      Set.uIoo (v.contacts.portFeet (v.port p)).1 (v.contacts.portFeet (v.port p)).2)
    {x : Nat} (inside : v.cut.Interior p x) :
    x ∈ Set.uIoo (v.contacts.portFeet (v.port p)).1 (v.contacts.portFeet (v.port p)).2 := by
  obtain ⟨ends, neStart, neStop⟩ := v.port_geometry p
  rw [← ends]
  have fm := v.cut.first_lt_middle
  have ml := v.cut.middle_lt_last
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl
  · simpa [BoundaryCut.start, BoundaryCut.stop, BoundaryCut.Interior, Set.uIoo_of_lt fm] using inside
  · simpa [BoundaryCut.start, BoundaryCut.stop, BoundaryCut.Interior, Set.uIoo_of_lt ml] using inside
  · have ownPoint : v.cut.OnCut (v.contacts.portOther (v.port 2)) := by
      apply (OpenCut.endpoints v.cut_eq).mpr
      cases v.port 2 <;> simp [OpenCut.portOther]
    have mid : v.contacts.portOther (v.port 2) = v.cut.middle :=
      (ownPoint.resolve_left neStop).resolve_right neStart
    have enclosed : v.contacts.portOther (v.port 2) ∈ Set.uIoo (v.cut.start 2) (v.cut.stop 2) := by
      simp [BoundaryCut.start, BoundaryCut.stop, Set.uIoo_of_gt (fm.trans ml), mid, fm, ml]
    exact (third (ends ▸ enclosed)).elim

/-- In particular, the opposite port uses the interval between the
contacts when the station is outside that interval. -/
theorem Prepared.opposite_interior_between_contacts (v : Prepared word exterior) {p : Fin 3}
    (port : v.port p = .opposite) (station : v.contacts.station ∉ Set.uIoo v.contacts.upper v.contacts.lower)
    {x : Nat} (inside : v.cut.Interior p x) : x ∈ Set.uIoo v.contacts.upper v.contacts.lower := by
  have third : v.contacts.portOther (v.port p) ∉
      Set.uIoo (v.contacts.portFeet (v.port p)).1 (v.contacts.portFeet (v.port p)).2 := by
    simpa [port, OpenCut.portOther, OpenCut.portFeet] using station
  simpa [port, OpenCut.portFeet] using v.interior_between_feet third inside

/-- The directed wall order determines the two ports recognized by the
executable separation oracle. -/
theorem separation_of_wall_order {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (different : (candidate v).candidate.station ≠ (candidate u).candidate.station)
    (walls : (candidate v).cut.JoinedByWalls p (candidate u).cut q) :
    (separation candidate).portOf v u = some p ∧ (separation candidate).portOf u v = some q := by
  have vOn := OpenCut.station_on_cut (candidate v).cut_eq
  have uOn := OpenCut.station_on_cut (candidate u).cut_eq
  have offV : ¬ (candidate v).cut.OnCut (candidate u).contacts.station := fun on =>
    different ((candidate v).station_of_onCut (ExteriorCandidate.openContacts_station_eq (candidate u).contacts_eq) on).symm
  have offU : ¬ (candidate u).cut.OnCut (candidate v).contacts.station := fun on =>
    different ((candidate u).station_of_onCut (ExteriorCandidate.openContacts_station_eq (candidate v).contacts_eq) on)
  exact ⟨BoundaryCut.stationSeparation_eq_some.mpr
      ⟨walls.child_in_port, walls.child_interior_of_not_onCut uOn offV⟩,
    BoundaryCut.stationSeparation_eq_some.mpr
      ⟨walls.symm.child_in_port, walls.symm.child_interior_of_not_onCut vOn offU⟩⟩

/-- Wall endpoints of a separating port lie after the lower slit. At
the opening, only the upper port can face another cut. -/
theorem separating_port_positive {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p : Fin 3} (out : (separation candidate).portOf v u = some p) :
    0 < (candidate v).cut.start p ∧ 0 < (candidate v).cut.stop p := by
  let cut := candidate v
  by_cases root : cut.candidate.station = exterior
  · have port := separation_at_opening candidate root out
    have coords := ExteriorCandidate.openContacts_at_opening cut.contacts_eq root
    rcases cut.port_feet p with ⟨start, stop⟩ | ⟨start, stop⟩ <;>
      simp [cut, start, stop, port, coords, OpenCut.portFeet]
  · obtain ⟨station, upper, lower⟩ := ExteriorCandidate.openContacts_other_bounds cut.contacts_eq root
    have positive (x : Nat) (on : cut.cut.OnCut x) : 0 < x := by
      rcases (OpenCut.endpoints cut.cut_eq).mp on with rfl | rfl | rfl
      · exact Nat.zero_lt_one.trans station.1
      · exact Nat.zero_lt_one.trans upper.1
      · exact Nat.zero_lt_one.trans lower.1
    exact ⟨positive _ (BoundaryCut.JoinedByWalls.start_onCut cut.cut p),
      positive _ (BoundaryCut.JoinedByWalls.stop_onCut cut.cut p)⟩

private theorem wall_intervals_of_separation (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (Prepared.all word exterior).length} {p q : Fin 3}
    (out : (separation (Prepared.all word exterior).get).portOf v u = some p)
    (back : (separation (Prepared.all word exterior).get).portOf u v = some q)
    (empty : let candidates := (Prepared.all word exterior).get
      ∀ {w x}, t.Contains w → (candidates w).cut.OnCut x →
        (candidates v).cut.Interior p x → ¬ (candidates u).cut.Interior q x) :
    let candidates := (Prepared.all word exterior).get
    let a := (candidates v).cut
    let b := (candidates u).cut
    a.JoinedByWalls p b q ∧ a.start p ≤ b.stop q ∧ b.start q ≤ a.stop p ∧
    ∀ {w x}, t.Contains w → (candidates w).cut.OnCut x →
      ¬ BoundaryCut.CircInterior (a.start p) (b.stop q) x ∧
      ¬ BoundaryCut.CircInterior (b.start q) (a.stop p) x := by
  let candidates := (Prepared.all word exterior).get
  have walls := BoundaryCut.JoinedByWalls.of_mutual (BoundaryCut.stationSeparation_eq_some.mp out).1
    (BoundaryCut.stationSeparation_eq_some.mp back).1
  have noCut {w x} (wMem : t.Contains w) (foot : (candidates w).cut.OnCut x) :
      ¬ BoundaryCut.CircInterior ((candidates v).cut.start p) ((candidates u).cut.stop q) x ∧
      ¬ BoundaryCut.CircInterior ((candidates u).cut.start q) ((candidates v).cut.stop p) x := by
    have noWall := fun h => (walls.wall_interiors.mpr h).elim (empty wMem foot)
    exact ⟨fun h => noWall (.inl h), fun h => noWall (.inr h)⟩
  have exteriorStation := (openStation_isStation (ExteriorCandidate.openContacts_station_eq
    (candidates v).contacts_eq)).1
  obtain ⟨root, rootMem, rootLabel⟩ := accepted_covers capOK valid
    ((openStation_exists exteriorStation).mp exteriorStation)
  have rootCoords := ExteriorCandidate.openContacts_at_opening (candidates root).contacts_eq rootLabel
  have slit : (candidates root).cut.OnCut 0 := by
    apply (OpenCut.endpoints (candidates root).cut_eq).mpr
    exact Or.inr (Or.inr (congrArg OpenCut.lower rootCoords).symm)
  have ⟨_, endV⟩ := separating_port_positive candidates out
  have ⟨_, endU⟩ := separating_port_positive candidates back
  have unwrapped {a b : Nat} (stop : 0 < b) (empty : ¬ BoundaryCut.CircInterior a b 0) : a ≤ b := by
    by_contra h
    exact empty (by simp [BoundaryCut.CircInterior, h, stop])
  have ⟨first, second⟩ := noCut rootMem slit
  exact ⟨walls, unwrapped endU first, unwrapped endV second, noCut⟩

/-- The two walls of a checked connection follow the opened boundary
without wrapping or skipping a cut point. -/
theorem accepted_connection_wall_intervals (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (Prepared.all word exterior).length} (vMem : t.Contains v) (uMem : t.Contains u)
    {p q : Fin 3} (connection : HiddenTree.Connection (searchOracles word exterior capOK) v p u q) :
    let candidates := (Prepared.all word exterior).get
    let a := (candidates v).cut
    let b := (candidates u).cut
    a.JoinedByWalls p b q ∧ a.start p ≤ b.stop q ∧ b.start q ≤ a.stop p ∧
      ∀ {w x}, t.Contains w → (candidates w).cut.OnCut x →
        ¬ BoundaryCut.CircInterior (a.start p) (b.stop q) x ∧
        ¬ BoundaryCut.CircInterior (b.start q) (a.stop p) x := by
  obtain ⟨out, back, empty⟩ := accepted_connection_open_walls capOK valid vMem uMem connection
  exact wall_intervals_of_separation capOK valid out back empty

/-- A chord connecting the two open walls of an accepted strip leaves
all three feet of every accepted cut on one side of the chord. -/
theorem accepted_connection_chord_separates_cuts (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v u w : Fin (Prepared.all word exterior).length} {p q : Fin 3}
    (vMem : t.Contains v) (uMem : t.Contains u) (wMem : t.Contains w)
    (connection : HiddenTree.Connection (searchOracles word exterior capOK) v p u q)
    {x y : Nat} (xy : x < y) :
    let candidates := (Prepared.all word exterior).get
    let a := (candidates v).cut
    let b := (candidates u).cut
    let c := (candidates w).cut
    a.start p < x → x < b.stop q → b.start q < y → y < a.stop p →
      (∀ z, c.OnCut z → x < z ∧ z < y) ∨ (∀ z, c.OnCut z → z < x ∨ y < z) := by
  intro candidates a b c ax xb by' ya
  obtain ⟨joined, _, _, empty⟩ := accepted_connection_wall_intervals capOK valid vMem uMem connection
  change a.JoinedByWalls p b q at joined
  have middle : b.stop q < b.start q := by
    rcases joined with h | h | h | h <;> omega
  have outer : a.start p ≤ a.stop p := by omega
  have coverA {z} (lo : x ≤ z) (hi : z ≤ y) : a.Interior p z := by
    rw [BoundaryCut.interior_endpoints, BoundaryCut.CircInterior, if_pos outer]
    exact ⟨ax.trans_le lo, hi.trans_lt ya⟩
  have coverB {z} (arc : BoundaryCut.CircArc (b.stop q) (b.start q) z) : x < z ∧ z < y := by
    rw [BoundaryCut.CircArc, if_pos middle.le] at arc
    exact ⟨xb.trans_le arc.1, arc.2.trans_lt by'⟩
  have allB {z : Nat} (on : b.OnCut z) : x < z ∧ z < y := by
    apply coverB
    rcases BoundaryCut.onCut_cases (p := q) on with rfl | rfl | interior
    · simp [BoundaryCut.CircArc, middle.le]
    · simp [BoundaryCut.CircArc, middle.le]
    · simp only [BoundaryCut.CircInterior, if_pos middle.le] at interior
      simpa only [BoundaryCut.CircArc, if_pos middle.le] using ⟨interior.1.le, interior.2.le⟩
  have feet {z : Nat} {r : Fin 3} {d : BoundaryCut}
      (inPort : d.InPort r c) (on : c.OnCut z) : d.Arc r z := by
    rcases on with rfl | rfl | rfl
    · exact inPort.1
    · exact inPort.2.1
    · exact inPort.2.2
  by_cases atV : w = v
  · right
    intro z on
    change ((candidates w).cut).OnCut z at on
    rw [atV] at on
    have outside : ¬ (x ≤ z ∧ z ≤ y) :=
      fun ⟨lo, hi⟩ => BoundaryCut.interior_not_onCut (coverA lo hi) on
    omega
  by_cases atU : w = u
  · left
    intro z on
    change ((candidates w).cut).OnCut z at on
    rw [atU] at on
    exact allB on
  obtain ⟨r, _, inA, atA⟩ := accepted_separating_port capOK valid vMem wMem (Ne.symm atV)
  by_cases same : r = p
  · subst r
    let station := (candidates w).contacts.station
    have stationOn : c.OnCut station := (OpenCut.endpoints (candidates w).cut_eq).mpr (Or.inl rfl)
    obtain ⟨s, _, inB, atB⟩ := accepted_separating_port capOK valid uMem wMem (Ne.symm atU)
    obtain ⟨first, second⟩ := empty wMem stationOn
    have other : s ≠ q := by
      rcases joined.on_child_or_interior atA first second with on | ⟨k, kOther, atK⟩
      · exact (BoundaryCut.interior_not_onCut atB on).elim
      · exact (BoundaryCut.interior_port_unique atB atK).trans_ne kOther
    exact Or.inl fun z on => coverB (BoundaryCut.arc_in_complement other (feet inB on))
  · right
    intro z on
    have outside : ¬ (x ≤ z ∧ z ≤ y) := fun ⟨lo, hi⟩ =>
      same ((BoundaryCut.interior_arc_port_unique (coverA lo hi) (feet inA on)).symm)
    omega

/-- The two directed boundary walls of an accepted edge contain no cut
point strictly between their ends and follow the opened boundary without
passing through the slit. -/
theorem accepted_port_wall_intervals (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (active : ((Prepared.all word exterior).get v).active p = true) :
    let candidates := (Prepared.all word exterior).get
    let a := (candidates v).cut
    ∃ u q, (t.Edge v p u ∨ t.Edge u q v) ∧
      let b := (candidates u).cut
      a.JoinedByWalls p b q ∧ a.start p ≤ b.stop q ∧ b.start q ≤ a.stop p ∧
      ∀ {w x}, t.Contains w → (candidates w).cut.OnCut x →
        ¬ BoundaryCut.CircInterior (a.start p) (b.stop q) x ∧
        ¬ BoundaryCut.CircInterior (b.start q) (a.stop p) x := by
  obtain ⟨u, q, edge, out, back, empty⟩ := accepted_port_open_walls capOK valid mem p active
  exact ⟨u, q, edge, wall_intervals_of_separation capOK valid out back empty⟩

/-- The station count for an ordered pair of strip walls is correct if
the walls have no station in their interiors and the child's inactive
ports other than the return port contain no station. -/
theorem edgeAccounts_of_wall_order {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (different : (candidate v).candidate.station ≠ (candidate u).candidate.station)
    (walls : (candidate v).cut.JoinedByWalls p (candidate u).cut q)
    (empty : ∀ {s x}, openStation word exterior s = some x →
      ¬ BoundaryCut.CircInterior ((candidate v).cut.start p) ((candidate u).cut.stop q) x ∧
      ¬ BoundaryCut.CircInterior ((candidate u).cut.start q) ((candidate v).cut.stop p) x)
    (active : ∀ {s x r}, openStation word exterior s = some x → r ≠ q →
      (candidate u).cut.Interior r x → (candidate u).active r = true) :
    edgeAccounts candidate (BoundaryCut.StationCounts.build ((stationEntries word exterior).map Prod.snd)) v u = true := by
  obtain ⟨out, back⟩ := separation_of_wall_order candidate different walls
  apply (edgeAccounts_coverage_iff candidate out back).mpr
  intro s x station inside
  obtain ⟨first, second⟩ := empty station
  rcases walls.on_child_or_interior inside first second with atChild | ⟨r, ne, inside⟩
  · exact Or.inl ((candidate u).station_of_onCut station atChild).symm
  · exact Or.inr ⟨r, ne, active station ne inside, inside⟩

end GluingCandidate
end MapFolding

