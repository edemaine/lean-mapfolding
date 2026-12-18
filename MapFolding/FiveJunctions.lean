import MapFolding.PeakDiagram
import MapFolding.ShortWords

/-! The interior of a five-junction word with ray endpoints has three
letters. The possible valleys give either small diagram witnesses or
crossing constraints in every proposed stack. -/

namespace MapFolding

open GluingCandidate TunnelWallOrder

private theorem not_flatFoldable_ray_east_west_east_ray (first : Bool) {left right : Junction}
    (leftRay : left.switchWalls = true) (rightRay : right.switchWalls = true) :
    ¬ FlatFoldable (Assignment.fromJunctions first
      ([left, .east, .west, .east, right] : List Junction).get) := by
  rw [flatFoldable_iff_tunnelWallOrder]
  rintro ⟨layout⟩
  let t := wallInterval layout.wallRank
  have outside : InsideTunnel (t 3) (t 1) :=
    layout.same_side_ray_turn_force_inside (j := 0) (k := 2)
      (show (0 : Fin 5) ≠ 2 by decide) (show 0 % 2 = 2 % 2 by decide)
      leftRay (by rfl) (Or.inr rfl) (layout.turn_inner_inside 1 (by rfl))
  have inside : InsideTunnel (t 2) (t 4) :=
    layout.same_side_turns_force_inside (j := 1) (k := 3)
      (show (1 : Fin 5) ≠ 3 by decide) (show 1 % 2 = 3 % 2 by decide)
      (by rfl) (by rfl) outside (layout.turn_inner_inside 2 (by rfl))
  have impossible : InsideTunnel (t 3) (t 4) :=
    layout.same_side_ray_turn_force_inside (j := 4) (k := 2)
      (show (4 : Fin 5) ≠ 2 by decide) (show 4 % 2 = 2 % 2 by decide)
      rightRay (by rfl) (Or.inl rfl) inside
  exact Nat.lt_asymm impossible.1 (layout.turn_inner_inside 3 (by rfl)).1

private theorem opposite_middle_ray_not_flatFoldable
    (first : Bool) (outer : RayMatching.Ray) :
    let letter := if outer = .north then Junction.north else Junction.south
    let opposite := if outer = .north then Junction.south else Junction.north
    ¬ FlatFoldable (Assignment.fromJunctions first
      ([letter, .east, opposite, .west, letter] : List Junction).get) := by
  dsimp only
  let word : Fin 5 → Junction := ([if outer = .north then .north else .south, .east,
    if outer = .north then .south else .north, .west,
    if outer = .north then .north else .south] : List Junction).get
  change ¬ FlatFoldable (Assignment.fromJunctions first word)
  rw [flatFoldable_iff_tunnelWallOrder]
  rintro ⟨layout⟩
  let t := wallInterval layout.wallRank
  have innerL : InsideTunnel (t 2) (t 1) := layout.turn_inner_inside 1 (by rfl)
  have innerR : InsideTunnel (t 3) (t 4) := layout.turn_inner_inside 3 (by rfl)
  have rayL : (word 0).switchWalls = true := by cases outer <;> decide
  have rayR : (word 4).switchWalls = true := by cases outer <;> decide
  have betweenL := ray_interiors_iff_of_noncrossing (word := word) (j := 0) (k := 2)
    (by decide) (by decide) rayL layout.ordered layout.laminar (layout.step 0)
    (layout.links 0 2 (by decide) (by decide))
  have betweenR := ray_interiors_iff_of_noncrossing (word := word) (j := 4) (k := 2)
    (by decide) (by decide) rayR layout.ordered layout.laminar (layout.step 4)
    (layout.links 4 2 (by decide) (by decide))
  have inL : InsideTunnel (t 3) (t 0) ∨ InsideTunnel (t 3) (t 1) :=
    betweenL.mp (Or.inr innerL)
  have inR : InsideTunnel (t 2) (t 4) ∨ InsideTunnel (t 2) (t 5) :=
    betweenR.mpr (Or.inl innerR)
  have direction :
      (BelowTunnel (t 0) (t 1) ∧ BelowTunnel (t 2) (t 3) ∧ BelowTunnel (t 4) (t 5)) ∨
      (BelowTunnel (t 1) (t 0) ∧ BelowTunnel (t 3) (t 2) ∧ BelowTunnel (t 5) (t 4)) := by
    cases outer <;> cases first
    · exact Or.inl ⟨layout.step 0, layout.step 2, layout.step 4⟩
    · exact Or.inr ⟨layout.step 0, layout.step 2, layout.step 4⟩
    · exact Or.inr ⟨layout.step 0, layout.step 2, layout.step 4⟩
    · exact Or.inl ⟨layout.step 0, layout.step 2, layout.step 4⟩
  have ordered (i : Fin 6) : (t i).1 < (t i).2 := layout.ordered i
  have tL : InsideTunnel (t 3) (t 1) := by
    apply inL.resolve_left
    intro far
    have low := ordered 2
    have high := ordered 3
    simp only [InsideTunnel, BelowTunnel] at direction far innerL
    omega
  have tR : InsideTunnel (t 2) (t 4) := by
    apply inR.resolve_right
    intro far
    have low := ordered 2
    have high := ordered 3
    simp only [InsideTunnel, BelowTunnel] at direction far innerR
    omega
  have order := layout.laminar (i := 1) (j := 4) (by decide)
  have outward := LaminarTunnels.containers_comparable order (ordered 2).le innerL tR
  have apart : BelowTunnel (t 2) (t 3) ∨ BelowTunnel (t 3) (t 2) :=
    direction.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.1)
  have low := ordered 2
  have high := ordered 3
  rcases outward with inside | inside
  · have nested : InsideTunnel (t 3) (t 2) :=
      layout.same_side_turns_force_inside (j := 3) (k := 1) (by decide) (by decide)
        (by rfl) (by rfl) inside tL
    simp only [InsideTunnel, BelowTunnel] at nested apart
    omega
  · have nested : InsideTunnel (t 2) (t 3) :=
      layout.same_side_turns_force_inside (j := 1) (k := 3) (by decide) (by decide)
        (by rfl) (by rfl) inside tR
    simp only [InsideTunnel, BelowTunnel] at nested apart
    omega

end MapFolding

namespace MapFolding.GluingCandidate

open List
open RayMatching (Ray)

/-- Read a marker without changing its compass label. -/
private def rayJunction (ray : Ray) : Junction :=
  if ray = .north then .north else .south

private def HasDiagram (word : List Junction) : Prop :=
  ∃ runs, RayDiagram.word runs = word ∧ RayDiagram.check runs = true

private theorem diagram_double_east (left right : Ray) :
    HasDiagram [rayJunction left, .east, .east, .west, rayJunction right] := by
  let runs : List RayDiagram.Run :=
    [⟨2, 5, 2, [(3, left)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 6, 0, []⟩, ⟨6, 0, 3, [(1, right)]⟩]
  refine ⟨runs, ?_, ?_⟩ <;> cases left <;> cases right <;> decide

private theorem diagram_double_west (left right : Ray) :
    HasDiagram [rayJunction left, .east, .west, .west, rayJunction right] := by
  let runs : List RayDiagram.Run :=
    [⟨0, 6, 3, [(1, left)]⟩, ⟨6, 4, 0, []⟩, ⟨4, 5, 1, []⟩, ⟨5, 2, 2, [(3, right)]⟩]
  refine ⟨runs, ?_, ?_⟩ <;> cases left <;> cases right <;> decide

private theorem diagram_valley_with_matched_left_ray (left right : Ray) :
    HasDiagram [rayJunction left, .east, rayJunction left, .west, rayJunction right] := by
  let runs : List RayDiagram.Run :=
    [⟨1, 3, 1, [(2, left)]⟩, ⟨3, 0, 0, [(2, left)]⟩, ⟨0, 5, 2, [(4, right)]⟩]
  refine ⟨runs, ?_, ?_⟩ <;> cases left <;> cases right <;> decide

private theorem diagram_valley_with_matched_right_ray (left right : Ray) :
    HasDiagram [rayJunction left, .east, rayJunction right, .west, rayJunction right] := by
  let runs : List RayDiagram.Run :=
    [⟨0, 5, 2, [(1, left)]⟩, ⟨5, 2, 0, [(3, right)]⟩, ⟨2, 4, 1, [(3, right)]⟩]
  refine ⟨runs, ?_, ?_⟩ <;> cases left <;> cases right <;> decide

private theorem reject_stack_ray_west_east_west_ray (first : Bool) {left right : Junction}
    (leftRay : left.switchWalls = true) (rightRay : right.switchWalls = true) :
    ¬ FlatFoldable (Assignment.fromJunctions first
      ([left, .west, .east, .west, right] : List Junction).get) := by
  rw [flatFoldable_iff_reverseWord]
  exact not_flatFoldable_ray_east_west_east_ray first
    (by cases right <;> simp [Junction.switchWalls, Junction.reverseTurn] at rightRay ⊢)
    (by cases left <;> simp [Junction.switchWalls, Junction.reverseTurn] at leftRay ⊢)

/-- A valley between rays can force crossing links, either through an
alternating turn or through a middle ray whose label differs from both ends. -/
inductive FiveJunctionObstruction : List Junction → Prop
  | eastWestEast {left right : Junction}
      (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) :
      FiveJunctionObstruction [left, .east, .west, .east, right]
  | westEastWest {left right : Junction}
      (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) :
      FiveJunctionObstruction [left, .west, .east, .west, right]
  | northSouthNorth : FiveJunctionObstruction [.north, .east, .south, .west, .north]
  | southNorthSouth : FiveJunctionObstruction [.south, .east, .north, .west, .south]

/-- A contiguous occurrence rules out static flat foldability for the
entire word and for either first seam. -/
theorem FiveJunctionObstruction.not_flatFoldable {core w : List Junction}
    (obstruction : FiveJunctionObstruction core) (factor : core <:+: w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rintro folded
  obtain ⟨leading, trailing, rfl⟩ := factor
  let foldable (v : List Junction) := FlatFoldable (Assignment.fromJunctions first v.get)
  change foldable ((leading ++ core) ++ trailing) at folded
  have restricted := flatFoldable_of_factor first leading core trailing
    (by simpa only [List.append_assoc] using folded : foldable (leading ++ (core ++ trailing)))
  cases obstruction with
  | eastWestEast rayL rayR => exact not_flatFoldable_ray_east_west_east_ray first rayL rayR restricted
  | westEastWest rayL rayR => exact reject_stack_ray_west_east_west_ray first rayL rayR restricted
  | northSouthNorth => exact opposite_middle_ray_not_flatFoldable first .north restricted
  | southNorthSouth => exact opposite_middle_ray_not_flatFoldable first .south restricted

private theorem read_five_factor {w : List Junction} {a b c d e : Junction}
    (factor : [a, b, c, d, e] <:+: w) :
    ∃ i, ∃ bound : i + 4 < w.length,
      w[i]'(by omega) = a ∧ w[i + 1]'(by omega) = b ∧ w[i + 2]'(by omega) = c ∧
        w[i + 3]'(by omega) = d ∧ w[i + 4]'bound = e := by
  obtain ⟨i, length, reads⟩ := List.infix_iff_getElem?.mp factor
  simp only [List.length_cons, List.length_nil] at length
  have bound : i + 4 < w.length := by omega
  have read (j : Nat) (lt : j < 5) :
      w[i + j]'(by omega) = ([a, b, c, d, e] : List Junction)[j] := by
    have value := reads j (by simpa only [List.length_cons, List.length_nil] using lt)
    rw [Nat.add_comm j i, List.getElem?_eq_getElem (by omega)] at value
    exact Option.some.inj value
  exact ⟨i, bound, read 0 (by decide), read 1 (by decide), read 2 (by decide),
    read 3 (by decide), read 4 (by decide)⟩

private theorem reject_ray_east_west_east_ray {w : List Junction} {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true)
    (factor : [left, .east, .west, .east, right] <:+: w) : solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp yes
  obtain ⟨i, bound, readL, east, west, east', readR⟩ := read_five_factor factor
  exact RayDiagram.no_ray_bounded_down_up_down order injective stations checked i bound
    (readL.symm ▸ rayL) east west east' (readR.symm ▸ rayR)

private theorem reject_mismatched_marked_valley {w : List Junction} {a b : Junction}
    {outer middle : RayMatching.Ray} (different : outer ≠ middle)
    (readOuter : toRay a = some outer) (readMiddle : toRay b = some middle)
    (factor : [a, .east, b, .west, a] <:+: w) : solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp yes
  obtain ⟨i, bound, rayL, east, rayM, west, rayR⟩ := read_five_factor factor
  exact RayDiagram.no_mismatched_marked_valley order injective stations checked i bound outer middle different
    (rayL.symm ▸ readOuter) east (rayM.symm ▸ readMiddle) west (rayR.symm ▸ readOuter)

/-- Reversal preserves contiguous factors. -/
theorem reverseWord_infix {core w : List Junction} (factor : core <:+: w) :
    reverseWord core <:+: reverseWord w := by
  obtain ⟨leading, trailing, rfl⟩ := factor
  rw [reverseWord_append, reverseWord_append]
  exact List.infix_append' _ _ _

/-- A checked ray diagram cannot contain any of the five-junction
obstructions as a contiguous factor. -/
theorem FiveJunctionObstruction.solveWordCached_eq_false {core w : List Junction}
    (obstruction : FiveJunctionObstruction core) (factor : core <:+: w) :
    solveWordCached w = false := by
  cases obstruction with
  | eastWestEast rayL rayR => exact reject_ray_east_west_east_ray rayL rayR factor
  | westEastWest rayL rayR =>
    rw [← solveWordCached_reverseWord w]
    exact reject_ray_east_west_east_ray
      ((Junction.switchWalls_reverseTurn _).trans rayR)
      ((Junction.switchWalls_reverseTurn _).trans rayL) (reverseWord_infix factor)
  | northSouthNorth =>
    exact reject_mismatched_marked_valley (outer := .north) (middle := .south)
      (by decide) rfl rfl factor
  | southNorthSouth =>
    exact reject_mismatched_marked_valley (outer := .south) (middle := .north)
      (by decide) rfl rfl factor

/-- Convert lower and upper wall coordinates to a proposed cell ranking
for an assignment whose first phase is false. -/
def rankingOfWallPairs {n : Nat} (letters : Fin n → Junction)
    (walls : Fin (n + 1) → Nat × Nat) : Ranking (n + 1) := fun (row, col) =>
  let interval := walls col
  Fin.ofNat (2 * (n + 1)) (if (row == 0) == tunnelPhase false letters col then interval.1 else interval.2)

private def wallPair (base : Nat) : Nat × Nat := (base, base + 1)

private def shiftPair (offset : Nat) (interval : Nat × Nat) : Nat × Nat :=
  (interval.1 + offset, interval.2 + offset)

private theorem reverse_rayJunction (ray : Ray) : (rayJunction ray).reverseTurn = rayJunction ray := by
  cases ray <;> rfl

private theorem fold_reverse {w v : List Junction} (reads : reverseWord w = v)
    (folded : FlatFoldable (Assignment.fromJunctions false v.get)) :
    FlatFoldable (Assignment.fromJunctions false w.get) :=
  (flatFoldable_iff_reverseWord false w).mpr
    (congrArg (fun word : List Junction => FlatFoldable (Assignment.fromJunctions false word.get))
      reads.symm ▸ folded)

-- The last ascent encloses the two descents. The first ray sits beside
-- the chain and the last ray is outside the enclosing tunnel.
private theorem fold_double_east (left right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, .east, .east, .west, rayJunction right] : List Junction).get) := by
  let w : List Junction := [rayJunction left, .east, .east, .west, rayJunction right]
  let l := if left = .north then 2 else 0
  let r := if right = .north then 2 else 0
  let walls : Fin 6 → Nat × Nat := ![
    shiftPair r (wallPair (if left = .north then 1 else 7)),
    shiftPair r (l + 1, l + 6), shiftPair r (l + 2, l + 5), shiftPair r (l + 3, l + 4),
    shiftPair r (0, 9), wallPair (if right = .north then 0 else 10)]
  refine ⟨rankingOfWallPairs w.get walls, (checkStack_iff _ _).mp ?_⟩
  cases left <;> cases right <;> decide

private theorem fold_double_west (left right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, .east, .west, .west, rayJunction right] : List Junction).get) := by
  exact fold_reverse (by simp [reverseWord, reverse_rayJunction]; exact ⟨rfl, rfl⟩)
    (fold_double_east right left)

-- For a matched valley both middle tunnels fit in the two ray branches.
-- Changing every ray label reflects the wall ranks.
private theorem fold_valley_with_matched_left_ray (left right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, .east, rayJunction left, .west, rayJunction right] : List Junction).get) := by
  let w : List Junction := [rayJunction left, .east, rayJunction left, .west, rayJunction right]
  let rise := left == right
  let offset := if rise then 0 else 2
  let base : Fin 6 → Nat × Nat := ![
    (1 + offset, 4 + offset), (7, 10), (8, 9), (2 + offset, 3 + offset),
    (offset, if rise then 5 else 11), (if rise then (6, 11) else (0, 1))]
  let walls (col : Fin 6) :=
    let p := base col
    if left = .north then p else (11 - p.2, 11 - p.1)
  refine ⟨rankingOfWallPairs w.get walls, (checkStack_iff _ _).mp ?_⟩
  cases left <;> cases right <;> decide

private theorem fold_valley_with_matched_right_ray (left right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, .east, rayJunction right, .west, rayJunction right] : List Junction).get) := by
  exact fold_reverse (by simp [reverseWord, reverse_rayJunction]; exact ⟨rfl, rfl⟩)
    (fold_valley_with_matched_left_ray right left)

-- The two branches of a peak are disjoint blocks inside the shared tunnel.
private theorem fold_peak_two_west (left right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, .west, .west, .east, rayJunction right] : List Junction).get) := by
  let w : List Junction := [rayJunction left, .west, .west, .east, rayJunction right]
  let l := left == .north
  let r := right == .north
  let walls : Fin 6 → Nat × Nat := ![
    wallPair (if l then 6 else 8), wallPair (if l then 8 else 6),
    (5, 10), (0, 11), wallPair (if r then 3 else 1), wallPair (if r then 1 else 3)]
  refine ⟨rankingOfWallPairs w.get walls, (checkStack_iff _ _).mp ?_⟩
  cases left <;> cases right <;> decide

private theorem fold_peak_two_east (left right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, .west, .east, .east, rayJunction right] : List Junction).get) := by
  exact fold_reverse (by simp [reverseWord, reverse_rayJunction]; exact ⟨rfl, rfl⟩)
    (fold_peak_two_west right left)

-- A ray at the peak separates the two highest tunnels.
private theorem fold_peak_middle_ray (left middle right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, .west, rayJunction middle, .east, rayJunction right] : List Junction).get) := by
  let w : List Junction := [rayJunction left, .west, rayJunction middle, .east, rayJunction right]
  let l := left == .north
  let r := right == .north
  let m := middle == .north
  let a := if m then 6 else 0
  let b := if m then 0 else 6
  let walls : Fin 6 → Nat × Nat := ![
    shiftPair a (wallPair (if l then 1 else 3)), shiftPair a (wallPair (if l then 3 else 1)),
    shiftPair a (0, 5), shiftPair b (0, 5),
    shiftPair b (wallPair (if r then 1 else 3)), shiftPair b (wallPair (if r then 3 else 1))]
  refine ⟨rankingOfWallPairs w.get walls, (checkStack_iff _ _).mp ?_⟩
  cases left <;> cases middle <;> cases right <;> decide

private theorem fold_peak_leading_ray (left middle right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, rayJunction middle, .west, .east, rayJunction right] : List Junction).get) := by
  let w : List Junction := [rayJunction left, rayJunction middle, .west, .east, rayJunction right]
  let l := left == .north
  let m := middle == .north
  let r := right == .north
  let a := if m then 3 else 1
  let walls : Fin 6 → Nat × Nat := ![
    wallPair (if l then a else a + 2), wallPair (if l then a + 2 else a),
    wallPair (if m then 1 else 5), (0, 11),
    wallPair (if r then 7 else 9), wallPair (if r then 9 else 7)]
  refine ⟨rankingOfWallPairs w.get walls, (checkStack_iff _ _).mp ?_⟩
  cases left <;> cases middle <;> cases right <;> decide

private theorem fold_peak_trailing_ray (left middle right : Ray) :
    FlatFoldable (Assignment.fromJunctions false
      ([rayJunction left, .west, .east, rayJunction middle, rayJunction right] : List Junction).get) := by
  exact fold_reverse (by simp [reverseWord, reverse_rayJunction]; exact ⟨rfl, rfl⟩)
    (fold_peak_leading_ray right middle left)

private theorem exists_rayJunction {letter : Junction} (ray : letter.switchWalls = true) :
    ∃ color : Ray, letter = rayJunction color := by
  cases letter
  · exact ⟨.north, rfl⟩
  · exact ⟨.south, rfl⟩
  · cases ray
  · cases ray

private theorem valley_patterns (left b c d right : Junction)
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true)
    (eastBeforeWest : [.east, .west] <+ [left, b, c, d, right])
    (unobstructed : ¬ EastWestBetweenRays [left, b, c, d, right]) :
    [b, c, d] = [.east, .east, .west] ∨ [b, c, d] = [.east, .west, .west] ∨
    [b, c, d] = [.east, .west, .east] ∨ [b, c, d] = [.west, .east, .west] ∨
    b = .east ∧ c.switchWalls = true ∧ d = .west := by
  have tail : [.east, .west] <+ ([b, c, d] ++ [right]) := by
    rcases List.cons_sublist_cons'.mp eastBeforeWest with tail | ⟨eq, _⟩
    · exact tail
    · subst left
      cases rayL
  have middle : [.east, .west] <+ [b, c, d] :=
    List.Sublist.of_sublist_append_left (fun k mem blocked => by
      have same : k = right := List.mem_singleton.mp blocked
      subst k
      cases right <;> simp_all [Junction.switchWalls]) tail
  cases b <;> cases c <;> cases d <;>
    simp [List.cons_sublist_cons'] at middle
  all_goals first
    | decide
    | exact (unobstructed ⟨0, by simp, rayL, rfl, rfl, rfl⟩).elim
    | exact (unobstructed ⟨1, by simp, rfl, rfl, rfl, rayR⟩).elim

private theorem solve_five_ray_endpoints {w : List Junction}
    (length : w.length = 5)
    (firstRay : w.head?.any Junction.switchWalls = true)
    (lastRay : w.getLast?.any Junction.switchWalls = true)
    (eastBeforeWest : [.east, .west] <+ w)
    (unobstructed : ¬ EastWestBetweenRays w)
    (clearFive : ∀ core, core <:+: w → ¬ FiveJunctionObstruction core) :
    solveWordCached w = true := by
  apply (AcceptedGap.solveWordCached_iff_diagram _).mpr
  change HasDiagram w
  rcases w with _ | ⟨left, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨right, rest⟩⟩⟩⟩⟩ <;> simp at length
  subst rest
  have rayL : left.switchWalls = true := firstRay
  have rayR : right.switchWalls = true := lastRay
  obtain ⟨lc, rfl⟩ := exists_rayJunction rayL
  obtain ⟨rc, rfl⟩ := exists_rayJunction rayR
  rcases valley_patterns _ _ _ _ _ rayL rayR eastBeforeWest unobstructed with
    shape | shape | shape | shape | ⟨rfl, middleRay, rfl⟩
  · simp only [List.cons.injEq, and_true] at shape
    obtain ⟨rfl, rfl, rfl⟩ := shape
    exact diagram_double_east lc rc
  · simp only [List.cons.injEq, and_true] at shape
    obtain ⟨rfl, rfl, rfl⟩ := shape
    exact diagram_double_west lc rc
  · simp only [List.cons.injEq, and_true] at shape
    obtain ⟨rfl, rfl, rfl⟩ := shape
    exact (clearFive _ (List.infix_refl _) (.eastWestEast rayL rayR)).elim
  · simp only [List.cons.injEq, and_true] at shape
    obtain ⟨rfl, rfl, rfl⟩ := shape
    exact (clearFive _ (List.infix_refl _) (.westEastWest rayL rayR)).elim
  · obtain ⟨mc, rfl⟩ := exists_rayJunction middleRay
    by_cases matchLeft : mc = lc
    · subst mc
      exact diagram_valley_with_matched_left_ray lc rc
    · by_cases matchRight : mc = rc
      · subst mc
        exact diagram_valley_with_matched_right_ray lc rc
      · cases lc <;> cases rc <;> cases mc <;> simp at matchLeft matchRight
        · exact (clearFive _ (List.infix_refl _) .northSouthNorth).elim
        · exact (clearFive _ (List.infix_refl _) .southNorthSouth).elim


/-- Completeness at five junctions with two ray endpoints follows by
classifying the three interior letters. -/
theorem solveWordCached_complete_of_length_five {w : List Junction}
    (length : w.length = 5)
    (firstRay : w.head?.any Junction.switchWalls = true)
    (lastRay : w.getLast?.any Junction.switchWalls = true)
    (eastBeforeWest : [.east, .west] <+ w)
    (unobstructed : ¬ EastWestBetweenRays w)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) :
    solveWordCached w = true :=
  solve_five_ray_endpoints length firstRay lastRay eastBeforeWest unobstructed
    (fun _ factor bad => bad.not_flatFoldable factor false folded)

private theorem turn_mem_interior {left b c d right turn : Junction}
    (leftRay : left.switchWalls = true) (rightRay : right.switchWalls = true)
    (isTurn : turn.switchWalls = false) (mem : turn ∈ [left, b, c, d, right]) :
    turn ∈ [b, c, d] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  rcases mem with eq | eq | eq | eq | eq
  · exact Bool.noConfusion ((eq ▸ isTurn).symm.trans leftRay)
  · exact Or.inl eq
  · exact Or.inr (Or.inl eq)
  · exact Or.inr (Or.inr eq)
  · exact Bool.noConfusion ((eq ▸ isTurn).symm.trans rightRay)

private theorem peak_patterns (b c d : Junction)
    (east : .east ∈ [b, c, d]) (west : .west ∈ [b, c, d])
    (noValley : ¬ [.east, .west] <+ [b, c, d]) :
    [b, c, d] = [.west, .west, .east] ∨ [b, c, d] = [.west, .east, .east] ∨
    (b = .west ∧ c.switchWalls = true ∧ d = .east) ∨
    (b.switchWalls = true ∧ c = .west ∧ d = .east) ∨
    (b = .west ∧ c = .east ∧ d.switchWalls = true) := by
  cases b <;> cases c <;> cases d <;>
    simp [List.cons_sublist_cons', Junction.switchWalls] at east west noValley ⊢

private theorem sound_five_ray_endpoints {left b c d right : Junction}
    (leftRay : left.switchWalls = true) (rightRay : right.switchWalls = true)
    (yes : solveWordCached [left, b, c, d, right] = true) :
    FlatFoldable (Assignment.fromJunctions false ([left, b, c, d, right] : List Junction).get) := by
  let w : List Junction := [left, b, c, d, right]
  by_cases east : .east ∈ w
  · by_cases west : .west ∈ w
    · obtain ⟨lc, rfl⟩ := exists_rayJunction leftRay
      obtain ⟨rc, rfl⟩ := exists_rayJunction rightRay
      by_cases valley : [.east, .west] <+ w
      · have clear : ¬ EastWestBetweenRays w := fun bad =>
          Bool.noConfusion (yes.symm.trans (solveWordCached_reject_eastWestBetweenRays bad))
        rcases valley_patterns _ _ _ _ _ leftRay rightRay valley clear with
          shape | shape | shape | shape | ⟨rfl, middleRay, rfl⟩
        · simp only [List.cons.injEq, and_true] at shape
          obtain ⟨rfl, rfl, rfl⟩ := shape
          exact fold_double_east lc rc
        · simp only [List.cons.injEq, and_true] at shape
          obtain ⟨rfl, rfl, rfl⟩ := shape
          exact fold_double_west lc rc
        · simp only [List.cons.injEq, and_true] at shape
          obtain ⟨rfl, rfl, rfl⟩ := shape
          exact Bool.noConfusion (yes.symm.trans
            ((FiveJunctionObstruction.eastWestEast leftRay rightRay).solveWordCached_eq_false (List.infix_refl _)))
        · simp only [List.cons.injEq, and_true] at shape
          obtain ⟨rfl, rfl, rfl⟩ := shape
          exact Bool.noConfusion (yes.symm.trans
            ((FiveJunctionObstruction.westEastWest leftRay rightRay).solveWordCached_eq_false (List.infix_refl _)))
        · obtain ⟨mc, rfl⟩ := exists_rayJunction middleRay
          by_cases leftMatch : mc = lc
          · subst mc
            exact fold_valley_with_matched_left_ray lc rc
          · by_cases rightMatch : mc = rc
            · subst mc
              exact fold_valley_with_matched_right_ray lc rc
            · cases lc <;> cases rc <;> cases mc <;> simp at leftMatch rightMatch
              · exact Bool.noConfusion (yes.symm.trans
                  (FiveJunctionObstruction.northSouthNorth.solveWordCached_eq_false (List.infix_refl _)))
              · exact Bool.noConfusion (yes.symm.trans
                  (FiveJunctionObstruction.southNorthSouth.solveWordCached_eq_false (List.infix_refl _)))
      · have innerEast := turn_mem_interior leftRay rightRay rfl east
        have innerWest := turn_mem_interior leftRay rightRay rfl west
        have noValley : ¬ [.east, .west] <+ [b, c, d] :=
          fun inner => valley ((inner.trans (List.sublist_append_left [b, c, d] [_])).cons _)
        rcases peak_patterns b c d innerEast innerWest noValley with
          shape | shape | ⟨rfl, midRay, rfl⟩ | ⟨midRay, rfl, rfl⟩ | ⟨rfl, rfl, midRay⟩
        · simp only [List.cons.injEq, and_true] at shape
          obtain ⟨rfl, rfl, rfl⟩ := shape
          exact fold_peak_two_west lc rc
        · simp only [List.cons.injEq, and_true] at shape
          obtain ⟨rfl, rfl, rfl⟩ := shape
          exact fold_peak_two_east lc rc
        · obtain ⟨mc, rfl⟩ := exists_rayJunction midRay
          exact fold_peak_middle_ray lc mc rc
        · obtain ⟨mc, rfl⟩ := exists_rayJunction midRay
          exact fold_peak_leading_ray lc mc rc
        · obtain ⟨mc, rfl⟩ := exists_rayJunction midRay
          exact fold_peak_trailing_ray lc mc rc
    · exact (solveWordCached_iff_flatFoldable_of_no_west w false west).mp yes
  · exact (solveWordCached_iff_flatFoldable_of_no_east w false east).mp yes

private theorem turns_of_singleton {k : Junction} (notRay : k.switchWalls ≠ true) :
    ∀ j ∈ [k], j = .east ∨ j = .west := by
  intro j mem
  have same := List.mem_singleton.mp mem
  subst j
  cases k <;> simp_all [Junction.switchWalls]

/-- The cached search agrees with static flat foldability through five
junctions. A leading or trailing turn reduces the five-junction case
to the four-junction theorem. -/
theorem solveWordCached_iff_flatFoldable_of_length_le_five (w : List Junction) (length : w.length ≤ 5) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get) := by
  by_cases short : w.length ≤ 4
  · exact solveWordCached_iff_flatFoldable_of_length_le_four false w short
  have five : w.length = 5 := by omega
  rcases w with _ | ⟨left, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨right, rest⟩⟩⟩⟩⟩ <;> simp at five
  subst rest
  by_cases leftRay : left.switchWalls = true
  · by_cases rightRay : right.switchWalls = true
    · refine ⟨sound_five_ray_endpoints leftRay rightRay, fun folded => ?_⟩
      by_cases valley : [.east, .west] <+ [left, b, c, d, right]
      · exact solveWordCached_complete_of_length_five rfl leftRay rightRay valley
          (fun blocked => blocked.not_flatFoldable false folded) folded
      · exact solveWordCached_of_no_east_before_west valley
    · exact solveWordCached_iff_flatFoldable_of_short_core false [] [left, b, c, d] [right]
        (by simp) (by simp) (turns_of_singleton rightRay)
  · exact solveWordCached_iff_flatFoldable_of_short_core false [left] [b, c, d, right] []
      (by simp) (turns_of_singleton leftRay) (by simp)

/-- Through five junctions the only rejections come from one of the
four- or five-junction obstructions occurring as a factor. -/
theorem solveWordCached_eq_false_iff_of_length_le_five (w : List Junction) (length : w.length ≤ 5) :
    solveWordCached w = false ↔ EastWestBetweenRays w ∨
      ∃ core, core <:+: w ∧ FiveJunctionObstruction core := by
  constructor
  · intro rejected
    by_contra! clear
    have acceptFour (v : List Junction) (short : v.length ≤ 4) (good : ¬ EastWestBetweenRays v) :
        solveWordCached v = true := by
      cases val : solveWordCached v
      · exact (good ((solveWordCached_eq_false_iff_of_length_le_four v short).mp val)).elim
      · rfl
    have shortOrFive : solveWordCached w = true := by
      by_cases short : w.length ≤ 4
      · exact acceptFour w short clear.1
      have five : w.length = 5 := by omega
      rcases w with _ | ⟨left, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨right, rest⟩⟩⟩⟩⟩ <;> simp at five
      subst rest
      by_cases firstRay : left.switchWalls = true
      · by_cases lastRay : right.switchWalls = true
        · by_cases valley : [.east, .west] <+ [left, b, c, d, right]
          · exact solve_five_ray_endpoints rfl firstRay lastRay valley clear.1 clear.2
          · exact solveWordCached_of_no_east_before_west valley
        · rw [show [left, b, c, d, right] = [] ++ ([left, b, c, d] ++ [right]) by rfl]
          rw [solveWordCached_eq_of_short_core [] [left, b, c, d] [right]
            (by simp) (by simp) (turns_of_singleton lastRay)]
          exact acceptFour _ (by simp) (fun bad => clear.1 (bad.in_context [] [right]))
      · rw [show [left, b, c, d, right] = [left] ++ ([b, c, d, right] ++ []) by rfl]
        rw [solveWordCached_eq_of_short_core [left] [b, c, d, right] []
          (by simp) (turns_of_singleton firstRay) (by simp)]
        exact acceptFour _ (by simp) (fun bad => clear.1 (bad.in_context [left] []))
    exact Bool.noConfusion (rejected.symm.trans shortOrFive)
  · rintro (bad | ⟨core, factor, bad⟩)
    · exact solveWordCached_reject_eastWestBetweenRays bad
    · exact bad.solveWordCached_eq_false factor

/-- Any number of terminal east or west turns preserve and reflect the
cached solver's answer on a core of at most five junctions. -/
theorem solveWordCached_eq_of_core_length_le_five (leading w trailing : List Junction)
    (length : w.length ≤ 5)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    solveWordCached (leading ++ (w ++ trailing)) = solveWordCached w := by
  cases accepted : solveWordCached w
  · rcases (solveWordCached_eq_false_iff_of_length_le_five w length).mp accepted with
      bad | ⟨core, factor, bad⟩
    · exact solveWordCached_reject_eastWestBetweenRays (bad.in_context leading trailing)
    · exact bad.solveWordCached_eq_false (factor.trans (List.infix_append' _ _ _))
  · exact solveWordCached_prepend_turns (solveWordCached_append_turns accepted rightTurns) leftTurns

/-- Static correctness extends to every word whose core has at most five
junctions and whose leading and trailing junctions are turns. -/
theorem solveWordCached_iff_flatFoldable_of_core_length_le_five (leading w trailing : List Junction)
    (length : w.length ≤ 5)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions false (leading ++ (w ++ trailing)).get) := by
  rw [solveWordCached_eq_of_core_length_le_five leading w trailing length leftTurns rightTurns,
    flatFoldable_iff_prepend_terminal_turns false leading (w ++ trailing) leftTurns,
    flatFoldable_iff_append_terminal_turns false w trailing rightTurns]
  exact solveWordCached_iff_flatFoldable_of_length_le_five w length

end MapFolding.GluingCandidate
