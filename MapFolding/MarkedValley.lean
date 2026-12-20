import MapFolding.TurnForest
import MapFolding.ValleyObstruction

/-! In a valley whose middle run consists of rays, one of the bounding
rays needs an interior ray of the same label and folded side. -/

namespace MapFolding.GluingCandidate

open List TunnelWallOrder

private structure MarkedValley {n : Nat} (word : Fin n → Junction) where
  left : Fin n
  east : Fin n
  west : Fin n
  right : Fin n
  leftNext : left.val + 1 = east.val
  middle : east.val < west.val
  rightNext : west.val + 1 = right.val
  leftRay : (word left).switchWalls = true
  rightRay : (word right).switchWalls = true
  eastKind : word east = .east
  westKind : word west = .west
  middleRays : ∀ j : Fin n, east < j → j < west → (word j).switchWalls = true
  noLeft : ∀ j : Fin n, east < j → j < west → j.val % 2 = left.val % 2 → word j ≠ word left
  noRight : ∀ j : Fin n, east < j → j < west → j.val % 2 = right.val % 2 → word j ≠ word right

/-- A ray-bounded valley whose inner letters are rays, none of which
agrees with a bounding ray in both compass label and junction parity. -/
def ValleyWithoutAlignedRays (w : List Junction) : Prop :=
  Nonempty (MarkedValley w.get)

namespace MarkedValley

variable {n : Nat} {word : Fin n → Junction} (v : MarkedValley word)

private theorem left_col : v.left.succ = v.east.castSucc := Fin.ext v.leftNext
private theorem right_col : v.west.succ = v.right.castSucc := Fin.ext v.rightNext
private theorem east_turn : (word v.east).switchWalls = false := by rw [v.eastKind]; rfl
private theorem west_turn : (word v.west).switchWalls = false := by rw [v.westKind]; rfl

private def reverse : MarkedValley (fun j : Fin n => (word j.rev).reverseTurn) where
  left := v.right.rev
  east := v.west.rev
  west := v.east.rev
  right := v.left.rev
  leftNext := by simp [Fin.val_rev] ; have := v.rightNext; have := v.right.isLt; omega
  middle := by simp [Fin.val_rev] ; have := v.middle; have := v.west.isLt; omega
  rightNext := by simp [Fin.val_rev] ; have := v.leftNext; have := v.east.isLt; omega
  leftRay := by simpa using v.rightRay
  rightRay := by simpa using v.leftRay
  eastKind := by simp [Junction.reverseTurn, v.westKind]
  westKind := by simp [Junction.reverseTurn, v.eastKind]
  middleRays j start finish := by
    rw [Junction.switchWalls_reverseTurn]
    exact v.middleRays j.rev
      (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact finish)
      (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact start)
  noLeft j start finish side equal := by
    have parity : j.rev.val % 2 = v.right.val % 2 := by
      simp only [Fin.val_rev] at side ⊢
      have := j.isLt
      have := v.right.isLt
      omega
    apply v.noRight j.rev
      (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact finish)
      (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact start) parity
    simpa using congrArg Junction.reverseTurn equal
  noRight j start finish side equal := by
    have parity : j.rev.val % 2 = v.left.val % 2 := by
      simp only [Fin.val_rev] at side ⊢
      have := j.isLt
      have := v.left.isLt
      omega
    apply v.noLeft j.rev
      (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact finish)
      (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact start) parity
    simpa using congrArg Junction.reverseTurn equal

end MarkedValley

private theorem gapRun_same_between_rays {w : List Junction} {a b : Fin (w.length + 1)}
    (order : a ≤ b)
    (rays : ∀ j : Fin w.length, a.val ≤ j.val → j.val < b.val → (w.get j).switchWalls = true) :
    gapRun w a = gapRun w b := by
  induction b using Fin.induction with
  | zero => have eq : a = 0 := le_antisymm order (Fin.zero_le _); rw [eq]
  | succ j ih =>
    by_cases equal : a = j.succ
    · rw [equal]
    have before : a ≤ j.castSucc := by
      have le : a.val ≤ j.val + 1 := order
      have different : a.val ≠ j.val + 1 := fun h => equal (Fin.ext h)
      change a.val ≤ j.val
      omega
    exact (ih before (fun k lo hi => rays k lo (by exact hi.trans (Nat.lt_succ_self _)))).trans
      (ray_same_run j (rays j before (Nat.lt_succ_self _)))

private theorem ray_tunnel_direction {k : Junction} {phase : Bool} {a b : Nat × Nat}
    (ray : k.switchWalls = true) (step : TunnelStep k phase a b) :
    if (k == .north) ^^ phase then BelowTunnel a b else BelowTunnel b a := by
  cases k <;> cases phase <;> simp_all [Junction.switchWalls, TunnelStep]

private theorem opposite_labels_and_phases {a b : Junction} {phase : Bool}
    (aRay : a.switchWalls = true) (bRay : b.switchWalls = true) (different : b ≠ a) :
    ((b == .north) ^^ !phase) = ((a == .north) ^^ phase) := by
  cases a <;> cases b <;> cases phase <;> simp_all [Junction.switchWalls]

-- A same-side ray that moves in the direction of an earlier ray
-- cannot leave the second tunnel of that earlier ray.
private theorem ray_stays_in_second_tunnel {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) {left next : Fin n}
    (different : left ≠ next) (sameSide : left.val % 2 = next.val % 2)
    (leftRay : (word left).switchWalls = true) (nextRay : (word next).switchWalls = true)
    (direction : ((word next == .north) ^^ tunnelPhase first word next.castSucc) =
      ((word left == .north) ^^ tunnelPhase first word left.castSucc))
    (inside : InsideTunnel (wallInterval layout.wallRank next.castSucc)
      (wallInterval layout.wallRank left.succ)) :
    InsideTunnel (wallInterval layout.wallRank next.succ) (wallInterval layout.wallRank left.succ) := by
  let t := wallInterval layout.wallRank
  have shapes := ray_interiors_iff_of_noncrossing different sameSide leftRay
    layout.ordered layout.laminar (layout.step left) (layout.links _ _ different sameSide)
  refine (shapes.mp (Or.inr inside)).resolve_left fun outside => ?_
  have moveLeft := ray_tunnel_direction leftRay (layout.step left)
  have moveNext := ray_tunnel_direction nextRay (layout.step next)
  rw [direction] at moveNext
  have orderedStart : (t next.castSucc).1 < (t next.castSucc).2 := layout.ordered _
  have orderedEnd : (t next.succ).1 < (t next.succ).2 := layout.ordered _
  cases sense : ((word left == .north) ^^ tunnelPhase first word left.castSucc) <;>
    simp [sense, BelowTunnel, InsideTunnel, t] at inside outside moveLeft moveNext orderedStart orderedEnd <;>
    omega

namespace MarkedValley

variable {n : Nat} {word : Fin n → Junction} (v : MarkedValley word)

-- The state of each middle tunnel relative to the first descent.
-- Every tunnel is inside the outer one. After the first tunnel,
-- all tunnels lie in the same wall band of the first descent.
private theorem left_nesting (first : Bool) (layout : TunnelWallOrder first word) :
    ∀ c : Fin (n + 1), v.east.succ ≤ c → c ≤ v.west.castSucc →
      InsideTunnel (wallInterval layout.wallRank c) (wallInterval layout.wallRank v.east.castSucc) ∧
      (c = v.east.succ ∨
        BelowTunnel (wallInterval layout.wallRank c) (wallInterval layout.wallRank v.east.succ) ∨
        BelowTunnel (wallInterval layout.wallRank v.east.succ) (wallInterval layout.wallRank c)) := by
  let t := wallInterval layout.wallRank
  let outer := t v.east.castSucc
  let inner := t v.east.succ
  let phase := tunnelPhase first word v.left.castSucc
  let up := (word v.left == .north) ^^ phase
  let ahead (a b : Nat × Nat) := if up then BelowTunnel a b else BelowTunnel b a
  have initialInside : InsideTunnel inner outer := by
    simpa [turnInner, turnOuter, v.eastKind] using layout.turn_inner_inside v.east v.east_turn
  have go {a b c : Fin (n + 1)} (ab : ahead (t a) (t b)) (bc : ahead (t b) (t c)) : ahead (t a) (t c) := by
    have ordered : (t b).1 < (t b).2 := layout.ordered b
    cases sense : up <;> simp [ahead, sense, BelowTunnel] at ab bc ⊢ <;> omega
  have payload (c : Fin (n + 1)) (lo : v.east.succ ≤ c) (hi : c ≤ v.west.castSucc) :
      InsideTunnel (t c) outer ∧ (c = v.east.succ ∨ ahead inner (t c)) ∧
        tunnelPhase first word c = (phase ^^ decide (c.val % 2 = v.left.val % 2)) := by
    induction c using Fin.induction with
    | zero =>
      have impossible : v.east.val + 1 ≤ 0 := lo
      omega
    | succ j ih =>
      by_cases initial : j.succ = v.east.succ
      · rw [initial]
        have sameParity : v.east.succ.val % 2 = v.left.val % 2 := by
          have := v.leftNext
          change (v.east.val + 1) % 2 = v.left.val % 2
          omega
        have phaseInner : tunnelPhase first word v.east.succ = (phase ^^ true) := by
          rw [tunnelPhase_succ, ← v.left_col, tunnelPhase_succ, v.east_turn, v.leftRay, Bool.xor_false]
        exact ⟨initialInside, Or.inl rfl, phaseInner.trans (by simp only [sameParity, decide_true])⟩
      · have jLo : v.east.succ ≤ j.castSucc := by
          have bound : v.east.val + 1 ≤ j.val + 1 := lo
          have different : j.val ≠ v.east.val := fun eq => initial (Fin.ext (by simp [eq]))
          change v.east.val + 1 ≤ j.val
          omega
        have jHi : j.castSucc ≤ v.west.castSucc := (Nat.le_succ _).trans hi
        have eastLt : v.east < j := by exact jLo
        have westLt : j < v.west := by exact hi
        have ray := v.middleRays j eastLt westLt
        obtain ⟨inside, band, orient⟩ := ih jLo jHi
        have phaseNext : tunnelPhase first word j.succ = (phase ^^ decide (j.succ.val % 2 = v.left.val % 2)) := by
          rw [tunnelPhase_succ, ray, orient]
          change ((phase ^^ decide (j.val % 2 = v.left.val % 2)) ^^ true) =
            (phase ^^ decide ((j.val + 1) % 2 = v.left.val % 2))
          by_cases same : j.val % 2 = v.left.val % 2
          · simp [same, show (j.val + 1) % 2 ≠ v.left.val % 2 by omega]
          · simp [same, show (j.val + 1) % 2 = v.left.val % 2 by omega]
        have moveInside : InsideTunnel (t j.succ) outer ∧
            (j.succ = v.east.succ ∨ ahead inner (t j.succ)) := by
          by_cases parity : j.val % 2 = v.left.val % 2
          · have ne : v.left ≠ j := by
              intro eq
              have same := congrArg Fin.val eq
              have earlier := v.leftNext
              have after : v.east.val < j.val := eastLt
              omega
            have flipped : tunnelPhase first word j.castSucc = !phase := by simpa [parity] using orient
            have sameDirection : ((word j == .north) ^^ tunnelPhase first word j.castSucc) = up := by
              rw [flipped, opposite_labels_and_phases v.leftRay ray (v.noLeft j eastLt westLt parity)]
            have movement : ahead (t j.castSucc) (t j.succ) := by
              simpa only [sameDirection, ahead, t] using ray_tunnel_direction ray (layout.step j)
            have remains := ray_stays_in_second_tunnel layout ne parity.symm v.leftRay ray
              sameDirection (by simpa only [v.left_col] using inside)
            refine ⟨?_, ?_⟩
            · simpa only [v.left_col] using remains
            · refine Or.inr ?_
              rcases band with equal | earlier
              · simpa only [equal] using movement
              · exact go earlier movement
          · have ne : v.east ≠ j := eastLt.ne
            have side : v.east.val % 2 = j.val % 2 := by have := v.leftNext; omega
            have current : ahead inner (t j.castSucc) := by
              refine band.resolve_left fun equal => parity ?_
              have same := congrArg Fin.val equal
              change j.val = v.east.val + 1 at same
              have := v.leftNext
              omega
            have regions := TunnelForest.turn_ray_regions layout ne side v.east_turn ray
            simp only [turnInner, turnOuter, v.eastKind, ite_true] at regions
            have ordered := layout.ordered v.east.succ
            change inner.1 < inner.2 at ordered
            have orderedCurrent : (t j.castSucc).1 < (t j.castSucc).2 := layout.ordered _
            change InsideTunnel (t j.succ) outer ∧ (j.succ = v.east.succ ∨ ahead inner (t j.succ))
            cases sense : up <;>
              simp [ahead, sense, BelowTunnel, InsideTunnel, outer, inner, t] at regions current inside ordered orderedCurrent ⊢ <;> omega
        exact ⟨moveInside.1, moveInside.2, phaseNext⟩
  intro c lo hi
  obtain ⟨inside, band, _⟩ := payload c lo hi
  refine ⟨inside, band.imp_right fun comparison => ?_⟩
  cases sense : up
  · exact Or.inl (by simpa [ahead, sense] using comparison)
  · exact Or.inr (by simpa [ahead, sense] using comparison)

end MarkedValley

namespace MarkedValley

variable {n : Nat} {word : Fin n → Junction} (v : MarkedValley word)

include v in
private theorem impossible (first : Bool) (layout : TunnelWallOrder first word) : False := by
  let t := wallInterval layout.wallRank
  let a := t v.east.succ
  let b := t v.west.castSucc
  let p := t v.east.castSucc
  let q := t v.west.succ
  have starts : v.east.succ ≤ v.west.castSucc := v.middle
  have left := v.left_nesting first layout v.west.castSucc starts le_rfl
  have right : InsideTunnel a q := by
    have lower : v.reverse.east.succ ≤ v.east.succ.rev := by
      change v.west.rev.succ ≤ v.east.succ.rev
      rw [← Fin.rev_castSucc, Fin.rev_le_rev]
      exact starts
    have upper : v.east.succ.rev ≤ v.reverse.west.castSucc := by
      change v.east.succ.rev ≤ v.east.rev.castSucc
      rw [Fin.rev_succ]
    have inside := (v.reverse.left_nesting _ layout.reverse v.east.succ.rev lower upper).1
    change InsideTunnel (t v.east.succ.rev.rev) (t v.west.rev.castSucc.rev) at inside
    simpa only [Fin.rev_rev, ← Fin.rev_succ] using inside
  have leftInside : InsideTunnel b p := left.1
  have westNotEast : Junction.west ≠ Junction.east := by decide
  by_cases same : v.east.val % 2 = v.west.val % 2
  · have apart : BelowTunnel b a ∨ BelowTunnel a b := by
      refine left.2.resolve_left fun equal => ?_
      have value := congrArg Fin.val equal
      change v.west.val = v.east.val + 1 at value
      omega
    have outerNe : v.east.castSucc ≠ v.west.succ := by
      intro eq
      have value := congrArg Fin.val eq
      change v.east.val = v.west.val + 1 at value
      have := v.middle
      omega
    have bInside : InsideTunnel b q := by
      simpa only [turnInner, turnOuter, v.westKind, westNotEast, ite_false] using
        layout.turn_inner_inside v.west v.west_turn
    have bOrdered : b.1 < b.2 := layout.ordered _
    have aOrdered : a.1 < a.2 := layout.ordered _
    rcases LaminarTunnels.containers_comparable (layout.laminar outerNe) bOrdered.le leftInside bInside with ph | qh
    · have cross := layout.same_side_turns_force_inside (ne_of_gt v.middle) same.symm v.west_turn v.east_turn
      simp only [turnInner, turnOuter, v.eastKind, v.westKind, westNotEast, ite_true, ite_false] at cross
      have unlawful : InsideTunnel b a := cross ph leftInside
      simp only [InsideTunnel, BelowTunnel] at unlawful apart
      omega
    · have cross := layout.same_side_turns_force_inside (ne_of_lt v.middle) same v.east_turn v.west_turn
      simp only [turnInner, turnOuter, v.eastKind, v.westKind, westNotEast, ite_true, ite_false] at cross
      have unlawful : InsideTunnel a b := cross qh right
      simp only [InsideTunnel, BelowTunnel] at unlawful apart
      omega
  · have westOnLeft : v.left.val % 2 = v.west.val % 2 := by have := v.leftNext; omega
    have eastOnRight : v.right.val % 2 = v.east.val % 2 := by have := v.rightNext; omega
    have lw : v.left ≠ v.west := by
      intro equal
      have value := congrArg Fin.val equal
      have before : v.east.val < v.west.val := v.middle
      have := v.leftNext
      omega
    have re : v.right ≠ v.east := by
      intro equal
      have value := congrArg Fin.val equal
      have before : v.east.val < v.west.val := v.middle
      have := v.rightNext
      omega
    have qIn := layout.same_side_ray_turn_force_inside lw westOnLeft v.leftRay v.west_turn
      (g := v.left.succ) (Or.inr rfl)
    simp only [turnInner, turnOuter, v.westKind, westNotEast, ite_false, v.left_col] at qIn
    have pIn := layout.same_side_ray_turn_force_inside re eastOnRight v.rightRay v.east_turn
      (g := v.right.castSucc) (Or.inl rfl)
    simp only [turnInner, turnOuter, v.eastKind, ite_true, ← v.right_col] at pIn
    exact Nat.lt_asymm (qIn leftInside).1 (pIn right).1

end MarkedValley

/-- The two bounding rays cannot both lack a match in a statically
folded valley. -/
theorem ValleyWithoutAlignedRays.not_flatFoldable {w : List Junction}
    (bad : ValleyWithoutAlignedRays w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rw [flatFoldable_iff_tunnelWallOrder]
  obtain ⟨v⟩ := bad
  rintro ⟨layout⟩
  exact v.impossible first layout

namespace MarkedValley

open RayDiagram

private theorem no_checked {w : List Junction} (v : MarkedValley w.get)
    {x : WordPoint w → Nat} {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) : False := by
  have middleRun : gapRun w v.east.succ = gapRun w v.west.castSucc :=
    gapRun_same_between_rays v.middle (fun j lo hi => v.middleRays j lo hi)
  obtain ⟨⟨a, b⟩, ePair, ah, bh, _⟩ := turn_pair_at_station order stations v.east v.east_turn
  obtain ⟨⟨b', c⟩, wPair, b'h, ch, _⟩ := turn_pair_at_station order stations v.west v.west_turn
  have same := drawWord_run_eq_of_height injective
    (List.mem_of_mem_tail (List.of_mem_zip ePair).2) (List.of_mem_zip wPair).1
    (bh.trans ((congrArg height middleRun).trans b'h.symm))
  subst b'
  have down : b.height < a.height := by rw [bh, ah]; exact order.east v.east v.eastKind
  have up : b.height < c.height := by rw [b'h, ch]; exact order.west v.west v.westKind
  have distinct : a.height ≠ c.height := by
    intro equal
    have equalRuns := congrArg Fin.val (injective (ah.symm.trans (equal.trans ch)))
    have eStep := turn_run_step v.east v.east_turn
    have wStep := turn_run_step v.west v.west_turn
    rw [middleRun] at eStep
    omega
  have invalid (k : Fin w.length) (ray : (w.get k).switchWalls = true)
      (blocked : ∀ j : Fin w.length, v.east < j → j < v.west →
        j.val % 2 = k.val % 2 → w.get j ≠ w.get k)
      (r : Run) (rMem : r ∈ drawWord x height) (level : r.height = height (gapRun w k.castSucc))
      (follows : ∀ m ∈ r.marks, m ∈ b.marks) : False := by
    obtain ⟨color, reads⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay k).symm.trans ray)
    have onRun := marked_on_run order injective rMem k reads level
    obtain ⟨j, _, afterEast, beforeWest, _, aligned⟩ :=
      mark_between_turns order injective (List.of_mem_zip wPair).1
        v.east_turn v.west_turn bh b'h (follows _ onRun)
    have agree := RayStationStack.aligned_agree order injective stations checked ray
      (v.middleRays j afterEast beforeWest) (congrArg Prod.fst aligned)
    exact blocked j afterEast beforeWest agree.2.symm agree.1.symm
  rcases lower_outer_marks_in_middle checked ePair wPair down up distinct with left | right
  · have level : a.height = height (gapRun w v.left.castSucc) := by
      rw [ah, ← v.left_col, ray_same_run v.left v.leftRay]
    exact invalid v.left v.leftRay v.noLeft a (List.of_mem_zip ePair).1 level left
  · have level : c.height = height (gapRun w v.right.castSucc) := by rw [ch, v.right_col]
    exact invalid v.right v.rightRay v.noRight c (List.mem_of_mem_tail (List.of_mem_zip wPair).2) level right

end MarkedValley

/-- The cached solver rejects valleys with no match for either bounding
ray, even if the valley occurs inside a longer word. -/
theorem ValleyWithoutAlignedRays.solveWordCached_eq_false {w : List Junction}
    (bad : ValleyWithoutAlignedRays w) : solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨v⟩ := bad
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  exact v.no_checked order injective stations checked

/-- A factor consisting of a ray, E, an all-ray word, W, and a ray is
obstructed when neither bounding ray matches an interior letter on its side. -/
theorem ValleyWithoutAlignedRays.of_factor {w : List Junction} {left right : Junction}
    {middle : List Junction} (leftRay : left.switchWalls = true) (rightRay : right.switchWalls = true)
    (middleRays : ∀ j : Fin middle.length, (middle.get j).switchWalls = true)
    (noLeft : ∀ j : Fin middle.length, j.val % 2 = 0 → middle.get j ≠ left)
    (noRight : ∀ j : Fin middle.length, j.val % 2 = (middle.length + 3) % 2 → middle.get j ≠ right)
    (factor : (left :: .east :: (middle ++ [.west, right])) <:+: w) :
    ValleyWithoutAlignedRays w := by
  let core := left :: Junction.east :: (middle ++ [.west, right])
  obtain ⟨offset, bound, reads⟩ := List.infix_iff_getElem?.mp factor
  have length : core.length = middle.length + 4 := by simp [core]
  change core.length + offset ≤ w.length at bound
  have read (j : Nat) (within : j < core.length) : w[offset + j]'(by omega) = core[j] := by
    have eq := reads j within
    rw [Nat.add_comm j offset, List.getElem?_eq_getElem (by omega)] at eq
    exact Option.some.inj eq
  let l : Fin w.length := ⟨offset, by omega⟩
  let e : Fin w.length := ⟨offset + 1, by omega⟩
  let u : Fin w.length := ⟨offset + (middle.length + 2), by omega⟩
  let r : Fin w.length := ⟨offset + (middle.length + 3), by omega⟩
  have between (j : Fin w.length) (after : e < j) (before : j < u) :
      ∃ i : Fin middle.length, j.val = offset + 2 + i.val ∧ w.get j = middle.get i := by
    have lo : offset + 1 < j.val := after
    have hi : j.val < offset + (middle.length + 2) := before
    let i : Fin middle.length := ⟨j.val - (offset + 2), by omega⟩
    have loc : j.val = offset + 2 + i.val := by dsimp [i]; omega
    refine ⟨i, loc, ?_⟩
    have letter := read (2 + i.val) (by have := i.isLt; omega)
    have coreAt : core[2 + i.val]'(by have := i.isLt; omega) = middle[i.val] := by
      have lt := i.isLt
      simp only [core, Nat.add_comm 2 i.val, List.getElem_cons_succ]
      exact List.getElem_append_left lt
    rw [coreAt] at letter
    have index : offset + (2 + i.val) = j.val := by omega
    simpa only [List.get_eq_getElem, index] using letter
  refine ⟨⟨l, e, u, r, rfl, by change offset + 1 < offset + (middle.length + 2); omega,
    by change offset + (middle.length + 2) + 1 = offset + (middle.length + 3); omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have letter : w.get l = left := by simpa [core, l] using read 0 (by omega)
    exact (congrArg Junction.switchWalls letter).trans leftRay
  · have letter : w.get r = right := by
      have eq := read (middle.length + 3) (by omega)
      simpa [core, r, List.getElem_append_right, show middle.length + 1 - middle.length = 1 by omega] using eq
    exact (congrArg Junction.switchWalls letter).trans rightRay
  · simpa [core, e] using read 1 (by omega)
  · simpa [core, u, List.getElem_append_right] using read (middle.length + 2) (by omega)
  · intro j after before
    obtain ⟨i, _, eq⟩ := between j after before
    rw [eq]
    exact middleRays i
  · intro j after before parity equal
    obtain ⟨i, loc, eq⟩ := between j after before
    have iEven : i.val % 2 = 0 := by change j.val % 2 = offset % 2 at parity; omega
    have leftLabel : w.get l = left := by simpa [core, l] using read 0 (by omega)
    exact noLeft i iEven (eq.symm.trans (equal.trans leftLabel))
  · intro j after before parity equal
    obtain ⟨i, loc, eq⟩ := between j after before
    have iParity : i.val % 2 = (middle.length + 3) % 2 := by
      change j.val % 2 = (offset + (middle.length + 3)) % 2 at parity
      omega
    have rightLabel : w.get r = right := by
      have found := read (middle.length + 3) (by omega)
      simpa [core, r, List.getElem_append_right, show middle.length + 1 - middle.length = 1 by omega] using found
    exact noRight i iParity (eq.symm.trans (equal.trans rightLabel))

private structure ExtendedValleyAt {n : Nat} (word : Fin n → Junction) where
  left : Fin n
  east : Fin n
  middle : Fin n
  west : Fin n
  next : Fin n
  right : Fin n
  leftNext : left.val + 1 = east.val
  eastNext : east.val + 1 = middle.val
  middleNext : middle.val + 1 = west.val
  westNext : west.val + 1 = next.val
  nextRight : next.val + 1 = right.val
  leftRay : (word left).switchWalls = true
  eastKind : word east = .east
  middleRay : (word middle).switchWalls = true
  westKind : word west = .west
  nextKind : (word next).switchWalls = true ∨ word next = .east
  rightRay : (word right).switchWalls = true

/-- A ray, E, a ray of the opposite label, W, a ray or E, and a ray,
occurring in either traversal direction. -/
def ExtendedMismatchedValley (w : List Junction) : Prop :=
  (∃ v : ExtendedValleyAt w.get, w.get v.middle ≠ w.get v.left) ∨
    ∃ v : ExtendedValleyAt (reverseWord w).get, (reverseWord w).get v.middle ≠ (reverseWord w).get v.left

namespace ExtendedValleyAt

variable {n : Nat} {word : Fin n → Junction} (v : ExtendedValleyAt word)

private theorem left_col : v.left.succ = v.east.castSucc := Fin.ext v.leftNext
private theorem east_col : v.east.succ = v.middle.castSucc := Fin.ext v.eastNext
private theorem middle_col : v.middle.succ = v.west.castSucc := Fin.ext v.middleNext
private theorem west_col : v.west.succ = v.next.castSucc := Fin.ext v.westNext
private theorem next_col : v.next.succ = v.right.castSucc := Fin.ext v.nextRight
private theorem east_turn : (word v.east).switchWalls = false := by rw [v.eastKind]; rfl
private theorem west_turn : (word v.west).switchWalls = false := by rw [v.westKind]; rfl

include v in
private theorem impossible_if_middle_inside (first : Bool) (layout : TunnelWallOrder first word)
    (bInP : InsideTunnel (wallInterval layout.wallRank v.middle.succ)
      (wallInterval layout.wallRank v.east.castSucc)) : False := by
  let t := wallInterval layout.wallRank
  let p := t v.east.castSucc
  let a := t v.middle.castSucc
  let b := t v.middle.succ
  let q := t v.next.castSucc
  let c := t v.next.succ
  have leq := v.leftNext
  have em := v.eastNext
  have mw := v.middleNext
  have wk := v.westNext
  have kr := v.nextRight
  have westNotEast : Junction.west ≠ .east := by decide
  have eastInside : InsideTunnel a p := by
    simpa only [turnInner, turnOuter, v.eastKind, ite_true, v.east_col] using
      layout.turn_inner_inside v.east v.east_turn
  have westInside : InsideTunnel b q := by
    simpa only [turnInner, turnOuter, v.westKind, westNotEast, ite_false, ← v.middle_col, v.west_col] using
      layout.turn_inner_inside v.west v.west_turn
  have separateAB : BelowTunnel a b ∨ BelowTunnel b a := by
    have step := ray_tunnel_direction v.middleRay (layout.step v.middle)
    split at step
    · exact Or.inl step
    · exact Or.inr step
  have aOrdered : a.1 < a.2 := layout.ordered _
  have bOrdered : b.1 < b.2 := layout.ordered _
  have pq : InsideTunnel p q ∨ InsideTunnel q p := by
    have different : v.east.castSucc ≠ v.next.castSucc := by
      intro eq
      have same := congrArg Fin.val eq
      change v.east.val = v.next.val at same
      omega
    exact LaminarTunnels.containers_comparable (layout.laminar different) bOrdered.le bInP westInside
  have eastWestNe : v.east ≠ v.west := by
    intro eq
    have same := congrArg Fin.val eq
    omega
  have eastWestSide : v.east.val % 2 = v.west.val % 2 := by omega
  have qInP : InsideTunnel q p := by
    refine pq.resolve_left fun pInQ => ?_
    have aInQ : InsideTunnel a q := ⟨pInQ.1.trans eastInside.1, eastInside.2.trans pInQ.2⟩
    have links := layout.same_side_turns_force_inside eastWestNe.symm eastWestSide.symm v.west_turn v.east_turn
    simp only [turnInner, turnOuter, v.eastKind, v.westKind, westNotEast, ite_false, ite_true,
      v.east_col, ← v.middle_col, v.west_col] at links
    have impossible : InsideTunnel b a := links pInQ bInP
    simp only [InsideTunnel, BelowTunnel] at impossible separateAB
    omega
  have aNotInQ : ¬ InsideTunnel a q := by
    intro inside
    have links := layout.same_side_turns_force_inside eastWestNe eastWestSide v.east_turn v.west_turn
    simp only [turnInner, turnOuter, v.eastKind, v.westKind, westNotEast, ite_false, ite_true,
      v.east_col, ← v.middle_col, v.west_col] at links
    have impossible : InsideTunnel a b := links qInP inside
    simp only [InsideTunnel, BelowTunnel] at impossible separateAB
    omega
  rcases v.nextKind with rayNext | eastNext
  · have different : v.next ≠ v.middle := by
      intro eq
      have same := congrArg Fin.val eq
      omega
    have parity : v.next.val % 2 = v.middle.val % 2 := by omega
    have paired := ray_interiors_iff_of_noncrossing different parity rayNext layout.ordered layout.laminar
      (layout.step v.next) (layout.links _ _ different parity)
    have aInC : InsideTunnel a c := (paired.mpr (Or.inl westInside)).resolve_left aNotInQ
    have cInP : InsideTunnel c p := by
      have distinct : v.east.castSucc ≠ v.next.succ := by
        intro eq
        have same := congrArg Fin.val eq
        change v.east.val = v.next.val + 1 at same
        omega
      have possible := LaminarTunnels.containers_comparable (layout.laminar distinct) aOrdered.le eastInside aInC
      refine possible.resolve_left fun pInC => ?_
      have qInC : InsideTunnel q c := ⟨pInC.1.trans qInP.1, qInP.2.trans pInC.2⟩
      have choices : BelowTunnel q c ∨ BelowTunnel c q := by
        have step := ray_tunnel_direction rayNext (layout.step v.next)
        split at step
        · exact Or.inl step
        · exact Or.inr step
      have orderedQ : q.1 < q.2 := layout.ordered _
      simp only [InsideTunnel, BelowTunnel] at qInC choices
      omega
    have distinct : v.east ≠ v.right := by
      intro eq
      have same := congrArg Fin.val eq
      omega
    have side : v.east.val % 2 = v.right.val % 2 := by omega
    have bad := TunnelForest.turn_ray_forbids_intermediate layout distinct side
      v.east_turn v.rightRay (g := v.next.succ) (Or.inl v.next_col)
    simp only [turnInner, turnOuter, v.eastKind, ite_true, v.east_col] at bad
    exact bad cInP aInC
  · have turnNext : (word v.next).switchWalls = false := by rw [eastNext]; rfl
    have different : v.next ≠ v.middle := by
      intro eq
      have same := congrArg Fin.val eq
      omega
    have parity : v.next.val % 2 = v.middle.val % 2 := by omega
    have regions := TunnelForest.turn_ray_regions layout different parity turnNext v.middleRay
    simp only [turnInner, turnOuter, eastNext, ite_true] at regions
    have bInC : InsideTunnel b c := by
      rcases regions with outside | bands
      · exact outside.2.resolve_left (fun no => no westInside)
      · exact (aNotInQ bands.1).elim
    have distinct : v.right ≠ v.west := by
      intro eq
      have same := congrArg Fin.val eq
      omega
    have side : v.right.val % 2 = v.west.val % 2 := by omega
    have force := layout.same_side_ray_turn_force_inside distinct side v.rightRay v.west_turn
      (g := v.next.succ) (Or.inl v.next_col)
    simp only [turnOuter, turnInner, v.westKind, westNotEast, ite_false, ← v.middle_col, v.west_col] at force
    have cInQ : InsideTunnel c q := by
      simpa only [turnInner, turnOuter, eastNext, ite_true] using layout.turn_inner_inside v.next turnNext
    exact Nat.lt_asymm (force bInC).1 cInQ.1

private theorem impossible (first : Bool) (layout : TunnelWallOrder first word)
    (mismatch : word v.middle ≠ word v.left) : False := by
  let t := wallInterval layout.wallRank
  let p := t v.east.castSucc
  let b := t v.middle.succ
  have eastInside : InsideTunnel (t v.middle.castSucc) p := by
    simpa only [turnInner, turnOuter, v.eastKind, ite_true, v.east_col] using
      layout.turn_inner_inside v.east v.east_turn
  have leq := v.leftNext
  have em := v.eastNext
  have bInP : InsideTunnel b p := by
    have phase : tunnelPhase first word v.middle.castSucc = !tunnelPhase first word v.left.castSucc := by
      rw [← v.east_col, tunnelPhase_succ, v.east_turn, Bool.xor_false,
        ← v.left_col, tunnelPhase_succ, v.leftRay, Bool.xor_true]
    have differs : v.left ≠ v.middle := fun eq => by have same := congrArg Fin.val eq; omega
    have sameSide : v.left.val % 2 = v.middle.val % 2 := by omega
    have direction := opposite_labels_and_phases (phase := tunnelPhase first word v.left.castSucc)
      v.leftRay v.middleRay mismatch
    rw [← phase] at direction
    have remains := ray_stays_in_second_tunnel layout differs sameSide v.leftRay v.middleRay direction
      (by simpa only [v.left_col] using eastInside)
    simpa only [v.left_col] using remains
  exact v.impossible_if_middle_inside first layout bInP

private def reverseWithRay (before : Fin n) (next : before.val + 1 = v.left.val)
    (beforeRay : (word before).switchWalls = true) (nextRay : (word v.next).switchWalls = true) :
    ExtendedValleyAt (fun j : Fin n => (word j.rev).reverseTurn) where
  left := v.next.rev
  east := v.west.rev
  middle := v.middle.rev
  west := v.east.rev
  next := v.left.rev
  right := before.rev
  leftNext := by have := v.westNext; simp only [Fin.val_rev]; have := v.next.isLt; omega
  eastNext := by have := v.middleNext; simp only [Fin.val_rev]; have := v.west.isLt; omega
  middleNext := by have := v.eastNext; simp only [Fin.val_rev]; have := v.middle.isLt; omega
  westNext := by have := v.leftNext; simp only [Fin.val_rev]; have := v.east.isLt; omega
  nextRight := by simp only [Fin.val_rev]; have := v.left.isLt; omega
  leftRay := by simpa using nextRay
  eastKind := by simp [v.westKind, Junction.reverseTurn]
  middleRay := by simpa using v.middleRay
  westKind := by simp [v.eastKind, Junction.reverseTurn]
  nextKind := Or.inl (by simpa using v.leftRay)
  rightRay := by simpa using beforeRay

set_option maxHeartbeats 800000 in
/-- If both outer runs have another ray, trying either nesting
orientation forces a crossing. -/
private theorem impossible_with_rays_at_both_ends (first : Bool) (layout : TunnelWallOrder first word)
    (before : Fin n) (beforeNext : before.val + 1 = v.left.val)
    (beforeRay : (word before).switchWalls = true) (nextRay : (word v.next).switchWalls = true) : False := by
  let t := wallInterval layout.wallRank
  let outerL := t v.east.castSucc
  let outerR := t v.next.castSucc
  let insideL := t v.middle.castSucc
  let insideR := t v.middle.succ
  let extraL := t v.left.castSucc
  let extraR := t v.next.succ
  have le := v.leftNext
  have em := v.eastNext
  have mw := v.middleNext
  have wn := v.westNext
  have nr := v.nextRight
  have east : InsideTunnel insideL outerL := by
    simpa only [turnInner, turnOuter, v.eastKind, ite_true, v.east_col] using
      layout.turn_inner_inside v.east v.east_turn
  have west : InsideTunnel insideR outerR := by
    simpa only [turnInner, turnOuter, v.westKind, show Junction.west ≠ .east by decide,
      ite_false, ← v.middle_col, v.west_col] using layout.turn_inner_inside v.west v.west_turn
  have leftNe : v.left ≠ v.middle := fun eq => by have := congrArg Fin.val eq; omega
  have rightNe : v.next ≠ v.middle := fun eq => by have := congrArg Fin.val eq; omega
  have leftSide : v.left.val % 2 = v.middle.val % 2 := by omega
  have rightSide : v.next.val % 2 = v.middle.val % 2 := by omega
  have leftPair := ray_interiors_iff_of_noncrossing leftNe leftSide v.leftRay
    layout.ordered layout.laminar (layout.step v.left) (layout.links _ _ leftNe leftSide)
  have rightPair := ray_interiors_iff_of_noncrossing rightNe rightSide nextRay
    layout.ordered layout.laminar (layout.step v.next) (layout.links _ _ rightNe rightSide)
  have leftAdjacent : InsideTunnel insideL (t v.left.succ) := by
    rw [v.left_col]
    exact east
  have rightOptions : InsideTunnel insideR extraL ∨ InsideTunnel insideR outerL := by
    simpa only [v.left_col] using leftPair.mp (Or.inr leftAdjacent)
  rcases rightOptions with inExtraL | inOuterL
  swap
  · exact v.impossible_if_middle_inside first layout inOuterL
  rcases rightPair.mpr (Or.inl west) with inOuterR | inExtraR
  · let backwards := v.reverseWithRay before beforeNext beforeRay nextRay
    apply backwards.impossible_if_middle_inside _ layout.reverse
    simpa only [backwards, reverseWithRay, TunnelWallOrder.reverse, wallInterval, ← Fin.rev_castSucc,
      ← Fin.rev_succ, Fin.rev_rev, v.west_col] using inOuterR
  have rDistinct : v.east.castSucc ≠ v.next.succ := by
    intro eq
    have h := congrArg Fin.val eq
    change v.east.val = v.next.val + 1 at h
    omega
  have lDistinct : v.west.succ ≠ v.left.castSucc := by
    intro eq
    have h := congrArg Fin.val eq
    change v.west.val + 1 = v.left.val at h
    omega
  have leftEnclosed : InsideTunnel outerL extraR := by
    rcases LaminarTunnels.containers_comparable (layout.laminar rDistinct)
      (layout.ordered v.middle.castSucc).le east inExtraR with inside | outside
    · exact inside
    · have ne : v.east ≠ v.right := fun eq => by have := congrArg Fin.val eq; omega
      have side : v.east.val % 2 = v.right.val % 2 := by omega
      have forbid' := TunnelForest.turn_ray_forbids_intermediate layout ne side
        v.east_turn v.rightRay (g := v.next.succ) (Or.inl v.next_col)
      have forbid : InsideTunnel extraR outerL → InsideTunnel insideL extraR → False := by
        simpa only [turnInner, turnOuter, v.eastKind, ite_true, v.east_col] using forbid'
      exact (forbid outside inExtraR).elim
  have rightEnclosed : InsideTunnel outerR extraL := by
    have laminar := layout.laminar lDistinct
    rw [v.west_col] at laminar
    rcases LaminarTunnels.containers_comparable laminar (layout.ordered v.middle.succ).le west inExtraL with inside | outside
    · exact inside
    · have ne : v.west ≠ before := fun eq => by have := congrArg Fin.val eq; omega
      have side : v.west.val % 2 = before.val % 2 := by omega
      have port : v.left.castSucc = before.succ := Fin.ext beforeNext.symm
      have forbid' := TunnelForest.turn_ray_forbids_intermediate layout ne side
        v.west_turn beforeRay (g := v.left.castSucc) (Or.inr port)
      have forbid : InsideTunnel extraL outerR → InsideTunnel insideR extraL → False := by
        simpa only [turnOuter, turnInner, v.westKind, show Junction.west ≠ .east by decide,
          ite_false, ← v.middle_col, v.west_col] using forbid'
      exact (forbid outside inExtraL).elim
  have different : v.next ≠ v.left := fun eq => by have := congrArg Fin.val eq; omega
  have sameSide : v.next.val % 2 = v.left.val % 2 := by omega
  have paired := ray_interiors_iff_of_noncrossing different sameSide nextRay
    layout.ordered layout.laminar (layout.step v.next) (layout.links _ _ different sameSide)
  have extraOptions : InsideTunnel extraL outerR ∨ InsideTunnel extraL extraR := by
    apply paired.mpr
    exact Or.inr (show InsideTunnel (t v.left.succ) extraR from v.left_col.symm ▸ leftEnclosed)
  have orderQ := layout.ordered v.next.castSucc
  have orderExtra := layout.ordered v.left.castSucc
  have rightApart : BelowTunnel outerR extraR ∨ BelowTunnel extraR outerR :=
    ray_tunnel_direction nextRay (layout.step v.next) |> fun cmp => by split at cmp <;> tauto
  rcases extraOptions with inside | outside
  · exact Nat.lt_asymm inside.1 rightEnclosed.1
  · have cycle : InsideTunnel outerR extraR :=
      ⟨outside.1.trans rightEnclosed.1, rightEnclosed.2.trans outside.2⟩
    rcases rightApart with below | above
    · exact Nat.lt_asymm (cycle.1.trans orderQ) below
    · exact Nat.lt_asymm (orderQ.trans cycle.2) above


end ExtendedValleyAt

/-- The extended mismatched valley cannot occur in a static flat fold. -/
theorem ExtendedMismatchedValley.not_flatFoldable {w : List Junction} (bad : ExtendedMismatchedValley w)
    (first : Bool) : ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  have reject (u : List Junction) (bad : ∃ v : ExtendedValleyAt u.get, u.get v.middle ≠ u.get v.left) :
      ¬ FlatFoldable (Assignment.fromJunctions first u.get) := by
    obtain ⟨v, mismatch⟩ := bad
    rw [flatFoldable_iff_tunnelWallOrder]
    rintro ⟨layout⟩
    exact v.impossible first layout mismatch
  exact bad.elim (reject w) (fun rev folded => reject (reverseWord w) rev
    ((flatFoldable_iff_reverseWord first w).mp folded))

namespace ExtendedValleyAt

open RayDiagram

private theorem no_checked_of_left_ray_obstruction {w : List Junction} (v : ExtendedValleyAt w.get)
    (bad : ∃ j : Fin w.length, (w.get j).switchWalls = true ∧
      gapRun w j.castSucc = gapRun w v.left.castSucc ∧
      ¬ (w.get j = w.get v.middle ∧ j.val % 2 = v.middle.val % 2))
    {x : WordPoint w → Nat} {height : RunIndex w → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) : False := by
  let runs := drawWord x height
  have leq := v.leftNext
  have em := v.eastNext
  have mw := v.middleNext
  have wk := v.westNext
  have kr := v.nextRight
  obtain ⟨⟨a, b⟩, ePair, ah, bh, _⟩ := turn_pair_at_station order stations v.east v.east_turn
  obtain ⟨⟨b', c⟩, wPair, b'h, ch, _⟩ := turn_pair_at_station order stations v.west v.west_turn
  have middleRun : gapRun w v.east.succ = gapRun w v.west.castSucc := by
    rw [v.east_col, ← v.middle_col, ray_same_run v.middle v.middleRay]
  have sameB := drawWord_run_eq_of_height injective
    (List.mem_of_mem_tail (List.of_mem_zip ePair).2) (List.of_mem_zip wPair).1
    (bh.trans ((congrArg height middleRun).trans b'h.symm))
  subst b'
  have down : b.height < a.height := by rw [bh, ah]; exact order.east v.east v.eastKind
  have up : b.height < c.height := by rw [b'h, ch]; exact order.west v.west v.westKind
  have distinctAC : a.height ≠ c.height := by
    intro equal
    have equalRuns := congrArg Fin.val (injective (ah.symm.trans (equal.trans ch)))
    have eStep := turn_run_step v.east v.east_turn
    have wStep := turn_run_step v.west v.west_turn
    rw [middleRun] at eStep
    omega
  have invalid (j : Fin w.length) (ray : (w.get j).switchWalls = true)
      (notAligned : ¬ (w.get j = w.get v.middle ∧ j.val % 2 = v.middle.val % 2))
      (color : RayMatching.Ray) : (x (markerPoint j), color) ∉ b.marks := by
    intro marked
    obtain ⟨k, _, lo, hi, _, atK⟩ := mark_between_turns order injective (List.of_mem_zip wPair).1
      v.east_turn v.west_turn bh b'h marked
    have same : k = v.middle := Fin.ext (by omega)
    subst k
    exact notAligned (RayStationStack.aligned_agree order injective stations checked ray v.middleRay
      (congrArg Prod.fst atK))
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have reject (j : Fin w.length) (ray : (w.get j).switchWalls = true)
      (notAligned : ¬ (w.get j = w.get v.middle ∧ j.val % 2 = v.middle.val % 2))
      (r : Run) (rMem : r ∈ runs) (level : r.height = height (gapRun w j.castSucc))
      (higher : b.height < r.height) (span : b.left ≤ r.left ∧ r.right ≤ b.right) : False := by
    obtain ⟨color, reads⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
    have onRun := marked_on_run order injective rMem j reads level
    have ⟨lo, hi⟩ := r.mark_inside (List.all_eq_true.mp (ordered_of_check checked) r rMem) onRun
    exact invalid j ray notAligned color (match_of_matchingRays matched rMem (List.of_mem_zip wPair).1
      onRun higher (by simp [Run.covers, span.1.trans lo.le, hi.le.trans span.2]))
  have ab := joins_of_check checked ePair
  have bc := joins_of_check checked wPair
  have rightNotAligned : ¬ (w.get v.right = w.get v.middle ∧ v.right.val % 2 = v.middle.val % 2) := by
    rintro ⟨_, parity⟩
    omega
  obtain ⟨spanA, spanC⟩ := outer_span_inside_middle ab bc
  rcases lt_or_gt_of_ne distinctAC with aLow | cLow
  · have span := spanA (List.of_mem_zip ePair).1
      (by simpa [min_eq_left up.le, max_eq_right up.le] using ⟨down, aLow⟩)
    obtain ⟨j, ray, run, blocked⟩ := bad
    apply reject j ray blocked a (List.of_mem_zip ePair).1 ?_ down span
    rw [run, ah, ← v.left_col, ray_same_run v.left v.leftRay]
  · have cMem := List.mem_of_mem_tail (List.of_mem_zip wPair).2
    have cInside := spanC cMem
      (by simpa [min_eq_right down.le, max_eq_left down.le] using ⟨up, cLow⟩)
    rcases v.nextKind with rayNext | eastNext
    · apply reject v.right v.rightRay rightNotAligned c cMem ?_ up cInside
      rw [ch, v.west_col, ray_same_run v.next rayNext, v.next_col]
    · have turnNext : (w.get v.next).switchWalls = false := by rw [eastNext]; rfl
      obtain ⟨⟨c', d⟩, nextPair, c'h, dh, _⟩ := turn_pair_at_station order stations v.next turnNext
      have sameC := drawWord_run_eq_of_height injective cMem (List.of_mem_zip nextPair).1
        (ch.trans ((congrArg (fun g => height (gapRun w g)) v.west_col).trans c'h.symm))
      subst c'
      have cd := joins_of_check checked nextPair
      have lastDown : d.height < c.height := by rw [dh, c'h]; exact order.east v.next eastNext
      have distinctBD : b.height ≠ d.height := by
        intro equal
        have equalRuns := congrArg Fin.val (injective (b'h.symm.trans (equal.trans dh)))
        have wStep := turn_run_step v.west v.west_turn
        have kStep := turn_run_step v.next turnNext
        rw [v.west_col] at wStep
        omega
      rcases lt_or_gt_of_ne distinctBD with above | below
      · have dMem := List.mem_of_mem_tail (List.of_mem_zip nextPair).2
        have spanD := (outer_span_inside_middle bc cd).2 dMem
          (by simpa [min_eq_left up.le, max_eq_right up.le] using ⟨above, lastDown⟩)
        apply reject v.right v.rightRay rightNotAligned d dMem ?_ above
          ⟨cInside.1.trans spanD.1, spanD.2.trans cInside.2⟩
        rw [dh, v.next_col]
      · have clear := avoids_connector_of_between cd (List.of_mem_zip wPair).1
          (by simpa [min_eq_right lastDown.le, max_eq_left lastDown.le] using ⟨below, up⟩)
        exact clear ⟨cInside.1.trans (min_le_right _ _), (le_max_right _ _).trans cInside.2⟩

end ExtendedValleyAt

/-- The cached solver rejects an extended mismatched valley in either
traversal direction. -/
theorem ExtendedMismatchedValley.solveWordCached_eq_false {w : List Junction}
    (bad : ExtendedMismatchedValley w) : solveWordCached w = false := by
  have reject (u : List Junction) (bad : ∃ v : ExtendedValleyAt u.get, u.get v.middle ≠ u.get v.left) : solveWordCached u = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    obtain ⟨v, mismatch⟩ := bad
    obtain ⟨x, height, order, injective, stations, checked⟩ :=
      (AcceptedGap.solveWordCached_iff_indexed_diagram u).mp accepted
    exact v.no_checked_of_left_ray_obstruction
      ⟨v.left, v.leftRay, rfl, fun same => mismatch same.1.symm⟩ order injective stations checked
  rcases bad with forward | backward
  · exact reject w forward
  · rw [← solveWordCached_reverseWord w]
    exact reject (reverseWord w) backward

/-- An occurrence of the six-junction extension is obstructed. The
right endpoint and the preceding ray, if present, can have either label. -/
theorem ExtendedMismatchedValley.of_factor {w : List Junction}
    {left middle next right : Junction}
    (leftRay : left.switchWalls = true) (middleRay : middle.switchWalls = true)
    (mismatch : middle ≠ left) (nextKind : next.switchWalls = true ∨ next = .east)
    (rightRay : right.switchWalls = true) (factor : [left, .east, middle, .west, next, right] <:+: w) :
    ExtendedMismatchedValley w := by
  obtain ⟨i, enough, read⟩ := List.infix_iff_getElem?.mp factor
  have bound : i + 5 < w.length := by simp only [List.length_cons, List.length_nil] at enough; omega
  have letter (k : Nat) (within : k < 6) :
      w[i + k]'(by omega) = ([left, .east, middle, .west, next, right] : List Junction)[k] := by
    have eq := read k (by exact within)
    rw [Nat.add_comm k i, List.getElem?_eq_getElem (by omega)] at eq
    exact Option.some.inj eq
  refine Or.inl ⟨⟨⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩,
    ⟨i + 3, by omega⟩, ⟨i + 4, by omega⟩, ⟨i + 5, bound⟩, rfl, rfl, rfl, rfl, rfl,
    ?_, letter 1 (by decide), ?_, letter 3 (by decide), ?_, ?_⟩, ?_⟩
  · exact (congrArg Junction.switchWalls (letter 0 (by decide))).trans leftRay
  · exact (congrArg Junction.switchWalls (letter 2 (by decide))).trans middleRay
  · change w[i + 4].switchWalls = true ∨ w[i + 4] = .east
    rw [letter 4 (by decide)]
    exact nextKind
  · exact (congrArg Junction.switchWalls (letter 5 (by decide))).trans rightRay

  · intro eq
    exact mismatch ((letter 2 (by decide)).symm.trans (eq.trans (letter 0 (by decide))))

private theorem extended_valley_with_two_rays_on_each_end {w : List Junction}
    {before left middle next right : Junction}
    (beforeRay : before.switchWalls = true) (leftRay : left.switchWalls = true)
    (middleRay : middle.switchWalls = true) (nextRay : next.switchWalls = true) (rightRay : right.switchWalls = true)
    (factor : [before, left, .east, middle, .west, next, right] <:+: w) :
    ∃ (v : ExtendedValleyAt w.get) (j : Fin w.length),
      j.val + 1 = v.left.val ∧ (w.get j).switchWalls = true ∧ (w.get v.next).switchWalls = true := by
  obtain ⟨i, enough, read⟩ := List.infix_iff_getElem?.mp factor
  have bound : i + 6 < w.length := by simp only [List.length_cons, List.length_nil] at enough; omega
  let atIndex (k : Nat) (small : k ≤ 6) : Fin w.length := ⟨i + k, by omega⟩
  have letter (k : Fin 7) :
      w.get (atIndex k.val (by have := k.isLt; omega)) =
        ([before, left, .east, middle, .west, next, right] : List Junction).get k := by
    have found := read k.val k.isLt
    rw [Nat.add_comm k.val i, List.getElem?_eq_getElem (by have := k.isLt; omega)] at found
    exact Option.some.inj found
  have rayBefore : (w.get (atIndex 0 (by decide))).switchWalls = true :=
    (congrArg Junction.switchWalls (letter 0)).trans beforeRay
  have rayNext : (w.get (atIndex 5 (by decide))).switchWalls = true :=
    (congrArg Junction.switchWalls (letter 5)).trans nextRay
  refine ⟨{
    left := atIndex 1 (by decide)
    east := atIndex 2 (by decide)
    middle := atIndex 3 (by decide)
    west := atIndex 4 (by decide)
    next := atIndex 5 (by decide)
    right := atIndex 6 (by decide)
    leftNext := rfl
    eastNext := rfl
    middleNext := rfl
    westNext := rfl
    nextRight := rfl
    leftRay := (congrArg Junction.switchWalls (letter 1)).trans leftRay
    eastKind := letter 2
    middleRay := (congrArg Junction.switchWalls (letter 3)).trans middleRay
    westKind := letter 4
    nextKind := Or.inl rayNext
    rightRay := (congrArg Junction.switchWalls (letter 6)).trans rightRay
  }, atIndex 0 (by decide), rfl, rayBefore, rayNext⟩

/-- A one-ray valley with two consecutive rays at each outer end
is impossible in both the ray diagram and the static stack. -/
theorem reject_single_ray_valley_with_two_rays_on_each_end {w : List Junction}
    {before left middle next right : Junction}
    (beforeRay : before.switchWalls = true) (leftRay : left.switchWalls = true)
    (middleRay : middle.switchWalls = true) (nextRay : next.switchWalls = true) (rightRay : right.switchWalls = true)
    (factor : [before, left, .east, middle, .west, next, right] <:+: w) :
    solveWordCached w = false ∧ ∀ first, ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨v, j, next, ray, laterRay⟩ := extended_valley_with_two_rays_on_each_end
    beforeRay leftRay middleRay nextRay rightRay factor
  constructor
  · apply Bool.eq_false_iff.mpr
    intro accepted
    obtain ⟨x, height, order, injective, stations, checked⟩ :=
      (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
    have before : j.succ = v.left.castSucc := Fin.ext next
    refine v.no_checked_of_left_ray_obstruction ⟨j, ray, ?_, ?_⟩ order injective stations checked
    · rw [← before, ray_same_run j ray]
    · have le := v.leftNext
      have em := v.eastNext
      rintro ⟨_, parity⟩
      omega
  · intro first
    rw [flatFoldable_iff_tunnelWallOrder]
    rintro ⟨layout⟩
    exact v.impossible_with_rays_at_both_ends first layout j next ray laterRay

/-- A one-ray E/W valley with at least two rays on each outer run. -/
def SingleRayValleyWithTwoRaysEachEnd (w : List Junction) : Prop :=
  ∃ before left middle next right : Junction,
    before.switchWalls = true ∧ left.switchWalls = true ∧ middle.switchWalls = true ∧
      next.switchWalls = true ∧ right.switchWalls = true ∧
      [before, left, .east, middle, .west, next, right] <:+: w

theorem SingleRayValleyWithTwoRaysEachEnd.not_flatFoldable {w : List Junction}
    (bad : SingleRayValleyWithTwoRaysEachEnd w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨_, _, _, _, _, before, left, middle, next, right, factor⟩ := bad
  exact (reject_single_ray_valley_with_two_rays_on_each_end before left middle next right factor).2 first

theorem SingleRayValleyWithTwoRaysEachEnd.solveWordCached_eq_false {w : List Junction}
    (bad : SingleRayValleyWithTwoRaysEachEnd w) : solveWordCached w = false := by
  obtain ⟨_, _, _, _, _, before, left, middle, next, right, factor⟩ := bad
  exact (reject_single_ray_valley_with_two_rays_on_each_end before left middle next right factor).1

open RayDiagram RayMatching in
private def descendingValleyMarks : List Ray → List Mark
  | [] => []
  | ray :: rest => (3 * (rest.length + 1), ray) :: descendingValleyMarks rest

open RayDiagram RayMatching in
private theorem descendingValleyMarks_bounds (rays : List Ray) :
    ∀ m ∈ descendingValleyMarks rays, 3 ≤ m.1 ∧ m.1 ≤ 3 * rays.length := by
  induction rays with
  | nil => simp [descendingValleyMarks]
  | cons ray rest ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | earlier
    · simp only [List.length_cons]
      omega
    · have bound := ih m earlier
      simp only [List.length_cons]
      omega

open RayDiagram RayMatching in
private theorem descendingValleyMarks_ordered (rays : List Ray) :
    ((descendingValleyMarks rays).map Prod.fst).Pairwise (fun a b => b < a) := by
  induction rays with
  | nil => exact .nil
  | cons ray rest ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x mem
    obtain ⟨m, mm, rfl⟩ := List.mem_map.mp mem
    have bound := (descendingValleyMarks_bounds rest m mm).2
    omega

open RayDiagram RayMatching in
/-- Match the singleton left ray of a valley after a balanced prefix of
its middle run. The matching run covers the prefix, and the last run
can be extended by any suffix of rays. -/
theorem solveWordCached_of_balanced_valley_match
    (label : Ray) (lead middle suffix : List Ray) (balanced : balance lead = 0) :
    solveWordCached
      ([if label = .north then Junction.north else .south, .east] ++
        lead.map (fun ray => if ray = .north then Junction.north else .south) ++
        [if label = .north then Junction.north else .south] ++
        middle.map (fun ray => if ray = .north then Junction.north else .south) ++
        [.west] ++ suffix.map (fun ray => if ray = .north then Junction.north else .south)) = true := by
  let x := 3 * (middle.length + 1)
  let y := x + 3 * (lead.length + 1)
  let shift (m : Mark) : Mark := (x + m.1, m.2)
  let before := (descendingValleyMarks lead).map shift
  let after := descendingValleyMarks middle
  let a : Run := ⟨x - 1, y, 1, [(x, label)]⟩
  let b : Run := ⟨y, 0, 0, before ++ (x, label) :: after⟩
  let c : Run := ⟨0, 1, 2, []⟩
  have xLarge : 3 ≤ x := by dsimp [x]; omega
  have endAfter : x < y := by dsimp [y]; omega
  have aDir : a.forward = true := by simp [a, Run.forward]; omega
  have bDir : b.forward = false := by simp [b, Run.forward]
  have cDir : c.forward = true := rfl
  have above (m : Mark) (mem : m ∈ before) : x < m.1 ∧ m.1 < y := by
    obtain ⟨old, hm, rfl⟩ := List.mem_map.mp mem
    have data := descendingValleyMarks_bounds lead old hm
    dsimp [shift, y]
    omega
  have below (m : Mark) (mem : m ∈ after) : 1 < m.1 ∧ m.1 < x - 1 := by
    have data := descendingValleyMarks_bounds middle m mem
    dsimp [x]
    omega
  have sortedBefore : (before.map Prod.fst).Pairwise (fun a b => b < a) := by
    rw [show before.map Prod.fst = ((descendingValleyMarks lead).map Prod.fst).map (x + ·) by
      simp [before, shift, List.map_map, Function.comp_def]]
    exact (descendingValleyMarks_ordered lead).map _ (by intro a b h; omega)
  have sortedAfter : ((after.map Prod.fst) ++ [0]).Pairwise (fun a b => b < a) := by
    refine List.pairwise_append.mpr ⟨descendingValleyMarks_ordered middle, by simp, ?_⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨m, mm, rfl⟩ := List.mem_map.mp hp
    exact Nat.zero_lt_of_lt (below m mm).1
  have fromMatch (p : Nat) (mem : p ∈ after.map Prod.fst ++ [0]) : p < x := by
    rcases List.mem_append.mp mem with tail | at0
    · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp tail
      have low := (below m mm).2
      omega
    · rw [List.mem_singleton.mp at0]
      omega
  have sorted : b.points.Pairwise (fun a b => b < a) := by
    change (y :: (before ++ (x, label) :: after).map Prod.fst ++ [0]).Pairwise _
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    apply List.pairwise_cons.mpr
    constructor
    · intro p mem
      rcases List.mem_append.mp mem with head | others
      · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp head
        exact (above m mm).2
      · rcases List.mem_cons.mp others with rfl | tail
        · exact endAfter
        · exact (fromMatch p tail).trans endAfter
    · refine List.pairwise_append.mpr ⟨sortedBefore, List.pairwise_cons.mpr ⟨fromMatch, sortedAfter⟩, ?_⟩
      intro p hp q hq
      obtain ⟨m, mm, rfl⟩ := List.mem_map.mp hp
      have upper := (above m mm).1
      rcases List.mem_cons.mp hq with rfl | tail
      · exact upper
      · exact (fromMatch q tail).trans upper
  have adjacent (points : List Nat) (sorted : points.Pairwise (fun a b => b < a)) :
      (points.zip points.tail).all (fun (a,b) => decide (b < a)) = true := by
    induction points with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest =>
        obtain ⟨near, later⟩ := List.pairwise_cons.mp sorted
        simpa [near b List.mem_cons_self] using ih later
  have aOrdered : a.wellOrdered = true := by
    simp [Run.wellOrdered, Run.points, aDir, a, endAfter, show 0 < x by omega]
  have bOrdered : b.wellOrdered = true := by
    simpa only [Run.wellOrdered, bDir, Bool.false_eq_true, ↓reduceIte] using adjacent b.points sorted
  have cOrdered : c.wellOrdered = true := rfl
  have labels : ∀ rays, (descendingValleyMarks rays).map Prod.snd = rays := by
    intro rays
    induction rays with
    | nil => rfl
    | cons ray rays ih => simp [descendingValleyMarks, ih]
  have beforeLabels : before.map Prod.snd = lead := by
    simp [before, shift, List.map_map, Function.comp_def, labels]
  let runs := [a,b,c]
  have aBalance {lo hi : Nat} (seg : (lo, hi) ∈ a.segments) :
      visibleBalance [b] a lo hi = 0 := by
    have choices : (lo, hi) = (x - 1, x) ∨ (lo, hi) = (x, y) := by
      rw [show a.segments = [(x - 1,x), (x,y)] by simp [Run.segments, aDir, Run.points, a]] at seg
      simpa using seg
    have seesBoth {m : Mark} (hm : m ∈ before) : visible [b] b a m.1 = true := by
      have mid := above m hm
      have left : x - 1 ≤ m.1 := by omega
      simp [visible, Run.covers, Run.left, Run.right, a, b,
        Nat.min_eq_left (show x - 1 ≤ y by omega), Nat.max_eq_right (show x - 1 ≤ y by omega),
        left, mid.2.le]
    rcases choices with left | right
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj left
      have empty : (b.marks.filter
          (fun m => x - 1 < m.1 && m.1 < x && visible [b] b a m.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m hm
        rcases List.mem_append.mp hm with head | rest
        · have notLt : ¬ m.1 < x := by have := (above m head).1; omega
          simp [notLt]
        · rcases List.mem_cons.mp rest with rfl | tail
          · simp
          · have notLt : ¬ x - 1 < m.1 := by have := (below m tail).2; omega
            simp [notLt]
      simp only [visibleBalance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      balanceWhere, empty, List.map_nil, balance, Int.add_zero]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj right
      have keep : before.filter (fun m => x < m.1 && m.1 < y && visible [b] b a m.1) = before := by
        apply List.filter_eq_self.mpr
        intro m mem
        have mid := above m mem
        simp [mid.1, mid.2, seesBoth mem]
      have skipRest : ((x, label) :: after).filter
          (fun m => x < m.1 && m.1 < y && visible [b] b a m.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m mem
        rcases List.mem_cons.mp mem with rfl | tail
        · simp
        · have notLt : ¬ x < m.1 := by have := (below m tail).2; omega
          simp [notLt]
      have kept : b.marks.filter (fun m => x < m.1 && m.1 < y && visible [b] b a m.1) = before := by
        change (before ++ (x,label) :: after).filter _ = before
        rw [List.filter_append, keep, skipRest, List.append_nil]
      simpa [visibleBalance, balanceWhere, kept, beforeLabels] using balanced
  have cBalance {lo hi : Nat} (seg : (lo, hi) ∈ c.segments) :
      visibleBalance [a,b] c lo hi = 0 := by
    have pair : (lo, hi) = (0,1) := List.mem_singleton.mp seg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have empty (s : Run) : s.marks.filter (fun m => 0 < m.1 && m.1 < 1 && visible [a,b] s c m.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m _
      by_cases h : 0 < m.1
      · simp [Nat.not_lt_of_ge h]
      · simp [h]
    simp only [visibleBalance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      balanceWhere, empty, List.map_nil, balance, Int.add_zero]
  have conditions : RunConditions runs := by
    apply (RunConditions.iff_checks_against_lower _).mpr
    refine ⟨by simp [runs,a,b,c], ?_⟩
    intro s sm
    rcases List.mem_cons.mp sm with rfl | sm
    · rw [show belowHeight runs a.height = [b] by simp [belowHeight,runs,a,b,c]]
      refine ⟨aOrdered, ?_, fun _ _ seg _ => aBalance seg⟩
      intro m mm t tm _
      have eqM : m = (x,label) := List.mem_singleton.mp mm
      obtain rfl := List.mem_singleton.mp tm
      exact eqM.symm ▸ List.mem_append_right _ List.mem_cons_self
    · rcases List.mem_cons.mp sm with rfl | sm
      · rw [show belowHeight runs b.height = [] by simp [belowHeight,runs,a,b,c]]
        exact ⟨bOrdered, by simp, fun _ _ _ _ => rfl⟩
      · obtain rfl := List.mem_singleton.mp sm
        rw [show belowHeight runs c.height = [a,b] by simp [belowHeight,runs,a,b,c]]
        exact ⟨cOrdered, by simp [c], fun _ _ seg _ => cBalance seg⟩
  have path : RunConnections runs := by
    refine ⟨?_, ?_, ?_⟩
    · simp [runs, stationAbscissas, a, b, c]
      omega
    · intro p q edge
      have edges : runs.zip runs.tail = [(a,b),(b,c)] := rfl
      rw [edges] at edge
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
      rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [joins, aDir, bDir, runs, a, b, c]
      · simp [joins, bDir, cDir, runs, a, b, c, Run.covers, Run.left, Run.right,
          show x - 1 ≠ 0 by omega, show y ≠ 0 by omega]
    · intro s sm m mm
      have miss (p : Nat) (lo : 1 < p) (ne : p ≠ x - 1) (hi : p < y) :
          p ∉ stationAbscissas runs := by
        simp [runs, stationAbscissas, a, b, c]
        omega
      rcases List.mem_cons.mp sm with rfl | sm
      · obtain rfl := List.mem_singleton.mp mm
        exact miss x (by omega) (by omega) endAfter
      · rcases List.mem_cons.mp sm with rfl | sm
        · rcases List.mem_append.mp mm with head | rest
          · have mid := above m head
            exact miss m.1 (by omega) (by omega) mid.2
          · rcases List.mem_cons.mp rest with rfl | tail
            · exact miss x (by omega) (by omega) endAfter
            · have mid := below m tail
              exact miss m.1 mid.1 (by omega) (by omega)
        · obtain rfl := List.mem_singleton.mp sm
          simp [c] at mm
  have valid : check ([a,b] ++ [c]) = true := path.check conditions aDir
  have high : ∀ s ∈ [a,b], s.height < c.height := by
    intro s mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.lt_succ_self _
    · obtain rfl := List.mem_singleton.mp mem
      exact Nat.zero_lt_succ _
  have rayLabels (marks : List Mark) :
      marks.map (fun m => if m.2 = .north then Junction.north else .south) =
      (marks.map Prod.snd).map (fun ray => if ray = .north then Junction.north else .south) := by
    rw [List.map_map]
    rfl
  have read : word ([a,b] ++ [c]) =
      [if label = .north then Junction.north else .south, .east] ++
      lead.map (fun ray => if ray = .north then Junction.north else .south) ++
      [if label = .north then Junction.north else .south] ++
      middle.map (fun ray => if ray = .north then Junction.north else .south) ++ [.west] := by
    have readAfter : after.map Prod.snd = middle := labels middle
    simp [word, a,b,c, rayLabels before, rayLabels after, beforeLabels, readAfter, List.append_assoc]
  simpa only [read, List.append_assoc] using solveWordCached_append_rays_of_highest_finish valid high suffix

end MapFolding.GluingCandidate
