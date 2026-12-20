import MapFolding.TurnForest
import MapFolding.ValleyObstruction
import MapFolding.ValleyArrangement
import MapFolding.CoveredRunCeiling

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
private def MarkedValley.NoLeft {n : Nat} {word : Fin n → Junction} (v : MarkedValley word) : Prop :=
  ∀ j : Fin n, v.east < j → j < v.west → j.val % 2 = v.left.val % 2 → word j ≠ word v.left

private def MarkedValley.NoRight {n : Nat} {word : Fin n → Junction} (v : MarkedValley word) : Prop :=
  ∀ j : Fin n, v.east < j → j < v.west → j.val % 2 = v.right.val % 2 → word j ≠ word v.right

/-- A ray-bounded valley whose inner letters are rays, none of which
agrees with a bounding ray in both compass label and junction parity. -/
def ValleyWithoutAlignedRays (w : List Junction) : Prop :=
  ∃ v : MarkedValley w.get, v.NoLeft ∧ v.NoRight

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

private theorem reverse_noLeft (noRight : v.NoRight) : v.reverse.NoLeft := by
  intro j start finish side equal
  change j.val % 2 = v.right.rev.val % 2 at side
  have parity : j.rev.val % 2 = v.right.val % 2 := by
    simp only [Fin.val_rev] at side ⊢
    have := j.isLt
    have := v.right.isLt
    omega
  apply noRight j.rev
    (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact finish)
    (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact start) parity
  change (word j.rev).reverseTurn = (word v.right.rev.rev).reverseTurn at equal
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

private def ahead (first : Bool) (layout : TunnelWallOrder first word) (p : Fin (n+1)) : Prop :=
  let t := wallInterval layout.wallRank
  if (word v.left == .north) ^^ tunnelPhase first word v.left.castSucc then
    BelowTunnel (t v.east.succ) (t p)
  else BelowTunnel (t p) (t v.east.succ)

private def NoReturn (first : Bool) (layout : TunnelWallOrder first word) : Prop :=
  ∀ j : Fin n, v.east < j → j < v.west → j.val % 2 = v.left.val % 2 → word j = word v.left →
    (∀ p, v.east.succ < p → p ≤ j.castSucc → v.ahead first layout p) →
    v.ahead first layout j.succ

-- The state of each middle tunnel relative to the first descent.
-- Every tunnel is inside the outer one. After the first tunnel,
-- all tunnels lie in the same wall band of the first descent.
private theorem left_nesting (first : Bool) (layout : TunnelWallOrder first word)
    (noReturn : v.NoReturn first layout) :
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
    induction c using (measure (fun c : Fin (n+1) => c.val)).wf.induction with
    | h c ih =>
      cases c using Fin.cases with
      | zero =>
        have impossible : v.east.val + 1 ≤ 0 := lo
        omega
      | succ j =>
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
          obtain ⟨inside, band, orient⟩ := ih j.castSucc (Nat.lt_succ_self _) jLo jHi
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
              by_cases labelsMatch : word j = word v.left
              · have subsequent := noReturn j eastLt westLt parity labelsMatch (fun c later prior => by
                  obtain ⟨_, past, _⟩ := ih c (Nat.lt_of_le_of_lt prior (Nat.lt_succ_self _)) later.le
                    (prior.trans jHi)
                  exact past.resolve_left (fun pos => later.ne pos.symm))
                change ahead inner (t j.succ) at subsequent
                have rayRegions := ray_interiors_iff_of_noncrossing ne parity.symm v.leftRay
                  layout.ordered layout.laminar (layout.step v.left) (layout.links _ _ ne parity.symm)
                have holds := rayRegions.mp (Or.inr (by simpa only [v.left_col] using inside))
                have noOther : ¬ InsideTunnel (t j.succ) (t v.left.castSucc) := by
                  intro atOther
                  have firstMove := ray_tunnel_direction v.leftRay (layout.step v.left)
                  rw [v.left_col] at firstMove
                  change (if up then BelowTunnel (t v.left.castSucc) outer else BelowTunnel outer (t v.left.castSucc)) at firstMove
                  have earlierOrdered : inner.1 < inner.2 := layout.ordered v.east.succ
                  have laterOrdered : (t j.succ).1 < (t j.succ).2 := layout.ordered j.succ
                  cases sense : up
                  · have p : BelowTunnel outer (t v.left.castSucc) := by simpa only [sense, Bool.false_eq_true, ↓reduceIte] using firstMove
                    have q : BelowTunnel (t j.succ) inner := by simpa only [ahead, sense, Bool.false_eq_true, ↓reduceIte] using subsequent
                    unfold BelowTunnel at p q
                    unfold InsideTunnel at atOther initialInside
                    omega
                  · have p : BelowTunnel (t v.left.castSucc) outer := by simpa only [sense, ↓reduceIte] using firstMove
                    have q : BelowTunnel inner (t j.succ) := by simpa only [ahead, sense, ↓reduceIte] using subsequent
                    unfold BelowTunnel at p q
                    unfold InsideTunnel at atOther initialInside
                    omega
                exact ⟨by simpa only [v.left_col] using holds.resolve_left noOther, Or.inr subsequent⟩
              · have flipped : tunnelPhase first word j.castSucc = !phase := by simpa [parity] using orient
                have sameDirection : ((word j == .north) ^^ tunnelPhase first word j.castSucc) = up := by
                  rw [flipped, opposite_labels_and_phases v.leftRay ray labelsMatch]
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
private theorem impossible (first : Bool) (layout : TunnelWallOrder first word)
    (noReturn : v.NoReturn first layout) (reverseNoReturn : v.reverse.NoReturn _ layout.reverse) : False := by
  let t := wallInterval layout.wallRank
  let a := t v.east.succ
  let b := t v.west.castSucc
  let p := t v.east.castSucc
  let q := t v.west.succ
  have starts : v.east.succ ≤ v.west.castSucc := v.middle
  have left := v.left_nesting first layout noReturn v.west.castSucc starts le_rfl
  have right : InsideTunnel a q := by
    have lower : v.reverse.east.succ ≤ v.east.succ.rev := by
      change v.west.rev.succ ≤ v.east.succ.rev
      rw [← Fin.rev_castSucc, Fin.rev_le_rev]
      exact starts
    have upper : v.east.succ.rev ≤ v.reverse.west.castSucc := by
      change v.east.succ.rev ≤ v.east.rev.castSucc
      rw [Fin.rev_succ]
    have inside := (v.reverse.left_nesting _ layout.reverse reverseNoReturn v.east.succ.rev lower upper).1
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

namespace MarkedValley

open ComponentAssembly RayMatching

variable {n : Nat} {letters : Fin n → Junction} (v : MarkedValley letters)

private def raysBefore (j : Fin n) : List Ray :=
  List.ofFn fun i : Fin (j.val - (v.east.val+1)) =>
    if letters ⟨v.east.val+1+i.val, by have := i.isLt; have := j.isLt; omega⟩ = .north then .north else .south

private def NoLeftBalanced : Prop :=
  ∀ j, v.east < j → j < v.west → j.val%2 = v.left.val%2 → letters j = letters v.left →
    balance (v.raysBefore j) ≠ 0

private theorem noReturn_of_noLeftBalanced_list {w : List Junction} (v : MarkedValley w.get)
    (noMatch : v.NoLeftBalanced) (first : Bool) (layout : TunnelWallOrder first w.get) :
    v.NoReturn first layout := by
  intro j after before side label prior
  by_contra returns
  let start := v.east.val+1
  let length := j.val-start
  have jAt : j.val = start+length := by
    have : v.east.val < j.val := after
    dsimp [start,length]
    omega
  have even : length%2 = 0 := by
    have near := v.leftNext
    dsimp [start] at jAt
    omega
  let run : RayRun w start length :=
    ⟨jAt ▸ j.isLt.le, fun k kLo kHi => v.middleRays k (by dsimp [start] at kLo; omega)
      (by have : j.val < v.west.val := before; omega)⟩
  have firstGap : run.gap 0 = v.east.succ := rfl
  have kept (p : Gap w) (pm : p ∈ rayRunColumns w start length) (ne : p ≠ run.gap 0) :
      v.east.succ < p ∧ p ≤ j.castSucc := by
    have bounds := mem_rayRunColumns.mp pm
    have notFirst := Fin.val_injective.ne ne
    change p.val ≠ start+0 at notFirst
    change start < p.val ∧ p.val ≤ j.val
    omega
  have stays (p : Gap w) (pm : p ∈ rayRunColumns w start length) (ne : p ≠ run.gap 0) :=
    prior p (kept p pm ne).1 (kept p pm ne).2
  have noAdvance : ¬ (if (w.get v.left == .north) ^^ tunnelPhase first w.get v.left.castSucc then
        BelowTunnel (wallInterval layout.wallRank (run.gap 0)) (wallInterval layout.wallRank j.succ)
      else BelowTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank (run.gap 0))) := by
    exact firstGap ▸ returns
  have balancePrefix := run.balance_of_return_to_start layout
    ((w.get v.left == .north) ^^ tunnelPhase first w.get v.left.castSucc) even jAt
    (v.middleRays j after before) (fun p pm ne => firstGap ▸ stays p pm ne) noAdvance
  exact noMatch j after before side label balancePrefix

private theorem noReturn_of_noLeftBalanced (noMatch : v.NoLeftBalanced) (first : Bool)
    (layout : TunnelWallOrder first letters) : v.NoReturn first layout := by
  have representation :
      ∃ w : List Junction, ∃ len : n = w.length, letters = fun i => w.get (i.cast len) := by
    refine ⟨List.ofFn letters, List.length_ofFn.symm, ?_⟩
    funext i
    simp
  obtain ⟨w, rfl, rfl⟩ := representation
  exact v.noReturn_of_noLeftBalanced_list noMatch first layout

end MarkedValley

/-- The two bounding rays cannot both lack a match in a statically
folded valley. -/
theorem ValleyWithoutAlignedRays.not_flatFoldable {w : List Junction}
    (bad : ValleyWithoutAlignedRays w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rw [flatFoldable_iff_tunnelWallOrder]
  obtain ⟨v, noLeft, noRight⟩ := bad
  rintro ⟨layout⟩
  exact v.impossible first layout
    (fun j lo hi parity label _ => (noLeft j lo hi parity label).elim)
    (fun j lo hi parity label _ => (v.reverse_noLeft noRight j lo hi parity label).elim)

namespace MarkedValley

open RayDiagram

private theorem no_checked {w : List Junction} (v : MarkedValley w.get)
    (noLeft : v.NoLeft) (noRight : v.NoRight)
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
    exact invalid v.left v.leftRay noLeft a (List.of_mem_zip ePair).1 level left
  · have level : c.height = height (gapRun w v.right.castSucc) := by rw [ch, v.right_col]
    exact invalid v.right v.rightRay noRight c (List.mem_of_mem_tail (List.of_mem_zip wPair).2) level right

end MarkedValley

/-- The cached solver rejects valleys with no match for either bounding
ray, even if the valley occurs inside a longer word. -/
theorem ValleyWithoutAlignedRays.solveWordCached_eq_false {w : List Junction}
    (bad : ValleyWithoutAlignedRays w) : solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨v, noLeft, noRight⟩ := bad
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  exact v.no_checked noLeft noRight order injective stations checked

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
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
namespace MarkedValley

open ComponentAssembly RayMatching
variable {n : Nat} {letters : Fin n → Junction} (v : MarkedValley letters)

private def encodeRay (r : Ray) : Junction :=
  if r = .north then .north else .south

private theorem encodeRay_injective : Function.Injective encodeRay := by
  intro a b
  cases a <;> cases b <;> simp [encodeRay]

private theorem noLeftBalanced_of_unarranged (left : Ray) (middle : List Ray)
    (readLeft : letters v.left = encodeRay left)
    (length : v.west.val = v.east.val+1+middle.length)
    (readMiddle : ∀ i : Fin middle.length,
      letters ⟨v.east.val+1+i.val, by have := v.west.isLt; have := i.isLt; omega⟩ = encodeRay (middle.get i))
    (unarranged : ¬ ∃ trailing, Arrangable 0 trailing [left] middle) :
    v.NoLeftBalanced := by
  intro j after before _ label balanced
  let count := j.val - (v.east.val + 1)
  have afterJ : v.east.val < j.val := after
  have beforeJ : j.val < v.west.val := before
  have loc : j.val = v.east.val+1+count := by dsimp [count]; omega
  have valid : count < middle.length := by omega
  let i : Fin middle.length := ⟨count, valid⟩
  have same : j = ⟨v.east.val+1+i.val, by omega⟩ := Fin.ext loc
  have color : middle[i.val] = left := by
    apply encodeRay_injective
    exact (readMiddle i).symm.trans (same.symm ▸ (label.trans readLeft))
  have readsPrefix : v.raysBefore j = middle.take count := by
    apply List.ext_getElem
    · simp [raysBefore, count, Nat.min_eq_left valid.le]
    · intro m lo hi
      have bound : m < count := by simpa [raysBefore, count] using lo
      let mt : Fin middle.length := ⟨m, bound.trans valid⟩
      have letter := readMiddle mt
      simp only [raysBefore, List.getElem_ofFn, List.getElem_take, List.get_eq_getElem] at letter ⊢
      change (if letters ⟨v.east.val+1+m, _⟩ = .north then Ray.north else .south) = middle[m]
      rw [show letters ⟨v.east.val+1+m, _⟩ = encodeRay middle[m] from letter]
      cases middle[m] <;> rfl
  have pieces : middle = middle.take count ++ left :: middle.drop (count+1) := by
    conv_lhs => rw [← List.take_append_drop count middle]
    rw [List.drop_eq_getElem_cons valid, color]
  apply unarranged
  refine ⟨balance (middle.drop (count+1)), ?_⟩
  have prefixBalanced : balance (middle.take count) = 0 := readsPrefix ▸ balanced
  conv => rhs; rw [pieces]
  exact .matchRay prefixBalanced (.done (by simp))

end MarkedValley

namespace MarkedValley

open RayMatching
variable {n : Nat} {letters : Fin n → Junction} (v : MarkedValley letters)

private theorem reverse_noLeftBalanced_of_unarranged (right : Ray) (middle : List Ray)
    (readRight : letters v.right = encodeRay right)
    (length : v.west.val = v.east.val+1+middle.length)
    (readMiddle : ∀ i : Fin middle.length,
      letters ⟨v.east.val+1+i.val, by have := v.west.isLt; have := i.isLt; omega⟩ = encodeRay (middle.get i))
    (unarranged : ¬ ∃ trailing, Arrangable 0 trailing [right] middle.reverse) :
    v.reverse.NoLeftBalanced := by
  apply v.reverse.noLeftBalanced_of_unarranged right middle.reverse _ _ _ unarranged
  · change (letters v.right.rev.rev).reverseTurn = encodeRay right
    rw [Fin.rev_rev, readRight]
    cases right <;> rfl
  · change v.east.rev.val = v.west.rev.val + 1 + middle.reverse.length
    simp only [Fin.val_rev, List.length_reverse]
    have a := v.east.isLt
    have b := v.west.isLt
    omega
  · intro i
    let j : Fin middle.length := ⟨middle.length-(i.val+1), by
      have hi : i.val < middle.length := by simpa using i.isLt
      omega⟩
    let old : Fin n := ⟨v.east.val+1+j.val, by have := v.west.isLt; have := j.isLt; omega⟩
    let mirrored : Fin n := ⟨v.reverse.east.val+1+i.val, by
      have hi : i.val < middle.length := by simpa using i.isLt
      have bound := v.west.isLt
      change v.west.rev.val+1+i.val < n
      simp only [Fin.val_rev]
      omega⟩
    have coord : mirrored.rev = old := by
      apply Fin.ext
      change n - ((v.west.rev.val+1+i.val)+1) = v.east.val+1+(middle.length-(i.val+1))
      simp only [Fin.val_rev]
      have hi : i.val < middle.length := by simpa using i.isLt
      have bound := v.west.isLt
      omega
    change (letters mirrored.rev).reverseTurn = encodeRay (middle.reverse.get i)
    rw [coord, show letters old = encodeRay (middle.get j) from readMiddle j]
    have flipped : middle.reverse.get i = middle.get j := by
      simp only [List.get_eq_getElem, List.getElem_reverse, j]
      congr 1
      omega
    rw [flipped]
    cases middle.get j <;> rfl

end MarkedValley

open RayMatching in
/-- A statically foldable two-turn valley with a singleton ray on
each outer run passes the cached search, for arbitrary middle rays. -/
theorem solveWordCached_complete_of_singleton_outer_valley (first : Bool) (left : Ray) (middle : List Ray) (right : Ray) :
    let w := [MarkedValley.encodeRay left, .east] ++ middle.map MarkedValley.encodeRay ++
      [.west, MarkedValley.encodeRay right]
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  let w := [MarkedValley.encodeRay left, .east] ++ middle.map MarkedValley.encodeRay ++
    [.west, MarkedValley.encodeRay right]
  change FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true
  intro folded
  by_contra rejected
  have test : solveWordCached w = true ↔
      (∃ v, Arrangable 0 v [left] middle) ∨ (∃ v, Arrangable 0 v [right] middle.reverse) := by
    unfold w MarkedValley.encodeRay
    simpa [List.append_assoc] using
      solveWordCached_iff_arrangable_valley [left] middle [right] (by simp) (by simp)
  have noAlignment := not_or.mp (mt test.mpr rejected)
  have len : w.length = middle.length+4 := by simp [w]
  let l : Fin w.length := ⟨0, by omega⟩
  let e : Fin w.length := ⟨1, by omega⟩
  let t : Fin w.length := ⟨middle.length+2, by omega⟩
  let r : Fin w.length := ⟨middle.length+3, by omega⟩
  have rightRead : w.get r = MarkedValley.encodeRay right := by
    simp [w, r, List.getElem_append_right, List.getElem_cons_succ,
      show middle.length+1-middle.length=1 by omega]
  have westRead : w.get t = .west := by
    simp [w, t, List.getElem_append_right, List.getElem_cons_succ]
  have middleRead (i : Fin middle.length) : w.get ⟨2+i.val, by have := i.isLt; omega⟩ =
      MarkedValley.encodeRay (middle.get i) := by
    have bound : i.val < (middle.map MarkedValley.encodeRay).length := by simp
    simp only [w, List.cons_append, List.nil_append, List.get_eq_getElem, Nat.add_comm 2 i.val,
      List.getElem_cons_succ]
    rw [List.getElem_append_left bound, List.getElem_map]
  let v : MarkedValley w.get :=
    ⟨l,e,t,r,rfl,by change 1 < middle.length+2; omega,rfl,
      by cases left <;> rfl, by rw [rightRead]; cases right <;> rfl, rfl, westRead, ?_⟩
  · obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first w.get).mp folded
    have midLen : v.west.val = v.east.val+1+middle.length := by
      change middle.length+2 = 1+1+middle.length
      omega
    have noneLeft := v.noLeftBalanced_of_unarranged left middle rfl midLen middleRead noAlignment.1
    have noneRight := v.reverse_noLeftBalanced_of_unarranged right middle rightRead midLen middleRead noAlignment.2
    exact v.impossible first layout (v.noReturn_of_noLeftBalanced noneLeft _ _)
      (v.reverse.noReturn_of_noLeftBalanced noneRight _ _)
  · intro j lo hi
    have after : 1 < j.val := lo
    have before : j.val < middle.length+2 := hi
    let i : Fin middle.length := ⟨j.val-2, by omega⟩
    have same : j = ⟨2+i.val, by have := i.isLt; omega⟩ := Fin.ext (by change j.val = 2+(j.val-2); omega)
    rw [same, middleRead i]
    cases middle.get i <;> rfl


open RayMatching in
/-- A valley with singleton outer runs is forbidden as a factor of
a static fold when neither outer run admits an anchored match. -/
theorem not_flatFoldable_of_unarranged_singleton_valley_factor {w : List Junction}
    (first : Bool) (left : Ray) (middle : List Ray) (right : Ray)
    (factor : ([MarkedValley.encodeRay left, .east] ++ middle.map MarkedValley.encodeRay ++
      [.west, MarkedValley.encodeRay right]) <:+: w)
    (noLeft : ¬ ∃ v, Arrangable 0 v [left] middle)
    (noRight : ¬ ∃ v, Arrangable 0 v [right] middle.reverse) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let core := [MarkedValley.encodeRay left, .east] ++ middle.map MarkedValley.encodeRay ++
    [.west, MarkedValley.encodeRay right]
  change core <:+: w at factor
  obtain ⟨leading, trailing, rfl⟩ := factor
  intro folded
  have prefixFold : FlatFoldable (Assignment.fromJunctions first (leading ++ core).get) := by
    apply flatFoldable_of_append _ _ trailing
    simpa only [List.append_assoc] using folded
  have reversed := (flatFoldable_iff_reverseWord first (leading ++ core)).mp prefixFold
  rw [reverseWord_append] at reversed
  have restricted := (flatFoldable_iff_reverseWord first core).mpr
    (flatFoldable_of_append first _ _ reversed)
  have accepted := solveWordCached_complete_of_singleton_outer_valley first left middle right restricted
  have test : solveWordCached core = true ↔
      (∃ v, Arrangable 0 v [left] middle) ∨ (∃ v, Arrangable 0 v [right] middle.reverse) := by
    unfold core MarkedValley.encodeRay
    simpa [List.append_assoc] using
      solveWordCached_iff_arrangable_valley [left] middle [right] (by simp) (by simp)
  exact (test.mp accepted).elim noLeft noRight

end MapFolding.GluingCandidate
