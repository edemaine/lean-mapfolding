import MapFolding.RayChainBalance
import MapFolding.RayFaceAccounting
import MapFolding.WordIntervalOrders

/-! Compare the signed ray counts on either side of a turn in a
wall path whose nested endpoints are exposed. -/

namespace MapFolding.TunnelInsertion

open GluingCandidate RayFaceAccounting StackAssembly TunnelWallOrder

private def oneTurnSelection {n : Nat} (turn : Fin n) (p : Fin (n+1)) : Bool :=
  decide (p.val%2 = 1) ^^ decide (turn.val < p.val)

private theorem oneTurnSelection_flip {n : Nat} {word : Fin n → Junction} {turn : Fin n}
  (kind : (word turn).switchWalls = false)
  (rays : ∀ j : Fin n, j ≠ turn → (word j).switchWalls = true) (j : Fin n) :
  oneTurnSelection turn j.succ = (oneTurnSelection turn j.castSucc ^^ (word j).switchWalls) := by
  change (decide ((j.val+1)%2 = 1) ^^ decide (turn.val < j.val+1)) =
    ((decide (j.val%2 = 1) ^^ decide (turn.val < j.val)) ^^ (word j).switchWalls)
  by_cases same : j = turn
  · subst j
    rw [kind]
    by_cases side : turn.val%2 = 1 <;>
      simp [side, show ((turn.val+1)%2 = 1) ↔ turn.val%2 ≠ 1 by omega]
  · rw [rays j same]
    have parity : ((j.val+1)%2 = 1) ↔ j.val%2 ≠ 1 := by omega
    have after : (turn.val < j.val+1) ↔ turn.val < j.val := by
      have ne := Fin.val_injective.ne same
      omega
    by_cases side : j.val%2 = 1 <;> by_cases past : turn.val < j.val <;>
      simp [parity, side, after, past]

private theorem phase_of_one_turn {n : Nat} (first : Bool) {word : Fin n → Junction} {turn : Fin n}
    (kind : (word turn).switchWalls = false)
    (rays : ∀ j : Fin n, j ≠ turn → (word j).switchWalls = true) (p : Fin (n+1)) :
    tunnelPhase first word p = (first ^^ oneTurnSelection turn p) := by
  induction p using Fin.induction with
  | zero => simp [oneTurnSelection]
  | succ j ih => rw [tunnelPhase_succ, ih, oneTurnSelection_flip kind rays, Bool.xor_assoc]

/-- An odd-length subword with one turn has an even number of wall
switches and preserves its starting tunnel phase. -/
theorem phase_at_end_of_one_turn {n : Nat} (first : Bool) {word : Fin n → Junction} {turn : Fin n}
    (kind : (word turn).switchWalls = false)
    (rays : ∀ j : Fin n, j ≠ turn → (word j).switchWalls = true) (odd : n % 2 = 1) :
    tunnelPhase first word (Fin.last n) = first := by
  rw [phase_of_one_turn first kind rays]
  simp [oneTurnSelection, odd, turn.isLt]

/-- The signed ray counts on the two sides of a turn agree when
the exposed end walls are nested in the direction of that turn. -/
theorem PartialWallOrder.balance_across_one_turn {n : Nat} {first : Bool}
    {word : Fin n → Junction} (old : PartialWallOrder first word Finset.univ)
    (turn : Fin n) (kind : (word turn).switchWalls = false)
    (rays : ∀ j : Fin n, j ≠ turn → (word j).switchWalls = true)
    (odd : n % 2 = 1)
    (startFree : old.Exposed 1 (false, 0))
    (finishFree : old.Exposed 1 (false, Fin.last n))
    (nested : if word turn = .east then
      InsideTunnel (coordinateInterval old.coord (Fin.last n)) (coordinateInterval old.coord 0)
      else InsideTunnel (coordinateInterval old.coord 0) (coordinateInterval old.coord (Fin.last n))) :
    ∑ j : Fin n, (if j < turn then signedRay (word j) else -signedRay (word j)) = 0 := by
  let selected := oneTurnSelection turn
  have starts : selected 0 = false := by simp [selected, oneTurnSelection]
  have ends : selected (Fin.last n) = false := by simp [selected, oneTurnSelection, odd, turn.isLt]
  have flip (j : Fin n) : selected j.succ = (selected j.castSucc ^^ (word j).switchWalls) :=
    oneTurnSelection_flip kind rays j
  have phase (p : Fin (n+1)) : tunnelPhase first word p = (first ^^ selected p) :=
    phase_of_one_turn first kind rays p
  let path (k : Nat) : Wall n :=
    if h : k ≤ n then (selected ⟨k, by omega⟩, ⟨k, by omega⟩) else (false, 0)
  have atColumn (p : Fin (n+1)) : path p.val = (selected p, p) := by
    have bound : p.val ≤ n := Nat.le_of_lt_succ p.isLt
    simp [path, bound]
  have edge (j : Fin n) :
      link word j (selected j.castSucc) = (path j.val, path (j.val+1)) := by
    rw [show path j.val = _ from atColumn j.castSucc, show path (j.val+1) = _ from atColumn j.succ]
    simp only [link, flip]
  let rank (k : Nat) := old.coord (path k)
  let advance (k : Nat) : Bool := decide (rank k < rank (k+1))
  have ordered (p : Fin (n+1)) : old.coord (false,p) < old.coord (true,p) :=
    old.ordered p (Finset.mem_univ p)
  have kept (j : Fin n) : RetainedCut Finset.univ j := ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have startRank : rank 0 = old.coord (false, 0) := by
    rw [show rank 0 = old.coord (path (0 : Fin (n+1)).val) from rfl, atColumn, starts]
  have finishRank : rank n = old.coord (false, Fin.last n) := by
    rw [show rank n = old.coord (path (Fin.last n).val) from rfl, atColumn, ends]
  let pathOrder : RayChain.Order n advance := {
    rank := rank
    distinct := by
      intro i j il jl eq
      have same := old.distinct (Finset.mem_univ (path i).2) (Finset.mem_univ (path j).2) eq
      have values := congrArg (fun p : Wall n => p.2.val) same
      simpa only [path, dite_eq_left il, dite_eq_left jl] using values
    step := by
      intro j hj
      have ne : rank j ≠ rank (j+1) := by
        intro same
        have walls := old.distinct (Finset.mem_univ (path j).2) (Finset.mem_univ (path (j+1)).2) same
        have values := congrArg (fun p : Wall n => p.2.val) walls
        simp only [path, dite_eq_left hj.le, dite_eq_left (show j+1 ≤ n by omega)] at values
        omega
      by_cases below : rank j < rank (j+1)
      · simp only [advance, below, decide_true, ite_true]
      · simpa only [advance, below, decide_false, Bool.false_eq_true, ite_false] using
          lt_of_le_of_ne (Nat.le_of_not_gt below) ne.symm
    links := by
      intro j k hj hk different parity
      let p : Fin n := ⟨j,hj⟩
      let q : Fin n := ⟨k,hk⟩
      have apart : p ≠ q := fun eq => different (congrArg Fin.val eq)
      simpa only [linkCrosses, rank, edge p, edge q] using
        old.links p q (kept p) (kept q) apart parity (selected p.castSucc) (selected q.castSucc)
    startFree := by
      intro j hj side
      let p : Fin n := ⟨j,hj⟩
      simpa only [rank, edge p, ← startRank] using startFree p (kept p) side (selected p.castSucc)
    finishFree := by
      intro j hj side
      let p : Fin n := ⟨j,hj⟩
      simpa only [rank, edge p, ← finishRank] using finishFree p (kept p) (side.trans odd) (selected p.castSucc)
  }
  have atCut (j : Fin n) :
      rank j.val = old.coord (selected j.castSucc, j.castSucc) ∧
      rank (j.val+1) = old.coord (selected j.succ, j.succ) := by
    exact ⟨congrArg old.coord (atColumn j.castSucc), congrArg old.coord (atColumn j.succ)⟩
  have advanceRay (j : Fin n) (ray : (word j).switchWalls = true) :
      advance j.val = ((word j == .north) ^^ tunnelPhase first word j.castSucc) := by
    have step := old.step j (kept j)
    have here := ordered j.castSucc
    have there := ordered j.succ
    change decide (rank j.val < rank (j.val+1)) = _
    rw [(atCut j).1, (atCut j).2, flip, ray]
    have color : (word j == .north) = decide (word j = .north) := by cases word j <;> rfl
    rw [color]
    cases label : word j <;> rw [label] at ray <;> try contradiction
    all_goals cases face : tunnelPhase first word j.castSucc <;> cases bit : selected j.castSucc
    all_goals simp [label, face, TunnelStep, BelowTunnel, coordinateInterval] at step
    all_goals simp
    all_goals omega
  have advanceTurn : advance turn.val = ((word turn == .east) ^^ selected turn.castSucc) := by
    have step := old.step turn (kept turn)
    change decide (rank turn.val < rank (turn.val+1)) = _
    rw [(atCut turn).1, (atCut turn).2, flip, kind]
    have kindEq : (word turn == .east) = decide (word turn = .east) := by cases word turn <;> rfl
    rw [kindEq]
    cases label : word turn <;> rw [label] at kind <;> try contradiction
    all_goals cases bit : selected turn.castSucc
    all_goals simp [label, TunnelStep, InsideTunnel, coordinateInterval] at step
    all_goals simp
    all_goals omega
  let turnSign : Int := if word turn = .east then 1 else -1
  have endpointSign : (if rank 0 < rank n then (1 : Int) else -1) = turnSign := by
    rw [startRank, finishRank]
    by_cases east : word turn = .east
    · have inside := ite_eq_left east ▸ nested
      exact (ite_eq_left inside.1).trans (ite_eq_left east).symm
    · have inside := ite_eq_right east ▸ nested
      exact (ite_eq_right (Nat.not_lt_of_ge inside.1.le)).trans (ite_eq_right east).symm
  let signed (j : Fin n) : Int := if j < turn then signedRay (word j) else -signedRay (word j)
  let sign : Int := if first then -1 else 1
  have weight (j : Fin n) :
      (if advance j.val ^^ decide (j.val%2 = 1) then (1 : Int) else -1) =
        sign * signed j + if j = turn then turnSign else 0 := by
    by_cases equal : j = turn
    · subst j
      rw [advanceTurn]
      simp only [selected, oneTurnSelection, Fin.val_castSucc, lt_irrefl, decide_false, Bool.xor_false,
        Bool.xor_assoc, Bool.xor_self, signed, ↓reduceIte]
      cases label : word turn <;> simp [label, Junction.switchWalls] at kind
      all_goals simp [sign, signedRay, toRay, label, turnSign]
    · have ray := rays j equal
      rw [advanceRay j ray, phase]
      by_cases before : j < turn
      · have past : ¬ turn.val < j.val := fun h => Nat.lt_asymm before h
        cases label : word j <;> simp [label, Junction.switchWalls] at ray
        all_goals
          cases first <;> by_cases parity : j.val%2 = 1 <;>
            simp [selected, oneTurnSelection, sign, signed, before, past, label, signedRay, toRay, RayMatching.Ray.turn, equal, parity]
      · have past : turn.val < j.val := by
          have ne := Fin.val_injective.ne equal
          change ¬ j.val < turn.val at before
          omega
        cases label : word j <;> simp [label, Junction.switchWalls] at ray
        all_goals
          cases first <;> by_cases parity : j.val%2 = 1 <;>
            simp [selected, oneTurnSelection, sign, signed, before, past, label, signedRay, toRay, RayMatching.Ray.turn, equal, parity]
  have count := RayChain.alternating_sum_eq_endpoint_sign_of_odd_order odd pathOrder
  change (List.ofFn fun j : Fin n =>
    if advance j.val ^^ decide (j.val%2 = 1) then (1 : Int) else -1).sum =
      if rank 0 < rank n then 1 else -1 at count
  rw [endpointSign, List.sum_ofFn] at count
  simp only [weight, Finset.sum_add_distrib, ← Finset.mul_sum] at count
  have single : (∑ j : Fin n, if j = turn then turnSign else (0 : Int)) = turnSign :=
    Finset.sum_ite_eq' Finset.univ turn (fun _ => turnSign) |>.trans (by simp)
  rw [single] at count
  change (∑ j : Fin n, signed j) = 0
  cases first <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at count <;> omega

end MapFolding.TunnelInsertion

namespace MapFolding.JunctionInterval

open GluingCandidate RayFaceAccounting StackAssembly TunnelInsertion

/-- The exposed end walls and the signed ray counts of a one-turn
subword can be read directly in the original layout. -/
theorem balance_across_one_turn {n length : Nat} (interval : JunctionInterval n length)
    {first : Bool} {word : Fin n → Junction}
    (old : PartialWallOrder first word interval.columns)
    (turn : Fin length) (kind : (word (interval.junction turn)).switchWalls = false)
    (rays : ∀ j : Fin length, j ≠ turn → (word (interval.junction j)).switchWalls = true)
    (odd : length % 2 = 1)
    (startFree : old.Exposed ((interval.start + 1) % 2) (false, interval.gap 0))
    (finishFree : old.Exposed ((interval.start + 1) % 2) (false, interval.gap (Fin.last length)))
    (nested : if word (interval.junction turn) = .east then
      InsideTunnel (coordinateInterval old.coord (interval.gap (Fin.last length)))
        (coordinateInterval old.coord (interval.gap 0))
      else InsideTunnel (coordinateInterval old.coord (interval.gap 0))
        (coordinateInterval old.coord (interval.gap (Fin.last length)))) :
    ∑ j : Fin length, (if j < turn then signedRay (word (interval.junction j))
      else -signedRay (word (interval.junction j))) = 0 :=
  (interval.restrictPartialWallOrder old).balance_across_one_turn turn kind rays odd
    (interval.restrictPartialWallOrder_exposed old startFree)
    (interval.restrictPartialWallOrder_exposed old finishFree) nested

end MapFolding.JunctionInterval
