import MapFolding.TunnelOrder
import MapFolding.GluingOracle

/-! A static stack described by lower and upper tunnel walls. Local
junctions specify how the wall intervals meet and how to link them. -/

namespace MapFolding

/-- North and south exchange which paper row supplies each tunnel wall.
East and west preserve the wall identities. -/
def Junction.switchWalls : Junction → Bool
  | .north | .south => true
  | .east | .west => false

/-- Whether the upper paper row supplies the lower wall of a column. -/
def tunnelPhase {n : Nat} (first : Bool) (word : Fin n → Junction) : Fin (n + 1) → Bool :=
  Fin.induction first fun j below => below ^^ (word j).switchWalls

@[simp] theorem tunnelPhase_zero {n : Nat} (first : Bool) (word : Fin n → Junction) :
    tunnelPhase first word 0 = first := rfl

@[simp] theorem tunnelPhase_succ {n : Nat} (first : Bool) (word : Fin n → Junction) (j : Fin n) :
    tunnelPhase first word j.succ = (tunnelPhase first word j.castSucc ^^ (word j).switchWalls) := by
  simp [tunnelPhase, Fin.induction_succ]

/-- Wall orientation and ray traversal reverse at complementary sets of
junctions. The parity of the column gives the relation between them. -/
theorem tunnelPhase_eq_ray_direction (first : Bool) (word : List Junction)
    (j : Fin (word.length + 1)) :
    tunnelPhase first word.get j = (first ^^ (decide (j.val % 2 = 0) ^^ GluingCandidate.goingRight word j.val)) := by
  induction j using Fin.induction with
  | zero => cases first <;> rfl
  | succ j ih =>
    have parity (i : Nat) : decide ((i + 1) % 2 = 0) = !decide (i % 2 = 0) := by
      by_cases even : i % 2 = 0
      · simp [even, show (i + 1) % 2 ≠ 0 by omega]
      · simp [even, show (i + 1) % 2 = 0 by omega]
    have ray : (GluingCandidate.toRay word[j.val]).isSome = (word.get j).switchWalls := by
      change (GluingCandidate.toRay (word.get j)).isSome = (word.get j).switchWalls
      cases word.get j <;> rfl
    have dir : GluingCandidate.goingRight word j.succ.val =
        (GluingCandidate.goingRight word j.val ^^ !(word.get j).switchWalls) := by
      have step := GluingCandidate.runNumber_step (word := word) j.isLt
      change (GluingCandidate.runNumber word (j.val + 1) % 2 == 0) =
        ((GluingCandidate.runNumber word j.val % 2 == 0) ^^ !(word.get j).switchWalls)
      rw [step, ray]
      cases switch : (word.get j).switchWalls
      · let i := GluingCandidate.runNumber word j.val
        by_cases even : i % 2 = 0
        · have odd : (i + 1) % 2 ≠ 0 := by omega
          simpa [switch, i] using
            (show ((i + 1) % 2 == 0) = !(i % 2 == 0) by simp [even, odd])
        · have odd : (i + 1) % 2 = 0 := by omega
          simpa [switch, i] using
            (show ((i + 1) % 2 == 0) = !(i % 2 == 0) by simp [even, odd])
      · simp
    rw [tunnelPhase_succ, ih, dir]
    change ((first ^^ (decide (j.val % 2 = 0) ^^ GluingCandidate.goingRight word j.val)) ^^
        (word.get j).switchWalls) =
      (first ^^ (decide ((j.val + 1) % 2 = 0) ^^
        (GluingCandidate.goingRight word j.val ^^ !(word.get j).switchWalls)))
    rw [parity]
    generalize (decide (j.val % 2 = 0)) = even
    generalize GluingCandidate.goingRight word j.val = rightward
    generalize (word.get j).switchWalls = switch
    cases first <;> cases even <;> cases rightward <;> cases switch <;> rfl

/-- The ordered tunnel intervals at a junction, with the north and south
directions distinguished by the wall orientation. -/
def TunnelStep (k : Junction) (below : Bool) (l r : Nat × Nat) : Prop :=
  match k with
  | .north => if below then BelowTunnel r l else BelowTunnel l r
  | .south => if below then BelowTunnel l r else BelowTunnel r l
  | .east => InsideTunnel r l
  | .west => InsideTunnel l r

private def highWall (below : Bool) (row : Fin 2) : Bool :=
  (row == 0) ^^ below

private def wallRow (below high : Bool) : Fin 2 :=
  if high = !below then 0 else 1

private theorem row_cases (row : Fin 2) : row = 0 ∨ row = 1 := by
  have bound := row.isLt
  have : row.val = 0 ∨ row.val = 1 := by omega
  exact this.imp Fin.ext Fin.ext

@[simp] private theorem highWall_wallRow (below high : Bool) :
    highWall below (wallRow below high) = high := by cases below <;> cases high <;> rfl

@[simp] private theorem wallRow_highWall (below : Bool) (row : Fin 2) :
    wallRow below (highWall below row) = row := by
  rcases row_cases row with rfl | rfl <;> cases below <;> rfl

private theorem highWall_succ {n : Nat} (first : Bool) (word : Fin n → Junction)
    (j : Fin n) (row : Fin 2) :
    highWall (tunnelPhase first word j.succ) row =
      (highWall (tunnelPhase first word j.castSucc) row ^^ (word j).switchWalls) := by
  simp [highWall]

private def cut {n : Nat} (j : Fin n) : Fin (n + 1 - 1) :=
  Fin.cast (Nat.add_sub_cancel n 1).symm j

@[simp] private theorem cut_first {n : Nat} (j : Fin n) (row : Fin 2) :
    (Crease.vertical row (cut j)).first = (row, j.castSucc) := rfl

@[simp] private theorem cut_second {n : Nat} (j : Fin n) (row : Fin 2) :
    (Crease.vertical row (cut j)).second = (row, j.succ) := rfl

private theorem cut_side_iff {n : Nat} (j k : Fin n) (a b : Fin 2) :
    (Crease.vertical a (cut j)).side = (Crease.vertical b (cut k)).side ↔ j.val % 2 = k.val % 2 := by
  change (if j.val % 2 = 0 then Side.right else Side.left) =
    (if k.val % 2 = 0 then Side.right else Side.left) ↔ _
  by_cases jEven : j.val % 2 = 0 <;> by_cases kEven : k.val % 2 = 0 <;>
    simp [jEven, kEven] <;> omega

private theorem seam_firstBelow {n : Nat} (mv : Assignment n) (j : Fin n) :
    mv.firstBelow (.seam j) = (mv.seam j == decide (j.val % 2 = 0)) := by
  simp [Assignment.firstBelow, Assignment.mountain, Crease.first]

private theorem cut_firstBelow {n : Nat} (mv : Assignment (n + 1)) (j : Fin n) (row : Fin 2) :
    mv.firstBelow (.vertical row (cut j)) =
      (mv.vertical row (cut j) == decide ((row.val + j.val) % 2 = 0)) := rfl

private theorem seam_phase {n : Nat} (first : Bool) (word : Fin n → Junction) (i : Fin (n + 1)) :
    (Assignment.fromJunctions first word).firstBelow (.seam i) = tunnelPhase first word i := by
  let mv := Assignment.fromJunctions first word
  induction i using Fin.induction with
  | zero => simp [seam_firstBelow]
  | succ j ih =>
    have next : mv.seam j.succ = ((word j).labels (mv.seam j.castSucc)).east := by
      have labels := Assignment.fromJunctions_incident first word j
      have same := congrArg IncidentLabels.east labels
      exact same
    have parity : decide (j.succ.val % 2 = 0) = !decide (j.castSucc.val % 2 = 0) := by
      change decide ((j.val + 1) % 2 = 0) = !decide (j.val % 2 = 0)
      by_cases even : j.val % 2 = 0
      · simp [even, show (j.val + 1) % 2 ≠ 0 by omega]
      · simp [even, show (j.val + 1) % 2 = 0 by omega]
    rw [tunnelPhase_succ, ← ih, seam_firstBelow, seam_firstBelow]
    change (mv.seam j.succ == decide (j.succ.val % 2 = 0)) =
      ((mv.seam j.castSucc == decide (j.castSucc.val % 2 = 0)) ^^ (word j).switchWalls)
    rw [next, parity]
    cases letter : word j <;> cases before : mv.seam j.castSucc <;>
      cases even : decide (j.castSucc.val % 2 = 0) <;> simp [Junction.labels, Junction.switchWalls]

private def Junction.verticalBelow (k : Junction) (below : Bool) (row : Fin 2) : Bool :=
  if row == 0 then
    below ^^ (k == .north || k == .west)
  else
    !(below ^^ (k == .south || k == .west))

private theorem vertical_phase {n : Nat} (first : Bool) (word : Fin n → Junction) (j : Fin n)
    (row : Fin 2) :
    (Assignment.fromJunctions first word).firstBelow (.vertical row (cut j)) =
      (word j).verticalBelow (tunnelPhase first word j.castSucc) row := by
  let mv := Assignment.fromJunctions first word
  have labels : mv.incident j = (word j).labels (mv.seam j.castSucc) :=
    Assignment.fromJunctions_incident first word j
  have nLabel : mv.vertical 0 (cut j) = ((word j).labels (mv.seam j.castSucc)).north := by
    have same := congrArg IncidentLabels.north labels
    exact same
  have sLabel : mv.vertical 1 (cut j) = ((word j).labels (mv.seam j.castSucc)).south := by
    have same := congrArg IncidentLabels.south labels
    exact same
  have parity : decide ((1 + j.val) % 2 = 0) = !decide (j.val % 2 = 0) := by
    by_cases even : j.val % 2 = 0
    · simp [even, show (1 + j.val) % 2 ≠ 0 by omega]
    · simp [even, show (1 + j.val) % 2 = 0 by omega]
  rw [← seam_phase, seam_firstBelow, cut_firstBelow]
  rcases row_cases row with rfl | rfl
  · simp only [Fin.val_zero, Nat.zero_add]
    change (mv.vertical 0 (cut j) == decide (j.val % 2 = 0)) =
      (word j).verticalBelow (mv.seam j.castSucc == decide (j.val % 2 = 0)) 0
    rw [nLabel]
    cases letter : word j <;> cases west : mv.seam j.castSucc <;>
      cases even : decide (j.val % 2 = 0) <;> simp [Junction.labels, Junction.verticalBelow]
  · change (mv.vertical 1 (cut j) == decide ((1 + j.val) % 2 = 0)) =
      (word j).verticalBelow (mv.seam j.castSucc == decide (j.val % 2 = 0)) 1
    rw [sLabel, parity]
    cases letter : word j <;> cases west : mv.seam j.castSucc <;>
      cases even : decide (j.val % 2 = 0) <;> simp [Junction.labels, Junction.verticalBelow]

private def wall (walls : Nat × Nat) (high : Bool) : Nat :=
  if high then walls.2 else walls.1

private theorem tunnelStep_iff {l r : Nat × Nat} (lOrdered : l.1 < l.2) (rOrdered : r.1 < r.2)
    (different : ∀ a b : Bool, wall l a ≠ wall r b)
    (k : Junction) (below : Bool) :
    TunnelStep k below l r ↔
      ∀ row : Fin 2, wall l (highWall below row) < wall r (highWall (below ^^ k.switchWalls) row) ↔
        k.verticalBelow below row = true := by
  have both (p : Fin 2 → Prop) : (∀ row, p row) ↔ p 0 ∧ p 1 := by
    exact ⟨fun all => ⟨all 0, all 1⟩, fun h row => (row_cases row).elim (· ▸ h.1) (· ▸ h.2)⟩
  rw [both]
  have ll := different false false
  have lh := different false true
  have hl := different true false
  have hh := different true true
  simp [wall] at ll lh hl hh
  cases k <;> cases below <;>
    simp [TunnelStep, BelowTunnel, InsideTunnel, wall, highWall, Junction.switchWalls,
      Junction.verticalBelow] <;> omega

/-- The lower and upper ranks of a column in wall coordinates. -/
def wallInterval {n : Nat} (rank : Bool × Fin n → Fin (2 * n)) (j : Fin n) : Nat × Nat :=
  ((rank (false, j)).val, (rank (true, j)).val)

@[simp] private theorem wall_wallInterval {n : Nat} (rank : Bool × Fin n → Fin (2 * n))
    (j : Fin n) (a : Bool) : wall (wallInterval rank j) a = (rank (a, j)).val := by
  cases a <;> rfl

/-- A layer order in wall coordinates. Each column supplies one interval.
Links between neighboring columns are grouped by which side of the
folded square they occupy. -/
structure TunnelWallOrder {n : Nat} (first : Bool) (word : Fin n → Junction) where
  wallRank : Bool × Fin (n + 1) → Fin (2 * (n + 1))
  distinct : Function.Injective wallRank
  ordered : ∀ j, wallRank (false, j) < wallRank (true, j)
  laminar : ∀ {i j}, i ≠ j →
    BelowTunnel (wallInterval wallRank i) (wallInterval wallRank j) ∨
      BelowTunnel (wallInterval wallRank j) (wallInterval wallRank i) ∨
      InsideTunnel (wallInterval wallRank i) (wallInterval wallRank j) ∨
      InsideTunnel (wallInterval wallRank j) (wallInterval wallRank i)
  step : ∀ j, TunnelStep (word j) (tunnelPhase first word j.castSucc)
    (wallInterval wallRank j.castSucc) (wallInterval wallRank j.succ)
  links : ∀ (j k : Fin n), j ≠ k → j.val % 2 = k.val % 2 → ∀ a b : Bool,
    ¬ Alternates (wallRank (a, j.castSucc)).val (wallRank (a ^^ (word j).switchWalls, j.succ)).val
      (wallRank (b, k.castSucc)).val (wallRank (b ^^ (word k).switchWalls, k.succ)).val

namespace TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}

private theorem wallRow_succ (j : Fin n) (side : Bool) :
    wallRow (tunnelPhase first word j.succ) (side ^^ (word j).switchWalls) =
      wallRow (tunnelPhase first word j.castSucc) side := by
  have high := highWall_succ first word j (wallRow (tunnelPhase first word j.castSucc) side)
  rw [highWall_wallRow] at high
  rw [← high, wallRow_highWall]

private def fromRank (rank : Ranking (n + 1)) (endpoint : Bool × Fin (n + 1)) : Fin (2 * (n + 1)) :=
  rank (wallRow (tunnelPhase first word endpoint.2) endpoint.1, endpoint.2)

private theorem fromRank_distinct {rank : Ranking (n + 1)} (injective : Function.Injective rank) :
    Function.Injective (fromRank (first := first) (word := word) rank) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have pair := injective eq
  have same : i = j := congrArg Prod.snd pair
  subst j
  have row := congrArg (highWall (tunnelPhase first word i)) (congrArg Prod.fst pair)
  exact Prod.ext (by simpa only [highWall_wallRow] using row) rfl

private theorem fromRank_ordered {rank : Ranking (n + 1)}
    (valid : ValidStack (Assignment.fromJunctions first word) rank) (j : Fin (n + 1)) :
    fromRank (first := first) (word := word) rank (false, j) <
      fromRank (first := first) (word := word) rank (true, j) := by
  have below := valid.2.1 (.seam j)
  rw [seam_phase] at below
  cases phase : tunnelPhase first word j
  · have ne : rank (1, j) ≠ rank (0, j) := by
      intro eq
      have same := congrArg Prod.fst (valid.1 _ _ eq)
      exact (by decide : (1 : Fin 2) ≠ 0) same
    simpa [fromRank, phase, wallRow] using
      (lt_of_le_of_ne (le_of_not_gt (fun less => by simpa [phase] using below.mp less)) ne)
  · simpa [fromRank, phase, wallRow, Crease.first, Crease.second] using below.mpr phase

private theorem fromRank_interval {rank : Ranking (n + 1)}
    (valid : ValidStack (Assignment.fromJunctions first word) rank) (j : Fin (n + 1)) :
    wallInterval (fromRank (first := first) (word := word) rank) j = tunnel rank j := by
  have ordered := fromRank_ordered valid j
  cases phase : tunnelPhase first word j
  · have le : (rank (1, j)).val ≤ (rank (0, j)).val := by
      have lt : (rank (1, j)).val < (rank (0, j)).val := by
        simpa [fromRank, phase, wallRow] using ordered
      exact lt.le
    simp [wallInterval, tunnel, fromRank, phase, wallRow, min_eq_right le, max_eq_left le]
  · have le : (rank (0, j)).val ≤ (rank (1, j)).val := by
      have lt : (rank (0, j)).val < (rank (1, j)).val := by
        simpa [fromRank, phase, wallRow] using ordered
      exact lt.le
    simp [wallInterval, tunnel, fromRank, phase, wallRow, min_eq_left le, max_eq_right le]

/-- Read the wall order from a valid stack, forgetting row names. -/
def ofStack {rank : Ranking (n + 1)} (valid : ValidStack (Assignment.fromJunctions first word) rank) :
    TunnelWallOrder first word where
  wallRank := fromRank rank
  distinct := fromRank_distinct valid.1
  ordered := fromRank_ordered valid
  laminar := fun ne => by
    rw [fromRank_interval valid, fromRank_interval valid]
    exact valid.tunnels_laminar ne
  step := fun j => by
    have jNe : j.castSucc ≠ j.succ := by
      intro eq
      have same : j.val = j.val + 1 := congrArg Fin.val eq
      omega
    apply (tunnelStep_iff (fromRank_ordered valid j.castSucc) (fromRank_ordered valid j.succ) ?_ _ _).mpr
    · intro row
      have direction := valid.2.1 (.vertical row (cut j))
      rw [vertical_phase] at direction
      rw [← tunnelPhase_succ, wall_wallInterval, wall_wallInterval]
      simpa only [fromRank, wallRow_highWall, cut_first, cut_second, Fin.lt_def] using direction
    · intro a b eq
      exact jNe (congrArg Prod.snd (fromRank_distinct (first := first) (word := word) valid.1
        (Fin.ext (by simpa only [wall_wallInterval] using eq))))
  links := fun j k _ parity a b => by
    let rowJ := wallRow (tunnelPhase first word j.castSucc) a
    let rowK := wallRow (tunnelPhase first word k.castSucc) b
    have same := (cut_side_iff j k rowJ rowK).mpr parity
    have noCross := valid.2.2 (.vertical rowJ (cut j)) (.vertical rowK (cut k)) same
    simpa only [fromRank, wallRow_succ, Crosses, cut_first, cut_second, rowJ, rowK] using noCross

/-- Each wall of the order read from a stack comes from a cell in its column. -/
theorem ofStack_wallRank_eq {rank : Ranking (n + 1)}
    (valid : ValidStack (Assignment.fromJunctions first word) rank) (a : Bool) (i : Fin (n + 1)) :
    ∃ row : Fin 2, (ofStack valid).wallRank (a, i) = rank (row, i) :=
  ⟨wallRow (tunnelPhase first word i) a, rfl⟩

/-- Recover the stack ranking from the wall orientation in every column. -/
def toRank (layout : TunnelWallOrder first word) : Ranking (n + 1) :=
  fun c => layout.wallRank (highWall (tunnelPhase first word c.2) c.1, c.2)

private theorem wall_different (layout : TunnelWallOrder first word) {i j : Fin (n + 1)}
    (different : i ≠ j) (a b : Bool) :
    wall (wallInterval layout.wallRank i) a ≠ wall (wallInterval layout.wallRank j) b := by
  simp only [wall_wallInterval]
  intro same
  exact different (congrArg Prod.snd (layout.distinct (Fin.ext same)))

private theorem seam_nonalternating {l r : Nat × Nat} (lo : l.1 < l.2) (ro : r.1 < r.2)
    (laminar : BelowTunnel l r ∨ BelowTunnel r l ∨ InsideTunnel l r ∨ InsideTunnel r l)
    (a b : Bool) : ¬ Alternates (wall l a) (wall l (!a)) (wall r b) (wall r (!b)) := by
  cases a <;> cases b <;>
    simp [wall, Alternates, min_eq_left lo.le, min_eq_right lo.le, max_eq_left lo.le,
      max_eq_right lo.le, min_eq_left ro.le, min_eq_right ro.le, max_eq_left ro.le,
      max_eq_right ro.le] <;>
    rcases laminar with before | before | inside | inside <;>
    simp only [BelowTunnel, InsideTunnel] at * <;> omega

private theorem same_cut_nonalternating {l r : Nat × Nat} (lo : l.1 < l.2) (ro : r.1 < r.2)
    {letter : Junction} {phase : Bool} (place : TunnelStep letter phase l r) (a b : Bool) :
    ¬ Alternates (wall l a) (wall r (a ^^ letter.switchWalls))
      (wall l b) (wall r (b ^^ letter.switchWalls)) := by
  cases letter <;> cases phase <;> cases a <;> cases b <;>
    simp [TunnelStep, BelowTunnel, InsideTunnel, wall, Junction.switchWalls, Alternates,
      Nat.min_def, Nat.max_def] at place ⊢ <;>
    repeat' first | split | omega

private theorem cut_exists (i : Fin (n + 1 - 1)) : ∃ j : Fin n, cut j = i :=
  ⟨Fin.cast (Nat.add_sub_cancel n 1) i, Fin.ext rfl⟩

/-- A wall order meets every stack check, including crosses between links
emitted by the same local junction. -/
theorem toRank_valid (layout : TunnelWallOrder first word) :
    ValidStack (Assignment.fromJunctions first word) layout.toRank := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨row, col⟩ ⟨other, j⟩ eq
    have same := layout.distinct eq
    have sameCol : col = j := congrArg Prod.snd same
    subst j
    have sameWall := congrArg (wallRow (tunnelPhase first word col)) (congrArg Prod.fst same)
    exact Prod.ext (by simpa only [wallRow_highWall] using sameWall) rfl
  · intro edge
    cases edge with
    | seam j =>
      rw [seam_phase]
      cases phase : tunnelPhase first word j
      · simpa [toRank, phase, highWall, Crease.first, Crease.second] using (layout.ordered j).not_gt
      · simpa [toRank, phase, highWall, Crease.first, Crease.second] using layout.ordered j
    | vertical row i =>
      obtain ⟨j, rfl⟩ := cut_exists i
      rw [vertical_phase, cut_first, cut_second]
      have different : j.castSucc ≠ j.succ := by
        intro eq
        have same : j.val = j.val + 1 := congrArg Fin.val eq
        omega
      have vertical := (tunnelStep_iff (layout.ordered j.castSucc) (layout.ordered j.succ)
        (layout.wall_different different) _ _).mp (layout.step j) row
      rw [← tunnelPhase_succ] at vertical
      simpa only [toRank, wall_wallInterval, Fin.lt_def] using vertical
  · intro e f side
    cases e with
    | seam i =>
      cases f with
      | seam j =>
        by_cases same : i = j
        · subst j
          simp [Crosses, Alternates]
        · have complement (k : Fin (n + 1)) :
              highWall (tunnelPhase first word k) 1 = !highWall (tunnelPhase first word k) 0 := by
            cases tunnelPhase first word k <;> simp [highWall]
          simpa only [Crosses, Crease.first, Crease.second, toRank, wall_wallInterval, ← complement] using
            seam_nonalternating (layout.ordered i) (layout.ordered j) (layout.laminar same)
              (highWall (tunnelPhase first word i) 0) (highWall (tunnelPhase first word j) 0)
      | vertical row i => by_cases even : i.val % 2 = 0 <;> simp [Crease.side, even] at side
    | vertical a i =>
      cases f with
      | seam j => by_cases even : i.val % 2 = 0 <;> simp [Crease.side, even] at side
      | vertical b k =>
        obtain ⟨j, rfl⟩ := cut_exists i
        obtain ⟨k, rfl⟩ := cut_exists k
        let leftWall := highWall (tunnelPhase first word j.castSucc) a
        let rightWall := highWall (tunnelPhase first word k.castSucc) b
        simp only [Crosses, cut_first, cut_second, toRank, highWall_succ]
        by_cases same : j = k
        · subst k
          exact (by
            simpa only [wall_wallInterval] using
              same_cut_nonalternating (layout.ordered j.castSucc) (layout.ordered j.succ)
                (layout.step j) leftWall rightWall)
        · exact layout.links j k same ((cut_side_iff j k a b).mp side) leftWall rightWall

/-- Strict membership in the interval between two ranks, independently
of the order of the two boundaries. -/
def BetweenWalls (a b x : Nat) : Prop :=
  (a < x ∧ x < b) ∨ (b < x ∧ x < a)

private theorem nonalternating_between {a b x y : Nat}
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (byne : b ≠ y)
    (checked : ¬ Alternates a b x y) : BetweenWalls a b x ↔ BetweenWalls a b y := by
  unfold Alternates BetweenWalls at *
  by_cases ab : a ≤ b <;> by_cases xy : x ≤ y <;>
    simp only [Nat.min_def, Nat.max_def, ab, xy, ↓reduceIte] at checked <;> omega

/-- Different cuts on the same folded side have disjoint incident columns. -/
theorem separated_cuts {j k : Fin n} (different : j ≠ k)
    (parity : j.val % 2 = k.val % 2) :
    j.castSucc ≠ k.castSucc ∧ j.castSucc ≠ k.succ ∧ j.succ ≠ k.castSucc ∧ j.succ ≠ k.succ := by
  have ne : j.val ≠ k.val := fun same => different (Fin.ext same)
  refine ⟨fun eq => ne (congrArg (fun i : Fin (n + 1) => i.val) eq), ?_, ?_, ?_⟩
  · intro eq
    have same : j.val = k.val + 1 := congrArg Fin.val eq
    omega
  · intro eq
    have same : j.val + 1 = k.val := congrArg Fin.val eq
    omega
  · intro eq
    have same : j.val + 1 = k.val + 1 := congrArg Fin.val eq
    omega

/-- Following a wall link preserves which side it is on relative to any
other link on the same side of the folded square. -/
theorem link_between_iff (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2) (a b : Bool) :
    let u := (layout.wallRank (a, j.castSucc)).val
    let v := (layout.wallRank (a ^^ (word j).switchWalls, j.succ)).val
    let x := (layout.wallRank (b, k.castSucc)).val
    let y := (layout.wallRank (b ^^ (word k).switchWalls, k.succ)).val
    BetweenWalls u v x ↔ BetweenWalls u v y := by
  intro u v x y
  obtain ⟨ax, ay, bx, byne⟩ := separated_cuts different parity
  have distinct {c d : Bool} {i l : Fin (n + 1)} (ne : i ≠ l) :
      (layout.wallRank (c, i)).val ≠ (layout.wallRank (d, l)).val :=
    fun eq => ne (congrArg Prod.snd (layout.distinct (Fin.ext eq)))
  exact nonalternating_between (distinct ax) (distinct ay) (distinct bx) (distinct byne)
    (layout.links j k different parity a b)

/-- If both walls of a tunnel lie between the endpoints of a link, both
walls of its neighbor do too, on that same side of the folded square. -/
theorem tunnel_between_link_iff (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2) (a : Bool) :
    let u := (layout.wallRank (a, j.castSucc)).val
    let v := (layout.wallRank (a ^^ (word j).switchWalls, j.succ)).val
    (∀ b : Bool, BetweenWalls u v (layout.wallRank (b, k.castSucc)).val) ↔
      (∀ b : Bool, BetweenWalls u v (layout.wallRank (b, k.succ)).val) := by
  intro u v
  have through (b : Bool) := layout.link_between_iff different parity a b
  constructor
  · intro h b
    have moved := (through (b ^^ (word k).switchWalls)).mp (h (b ^^ (word k).switchWalls))
    change BetweenWalls u v (layout.wallRank ((b ^^ (word k).switchWalls) ^^ (word k).switchWalls, k.succ)).val
      at moved
    cases switch : (word k).switchWalls <;> cases b <;> simpa [switch] using moved
  · intro h b
    exact (through b).mpr (h (b ^^ (word k).switchWalls))

private def inTunnel (t : Nat × Nat) (x : Nat) : Prop :=
  t.1 < x ∧ x < t.2

private theorem in_disjoint_tunnels_iff {l r : Nat × Nat} (lo : l.1 < l.2) (ro : r.1 < r.2)
    (disjoint : BelowTunnel l r ∨ BelowTunnel r l) {x : Nat}
    (lLo : x ≠ l.1) (lHi : x ≠ l.2) (rLo : x ≠ r.1) (rHi : x ≠ r.2) :
    inTunnel l x ∨ inTunnel r x ↔
      (BetweenWalls l.1 r.2 x ∧ ¬ BetweenWalls l.2 r.1 x) ∨
        (BetweenWalls l.2 r.1 x ∧ ¬ BetweenWalls l.1 r.2 x) := by
  unfold BelowTunnel at disjoint
  unfold inTunnel BetweenWalls
  omega

private theorem disjoint_step (layout : TunnelWallOrder first word) (j : Fin n)
    (switch : (word j).switchWalls = true) :
    BelowTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank j.succ) ∨
      BelowTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank j.castSucc) := by
  have order := layout.step j
  cases letter : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
    simp [letter, Junction.switchWalls] at switch <;>
    simp [letter, phase, TunnelStep] at order <;>
    first | exact Or.inl order | exact Or.inr order

private theorem in_disjoint_tunnels_link_iff (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (switch : (word j).switchWalls = true) (side : Bool) :
    let l := wallInterval layout.wallRank j.castSucc
    let r := wallInterval layout.wallRank j.succ
    let x := (layout.wallRank (side, k.castSucc)).val
    let y := (layout.wallRank (side ^^ (word k).switchWalls, k.succ)).val
    (inTunnel l x ∨ inTunnel r x) ↔ (inTunnel l y ∨ inTunnel r y) := by
  intro l r x y
  obtain ⟨ax, ay, bx, byne⟩ := separated_cuts different parity
  have diff {c d : Bool} {i h : Fin (n + 1)} (ne : i ≠ h) :
      (layout.wallRank (c, h)).val ≠ (layout.wallRank (d, i)).val :=
    fun eq => ne (congrArg Prod.snd (layout.distinct (Fin.ext eq.symm)))
  have membership {z : Nat} (lLo : z ≠ l.1) (lHi : z ≠ l.2) (rLo : z ≠ r.1) (rHi : z ≠ r.2) :=
    in_disjoint_tunnels_iff (layout.ordered j.castSucc) (layout.ordered j.succ)
      (disjoint_step layout j switch) lLo lHi rLo rHi
  have outer : BetweenWalls l.1 r.2 x ↔ BetweenWalls l.1 r.2 y := by
    simpa only [l, r, x, y, wallInterval, switch, Bool.false_xor] using
      layout.link_between_iff different parity false side
  have inner : BetweenWalls l.2 r.1 x ↔ BetweenWalls l.2 r.1 y := by
    simpa only [l, r, x, y, wallInterval, switch, Bool.true_xor, Bool.not_true] using
      layout.link_between_iff different parity true side
  rw [membership (diff ax) (diff ax) (diff bx) (diff bx),
    membership (diff ay) (diff ay) (diff byne) (diff byne),
    outer, inner]

private theorem both_walls_in_tunnels {d l r : Nat × Nat}
    (laminarR : BelowTunnel d r ∨ BelowTunnel r d ∨ InsideTunnel d r ∨ InsideTunnel r d)
    (lo : inTunnel l d.1 ∨ inTunnel r d.1) (hi : inTunnel l d.2 ∨ inTunnel r d.2) :
    InsideTunnel d l ∨ InsideTunnel d r := by
  unfold BelowTunnel InsideTunnel inTunnel at *
  omega

/-- A disjoint junction carries neighboring tunnels along with it. If
one tunnel of another junction on that side lies inside one of the two
tunnels, its neighbor also lies inside one of them. -/
theorem inside_disjoint_tunnels_iff (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (switch : (word j).switchWalls = true) :
    let l := wallInterval layout.wallRank j.castSucc
    let r := wallInterval layout.wallRank j.succ
    let d := wallInterval layout.wallRank k.castSucc
    let e := wallInterval layout.wallRank k.succ
    (InsideTunnel d l ∨ InsideTunnel d r) ↔ (InsideTunnel e l ∨ InsideTunnel e r) := by
  intro l r d e
  obtain ⟨_, _, bx, byne⟩ := separated_cuts different parity
  have within {i : Fin (n + 1)} {t : Nat × Nat}
      (inside : InsideTunnel (wallInterval layout.wallRank i) t) (a : Bool) :
      inTunnel t (layout.wallRank (a,i)).val := by
    have order : (layout.wallRank (false, i)).val < (layout.wallRank (true, i)).val := layout.ordered i
    unfold InsideTunnel wallInterval at inside
    cases a <;> unfold inTunnel <;> omega
  have insideWall {i : Fin (n + 1)} (atSide : InsideTunnel (wallInterval layout.wallRank i) l ∨
      InsideTunnel (wallInterval layout.wallRank i) r) (a : Bool) :
      inTunnel l (layout.wallRank (a,i)).val ∨ inTunnel r (layout.wallRank (a,i)).val := by
    exact atSide.imp (within · a) (within · a)
  have through (a : Bool) := in_disjoint_tunnels_link_iff layout different parity switch a
  constructor
  · intro source
    have low := (through false).mp (insideWall source false)
    have high := (through true).mp (insideWall source true)
    apply both_walls_in_tunnels (layout.laminar (Ne.symm byne))
    · cases hs : (word k).switchWalls
      · simpa [l, r, hs, wallInterval] using low
      · simpa [l, r, hs, wallInterval] using high
    · cases hs : (word k).switchWalls
      · simpa [l, r, hs, wallInterval] using high
      · simpa [l, r, hs, wallInterval] using low
  · intro target
    exact both_walls_in_tunnels (layout.laminar (Ne.symm bx))
      ((through false).mpr (insideWall target _)) ((through true).mpr (insideWall target _))

/-- An interval strictly contains one tunnel and lies strictly inside
the other. -/
def BetweenTunnels (middle a b : Nat × Nat) : Prop :=
  (InsideTunnel a middle ∧ InsideTunnel middle b) ∨ (InsideTunnel b middle ∧ InsideTunnel middle a)

private theorem betweenTunnels_iff {d l r : Nat × Nat}
    (nested : InsideTunnel l r ∨ InsideTunnel r l) :
    BetweenTunnels d l r ↔ BetweenWalls l.1 r.1 d.1 ∧ BetweenWalls l.2 r.2 d.2 := by
  unfold BetweenTunnels BetweenWalls InsideTunnel at *
  omega

private theorem bracket_order {l r : Nat × Nat} {low high : Nat} (lo : l.1 < l.2) (ro : r.1 < r.2)
    (nested : InsideTunnel l r ∨ InsideTunnel r l)
    (above : BetweenWalls l.1 r.1 low) (below : BetweenWalls l.2 r.2 high) : low < high := by
  unfold BetweenWalls InsideTunnel at *
  omega

/-- A tunnel between two nested tunnels at a turn stays between them
across its next link on that folded side. The link cannot switch walls,
so the other junction must also be a turn. -/
theorem between_turn_tunnels_iff (layout : TunnelWallOrder first word)
    {j k : Fin n} (different : j ≠ k) (parity : j.val % 2 = k.val % 2)
    (turn : (word j).switchWalls = false) :
    let l := wallInterval layout.wallRank j.castSucc
    let r := wallInterval layout.wallRank j.succ
    let d := wallInterval layout.wallRank k.castSucc
    let e := wallInterval layout.wallRank k.succ
    (BetweenTunnels d l r → BetweenTunnels e l r ∧ (word k).switchWalls = false) ∧
    (BetweenTunnels e l r → BetweenTunnels d l r ∧ (word k).switchWalls = false) := by
  intro l r d e
  have stepOrder := layout.step j
  have nested : InsideTunnel l r ∨ InsideTunnel r l := by
    change TunnelStep (word j) (tunnelPhase first word j.castSucc) l r at stepOrder
    generalize word j = letter at turn stepOrder
    cases letter <;> simp [Junction.switchWalls] at turn <;> simp [TunnelStep] at stepOrder
    · exact Or.inr stepOrder
    · exact Or.inl stepOrder
  have lowTransfers (a : Bool) : BetweenWalls l.1 r.1 (layout.wallRank (a, k.castSucc)).val ↔
      BetweenWalls l.1 r.1 (layout.wallRank (a ^^ (word k).switchWalls, k.succ)).val := by
    simpa only [l, r, wallInterval, turn, Bool.false_xor] using
      layout.link_between_iff different parity false a
  have highTransfers (a : Bool) : BetweenWalls l.2 r.2 (layout.wallRank (a, k.castSucc)).val ↔
      BetweenWalls l.2 r.2 (layout.wallRank (a ^^ (word k).switchWalls, k.succ)).val := by
    simpa only [l, r, wallInterval, turn, Bool.xor_false] using
      layout.link_between_iff different parity true a
  have belowUpper {x y : Nat} := bracket_order (layout.ordered j.castSucc) (layout.ordered j.succ) nested
    (low := x) (high := y)
  constructor
  · intro aInside
    obtain ⟨lo, hi⟩ := (betweenTunnels_iff nested).mp aInside
    have low := (lowTransfers false).mp lo
    have high := (highTransfers true).mp hi
    cases switch : (word k).switchWalls
    · exact ⟨(betweenTunnels_iff nested).mpr (by
        simpa only [e, wallInterval, switch, Bool.xor_false] using And.intro low high), rfl⟩
    · rw [switch] at low high
      exact (lt_asymm (layout.ordered k.succ) (belowUpper low high)).elim
  · intro bInside
    obtain ⟨lo, hi⟩ := (betweenTunnels_iff nested).mp bInside
    cases switch : (word k).switchWalls
    · have low := (lowTransfers false).mpr (by simpa only [e, wallInterval, switch, Bool.xor_false] using lo)
      have high := (highTransfers true).mpr (by simpa only [e, wallInterval, switch, Bool.xor_false] using hi)
      exact ⟨(betweenTunnels_iff nested).mpr ⟨low, high⟩, rfl⟩
    · have low := (lowTransfers true).mpr (by simpa only [e, wallInterval, switch, Bool.true_xor, Bool.not_true] using lo)
      have high := (highTransfers false).mpr (by simpa only [e, wallInterval, switch, Bool.false_xor] using hi)
      exact (lt_asymm (layout.ordered k.castSucc) (belowUpper low high)).elim

end TunnelWallOrder

/-- The tunnel immediately to the left of a ray in the direction of the
ray diagram's horizontal coordinate. -/
def leftTunnelColumn (word : List Junction) (j : Fin word.length) : Fin (word.length + 1) :=
  if GluingCandidate.goingRight word j.val then j.castSucc else j.succ

/-- The tunnel immediately to the right of a ray in diagram coordinates. -/
def rightTunnelColumn (word : List Junction) (j : Fin word.length) : Fin (word.length + 1) :=
  if GluingCandidate.goingRight word j.val then j.succ else j.castSucc

namespace TunnelWallOrder

theorem disjoint_ray_columns {first : Bool} {word : List Junction}
    (layout : TunnelWallOrder first word.get) (j : Fin word.length)
    (switch : (word.get j).switchWalls = true) :
    let l := wallInterval layout.wallRank (leftTunnelColumn word j)
    let r := wallInterval layout.wallRank (rightTunnelColumn word j)
    BelowTunnel l r ∨ BelowTunnel r l := by
  have separated := disjoint_step layout j switch
  cases dir : GluingCandidate.goingRight word j.val
  · simpa [leftTunnelColumn, rightTunnelColumn, dir, or_comm] using separated
  · simpa [leftTunnelColumn, rightTunnelColumn, dir] using separated

private theorem ray_of_disjoint_columns {first : Bool} {word : List Junction}
    (layout : TunnelWallOrder first word.get) (j : Fin word.length)
    (separated : BelowTunnel (wallInterval layout.wallRank (leftTunnelColumn word j))
        (wallInterval layout.wallRank (rightTunnelColumn word j)) ∨
      BelowTunnel (wallInterval layout.wallRank (rightTunnelColumn word j))
        (wallInterval layout.wallRank (leftTunnelColumn word j))) :
    (word.get j).switchWalls = true := by
  let l := wallInterval layout.wallRank j.castSucc
  let r := wallInterval layout.wallRank j.succ
  have lOrdered : l.1 < l.2 := layout.ordered j.castSucc
  have rOrdered : r.1 < r.2 := layout.ordered j.succ
  have stepOrder := layout.step j
  change TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc) l r at stepOrder
  have apart : BelowTunnel l r ∨ BelowTunnel r l := by
    cases dir : GluingCandidate.goingRight word j.val
    · simpa [leftTunnelColumn, rightTunnelColumn, dir, l, r, or_comm] using separated
    · simpa [leftTunnelColumn, rightTunnelColumn, dir, l, r] using separated
  by_contra failed
  have nested : InsideTunnel l r ∨ InsideTunnel r l := by
    generalize word.get j = letter at failed stepOrder
    cases letter <;> simp [Junction.switchWalls] at failed <;>
      simp [TunnelStep] at stepOrder
    · exact Or.inr stepOrder
    · exact Or.inl stepOrder
  unfold BelowTunnel at apart
  unfold InsideTunnel at nested
  omega

private theorem ray_columns_below_aux {l r : Nat × Nat}
    (lOrdered : l.1 < l.2) (rOrdered : r.1 < r.2)
    (letter : Junction) (first even dir : Bool) (switch : letter.switchWalls = true)
    (stepOrder : TunnelStep letter (first ^^ (even ^^ dir)) l r) :
    (if dir then BelowTunnel l r else BelowTunnel r l) ↔
      (first ^^ (even ^^ (letter == .south))) = true := by
  cases letter <;> simp [Junction.switchWalls] at switch
  all_goals
    cases first <;> cases even <;> cases dir <;>
      simp [TunnelStep, BelowTunnel] at stepOrder ⊢ <;> omega

/-- For a north or south junction, the order of the two tunnels in
diagram coordinates depends on the marker and the parity of the cut. -/
theorem ray_columns_below_iff {first : Bool} {word : List Junction}
    (layout : TunnelWallOrder first word.get) (j : Fin word.length)
    (switch : (word.get j).switchWalls = true) :
    BelowTunnel (wallInterval layout.wallRank (leftTunnelColumn word j))
      (wallInterval layout.wallRank (rightTunnelColumn word j)) ↔
    (first ^^ (decide (j.val % 2 = 0) ^^ (word.get j == .south))) = true := by
  have stepOrder := layout.step j
  rw [tunnelPhase_eq_ray_direction] at stepOrder
  have rule := ray_columns_below_aux (layout.ordered j.castSucc) (layout.ordered j.succ) (word.get j)
    first (decide (j.val % 2 = 0)) (GluingCandidate.goingRight word j.val) switch stepOrder
  cases dir : GluingCandidate.goingRight word j.val <;>
    simpa [leftTunnelColumn, rightTunnelColumn, dir] using rule

/-- A ray whose left tunnel lies below its right tunnel satisfies the
local crease step when its letter and cut parity prescribe that order. -/
theorem ray_step_of_left_below {first : Bool} {word : List Junction} {j : Fin word.length}
    {l r : Nat × Nat} (switch : (word.get j).switchWalls = true)
    (direction : (first ^^ (decide (j.val % 2 = 0) ^^ (word.get j == .south))) = true)
    (walls : if GluingCandidate.goingRight word j.val then BelowTunnel l r else BelowTunnel r l) :
    TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc) l r := by
  rw [tunnelPhase_eq_ray_direction]
  change TunnelStep (word.get j)
    (first ^^ (decide (j.val % 2 = 0) ^^ GluingCandidate.goingRight word j.val)) l r
  generalize (decide (j.val % 2 = 0)) = even at direction ⊢
  cases letter : word.get j <;> simp only [letter, Junction.switchWalls] at switch
  all_goals
    cases first <;> cases even <;> cases h : GluingCandidate.goingRight word j.val <;>
      simp_all [TunnelStep]

/-- A pair of junctions with nested corresponding tunnels has equal
north/south markers exactly when both cuts are on the same folded side. -/
theorem aligned_nested_rays_iff {first : Bool} {word : List Junction}
    (layout : TunnelWallOrder first word.get) {j k : Fin word.length}
    (switch : (word.get j).switchWalls = true)
    (leftInside : InsideTunnel (wallInterval layout.wallRank (leftTunnelColumn word k))
      (wallInterval layout.wallRank (leftTunnelColumn word j)))
    (rightInside : InsideTunnel (wallInterval layout.wallRank (rightTunnelColumn word k))
      (wallInterval layout.wallRank (rightTunnelColumn word j))) :
    word.get j = word.get k ↔ j.val % 2 = k.val % 2 := by
  let l := wallInterval layout.wallRank (leftTunnelColumn word j)
  let r := wallInterval layout.wallRank (rightTunnelColumn word j)
  let a := wallInterval layout.wallRank (leftTunnelColumn word k)
  let b := wallInterval layout.wallRank (rightTunnelColumn word k)
  have before : BelowTunnel l r → BelowTunnel a b :=
    fun lr => leftInside.2.trans (lr.trans rightInside.1)
  have after : BelowTunnel r l → BelowTunnel b a :=
    fun rl => rightInside.2.trans (rl.trans leftInside.1)
  have disjoint : BelowTunnel l r ∨ BelowTunnel r l := disjoint_ray_columns layout j switch
  have smaller : BelowTunnel a b ∨ BelowTunnel b a := disjoint.imp before after
  have kSwitch := ray_of_disjoint_columns layout k smaller
  have same : BelowTunnel l r ↔ BelowTunnel a b := by
    refine ⟨before, fun ab => disjoint.resolve_right ?_⟩
    intro rl
    have ba := after rl
    have aOrdered : a.1 < a.2 := layout.ordered (leftTunnelColumn word k)
    have bOrdered : b.1 < b.2 := layout.ordered (rightTunnelColumn word k)
    unfold BelowTunnel at ab ba
    omega
  change BelowTunnel (wallInterval layout.wallRank (leftTunnelColumn word j))
      (wallInterval layout.wallRank (rightTunnelColumn word j)) ↔
    BelowTunnel (wallInterval layout.wallRank (leftTunnelColumn word k))
      (wallInterval layout.wallRank (rightTunnelColumn word k)) at same
  rw [ray_columns_below_iff layout j switch, ray_columns_below_iff layout k kSwitch] at same
  have ray_injective {a b : Junction} (aSwitch : a.switchWalls = true) (bSwitch : b.switchWalls = true)
      (code : (a == .south) = (b == .south)) : a = b := by
    cases a <;> cases b <;> simp_all [Junction.switchWalls]
  have labels :
      word.get j = word.get k ↔ (word.get j == .south) = (word.get k == .south) :=
    ⟨congrArg fun letter : Junction => letter == .south, ray_injective switch kSwitch⟩
  have phases : j.val % 2 = k.val % 2 ↔ decide (j.val % 2 = 0) = decide (k.val % 2 = 0) := by
    refine ⟨congrArg fun p : Nat => decide (p = 0), ?_⟩
    intro eq
    by_cases jEven : j.val % 2 = 0 <;> by_cases kEven : k.val % 2 = 0 <;>
      simp [jEven, kEven] at eq <;> omega
  rw [labels, phases]
  generalize (word.get j == .south) = a at same ⊢
  generalize (word.get k == .south) = b at same ⊢
  generalize (decide (j.val % 2 = 0)) = jEven at same ⊢
  generalize (decide (k.val % 2 = 0)) = kEven at same ⊢
  cases first <;> cases jEven <;> cases kEven <;> cases a <;> cases b <;> simp_all

/-- Aligned nested rays on the same folded side have the same marker. -/
theorem aligned_nested_rays {first : Bool} {word : List Junction}
    (layout : TunnelWallOrder first word.get) {j k : Fin word.length}
    (parity : j.val % 2 = k.val % 2) (switch : (word.get j).switchWalls = true)
    (leftInside : InsideTunnel (wallInterval layout.wallRank (leftTunnelColumn word k))
      (wallInterval layout.wallRank (leftTunnelColumn word j)))
    (rightInside : InsideTunnel (wallInterval layout.wallRank (rightTunnelColumn word k))
      (wallInterval layout.wallRank (rightTunnelColumn word j))) :
    word.get j = word.get k :=
  (aligned_nested_rays_iff layout switch leftInside rightInside).mpr parity

end TunnelWallOrder

/-- The layer-order model can equivalently be expressed in terms of
laminar ordered wall intervals and noncrossing links between columns. -/
theorem flatFoldable_iff_tunnelWallOrder {n : Nat} (first : Bool) (word : Fin n → Junction) :
    FlatFoldable (Assignment.fromJunctions first word) ↔ Nonempty (TunnelWallOrder first word) :=
  ⟨fun ⟨_, valid⟩ => ⟨TunnelWallOrder.ofStack valid⟩,
    fun ⟨layout⟩ => ⟨layout.toRank, layout.toRank_valid⟩⟩

end MapFolding
