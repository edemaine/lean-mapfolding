import MapFolding.SlabOrder

/-! A horizontal sweep recovers the vertical order of the centerline runs
from the unordered gaps and the local change at each station. The path of
gaps may include two distinguished exterior walls. -/

namespace MapFolding.SlabSweep

variable {α : Type*}

/-- Oriented gaps between consecutive walls listed from bottom to top. -/
def gaps (walls : List α) : List (α × α) :=
  walls.zip walls.tail

private theorem gaps_join (before : List α) (wall : α) (after : List α) :
    gaps (before ++ wall :: after) = gaps (before ++ [wall]) ++ gaps (wall :: after) := by
  induction before with
  | nil => simp [gaps]
  | cons a before ih =>
    cases before with
    | nil => simp [gaps]
    | cons b before =>
      simp only [gaps, List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
      rw [ih]

/-- The number of times a wall occurs as an endpoint of a gap. -/
def endpointCount [DecidableEq α] (a : α) (edges : List (α × α)) : Nat :=
  (edges.map Prod.fst).count a + (edges.map Prod.snd).count a

private theorem gap_lowers_sublist (walls : List α) : ((gaps walls).map Prod.fst).Sublist walls := by
  induction walls with
  | nil => simp [gaps]
  | cons a tail ih =>
    cases tail with
    | nil => simp [gaps]
    | cons b tail => exact ih.cons_cons a

theorem gap_uppers_nodup {walls : List α} (distinct : walls.Nodup) :
    ((gaps walls).map Prod.snd).Nodup := by
  unfold gaps
  rw [List.map_snd_zip (by simp)]
  exact distinct.tail

/-- A wall incident to two gaps has one gap below it. -/
theorem incoming_of_endpointCount_two [DecidableEq α] {walls : List α} (distinct : walls.Nodup)
    {a : α} (count : endpointCount a (gaps walls) = 2) : ∃ b, (b, a) ∈ gaps walls := by
  have lower : ((gaps walls).map Prod.fst).count a ≤ 1 :=
    List.nodup_iff_count_le_one.mp ((gap_lowers_sublist walls).nodup distinct) _
  have upper : a ∈ (gaps walls).map Prod.snd :=
    List.count_pos_iff.mp (by unfold endpointCount at count; omega)
  obtain ⟨⟨b, c⟩, mem, eq⟩ := List.mem_map.mp upper
  exact ⟨b, eq ▸ mem⟩

theorem endpointCount_pos [DecidableEq α] (a : α) (edges : List (α × α)) :
    0 < endpointCount a edges ↔ ∃ e ∈ edges, e.1 = a ∨ e.2 = a := by
  simp only [endpointCount, Nat.add_pos_iff_pos_or_pos, List.count_pos_iff, List.mem_map]
  constructor
  · rintro (⟨e, h, eq⟩ | ⟨e, h, eq⟩)
    · exact ⟨e, h, Or.inl eq⟩
    · exact ⟨e, h, Or.inr eq⟩
  · rintro ⟨e, h, eq | eq⟩
    · exact Or.inl ⟨e, h, eq⟩
    · exact Or.inr ⟨e, h, eq⟩

theorem endpointCount_perm [DecidableEq α] (a : α) {xs ys : List (α × α)}
    (perm : xs.Perm ys) : endpointCount a xs = endpointCount a ys := by
  simp only [endpointCount, (perm.map Prod.fst).count_eq, (perm.map Prod.snd).count_eq]

private theorem endpointCount_append [DecidableEq α] (a : α) (xs ys : List (α × α)) :
    endpointCount a (xs ++ ys) = endpointCount a xs + endpointCount a ys := by
  simp only [endpointCount, List.map_append, List.count_append]
  omega

/-- Interior walls are incident to two gaps. Both end walls contribute
one endpoint to the count. -/
theorem endpointCount_gaps [DecidableEq α] (a lower upper : α) (middle : List α) :
    endpointCount a (gaps (lower :: (middle ++ [upper]))) =
      endpointCount a [(lower, upper)] + 2 * middle.count a := by
  induction middle generalizing lower with
  | nil => simp [gaps]
  | cons b middle ih =>
    have split := gaps_join [lower] b (middle ++ [upper])
    change gaps (lower :: ((b :: middle) ++ [upper])) =
      [(lower, b)] ++ gaps (b :: (middle ++ [upper])) at split
    rw [split, endpointCount_append, ih]
    simp only [endpointCount, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
      beq_iff_eq, Nat.zero_add]
    omega

private theorem gaps_splice (before middle after : List α) (lower upper : α) :
    gaps (before ++ lower :: (middle ++ upper :: after)) =
      gaps (before ++ [lower]) ++ gaps (lower :: (middle ++ [upper])) ++ gaps (upper :: after) := by
  rw [gaps_join before]
  change gaps (before ++ [lower]) ++ gaps ((lower :: middle) ++ upper :: after) = _
  rw [gaps_join (lower :: middle), List.append_assoc]
  rfl

private theorem mem_gaps_iff {walls : List α} {a b : α} :
    (a, b) ∈ gaps walls ↔
      ∃ (i : Nat) (hi : i < walls.length) (hj : i + 1 < walls.length),
        walls[i] = a ∧ walls[i + 1] = b := by
  unfold gaps
  constructor
  · intro mem
    obtain ⟨i, bound, eq⟩ := List.mem_iff_getElem.mp mem
    have span : i < walls.tail.length :=
      (show i < min walls.length walls.tail.length by simpa only [List.length_zip] using bound).trans_le
        (Nat.min_le_right _ _)
    have next : i + 1 < walls.length := by rw [List.length_tail] at span; omega
    rw [List.getElem_zip, List.getElem_tail] at eq
    exact ⟨i, by omega, next, Prod.mk.inj eq⟩
  · rintro ⟨i, hi, hj, eqA, eqB⟩
    have hi' : i < (walls.zip walls.tail).length := by
      simp only [List.length_zip, List.length_tail]
      omega
    exact List.mem_iff_getElem.mpr ⟨i, hi', by rw [List.getElem_zip, List.getElem_tail, eqA, eqB]⟩

private theorem vertex_of_gap {walls : List α} {edge : α × α} (mem : edge ∈ gaps walls) :
    edge.1 ∈ walls ∧ edge.2 ∈ walls := by
  rcases edge with ⟨a, b⟩
  obtain ⟨_, hi, hj, rfl, rfl⟩ := mem_gaps_iff.mp mem
  exact ⟨List.getElem_mem hi, List.getElem_mem hj⟩

/-- A wall of a vertical order has at most one predecessor. -/
theorem lower_wall_unique {walls : List α} (distinct : walls.Nodup) {a b c : α}
    (ac : (a, c) ∈ gaps walls) (bc : (b, c) ∈ gaps walls) : a = b := by
  obtain ⟨i, _, hi, lo, upper⟩ := mem_gaps_iff.mp ac
  obtain ⟨j, _, hj, lo', upper'⟩ := mem_gaps_iff.mp bc
  have nextEq : i + 1 = j + 1 := distinct.getElem_inj_iff.mp (upper.trans upper'.symm)
  have same := Nat.succ.inj nextEq
  subst j
  exact lo.symm.trans lo'

private theorem pairwise_of_increasing_gaps (rank : α → Nat) {walls : List α}
    (increasing : ∀ e ∈ gaps walls, rank e.1 < rank e.2) : walls.Pairwise (fun a b => rank a < rank b) := by
  induction walls with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b tail =>
      have step : rank a < rank b := increasing (a, b) (by simp [gaps])
      have later : (b :: tail).Pairwise (fun a b => rank a < rank b) :=
        ih (fun e h => increasing e (List.mem_cons_of_mem _ h))
      refine List.pairwise_cons.mpr ⟨?_, later⟩
      intro v mem
      rcases List.mem_cons.mp mem with rfl | after
      · exact step
      · exact step.trans ((List.pairwise_cons.mp later).1 v after)

/-- If two walls both occur in an ordered slab, the one with larger
rank has an incoming gap. Its predecessor ranks at least as high as
the other wall. -/
theorem incoming_gap_of_lower_wall (rank : α → Nat) {walls : List α}
    (increasing : ∀ e ∈ gaps walls, rank e.1 < rank e.2) {low high : α}
    (loMem : low ∈ walls) (hiMem : high ∈ walls) (lt : rank low < rank high) :
    ∃ previous, (previous, high) ∈ gaps walls ∧ rank low ≤ rank previous := by
  obtain ⟨i, iBound, atLow⟩ := List.mem_iff_getElem.mp loMem
  obtain ⟨j, jBound, atHigh⟩ := List.mem_iff_getElem.mp hiMem
  have ordered := List.pairwise_iff_getElem.mp (pairwise_of_increasing_gaps rank increasing)
  have before : i < j := by
    rcases lt_trichotomy i j with before | equal | after
    · exact before
    · subst j
      exact ((lt.ne) (congrArg rank (atLow.symm.trans atHigh))).elim
    · exact (lt_asymm lt (atHigh ▸ atLow ▸ ordered j i jBound iBound after)).elim
  let k := j - 1
  have next : k + 1 = j := by dsimp [k]; omega
  have kBound : k < walls.length := by omega
  have nextBound : k + 1 < walls.length := next.symm ▸ jBound
  have highAt : walls[k + 1] = high := by simpa only [next] using atHigh
  refine ⟨walls[k], mem_gaps_iff.mpr ⟨k, kBound, nextBound, rfl, highAt⟩, ?_⟩
  rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with equal | earlier
  · subst i
    exact (congrArg rank atLow).symm.le
  · exact (atLow ▸ ordered i k iBound kBound earlier).le

private theorem vertex_has_gap {walls : List α} (size : 2 ≤ walls.length) {x : α}
    (mem : x ∈ walls) : ∃ edge ∈ gaps walls, edge.1 = x ∨ edge.2 = x := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  by_cases next : i + 1 < walls.length
  · exact ⟨(x, walls[i + 1]), mem_gaps_iff.mpr ⟨i, hi, next, eq, rfl⟩, Or.inl rfl⟩
  · let j := i - 1
    have ji : j + 1 = i := by dsimp [j]; omega
    have hj : j < walls.length := by omega
    have hj' : j + 1 < walls.length := by omega
    exact ⟨(walls[j], x), mem_gaps_iff.mpr ⟨j, hj, hj', rfl, by simpa only [ji] using eq⟩, Or.inr rfl⟩

/-- In a chain with distinct walls, any nonempty path whose gaps all occur
in the chain occurs there consecutively, provided its first wall occurs. -/
theorem infix_of_gaps {walls patch : List α} (nodup : walls.Nodup) (ne : patch ≠ [])
    (first : patch.head ne ∈ walls)
    (available : ∀ edge ∈ gaps patch, edge ∈ gaps walls) : patch <:+: walls := by
  obtain ⟨start, hs, eqStart⟩ := List.mem_iff_getElem.mp first
  have path (i : Nat) (hi : i < patch.length) :
      ∃ bound : start + i < walls.length, walls[start + i] = patch[i] := by
    induction i with
    | zero =>
      have head : patch[0] = patch.head ne := by
        cases patch with
        | nil => exact (ne rfl).elim
        | cons => rfl
      exact ⟨by simpa only [Nat.add_zero] using hs, by simpa only [Nat.add_zero, head] using eqStart⟩
    | succ i ih =>
      have earlier : i < patch.length := by omega
      obtain ⟨bound, prev⟩ := ih earlier
      have wanted : (patch[i], patch[i + 1]) ∈ gaps patch := mem_gaps_iff.mpr ⟨i, earlier, hi, rfl, rfl⟩
      obtain ⟨j, hj, hj', eq, next⟩ := mem_gaps_iff.mp (available _ wanted)
      have eqIndex : start + i = j := nodup.getElem_inj_iff.mp (prev.trans eq.symm)
      exact ⟨by omega, by simpa only [← eqIndex, Nat.add_assoc] using next⟩
  apply List.infix_iff_getElem?.mpr
  have last : patch.length - 1 < patch.length := by
    have : 0 < patch.length := List.length_pos_iff.mpr ne
    omega
  obtain ⟨bound, _⟩ := path (patch.length - 1) last
  exact ⟨start, by omega, fun i hi => by
    obtain ⟨found, eq⟩ := path i hi
    rw [Nat.add_comm i start, List.getElem?_eq_getElem found, eq]⟩


/-- At a station the unordered gaps of one local path disappear and the
gaps of another path with the same ends appear. New interior walls were
absent from all previous gaps. Unchanged gaps may occur in any list order. -/
structure GapMove (before after : List (α × α)) where
  lower : α
  upper : α
  removed : List α
  inserted : List α
  unchanged : List (α × α)
  beforeGaps : before.Perm (gaps (lower :: (removed ++ [upper])) ++ unchanged)
  afterGaps : after.Perm (gaps (lower :: (inserted ++ [upper])) ++ unchanged)
  insertedNodup : inserted.Nodup
  fresh : ∀ a ∈ inserted, ∀ edge ∈ before, edge.1 ≠ a ∧ edge.2 ≠ a

/-- A local replacement of unordered gaps changes a contiguous piece of
the vertical order. Every wall outside the piece keeps its relative order. -/
theorem GapMove.splice {before after : List (α × α)} (move : GapMove before after)
    {walls : List α} (nodup : walls.Nodup) (reads : (gaps walls).Perm before) :
    ∃ pre post : List α,
      walls = pre ++ move.lower :: (move.removed ++ move.upper :: post) ∧
      (pre ++ move.lower :: (move.inserted ++ move.upper :: post)).Nodup ∧
      (gaps (pre ++ move.lower :: (move.inserted ++ move.upper :: post))).Perm after ∧
      (∀ a ∈ move.inserted, a ∉ walls) := by
  let old := move.lower :: (move.removed ++ [move.upper])
  have size : 2 ≤ old.length := by simp [old]
  have available (edge : α × α) (mem : edge ∈ gaps old) : edge ∈ gaps walls :=
    (reads.trans move.beforeGaps).mem_iff.mpr (List.mem_append_left _ mem)
  have lowerIn : move.lower ∈ walls := by
    obtain ⟨edge, mem, hl | hl⟩ := vertex_has_gap size (show move.lower ∈ old by simp [old])
    · exact hl ▸ (vertex_of_gap (available edge mem)).1
    · exact hl ▸ (vertex_of_gap (available edge mem)).2
  obtain ⟨pre, post, eq⟩ := infix_of_gaps nodup (show old ≠ [] by simp [old]) lowerIn available
  have split : walls = pre ++ move.lower :: (move.removed ++ move.upper :: post) := by
    simpa [old, List.append_assoc] using eq.symm
  let left := pre ++ [move.lower]
  let right := move.upper :: post
  let oldGaps := gaps old
  let newGaps := gaps (move.lower :: (move.inserted ++ [move.upper]))
  have oldEq : walls = left ++ move.removed ++ right := by
    simpa [left, right, List.append_assoc] using split
  have fresh (a : α) (ha : a ∈ move.inserted) : a ∉ walls := by
    have enough : 2 ≤ walls.length := by rw [split]; simp only [List.length_append, List.length_cons]; omega
    intro seen
    obtain ⟨edge, mem, ha' | ha'⟩ := vertex_has_gap enough seen
    · exact (move.fresh a ha edge (reads.mem_iff.mp mem)).1 ha'
    · exact (move.fresh a ha edge (reads.mem_iff.mp mem)).2 ha'
  have stays : (left ++ right).Nodup := by
    rw [oldEq, List.append_assoc] at nodup
    exact (List.Sublist.append (List.Sublist.refl left) (List.sublist_append_right _ _)).nodup nodup
  obtain ⟨leftDup, rightDup, apart⟩ := List.nodup_append.mp stays
  have leftOld : ∀ a ∈ left, a ∈ walls := by
    intro a ha
    rw [oldEq]
    exact List.mem_append_left _ (List.mem_append_left _ ha)
  have rightOld : ∀ a ∈ right, a ∈ walls := by
    intro a ha
    rw [oldEq]
    exact List.mem_append_right _ ha
  have newDup : (left ++ move.inserted ++ right).Nodup := by
    rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨leftDup, List.nodup_append.mpr ⟨move.insertedNodup, rightDup, ?_⟩, ?_⟩
    · rintro a ha b hb rfl
      exact fresh a ha (rightOld a hb)
    · intro a ha b mem
      rcases List.mem_append.mp mem with ins | right
      · rintro rfl
        exact fresh a ins (leftOld a ha)
      · exact apart a ha b right
  have slide (xs : List (α × α)) :
      (gaps left ++ xs ++ gaps right).Perm (xs ++ (gaps left ++ gaps right)) := by
    rw [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  have oldPerm : (gaps left ++ gaps right).Perm move.unchanged := by
    have fromWalls := reads.trans move.beforeGaps
    rw [split, gaps_splice] at fromWalls
    change (gaps left ++ oldGaps ++ gaps right).Perm (oldGaps ++ move.unchanged) at fromWalls
    exact (List.perm_append_left_iff _).mp ((slide oldGaps).symm.trans fromWalls)
  refine ⟨pre, post, split, ?_, ?_, fresh⟩
  · simpa [left, right, List.append_assoc] using newDup
  rw [gaps_splice]
  exact (slide newGaps).trans ((oldPerm.append_left newGaps).trans move.afterGaps.symm)


/-- One gap piece, present from its left station up to its right station.
The two ends may be neighboring sweep positions or may contain other stations. -/
structure GapInterval (α : Type*) where
  left : Nat
  right : Nat
  positive : left < right
  walls : α × α

namespace GapInterval

private def covers (i : Nat) (p : GapInterval α) : Bool :=
  decide (p.left ≤ i ∧ i < p.right)

/-- The unsorted collection of gaps intersecting a slab. -/
def atSlab (pieces : List (GapInterval α)) (i : Nat) : List (α × α) :=
  (pieces.filter (covers i)).map GapInterval.walls

theorem mem_atSlab_iff {pieces : List (GapInterval α)} {edge : α × α} {i : Nat} :
    edge ∈ atSlab pieces i ↔ ∃ p ∈ pieces, p.left ≤ i ∧ i < p.right ∧ p.walls = edge := by
  simp only [atSlab, List.mem_map, List.mem_filter, covers, decide_eq_true_eq, and_assoc]

theorem walls_mem_atSlab {pieces : List (GapInterval α)} {p : GapInterval α} {i : Nat}
    (mem : p ∈ pieces) (started : p.left ≤ i) (live : i < p.right) :
    p.walls ∈ atSlab pieces i :=
  mem_atSlab_iff.mpr ⟨p, mem, started, live, rfl⟩

/-- The gaps that start at this station. -/
def startsAt (pieces : List (GapInterval α)) (i : Nat) : List (α × α) :=
  (pieces.filter fun p => decide (p.left = i)).map GapInterval.walls

/-- The gaps that end at this station. -/
def endsAt (pieces : List (GapInterval α)) (i : Nat) : List (α × α) :=
  (pieces.filter fun p => decide (p.right = i)).map GapInterval.walls

/-- At the first slab all live intervals have left endpoint zero. -/
theorem atSlab_zero (pieces : List (GapInterval α)) : atSlab pieces 0 = startsAt pieces 0 := by
  unfold atSlab startsAt
  congr 1
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp only [covers, decide_eq_true_eq, Nat.le_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, h ▸ p.positive⟩⟩

private def persists (pieces : List (GapInterval α)) (i : Nat) : List (α × α) :=
  (pieces.filter fun p => decide (p.left ≤ i ∧ i + 1 < p.right)).map GapInterval.walls

private theorem split_atSlab (pieces : List (GapInterval α)) (i : Nat) :
    (atSlab pieces i).Perm (endsAt pieces (i + 1) ++ persists pieces i) ∧
      (atSlab pieces (i + 1)).Perm (startsAt pieces (i + 1) ++ persists pieces i) := by
  have ends (p : GapInterval α) :
      (decide (p.right = i + 1) && covers i p) = decide (p.right = i + 1) := by
    have positive := p.positive
    apply Bool.eq_iff_iff.mpr
    simp [covers]
    omega
  have begins (p : GapInterval α) :
      (decide (p.left = i + 1) && covers (i + 1) p) = decide (p.left = i + 1) := by
    have positive := p.positive
    apply Bool.eq_iff_iff.mpr
    simp [covers]
    omega
  have carryLeft (p : GapInterval α) :
      (!decide (p.right = i + 1) && covers i p) = decide (p.left ≤ i ∧ i + 1 < p.right) := by
    apply Bool.eq_iff_iff.mpr
    simp [covers]
    omega
  have carryRight (p : GapInterval α) :
      (!decide (p.left = i + 1) && covers (i + 1) p) = decide (p.left ≤ i ∧ i + 1 < p.right) := by
    apply Bool.eq_iff_iff.mpr
    simp [covers]
    omega
  constructor
  · have split := (List.filter_append_perm
      (fun p : GapInterval α => decide (p.right = i + 1)) (pieces.filter (covers i))).symm.map
      GapInterval.walls
    simpa only [atSlab, endsAt, persists, List.map_append, List.filter_filter, ends, carryLeft] using split
  · have split := (List.filter_append_perm
      (fun p : GapInterval α => decide (p.left = i + 1)) (pieces.filter (covers (i + 1)))).symm.map
      GapInterval.walls
    simpa only [atSlab, startsAt, persists, List.map_append, List.filter_filter, begins, carryRight] using split

/-- Only the gaps beginning or ending at the station change the number
of gap endpoints incident to a wall. -/
theorem endpointCount_step [DecidableEq α] (pieces : List (GapInterval α)) (i : Nat) (a : α) :
    endpointCount a (atSlab pieces (i + 1)) + endpointCount a (endsAt pieces (i + 1)) =
      endpointCount a (atSlab pieces i) + endpointCount a (startsAt pieces (i + 1)) := by
  obtain ⟨before, after⟩ := split_atSlab pieces i
  rw [endpointCount_perm a before, endpointCount_perm a after, endpointCount_append, endpointCount_append]
  omega

/-- Checking only the intervals that end and begin at a station gives its
gap move. All other live intervals contribute the same gaps on both sides. -/
def move (pieces : List (GapInterval α)) (i : Nat) (lower upper : α)
    (removed inserted : List α)
    (leaving : (endsAt pieces (i + 1)).Perm (gaps (lower :: (removed ++ [upper]))))
    (entering : (startsAt pieces (i + 1)).Perm (gaps (lower :: (inserted ++ [upper]))))
    (unique : inserted.Nodup)
    (fresh : ∀ a ∈ inserted, ∀ edge ∈ atSlab pieces i, edge.1 ≠ a ∧ edge.2 ≠ a) :
    GapMove (atSlab pieces i) (atSlab pieces (i + 1)) where
  lower := lower
  upper := upper
  removed := removed
  inserted := inserted
  unchanged := persists pieces i
  beforeGaps := (split_atSlab pieces i).1.trans (leaving.append_right _)
  afterGaps := (split_atSlab pieces i).2.trans (entering.append_right _)
  insertedNodup := unique
  fresh := fresh

end GapInterval

section Ordered

variable [DecidableEq α]

/-- Strict bottom-to-top comparison between two walls present in a slab. -/
def Precedes (walls : List α) (a b : α) : Prop :=
  a ∈ walls ∧ b ∈ walls ∧ walls.idxOf a < walls.idxOf b

theorem precedes_of_gap {walls : List α} (nodup : walls.Nodup) {a b : α}
    (gap : (a, b) ∈ gaps walls) : Precedes walls a b := by
  obtain ⟨i, hi, hj, eqA, eqB⟩ := mem_gaps_iff.mp gap
  exact ⟨eqA ▸ List.getElem_mem hi, eqB ▸ List.getElem_mem hj, by
    rw [← eqA, ← eqB, nodup.idxOf_getElem, nodup.idxOf_getElem]
    omega⟩

/-- No wall of a slab lies strictly between the endpoints of a gap. -/
theorem no_between_of_gap {walls : List α} (nodup : walls.Nodup) {a b c : α}
    (gap : (a, b) ∈ gaps walls) (ac : Precedes walls a c) (cb : Precedes walls c b) : False := by
  obtain ⟨i, hi, hj, eqA, eqB⟩ := mem_gaps_iff.mp gap
  have lower := ac.2.2
  have upper := cb.2.2
  rw [← eqA, nodup.idxOf_getElem] at lower
  rw [← eqB, nodup.idxOf_getElem] at upper
  omega

private theorem precedes_append_insert {left middle right : List α} {a b : α}
    (aStays : a ∈ left ++ right) (bStays : b ∈ left ++ right)
    (aOff : a ∉ middle) (bOff : b ∉ middle) :
    Precedes (left ++ middle ++ right) a b ↔ Precedes (left ++ right) a b := by
  have mem {c : α} (h : c ∈ left ++ right) : c ∈ left ++ middle ++ right := by
    rcases List.mem_append.mp h with l | r
    · exact List.mem_append_left _ (List.mem_append_left _ l)
    · exact List.mem_append_right _ r
  simp only [Precedes, mem aStays, mem bStays, aStays, bStays, true_and]
  rw [List.append_assoc]
  by_cases al : a ∈ left <;> by_cases bl : b ∈ left
  · simp only [List.idxOf_append_of_mem al, List.idxOf_append_of_mem bl]
  · simp only [List.idxOf_append_of_mem al, List.idxOf_append_of_notMem bl, List.idxOf_append_of_notMem bOff]
    have h := List.idxOf_lt_length_iff.mpr al
    omega
  · simp only [List.idxOf_append_of_notMem al, List.idxOf_append_of_notMem aOff, List.idxOf_append_of_mem bl]
    have h := List.idxOf_lt_length_iff.mpr bl
    omega
  · simp only [List.idxOf_append_of_notMem al, List.idxOf_append_of_notMem bl,
      List.idxOf_append_of_notMem aOff, List.idxOf_append_of_notMem bOff]
    omega

/-- A move preserves every comparison between two walls present on both
sides of the station. -/
theorem GapMove.realize {before after : List (α × α)} (move : GapMove before after)
    {walls : List α} (nodup : walls.Nodup) (reads : (gaps walls).Perm before) :
    ∃ next : List α, next.Nodup ∧ 2 ≤ next.length ∧ (gaps next).Perm after ∧
      ∀ {a b}, a ∈ walls → b ∈ walls → a ∈ next → b ∈ next →
        (Precedes walls a b ↔ Precedes next a b) := by
  obtain ⟨pre, post, shape, nextDup, nextGaps, fresh⟩ := move.splice nodup reads
  let left := pre ++ [move.lower]
  let right := move.upper :: post
  have oldEq : walls = left ++ move.removed ++ right := by
    simpa [left, right, List.append_assoc] using shape
  let next := left ++ move.inserted ++ right
  have nextEq : next = pre ++ move.lower :: (move.inserted ++ move.upper :: post) := by
    simp [next, left, right, List.append_assoc]
  have size : 2 ≤ next.length := by rw [nextEq]; simp only [List.length_append, List.length_cons]; omega
  refine ⟨next, nextEq.symm ▸ nextDup, size, nextEq.symm ▸ nextGaps, ?_⟩
  intro a b aOld bOld aNew bNew
  have survivor {c : α} (old : c ∈ walls) (new : c ∈ next) :
      c ∈ left ++ right ∧ c ∉ move.removed ∧ c ∉ move.inserted := by
    have noNew : c ∉ move.inserted := fun hit => fresh c hit old
    have remains : c ∈ left ∨ c ∈ right := by
      simpa [next, List.mem_append, noNew] using new
    have beforeND := nodup
    rw [oldEq, List.append_assoc] at beforeND
    obtain ⟨_, restNodup, apart⟩ := List.nodup_append.mp beforeND
    have middleRight := (List.nodup_append.mp restNodup).2.2
    refine ⟨List.mem_append.mpr remains, ?_, noNew⟩
    intro hit
    rcases remains with l | r
    · exact apart c l c (List.mem_append_left _ hit) rfl
    · exact middleRight c hit c r rfl
  obtain ⟨aStays, aOldOff, aNewOff⟩ := survivor aOld aNew
  obtain ⟨bStays, bOldOff, bNewOff⟩ := survivor bOld bNew
  rw [oldEq, show next = left ++ move.inserted ++ right from rfl]
  exact (precedes_append_insert aStays bStays aOldOff bOldOff).trans
    (precedes_append_insert aStays bStays aNewOff bNewOff).symm

/-- Starting with an ordered initial slab, local gap moves suffice to
construct a vertical order in every later slab. -/
theorem exists_orders (atSlab : Nat → List (α × α)) (last : Nat) {first : List α}
    (initial : (gaps first).Perm (atSlab 0)) (nodup : first.Nodup) (size : 2 ≤ first.length)
    (step : ∀ i < last, Nonempty (GapMove (atSlab i) (atSlab (i + 1)))) :
    ∃ order : Nat → List α, order 0 = first ∧
      (∀ i ≤ last, (order i).Nodup ∧ 2 ≤ (order i).length ∧ (gaps (order i)).Perm (atSlab i)) ∧
      ∀ i < last, ∀ {a b}, a ∈ order i → b ∈ order i → a ∈ order (i + 1) → b ∈ order (i + 1) →
        (Precedes (order i) a b ↔ Precedes (order (i + 1)) a b) := by
  induction last with
  | zero =>
    refine ⟨fun _ => first, rfl, ?_, ?_⟩
    · intro i hi
      have zero : i = 0 := by omega
      subst i
      exact ⟨nodup, size, initial⟩
    · intro i hi
      omega
  | succ last ih =>
    obtain ⟨past, firstEq, properties, agrees⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨move⟩ := step last (by omega)
    obtain ⟨next, nextDup, nextSize, nextGaps, nextAgree⟩ :=
      move.realize (properties last le_rfl).1 (properties last le_rfl).2.2
    let order (i : Nat) : List α := if i = last + 1 then next else past i
    have old (i : Nat) (lo : i ≤ last) : order i = past i := by
      simp [order, show i ≠ last + 1 by omega]
    have new : order (last + 1) = next := by simp [order]
    refine ⟨order, (old 0 (Nat.zero_le _)).trans firstEq, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlo
      · rw [new]
        exact ⟨nextDup, nextSize, nextGaps⟩
      · rw [old i (by omega)]
        exact properties i (by omega)
    · intro i hi a b
      rcases Nat.eq_or_lt_of_le (show i ≤ last by omega) with eq | hlo
      · subst i
        rw [old last le_rfl, new]
        exact nextAgree
      · rw [old i (by omega), old (i + 1) (by omega)]
        exact agrees i hlo

omit [DecidableEq α] in
/-- With at least two walls, the walls of a slab are exactly the
endpoints of its ordered gaps. -/
theorem mem_order_iff {walls : List α} {edges : List (α × α)} (size : 2 ≤ walls.length)
    (reads : (gaps walls).Perm edges) (a : α) :
    a ∈ walls ↔ ∃ edge ∈ edges, edge.1 = a ∨ edge.2 = a := by
  constructor
  · intro mem
    obtain ⟨edge, h, side⟩ := vertex_has_gap size mem
    exact ⟨edge, reads.mem_iff.mp h, side⟩
  · rintro ⟨edge, h, hl | hr⟩
    · exact hl ▸ (vertex_of_gap (reads.mem_iff.mpr h)).1
    · exact hr ▸ (vertex_of_gap (reads.mem_iff.mpr h)).2

/-- Consecutive-slab agreement extends across any interval in which both
walls stay present. -/
theorem precedes_across_interval (order : Nat → List α) {last x y : Nat}
    (agree : ∀ i < last, ∀ {a b}, a ∈ order i → b ∈ order i → a ∈ order (i + 1) → b ∈ order (i + 1) →
      (Precedes (order i) a b ↔ Precedes (order (i + 1)) a b))
    (xBound : x ≤ last) (yBound : y ≤ last) {a b : α}
    (stays : ∀ z, min x y ≤ z → z ≤ max x y → a ∈ order z ∧ b ∈ order z) :
    Precedes (order x) a b ↔ Precedes (order y) a b := by
  have along {lo hi : Nat} (le : lo ≤ hi) (bound : hi ≤ last)
      (active : ∀ z, lo ≤ z → z ≤ hi → a ∈ order z ∧ b ∈ order z) :
      Precedes (order lo) a b ↔ Precedes (order hi) a b := by
    have advance (k : Nat) (within : lo + k ≤ hi) :
        Precedes (order lo) a b ↔ Precedes (order (lo + k)) a b := by
      induction k with
      | zero => simp
      | succ k ih =>
        have old := active (lo + k) (by omega) (by omega)
        have new := active (lo + k + 1) (by omega) (by omega)
        exact (ih (by omega)).trans (agree (lo + k) (by omega) old.1 old.2 new.1 new.2)
    simpa only [Nat.add_sub_of_le le] using advance (hi - lo) (by omega)
  rcases Nat.le_total x y with xy | yx
  · exact along xy yBound (by simpa only [Nat.min_eq_left xy, Nat.max_eq_right xy] using stays)
  · exact (along yx xBound (by simpa only [Nat.min_eq_right yx, Nat.max_eq_left yx] using stays)).symm

end Ordered

end MapFolding.SlabSweep

namespace MapFolding.GluingCandidate.Vertical

open SlabSweep

/-- Given gap data in horizontal sweep order, local station moves suffice
for a global height assignment. When a finite gap is present, its upper
and lower walls become adjacent among the active runs in that slab. -/
theorem exists_heights_of_gap_sweep {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3} {α : Type*} [DecidableEq α]
    (encode : RunIndex w ↪ α) (atSlab : Nat → List (α × α)) (last : Nat)
    (left right : RunIndex w → Nat) {first : List α}
    (initial : (gaps first).Perm (atSlab 0)) (nodup : first.Nodup) (size : 2 ≤ first.length)
    (step : ∀ i < last, Nonempty (GapMove (atSlab i) (atSlab (i + 1))))
    (extent : ∀ a, left a ≤ right a ∧ right a ≤ last)
    (occupied : ∀ i ≤ last, ∀ a, (∃ edge ∈ atSlab i, edge.1 = encode a ∨ edge.2 = encode a) ↔
      left a ≤ i ∧ i ≤ right a)
    (witnessed : ∀ a b, Below t a b → ∃ i ≤ last, (encode a, encode b) ∈ atSlab i) :
    ∃ height : RunIndex w → Nat, Function.Injective height ∧
      (∀ a, height a < (runNumber w w.length + 1) ^ 2) ∧
      (∀ a b, Below t a b → height a < height b) ∧
      ∀ i ≤ last, ∀ a b, (encode a, encode b) ∈ atSlab i →
        height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c → ¬ (height a < height c ∧ height c < height b) := by
  obtain ⟨order, _, valid, consistent⟩ := exists_orders atSlab last initial nodup size step
  have active {i : Nat} (hi : i ≤ last) (a : RunIndex w) :
      encode a ∈ order i ↔ left a ≤ i ∧ i ≤ right a :=
    (mem_order_iff (valid i hi).2.1 (valid i hi).2.2 (encode a)).trans (occupied i hi a)
  let below (i : Nat) (a b : RunIndex w) := Precedes (order i) (encode a) (encode b)
  have agrees {x y : Nat} {a b : RunIndex w}
      (xa : left a ≤ x) (ax : x ≤ right a) (xb : left b ≤ x) (bx : x ≤ right b)
      (ya : left a ≤ y) (ay : y ≤ right a) (yb : left b ≤ y) (by' : y ≤ right b)
      (before : below x a b) : below y a b := by
    have xBound := ax.trans (extent a).2
    have yBound := ay.trans (extent a).2
    apply (precedes_across_interval order consistent xBound yBound ?_).mp before
    intro z lo hi
    have bound : z ≤ last := hi.trans (max_le xBound yBound)
    exact ⟨(active bound a).mpr ⟨by omega, by omega⟩,
      (active bound b).mpr ⟨by omega, by omega⟩⟩
  have gap {i : Nat} {a b : RunIndex w} (hi : i ≤ last)
      (mem : (encode a, encode b) ∈ atSlab i) :
      (encode a, encode b) ∈ gaps (order i) := (valid i hi).2.2.mem_iff.mpr mem
  have witnesses (a b : RunIndex w) (h : Below t a b) :
      ∃ i, left a ≤ i ∧ i ≤ right a ∧ left b ≤ i ∧ i ≤ right b ∧ below i a b := by
    obtain ⟨i, hi, mem⟩ := witnessed a b h
    have orderAt := precedes_of_gap (valid i hi).1 (gap hi mem)
    obtain ⟨alo, ahi⟩ := (active hi a).mp orderAt.1
    obtain ⟨blo, bhi⟩ := (active hi b).mp orderAt.2.1
    exact ⟨i, alo, ahi, blo, bhi, orderAt⟩
  have strict (x : Nat) (a : RunIndex w) : ¬ below x a a := fun h => (Nat.lt_irrefl _) h.2.2
  have transitive {x : Nat} {a b c : RunIndex w} (ab : below x a b) (bc : below x b c) :
      below x a c := ⟨ab.1, bc.2.1, ab.2.2.trans bc.2.2⟩
  obtain ⟨height, injective, bound, followsTree, followsOrder⟩ := exists_heights_of_slab_orders
    left right below (fun a => (extent a).1) strict transitive agrees witnesses
  have reflect {i : Nat} {a b : RunIndex w} (hi : i ≤ last)
      (aIn : encode a ∈ order i) (bIn : encode b ∈ order i) (ab : height a < height b) : below i a b := by
    obtain ⟨alo, ahi⟩ := (active hi a).mp aIn
    obtain ⟨blo, bhi⟩ := (active hi b).mp bIn
    rcases lt_trichotomy ((order i).idxOf (encode a)) ((order i).idxOf (encode b)) with lt | eq | gt
    · exact ⟨aIn, bIn, lt⟩
    · have same := encode.injective ((List.idxOf_inj aIn).mp eq)
      exact (ab.ne (congrArg height same)).elim
    · exact (ab.not_gt (followsOrder i b a blo bhi alo ahi ⟨bIn, aIn, gt⟩)).elim
  refine ⟨height, injective, bound, followsTree, ?_⟩
  intro i hi a b mem
  have consecutive := gap hi mem
  have ordered := precedes_of_gap (valid i hi).1 consecutive
  obtain ⟨alo, ahi⟩ := (active hi a).mp ordered.1
  obtain ⟨blo, bhi⟩ := (active hi b).mp ordered.2.1
  refine ⟨followsOrder i a b alo ahi blo bhi ordered, ?_⟩
  rintro c clo chi ⟨ac, cb⟩
  have cIn := (active hi c).mpr ⟨clo, chi⟩
  exact no_between_of_gap (valid i hi).1 consecutive
    (reflect hi ordered.1 cIn ac) (reflect hi cIn ordered.2.1 cb)

end MapFolding.GluingCandidate.Vertical
