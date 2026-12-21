import MapFolding.StackAssembly

/-! Subdividing an east or west turn into three turns of the same kind. -/

namespace MapFolding.TurnSubdivision

open StackAssembly TunnelWallOrder

variable {n : Nat}

/-- The original index of a retained column when the two middle columns are deleted. -/
def keepColumn (pivot : Fin n) (col : Fin (n + 1)) : Fin (n + 3) :=
  ⟨if col.val ≤ pivot.val then col.val else col.val + 2, by split_ifs <;> omega⟩

/-- The original index of a retained cut. The shortcut uses the first old cut. -/
def keepCut (pivot cut : Fin n) : Fin (n + 2) :=
  ⟨if cut.val ≤ pivot.val then cut.val else cut.val + 2, by split_ifs <;> omega⟩

theorem keep_injective (pivot : Fin n) : Function.Injective (keepColumn pivot) := by
  intro a b same
  apply Fin.ext
  have eq := congrArg Fin.val same
  change (if a.val ≤ pivot.val then a.val else a.val + 2) =
    (if b.val ≤ pivot.val then b.val else b.val + 2) at eq
  split_ifs at eq <;> omega

theorem keep_left (pivot cut : Fin n) :
    keepColumn pivot cut.castSucc = (keepCut pivot cut).castSucc := Fin.ext rfl

theorem keep_right (pivot cut : Fin n) (different : cut ≠ pivot) :
    keepColumn pivot cut.succ = (keepCut pivot cut).succ := by
  apply Fin.ext
  have h := mt Fin.ext different
  change (if cut.val + 1 ≤ pivot.val then cut.val + 1 else cut.val + 1 + 2) =
    (if cut.val ≤ pivot.val then cut.val else cut.val + 2) + 1
  split_ifs <;> omega

theorem keep_parity (pivot cut : Fin n) :
    (keepCut pivot cut).val % 2 = cut.val % 2 := by
  change (if cut.val ≤ pivot.val then cut.val else cut.val + 2) % 2 = cut.val % 2
  split_ifs <;> omega

/-- One of the three consecutive cuts replaced by the shortcut. -/
def blockCut (pivot : Fin n) (offset : Fin 3) : Fin (n + 2) :=
  ⟨pivot.val + offset.val, by omega⟩

/-- One of the four columns incident to the three cuts. -/
def blockColumn (pivot : Fin n) (offset : Fin 4) : Fin (n + 3) :=
  ⟨pivot.val + offset.val, by omega⟩

theorem keep_away_from_removed (pivot : Fin n) (col : Fin (n + 1)) :
    keepColumn pivot col ≠ blockColumn pivot 1 ∧ keepColumn pivot col ≠ blockColumn pivot 2 := by
  change (⟨if col.val ≤ pivot.val then col.val else col.val + 2, _⟩ : Fin (n + 3)) ≠
    ⟨pivot.val + 1, _⟩ ∧ (⟨if col.val ≤ pivot.val then col.val else col.val + 2, _⟩ : Fin (n + 3)) ≠
    ⟨pivot.val + 2, _⟩
  simp only [ne_eq, Fin.mk.injEq]
  split_ifs <;> omega

theorem keep_cut_separated (pivot j : Fin n) (ne : j ≠ pivot) :
    (keepCut pivot j).val < pivot.val ∨ pivot.val + 2 < (keepCut pivot j).val := by
  have h := mt Fin.ext ne
  change (if j.val ≤ pivot.val then j.val else j.val + 2) < pivot.val ∨
    pivot.val + 2 < (if j.val ≤ pivot.val then j.val else j.val + 2)
  split_ifs <;> omega

theorem block_left (pivot : Fin n) (i : Fin 3) :
    (blockCut pivot i).castSucc = blockColumn pivot ⟨i.val, by omega⟩ := Fin.ext rfl

theorem block_right (pivot : Fin n) (i : Fin 3) :
    (blockCut pivot i).succ = blockColumn pivot ⟨i.val + 1, by omega⟩ := Fin.ext (by
  change pivot.val + i.val + 1 = pivot.val + (i.val + 1)
  omega)

theorem pivot_columns (pivot : Fin n) :
    keepColumn pivot pivot.castSucc = blockColumn pivot 0 ∧
      keepColumn pivot pivot.succ = blockColumn pivot 3 := by
  constructor <;> apply Fin.ext
  · change (if pivot.val ≤ pivot.val then pivot.val else pivot.val + 2) = pivot.val + 0
    simp
  · change (if pivot.val + 1 ≤ pivot.val then pivot.val + 1 else pivot.val + 1 + 2) = pivot.val + 3
    split_ifs <;> omega

theorem keep_cut_injective (pivot : Fin n) : Function.Injective (keepCut pivot) := by
  intro a b same
  have h := keep_injective pivot (show keepColumn pivot a.castSucc = keepColumn pivot b.castSucc by
    rw [keep_left, keep_left, same])
  exact Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) h)

/-- Collapse the two new positions onto the position immediately before them. -/
private def collapse (j i : Nat) : Nat := min i j + (i - (j + 2))

private def sourceCut (pivot : Fin n) (j : Fin (n + 2)) : Fin n :=
  ⟨collapse pivot.val j.val, by unfold collapse; omega⟩

private def sourceColumn (pivot : Fin n) (i : Fin (n + 3)) : Fin (n + 1) :=
  ⟨collapse (pivot.val + 1) i.val, by unfold collapse; omega⟩

/-- Repeat the chosen letter three times at its original position. -/
def expand (word : Fin n → Junction) (pivot : Fin n) : Fin (n + 2) → Junction :=
  fun j => word (sourceCut pivot j)

private def Short (pivot : Fin n) (j : Fin (n + 2)) : Prop := pivot.val < j.val ∧ j.val ≤ pivot.val + 2

private instance (pivot : Fin n) (j : Fin (n + 2)) : Decidable (Short pivot j) := by unfold Short; infer_instance

/-- Insert two consecutive east or west turns immediately after a cut. -/
def insertPair (word : Fin n → Junction) (pivot : Fin n) (east : Bool) : Fin (n + 2) → Junction :=
  fun j => if Short pivot j then (if east then .east else .west) else word (sourceCut pivot j)

theorem insertPair_eq_expand {word : Fin n → Junction} (pivot : Fin n) (east : Bool)
    (kind : word pivot = if east then .east else .west) :
    insertPair word pivot east = expand word pivot := by
  funext j
  by_cases h : Short pivot j
  · have atPivot : sourceCut pivot j = pivot := by
      unfold Short at h
      apply Fin.ext
      change collapse pivot.val j.val = pivot.val
      unfold collapse
      omega
    simp only [insertPair, expand, h, ite_true, atPivot, kind]
  · simp only [insertPair, expand, h, ite_false]

private theorem source_after (pivot : Fin n) (j : Fin (n + 2)) :
    sourceColumn pivot j.succ = (sourceCut pivot j).succ := by
  apply Fin.ext
  change collapse (pivot.val + 1) (j.val + 1) = collapse pivot.val j.val + 1
  unfold collapse
  omega

private theorem source_before (pivot : Fin n) (j : Fin (n + 2)) (h : ¬ Short pivot j) :
    sourceColumn pivot j.castSucc = (sourceCut pivot j).castSucc := by
  apply Fin.ext
  change collapse (pivot.val + 1) j.val = collapse pivot.val j.val
  unfold Short at h
  unfold collapse
  omega

private theorem source_short (pivot : Fin n) {j : Fin (n + 2)} (h : Short pivot j) :
    sourceCut pivot j = pivot ∧ sourceColumn pivot j.castSucc = pivot.succ := by
  unfold Short at h
  constructor <;> apply Fin.ext
  · change collapse pivot.val j.val = pivot.val
    unfold collapse
    omega
  · change collapse (pivot.val + 1) j.val = pivot.val + 1
    unfold collapse
    omega

private theorem parity (pivot : Fin n) (j : Fin (n + 2)) (h : ¬ Short pivot j) :
    (sourceCut pivot j).val % 2 = j.val % 2 := by
  change collapse pivot.val j.val % 2 = j.val % 2
  unfold Short at h
  unfold collapse
  omega

private theorem sourceCut_inj (pivot : Fin n) {j k : Fin (n + 2)} (hj : ¬ Short pivot j)
    (hk : ¬ Short pivot k) (eq : sourceCut pivot j = sourceCut pivot k) : j = k := by
  have val := congrArg Fin.val eq
  change collapse pivot.val j.val = collapse pivot.val k.val at val
  unfold Short at hj hk
  unfold collapse at val
  exact Fin.ext (by omega)

private theorem phase {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
    (east : Bool) (i : Fin (n + 3)) :
    tunnelPhase first (insertPair word pivot east) i = tunnelPhase first word (sourceColumn pivot i) := by
  induction i using Fin.induction with
  | zero => have eq : sourceColumn pivot 0 = 0 := Fin.ext (by simp [sourceColumn, collapse]); rw [eq]; rfl
  | succ j ih =>
    rw [tunnelPhase_succ, ih, source_after]
    by_cases h : Short pivot j
    · have ⟨cut, col⟩ := source_short pivot h
      cases east <;> simp [insertPair, h, cut, col, Junction.switchWalls]
    · rw [source_before pivot j h, tunnelPhase_succ]
      simp only [insertPair, h, ite_false]

/-- Inserting a pair of turns preserves the phase at each column
corresponding to the original column at the given index. -/
theorem tunnelPhase_insertPair {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
    (east : Bool) (i : Fin (n + 3)) (j : Fin (n + 1))
    (index : min i.val (pivot.val + 1) + (i.val - (pivot.val + 3)) = j.val) :
    tunnelPhase first (insertPair word pivot east) i = tunnelPhase first word j := by
  rw [phase pivot east i]
  exact congrArg (tunnelPhase first word) (Fin.ext index)

/-- Every retained column has its original wall orientation after
subdivision. The two inserted columns have the phase at the end of the turn. -/
theorem tunnelPhase_expand {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
    (turn : (word pivot).switchWalls = false) (i : Fin (n + 3)) (j : Fin (n + 1))
    (index : min i.val (pivot.val + 1) + (i.val - (pivot.val + 3)) = j.val) :
    tunnelPhase first (expand word pivot) i = tunnelPhase first word j := by
  have kind : ∃ east : Bool, word pivot = if east then .east else .west := by
    cases letter : word pivot with
    | north => simp [letter, Junction.switchWalls] at turn
    | south => simp [letter, Junction.switchWalls] at turn
    | east => exact ⟨true, rfl⟩
    | west => exact ⟨false, rfl⟩
  obtain ⟨east, kind⟩ := kind
  rw [← insertPair_eq_expand pivot east kind, phase pivot east i]
  exact congrArg (tunnelPhase first word) (Fin.ext index)

/-- The two inserted columns sit immediately next to the old turn wall. -/
private def distance (pivot : Fin n) (i : Fin (n + 3)) : Nat :=
  if i.val = pivot.val + 1 then 2 else if i.val = pivot.val + 2 then 1 else 0

private theorem distance_le (pivot : Fin n) (i : Fin (n + 3)) : distance pivot i ≤ 2 := by
  unfold distance
  split_ifs <;> decide

private theorem distance_inj (pivot : Fin n) {i j : Fin (n + 3)}
    (src : sourceColumn pivot i = sourceColumn pivot j) (same : distance pivot i = distance pivot j) : i = j := by
  have val := congrArg Fin.val src
  change collapse (pivot.val + 1) i.val = collapse (pivot.val + 1) j.val at val
  unfold collapse at val
  unfold distance at same
  apply Fin.ext
  split_ifs at same <;> omega

private theorem distance_short (pivot : Fin n) {j : Fin (n + 2)} (h : Short pivot j) :
    distance pivot j.castSucc = distance pivot j.succ + 1 := by
  unfold Short at h
  simp only [distance, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega


section Coordinates

variable {first : Bool} {word : Fin n → Junction}
variable (layout : TunnelWallOrder first word) (pivot : Fin n) (east : Bool)

private def origin (p : Wall (n + 2)) : Wall n := (p.1, sourceColumn pivot p.2)

private def offset (side : Bool) (d : Nat) : Nat := if side = east then 2 + d else 2 - d

private def rank (p : Wall (n + 2)) : Nat := (layout.wallRank (origin pivot p)).val

private def coord (p : Wall (n + 2)) : Nat :=
  5 * rank layout pivot p + offset east p.1 (distance pivot p.2)

private theorem coord_bounds (p : Wall (n + 2)) :
    5 * rank layout pivot p ≤ coord layout pivot east p ∧
      coord layout pivot east p < 5 * (rank layout pivot p + 1) := by
  have d := distance_le pivot p.2
  unfold coord offset
  split_ifs <;> omega

private theorem coord_lt {p q : Wall (n + 2)} (different : origin pivot p ≠ origin pivot q) :
    coord layout pivot east p < coord layout pivot east q ↔ rank layout pivot p < rank layout pivot q := by
  have ne : rank layout pivot p ≠ rank layout pivot q := fun eq => different (layout.distinct (Fin.ext eq))
  have hp := coord_bounds layout pivot east p
  have hq := coord_bounds layout pivot east q
  omega

private theorem coord_injective : Function.Injective (coord layout pivot east) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ eq
  have ha := coord_bounds layout pivot east (a, i)
  have hb := coord_bounds layout pivot east (b, j)
  have r : rank layout pivot (a, i) = rank layout pivot (b, j) := by omega
  have shared := layout.distinct (Fin.ext r)
  have e : a = b := congrArg Prod.fst shared
  subst b
  have columns : sourceColumn pivot i = sourceColumn pivot j := congrArg Prod.snd shared
  have d : distance pivot i = distance pivot j := by
    have hi := distance_le pivot i
    have hj := distance_le pivot j
    change 5 * rank layout pivot (a, i) + offset east a (distance pivot i) =
      5 * rank layout pivot (a, j) + offset east a (distance pivot j) at eq
    rw [r] at eq
    unfold offset at eq
    split_ifs at eq <;> omega
  exact congrArg (Prod.mk a) (distance_inj pivot columns d)

private theorem coord_ordered (i : Fin (n + 3)) : coord layout pivot east (false, i) < coord layout pivot east (true, i) :=
  (coord_lt layout pivot east (by simp [origin])).mpr (layout.ordered (sourceColumn pivot i))

private theorem near_inside {i j : Fin (n + 3)} (same : sourceColumn pivot i = sourceColumn pivot j)
    (lt : distance pivot i < distance pivot j) :
    if east then InsideTunnel (coordinateInterval (coord layout pivot east) i)
      (coordinateInterval (coord layout pivot east) j)
    else InsideTunnel (coordinateInterval (coord layout pivot east) j)
      (coordinateInterval (coord layout pivot east) i) := by
  have hi := distance_le pivot i
  have hj := distance_le pivot j
  have ranks (a : Bool) : rank layout pivot (a, i) = rank layout pivot (a, j) := by simp [rank, origin, same]
  cases east <;> simp [InsideTunnel, coordinateInterval, coord, offset, ranks] <;> omega

private theorem below_iff {i j : Fin (n + 3)} (different : sourceColumn pivot i ≠ sourceColumn pivot j) :
    BelowTunnel (coordinateInterval (coord layout pivot east) i) (coordinateInterval (coord layout pivot east) j) ↔
      BelowTunnel (wallInterval layout.wallRank (sourceColumn pivot i))
        (wallInterval layout.wallRank (sourceColumn pivot j)) := by
  exact coord_lt layout pivot east fun eq => different (congrArg Prod.snd eq)

private theorem inside_iff {i j : Fin (n + 3)} (different : sourceColumn pivot i ≠ sourceColumn pivot j) :
    InsideTunnel (coordinateInterval (coord layout pivot east) i) (coordinateInterval (coord layout pivot east) j) ↔
      InsideTunnel (wallInterval layout.wallRank (sourceColumn pivot i))
        (wallInterval layout.wallRank (sourceColumn pivot j)) := by
  exact and_congr (coord_lt layout pivot east fun eq => different (congrArg Prod.snd eq).symm)
    (coord_lt layout pivot east fun eq => different (congrArg Prod.snd eq))

private theorem coord_laminar {i j : Fin (n + 3)} (different : i ≠ j) :
    LaminarTunnels (coordinateInterval (coord layout pivot east) i) (coordinateInterval (coord layout pivot east) j) := by
  by_cases same : sourceColumn pivot i = sourceColumn pivot j
  · rcases lt_or_gt_of_ne (fun eq => different (distance_inj pivot same eq)) with lt | gt
    · have inside := near_inside layout pivot east same lt
      cases east
      · exact Or.inr (Or.inr (Or.inr inside))
      · exact Or.inr (Or.inr (Or.inl inside))
    · have inside := near_inside layout pivot east same.symm gt
      cases east
      · exact Or.inr (Or.inr (Or.inl inside))
      · exact Or.inr (Or.inr (Or.inr inside))
  · simpa only [LaminarTunnels, below_iff layout pivot east same, below_iff layout pivot east (Ne.symm same),
      inside_iff layout pivot east same, inside_iff layout pivot east (Ne.symm same)] using layout.laminar same

private theorem coord_step (j : Fin (n + 2)) :
    TunnelStep (insertPair word pivot east j) (tunnelPhase first (insertPair word pivot east) j.castSucc)
      (coordinateInterval (coord layout pivot east) j.castSucc)
      (coordinateInterval (coord layout pivot east) j.succ) := by
  rw [phase pivot east]
  by_cases h : Short pivot j
  · have ⟨cut, col⟩ := source_short pivot h
    have same : sourceColumn pivot j.succ = sourceColumn pivot j.castSucc := by rw [source_after, cut, col]
    have inside := near_inside layout pivot east same (show distance pivot j.succ < distance pivot j.castSucc by
      rw [distance_short pivot h]; exact Nat.lt_succ_self _)
    cases east <;> simpa only [insertPair, h, ite_true, Bool.false_eq_true, ite_true, ite_false, TunnelStep] using inside
  · have cmp : sourceColumn pivot j.castSucc ≠ sourceColumn pivot j.succ := by
      rw [source_before pivot j h, source_after]
      intro eq
      have val := congrArg Fin.val eq
      exact Nat.ne_of_lt (Nat.lt_succ_self _) val
    have old := layout.step (sourceCut pivot j)
    rw [← source_before pivot j h, ← source_after pivot j] at old
    rw [show insertPair word pivot east j = word (sourceCut pivot j) by simp only [insertPair, h, ite_false]]
    cases letter : word (sourceCut pivot j) <;>
      cases below : tunnelPhase first word (sourceColumn pivot j.castSucc) <;>
      simpa only [letter, below, TunnelStep, below_iff layout pivot east cmp, below_iff layout pivot east cmp.symm,
        inside_iff layout pivot east cmp, inside_iff layout pivot east cmp.symm, ↓reduceIte] using old


private theorem origin_link (j : Fin (n + 2)) (h : ¬ Short pivot j) (side : Bool) :
    Prod.map (origin pivot) (origin pivot) (link (insertPair word pivot east) j side) =
      link word (sourceCut pivot j) side := by
  simp [link, origin, insertPair, h, source_before pivot j h, source_after]

private theorem short_adjacent
    {j : Fin (n + 2)} (h : Short pivot j) (side : Bool) :
    let edge := link (insertPair word pivot east) j side
    coord layout pivot east edge.1 + 1 = coord layout pivot east edge.2 ∨
      coord layout pivot east edge.2 + 1 = coord layout pivot east edge.1 := by
  have ⟨cut, col⟩ := source_short pivot h
  have same : sourceColumn pivot j.castSucc = sourceColumn pivot j.succ := by rw [col, source_after, cut]
  have d := distance_short pivot h
  have bound := distance_le pivot j.castSucc
  have turn : (insertPair word pivot east j).switchWalls = false := by
    cases east <;> simp [insertPair, h, Junction.switchWalls]
  simp only [link, turn, Bool.xor_false, coord, rank, origin, ← same]
  unfold offset
  split_ifs <;> omega

private theorem no_crossing_short_left
    {j : Fin (n + 2)} (h : Short pivot j) (k : Fin (n + 2)) (a b : Bool) :
    ¬ linkCrosses (coord layout pivot east) (link (insertPair word pivot east) j a) (link (insertPair word pivot east) k b) := by
  have adjacent := short_adjacent layout pivot east h a
  unfold linkCrosses Alternates
  dsimp only at adjacent
  omega

private theorem no_crossing_long {j k : Fin (n + 2)} (hj : ¬ Short pivot j) (hk : ¬ Short pivot k)
    (ne : j ≠ k) (side : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses (coord layout pivot east) (link (insertPair word pivot east) j a) (link (insertPair word pivot east) k b) := by
  have disjoint := fun eq => ne (sourceCut_inj pivot hj hk eq)
  have same : (sourceCut pivot j).val % 2 = (sourceCut pivot k).val % 2 := by
    rw [parity pivot j hj, parity pivot k hk, side]
  obtain ⟨ll, lr, rl, rr⟩ := separated_cuts disjoint same
  let e := link (insertPair word pivot east) j a
  let f := link (insertPair word pivot east) k b
  have n11 : origin pivot e.1 ≠ origin pivot f.1 := by
    intro eq
    have c := congrArg Prod.snd eq
    simp only [e, f, link, origin, source_before pivot j hj, source_before pivot k hk] at c
    exact ll c
  have n12 : origin pivot e.1 ≠ origin pivot f.2 := by
    intro eq
    have c := congrArg Prod.snd eq
    simp only [e, f, link, origin, source_before pivot j hj, source_after] at c
    exact lr c
  have n21 : origin pivot e.2 ≠ origin pivot f.1 := by
    intro eq
    have c := congrArg Prod.snd eq
    simp only [e, f, link, origin, source_before pivot k hk, source_after] at c
    exact rl c
  have n22 : origin pivot e.2 ≠ origin pivot f.2 := by
    intro eq
    have c := congrArg Prod.snd eq
    simp only [e, f, link, origin, source_after] at c
    exact rr c
  have newNe {x y : Wall (n + 2)} (neq : origin pivot x ≠ origin pivot y) :
      coord layout pivot east x ≠ coord layout pivot east y :=
    fun eq => neq (congrArg (origin pivot) (coord_injective layout pivot east eq))
  apply (not_alternates_iff_between_walls (newNe n11) (newNe n12) (newNe n21) (newNe n22)).mpr
  simp only [BetweenWalls, coord_lt layout pivot east n11, coord_lt layout pivot east n12,
    coord_lt layout pivot east n21, coord_lt layout pivot east n22, coord_lt layout pivot east (Ne.symm n11),
    coord_lt layout pivot east (Ne.symm n12), coord_lt layout pivot east (Ne.symm n21),
    coord_lt layout pivot east (Ne.symm n22)]
  have me := origin_link pivot east (word := word) j hj a
  have mf := origin_link pivot east (word := word) k hk b
  change Prod.map (origin pivot) (origin pivot) e = _ at me
  change Prod.map (origin pivot) (origin pivot) f = _ at mf
  have me₁ := congrArg Prod.fst me
  have me₂ := congrArg Prod.snd me
  have mf₁ := congrArg Prod.fst mf
  have mf₂ := congrArg Prod.snd mf
  change origin pivot e.1 = (link word (sourceCut pivot j) a).1 at me₁
  change origin pivot e.2 = (link word (sourceCut pivot j) a).2 at me₂
  change origin pivot f.1 = (link word (sourceCut pivot k) b).1 at mf₁
  change origin pivot f.2 = (link word (sourceCut pivot k) b).2 at mf₂
  simp only [rank, me₁, me₂, mf₁, mf₂]
  exact layout.link_between_iff disjoint same a b

private theorem no_crossing (j k : Fin (n + 2))
    (ne : j ≠ k) (side : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses (coord layout pivot east) (link (insertPair word pivot east) j a) (link (insertPair word pivot east) k b) := by
  by_cases hj : Short pivot j
  · exact no_crossing_short_left layout pivot east hj k a b
  by_cases hk : Short pivot k
  · exact fun crossing => no_crossing_short_left layout pivot east hk j b a (Or.symm crossing)
  exact no_crossing_long layout pivot east hj hk ne side a b

include layout in
private theorem exists_layout :
    Nonempty (TunnelWallOrder first (insertPair word pivot east)) := by
  obtain ⟨result, _⟩ := exists_wall_order_of_coordinates (coord layout pivot east)
    (coord_injective layout pivot east) (coord_ordered layout pivot east)
    (coord_laminar layout pivot east) (coord_step layout pivot east)
    (no_crossing layout pivot east)
  exact ⟨result⟩

/-- The two inserted tunnels stay inside any enclosing column other than
the column being subdivided. -/
theorem exists_enclosing_insertPair {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (pivot : Fin n) (east : Bool)
    (outer : Fin (n + 1)) (different : outer ≠ pivot.succ)
    (encloses : ∀ q ≠ outer, InsideTunnel (wallInterval layout.wallRank q)
      (wallInterval layout.wallRank outer)) :
    ∃ result : TunnelWallOrder first (insertPair word pivot east), ∀ q ≠ keepColumn pivot outer,
      InsideTunnel (wallInterval result.wallRank q) (wallInterval result.wallRank (keepColumn pivot outer)) := by
  obtain ⟨result, compare⟩ := exists_wall_order_of_coordinates (coord layout pivot east)
    (coord_injective layout pivot east) (coord_ordered layout pivot east)
    (coord_laminar layout pivot east) (coord_step layout pivot east)
    (no_crossing layout pivot east)
  have kept : sourceColumn pivot (keepColumn pivot outer) = outer := by
    apply Fin.ext
    simp only [sourceColumn, keepColumn, collapse]
    split_ifs <;> omega
  refine ⟨result, fun q ne => ?_⟩
  have originNe : sourceColumn pivot q ≠ sourceColumn pivot (keepColumn pivot outer) := by
    rw [kept]
    intro eq
    have h := congrArg Fin.val eq
    have outerNe := Fin.val_injective.ne different
    simp only [sourceColumn, collapse, Fin.val_succ] at h outerNe
    apply ne
    apply Fin.ext
    simp only [keepColumn]
    split_ifs <;> omega
  have inner := (inside_iff layout pivot east originNe).mpr
    (kept.symm ▸ encloses (sourceColumn pivot q) (kept ▸ originNe))
  exact ⟨(compare _ _).mpr inner.1, (compare _ _).mpr inner.2⟩

end Coordinates

/-- Inserting two equal turns after a cut preserves static flat foldability. -/
theorem flatFoldable_insertPair {first : Bool} {word : Fin n → Junction} (pivot : Fin n) (east : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first word)) :
    FlatFoldable (Assignment.fromJunctions first (insertPair word pivot east)) := by
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first word).mp folded
  exact (flatFoldable_iff_tunnelWallOrder first _).mpr (exists_layout layout pivot east)

/-- Replacing any turn by three copies preserves static flat foldability. -/
theorem flatFoldable_expand {first : Bool} {word : Fin n → Junction} (pivot : Fin n)
    (turn : (word pivot).switchWalls = false)
    (folded : FlatFoldable (Assignment.fromJunctions first word)) :
    FlatFoldable (Assignment.fromJunctions first (expand word pivot)) := by
  cases letter : word pivot with
  | north => simp [letter, Junction.switchWalls] at turn
  | south => simp [letter, Junction.switchWalls] at turn
  | east => rw [← insertPair_eq_expand pivot true letter]; exact flatFoldable_insertPair pivot true folded
  | west => rw [← insertPair_eq_expand pivot false letter]; exact flatFoldable_insertPair pivot false folded

theorem insertPair_list_get (leading trailing : List Junction) (pivotLetter : Junction) (east : Bool)
    (pivot : Fin (leading ++ pivotLetter :: trailing).length) (position : pivot.val = leading.length)
    (newLen : (leading ++ pivotLetter :: (if east then .east else .west) ::
      (if east then .east else .west) :: trailing).length = (leading ++ pivotLetter :: trailing).length + 2) :
    insertPair (leading ++ pivotLetter :: trailing).get pivot east =
      fun i => (leading ++ pivotLetter :: (if east then .east else .west) ::
        (if east then .east else .west) :: trailing).get (i.cast newLen.symm) := by
  let turn : Junction := if east then .east else .west
  change insertPair (leading ++ pivotLetter :: trailing).get pivot east =
    fun i => (leading ++ pivotLetter :: turn :: turn :: trailing).get (i.cast newLen.symm)
  funext i
  by_cases before : i.val < leading.length
  · have long : ¬ Short pivot i := by simp [Short, position]; omega
    have same : collapse pivot.val i.val = i.val := by unfold collapse; omega
    simp only [insertPair, long, ite_false, List.get_eq_getElem, sourceCut, same, Fin.val_cast]
    rw [List.getElem_append_left before, List.getElem_append_left before]
  · have past : leading.length ≤ i.val := by omega
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_append_right past]
    by_cases atPivot : i.val = leading.length
    · have long : ¬ Short pivot i := by simp [Short, position, atPivot]
      simp [insertPair, long, List.get_eq_getElem, sourceCut, collapse, atPivot, position]
    · by_cases short : Short pivot i
      · have offsets : i.val-leading.length = 1 ∨ i.val-leading.length = 2 := by
          simp only [Short, position] at short
          omega
        rcases offsets with step | step <;> simp [insertPair, short, step, turn]
      · have away : leading.length + 2 < i.val := by simp only [Short, position] at short; omega
        have same : collapse pivot.val i.val = i.val-2 := by unfold collapse; omega
        have after : leading.length ≤ i.val-2 := by omega
        simp only [insertPair, short, ite_false, List.get_eq_getElem, sourceCut, same,
          List.getElem_append_right after]
        let k := i.val-2-leading.length-1
        have index : i.val-leading.length = k+1+1+1 := by dsimp [k]; omega
        have oldIndex : i.val-2-leading.length = k+1 := by dsimp [k]; omega
        simp only [oldIndex, index, List.getElem_cons_succ]

/-- A pair of consecutive equal turns can be inserted after any letter
of a statically foldable compass word. -/
theorem flatFoldable_insert_pair (first : Bool) (leading trailing : List Junction)
    (pivotLetter : Junction) (east : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ pivotLetter :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ pivotLetter ::
      (if east then .east else .west) :: (if east then .east else .west) :: trailing).get) := by
  let old := leading ++ pivotLetter :: trailing
  let new := leading ++ pivotLetter :: (if east then .east else .west) ::
    (if east then .east else .west) :: trailing
  let pivot : Fin old.length := ⟨leading.length, by simp [old]⟩
  have size : new.length = old.length + 2 := by simp [old, new]; omega
  have enlarged := flatFoldable_insertPair pivot east folded
  rw [insertPair_list_get leading trailing pivotLetter east pivot rfl size] at enlarged
  have transfer {m k : Nat} (eq : m = k) (word : Fin k → Junction) :
      FlatFoldable (Assignment.fromJunctions first (fun j => word (j.cast eq))) →
        FlatFoldable (Assignment.fromJunctions first word) := by
    subst k
    exact id
  exact transfer size.symm new.get enlarged

/-- The indexed subdivision reads as three copies of the chosen letter
in the same two list contexts. -/
theorem expand_list_get (leading trailing : List Junction) (turn : Junction)
    (pivot : Fin (leading ++ turn :: trailing).length) (position : pivot.val = leading.length)
    (newLen : (leading ++ turn :: turn :: turn :: trailing).length = (leading ++ turn :: trailing).length + 2) :
    expand (leading ++ turn :: trailing).get pivot =
      fun i => (leading ++ turn :: turn :: turn :: trailing).get (i.cast newLen.symm) := by
  let old := leading ++ turn :: trailing
  let longer := leading ++ turn :: turn :: turn :: trailing
  change expand old.get pivot = fun i => longer.get (i.cast newLen.symm)
  funext i
  have bound := i.isLt
  simp only [expand, sourceCut, position, List.get_eq_getElem, Fin.val_cast]
  by_cases before : i.val < leading.length
  · have v : collapse leading.length i.val = i.val := by unfold collapse; omega
    simp [v, old, longer, List.getElem_append_left before]
  · have after : leading.length ≤ i.val := by omega
    by_cases repeats : i.val ≤ leading.length + 2
    · have v : collapse leading.length i.val = leading.length := by unfold collapse; omega
      simp only [v, old, longer, List.getElem_append_right (Nat.le_refl leading.length),
        List.getElem_append_right after, Nat.sub_self, List.getElem_cons_zero]
      have index : i.val - leading.length = 0 ∨ i.val - leading.length = 1 ∨ i.val - leading.length = 2 := by omega
      rcases index with h | h | h <;> simp [h]
    · have v : collapse leading.length i.val = i.val - 2 := by unfold collapse; omega
      have a : leading.length ≤ i.val - 2 := by omega
      simp only [v, old, longer, List.getElem_append_right a, List.getElem_append_right after]
      let index := i.val - leading.length - 3
      have eq₁ : i.val - 2 - leading.length = index + 1 := by dsimp [index]; omega
      have eq₂ : i.val - leading.length = index + 1 + 1 + 1 := by dsimp [index]; omega
      simp only [eq₁, eq₂, List.getElem_cons_succ]

/-- The stack construction also applies to a turn in a concatenated word. -/
theorem flatFoldable_triple_turn (first : Bool) (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ turn :: turn :: turn :: trailing).get) := by
  let old := leading ++ turn :: trailing
  let longer := leading ++ turn :: turn :: turn :: trailing
  have oldLen : old.length = leading.length + 1 + trailing.length := by simp [old]; omega
  have newLen : longer.length = old.length + 2 := by simp [old, longer]; omega
  let pivot : Fin old.length := ⟨leading.length, by omega⟩
  have readsTurn : old.get pivot = turn := by
    simp [old, pivot, List.get_eq_getElem, List.getElem_append_right]
  have letters := expand_list_get leading trailing turn pivot rfl newLen
  have enlarged := flatFoldable_expand pivot (readsTurn.symm ▸ isTurn) folded
  rw [letters] at enlarged
  have transfer {m k : Nat} (eq : m = k) (word : Fin k → Junction) :
      FlatFoldable (Assignment.fromJunctions first (fun j => word (j.cast eq))) →
        FlatFoldable (Assignment.fromJunctions first word) := by
    subst k
    exact id
  exact transfer _ _ enlarged

/-- Reachability by successive subdivisions of east and west turns. -/
inductive Expands (seed : List Junction) : List Junction → Prop where
  | refl : Expands seed seed
  | subdivide {leading trailing : List Junction} {turn : Junction} :
      turn.switchWalls = false → Expands seed (leading ++ turn :: trailing) →
      Expands seed (leading ++ turn :: turn :: turn :: trailing)

/-- A sequence of turn subdivisions preserves static foldability. -/
theorem Expands.flatFoldable {seed word : List Junction} (expanded : Expands seed word) (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first seed.get)) :
    FlatFoldable (Assignment.fromJunctions first word.get) := by
  induction expanded with
  | refl => exact folded
  | subdivide turn _ ih => exact flatFoldable_triple_turn first _ _ _ turn ih

/-- Deleting two consecutive east turns can introduce a crossing in the
induced order of the surviving cells. The first and last vertical creases
of the resulting ENN word cross in row zero. -/
theorem eeenn_projected_ranking_crosses :
    ∃ (original : Ranking 6) (projected : Ranking 4),
      ValidStack (Assignment.fromJunctions false
        ([.east, .east, .east, .north, .north] : List Junction).get) original ∧
      (∀ a b : Cell 4,
        let keep : Fin 4 → Fin 6 := ([0, 3, 4, 5] : List (Fin 6)).get
        projected a < projected b ↔ original (a.1, keep a.2) < original (b.1, keep b.2)) ∧
      ¬ ValidStack (Assignment.fromJunctions false ([.east, .north, .north] : List Junction).get) projected := by
  let original : Ranking 6 := fun (row, col) =>
    if row = 0 then ([9, 8, 5, 4, 10, 7] : List (Fin 12)).get col
    else ([0, 1, 2, 3, 11, 6] : List (Fin 12)).get col
  let projected : Ranking 4 := fun (row, col) =>
    if row = 0 then ([5, 2, 6, 4] : List (Fin 8)).get col
    else ([0, 1, 7, 3] : List (Fin 8)).get col
  refine ⟨original, projected, (checkStack_iff _ original).mp (by decide), by decide, ?_⟩
  intro valid
  exact valid.2.2 (.vertical (n := 4) 0 0) (.vertical (n := 4) 0 2) (by decide) (by decide)

end MapFolding.TurnSubdivision
