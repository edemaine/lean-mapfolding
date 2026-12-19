import MapFolding.RayDiagram
import MapFolding.WireColumns

/-! A downward marker wire may cross a run only at a matching marker.
Consequently, the two connector wires at the ends of an unmarked run
can be spliced without changing the side of any intervening wire. -/

namespace MapFolding.RayDiagram

open RayMatching WireColumns

/-- Wires supported by a diagram run from a ray to the ground, between
successive runs at a turn, or consist of one run endpoint. -/
inductive SupportedWire (runs : List Run) : Nat → Nat → Nat → Prop
  | ray {r : Run} {mark : Mark} (member : r ∈ runs) (marked : mark ∈ r.marks) :
      SupportedWire runs mark.1 0 r.height
  | connector {a b : Run} (adjacent : (a, b) ∈ runs.zip runs.tail) :
      SupportedWire runs a.finish (min a.height b.height) (max a.height b.height)
  | start {r : Run} (member : r ∈ runs) : SupportedWire runs r.start r.height r.height
  | finish {r : Run} (member : r ∈ runs) : SupportedWire runs r.finish r.height r.height

private theorem same_run_of_height {runs : List Run} {a b : Run}
    (distinct : (runs.map Run.height).Nodup) (left : a ∈ runs) (right : b ∈ runs)
    (eq : a.height = b.height) : a = b := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp left
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp right
  have same : (runs.map Run.height)[i.val]'(by simp [i.isLt]) =
      (runs.map Run.height)[j.val]'(by simp [j.isLt]) := by simpa using eq
  exact congrArg runs.get (Fin.ext (distinct.getElem_inj_iff.mp same))

/-- At a height occupied by an unmarked run, every active wire is
outside that run or at one of its endpoints. -/
theorem SupportedWire.clear_unmarked {runs : List Run} (checked : check runs = true)
    {column low high : Nat} (wire : SupportedWire runs column low high)
    {r : Run} (member : r ∈ runs) (unmarked : r.marks = [])
    (above : low ≤ r.height) (below : r.height ≤ high) :
    ¬ (r.left < column ∧ column < r.right) := by
  intro inside
  have distinct := heights_nodup_of_check checked
  have covered : r.covers column = true := by simp [Run.covers, inside.1.le, inside.2.le]
  have notStart : r.start ≠ column := by
    intro eq
    rw [← eq] at inside
    unfold Run.left Run.right at inside
    omega
  have notFinish : r.finish ≠ column := by
    intro eq
    rw [← eq] at inside
    unfold Run.left Run.right at inside
    omega
  cases wire with
  | @ray source mark sm marked =>
    have hm : mark ∈ r.marks := by
      rcases lt_or_eq_of_le below with lt | eq
      · exact match_of_check checked sm member marked lt covered
      · exact (same_run_of_height distinct member sm eq).symm ▸ marked
    simp [unmarked] at hm
  | @connector a b adjacent =>
    obtain ⟨am, bm⟩ := List.of_mem_zip adjacent
    have bm' := List.mem_of_mem_tail bm
    have wall := joins_of_check checked adjacent
    have meet : a.finish = b.start := by
      simp only [joins, Bool.and_eq_true, beq_iff_eq] at wall
      exact wall.1.1
    by_cases atA : r.height = a.height
    · have eq := same_run_of_height distinct member am atA
      subst r
      exact notFinish rfl
    by_cases atB : r.height = b.height
    · have eq := same_run_of_height distinct member bm' atB
      subst r
      exact notStart meet.symm
    have lo : min a.height b.height < r.height := by omega
    have hi : r.height < max a.height b.height := by omega
    simp only [joins, Bool.and_eq_true] at wall
    have clear := List.all_eq_true.mp wall.2 r member
    simp [lo, hi, covered] at clear
  | @start a am =>
    have eq := same_run_of_height distinct member am (Nat.le_antisymm below above)
    subst r
    exact notStart rfl
  | @finish a am =>
    have eq := same_run_of_height distinct member am (Nat.le_antisymm below above)
    subst r
    exact notFinish rfl

private theorem clear_splice {α : Type*} (layout : Layout α) (column : α → Nat)
    (straight : ∀ j y, layout.x j y = column j) {a b : α} {r : Run}
    (clear : ∀ j, layout.Active j r.height → ¬ (r.left < column j ∧ column j < r.right))
    (ends : (column a = r.start ∧ column b = r.finish) ∨ (column a = r.finish ∧ column b = r.start))
    (atA : layout.Active a r.height) (atB : layout.Active b r.height)
    {d : α} (da : d ≠ a) (db : d ≠ b) (live : layout.Active d r.height) :
    layout.x a r.height < layout.x d r.height ↔ layout.x b r.height < layout.x d r.height := by
  rw [straight a, straight b, straight d]
  have interior := clear d live
  have differentA : column d ≠ column a := by
    simpa only [straight] using layout.distinct da live.1 live.2 atA.1 atA.2
  have differentB : column d ≠ column b := by
    simpa only [straight] using layout.distinct db live.1 live.2 atB.1 atB.2
  unfold Run.left Run.right at interior
  rcases ends with ⟨ca, cb⟩ | ⟨ca, cb⟩ <;>
    simp only [ca, cb] at differentA differentB ⊢ <;> omega

/-- The active interval of every supported wire is nonempty. -/
theorem SupportedWire.low_le_high {runs : List Run} {column low high : Nat}
    (wire : SupportedWire runs column low high) : low ≤ high := by
  cases wire
  · exact Nat.zero_le _
  · exact (min_le_left _ _).trans (le_max_left _ _)
  · exact le_rfl
  · exact le_rfl

/-- The three connectors can be straightened into one column if neither
middle run contains any active wire in its interior. -/
theorem exists_columns_across_clear_runs {n : Nat} (layout : Layout (Fin n))
    (column : Fin n → Nat) (straight : ∀ j y, layout.x j y = column j)
    (nonempty : ∀ j, layout.low j ≤ layout.high j)
    {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {r s : Run}
    (rClear : ∀ j, layout.Active j r.height → ¬ (r.left < column j ∧ column j < r.right))
    (sClear : ∀ j, layout.Active j s.height → ¬ (s.left < column j ∧ column j < s.right))
    (lowHigh : r.height < s.height)
    (aTop : layout.high a = r.height) (bLow : layout.low b = r.height)
    (bTop : layout.high b = s.height) (cLow : layout.low c = s.height)
    (rEnds : (column a = r.start ∧ column b = r.finish) ∨ (column a = r.finish ∧ column b = r.start))
    (sEnds : (column b = s.start ∧ column c = s.finish) ∨ (column b = s.finish ∧ column c = s.start)) :
    ∃ columns : Fin n → Nat, Function.Injective columns ∧ (∀ j, columns j < n * n) ∧
      (∀ i j y, i ≠ a → i ≠ b → i ≠ c → j ≠ a → j ≠ b → j ≠ c →
        layout.Active i y → layout.Active j y → (columns i < columns j ↔ column i < column j)) ∧
      (∀ j y, j ≠ a → j ≠ b → j ≠ c → layout.Active j y →
        layout.low a ≤ y → y ≤ layout.high c →
        (columns a < columns j ↔ (if y ≤ r.height then column a else if y ≤ s.height then column b else column c)
          < column j)) := by
  have aLive := nonempty a
  have bLive : layout.low b < layout.high b := bLow.symm ▸ bTop.symm ▸ lowHigh
  have cLive := nonempty c
  have aR : layout.Active a r.height := aTop ▸ ⟨aLive, le_rfl⟩
  have bR : layout.Active b r.height := bLow ▸ ⟨le_rfl, bLive.le⟩
  have bS : layout.Active b s.height := bTop ▸ ⟨bLive.le, le_rfl⟩
  have cS : layout.Active c s.height := cLow ▸ ⟨le_rfl, cLive⟩
  have first d da db (_dc : d ≠ c) (active : layout.Active d (layout.high a)) :=
    clear_splice layout column straight rClear rEnds aR bR da db (aTop ▸ active)
  have second d (_da : d ≠ a) db dc (active : layout.Active d (layout.high b)) :=
    clear_splice layout column straight sClear sEnds bS cS db dc (bTop ▸ active)
  obtain ⟨columns, distinct, bounded, retained, spliced⟩ := layout.exists_columns_after_three_splices
    ab ac bc (aTop.trans bLow.symm) (bTop.trans cLow.symm) aLive bLive cLive
    (fun d da db dc active => by simpa only [aTop] using first d da db dc active)
    (fun d da db dc active => by simpa only [bTop] using second d da db dc active)
  refine ⟨columns, distinct, bounded, ?_, ?_⟩
  · intro i j y ia ib ic ja jb jc liveI liveJ
    simpa only [straight] using retained i j y ia ib ic ja jb jc liveI liveJ
  · intro j y ja jb jc live lo hi
    simpa only [straight, aTop, bTop] using spliced j y ja jb jc live lo hi

end MapFolding.RayDiagram
