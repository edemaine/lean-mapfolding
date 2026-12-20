import MapFolding.TunnelInsertion
import Mathlib.Tactic

/-! A fold of a contiguous subword defines a partial wall order on the
original word. The starting phase and the cut parities are transported
using the subword's position. -/

namespace MapFolding

open StackAssembly TunnelInsertion TunnelWallOrder

/-- The `length` junctions beginning at `start` in a word of length `n`. -/
structure JunctionInterval (n length : Nat) where
  start : Nat
  fits : start + length ≤ n

namespace JunctionInterval

variable {n length : Nat} (interval : JunctionInterval n length)

/-- Include a gap of the subword into the original word. -/
def gap (p : Fin (length + 1)) : Fin (n + 1) :=
  ⟨interval.start + p.val, by have := interval.fits; have := p.isLt; omega⟩

/-- Include a junction of the subword into the original word. -/
def junction (j : Fin length) : Fin n :=
  ⟨interval.start + j.val, by have := interval.fits; have := j.isLt; omega⟩

@[simp] theorem gap_castSucc (j : Fin length) : interval.gap j.castSucc = (interval.junction j).castSucc := rfl

@[simp] theorem gap_succ (j : Fin length) : interval.gap j.succ = (interval.junction j).succ := by
  apply Fin.ext
  change interval.start + (j.val + 1) = interval.start + j.val + 1
  omega

def letters (word : Fin n → Junction) : Fin length → Junction :=
  word ∘ interval.junction

/-- The columns retained by the subword, including its two end gaps. -/
def columns : Finset (Fin (n + 1)) :=
  Finset.univ.map ⟨interval.gap, fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

theorem mem_columns {p : Fin (n + 1)} :
    p ∈ interval.columns ↔ ∃ q, interval.gap q = p := by
  simp [columns]
  rfl

@[simp] theorem gap_mem (p : Fin (length + 1)) : interval.gap p ∈ interval.columns :=
  interval.mem_columns.mpr ⟨p, rfl⟩

theorem junction_of_retained {j : Fin n} (kept : RetainedCut interval.columns j) :
    ∃ k, interval.junction k = j := by
  obtain ⟨p, lo⟩ := interval.mem_columns.mp kept.1
  obtain ⟨q, hi⟩ := interval.mem_columns.mp kept.2
  have left : interval.start + p.val = j.val := congrArg Fin.val lo
  have right : interval.start + q.val = j.val + 1 := congrArg Fin.val hi
  have qLength := q.isLt
  refine ⟨⟨p.val, by omega⟩, Fin.ext left⟩

theorem phase_at (first : Bool) (word : Fin n → Junction) (p : Fin (length + 1)) :
    tunnelPhase (tunnelPhase first word (interval.gap 0)) (interval.letters word) p =
      tunnelPhase first word (interval.gap p) := by
  induction p using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [tunnelPhase_succ, interval.gap_succ, tunnelPhase_succ, ← interval.gap_castSucc, ih]
    rfl

private def wall (p : Wall length) : Wall n :=
  (p.1, interval.gap p.2)

private theorem link_at (word : Fin n → Junction) (j : Fin length) (a : Bool) :
    link word (interval.junction j) a = Prod.map interval.wall interval.wall (link (interval.letters word) j a) := by
  simp [link, wall, letters, interval.gap_castSucc, interval.gap_succ]

/-- A wall order on the subword gives a partial order with the same
ranks for all walls of the subword. -/
theorem exists_partial_wall_order {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word)) :
    ∃ order : PartialWallOrder first word interval.columns,
      ∀ p : Wall length, order.coord (interval.wall p) = (layout.wallRank p).val := by
  classical
  let coord (p : Wall n) : Nat :=
    if mem : p.2 ∈ interval.columns then
      (layout.wallRank (p.1, Classical.choose (interval.mem_columns.mp mem))).val
    else 0
  have onGap (p : Wall length) : coord (interval.wall p) = (layout.wallRank p).val := by
    have used := Classical.choose_spec (interval.mem_columns.mp (interval.gap_mem p.2))
    have eq : Classical.choose (interval.mem_columns.mp (interval.gap_mem p.2)) = p.2 :=
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val used))
    simp only [coord, wall, dite_eq_left (interval.gap_mem p.2), eq]
  have onColumn (a : Bool) (p : Fin (length + 1)) :
      coord (a, interval.gap p) = (layout.wallRank (a, p)).val := onGap (a, p)
  have tunnel (p : Fin (length + 1)) :
      coordinateInterval coord (interval.gap p) = wallInterval layout.wallRank p := by
    simp [coordinateInterval, wallInterval, onColumn]
  refine ⟨⟨coord, ?_, ?_, ?_, ?_, ?_⟩, onGap⟩
  · rintro ⟨a, p⟩ hp ⟨b, q⟩ hq eq
    obtain ⟨p, rfl⟩ := interval.mem_columns.mp hp
    obtain ⟨q, rfl⟩ := interval.mem_columns.mp hq
    have localEq := layout.distinct (Fin.ext ((onColumn a p).symm.trans (eq.trans (onColumn b q))))
    exact congrArg interval.wall localEq
  · intro p hp
    obtain ⟨p, rfl⟩ := interval.mem_columns.mp hp
    rw [onColumn, onColumn]
    exact layout.ordered p
  · intro p q pm qm ne
    obtain ⟨p, rfl⟩ := interval.mem_columns.mp pm
    obtain ⟨q, rfl⟩ := interval.mem_columns.mp qm
    rw [tunnel, tunnel]
    exact layout.laminar (fun eq => ne (congrArg interval.gap eq))
  · intro j kept
    obtain ⟨j, rfl⟩ := interval.junction_of_retained kept
    rw [← interval.gap_castSucc, ← interval.gap_succ, ← interval.phase_at, tunnel, tunnel]
    exact layout.step j
  · intro j k jm km ne parity a b
    obtain ⟨j, rfl⟩ := interval.junction_of_retained jm
    obtain ⟨k, rfl⟩ := interval.junction_of_retained km
    have same : j.val % 2 = k.val % 2 := by
      change (interval.start + j.val) % 2 = (interval.start + k.val) % 2 at parity
      omega
    have different : j ≠ k := fun eq => ne (congrArg interval.junction eq)
    have h := layout.links j k different same a b
    rw [interval.link_at, interval.link_at]
    simpa only [linkCrosses, Prod.map_fst, Prod.map_snd, onGap, link] using h

theorem mem_columns_iff_bounds {p : Fin (n + 1)} :
    p ∈ interval.columns ↔ interval.start ≤ p.val ∧ p.val ≤ interval.start + length := by
  rw [interval.mem_columns]
  constructor
  · rintro ⟨q, hp⟩
    have atP : interval.start + q.val = p.val := congrArg Fin.val hp
    have width := q.isLt
    omega
  · rintro ⟨lower, upper⟩
    let q : Fin (length + 1) := ⟨p.val - interval.start, by omega⟩
    exact ⟨q, Fin.ext (by change interval.start + (p.val - interval.start) = p.val; omega)⟩

/-- The interval of the prefix ending at the indicated gap. -/
def beforeGap (word : List Junction) (g : Fin (word.length + 1)) :
    JunctionInterval word.length (word.take g.val).length :=
  ⟨0, by simp [List.length_take]⟩

/-- The interval of the suffix beginning at the indicated gap. -/
def afterGap (word : List Junction) (g : Fin (word.length + 1)) :
    JunctionInterval word.length (word.drop g.val).length :=
  ⟨g.val, by simp [List.length_drop, Nat.add_sub_of_le (Nat.le_of_lt_succ g.isLt)]⟩

@[simp] theorem beforeGap_letters (word : List Junction) (g : Fin (word.length + 1)) :
    (beforeGap word g).letters word.get = (word.take g.val).get := by
  funext j
  simp [letters, junction, beforeGap, List.get_eq_getElem, List.getElem_take]

@[simp] theorem afterGap_letters (word : List Junction) (g : Fin (word.length + 1)) :
    (afterGap word g).letters word.get = (word.drop g.val).get := by
  funext j
  simp [letters, junction, afterGap, List.get_eq_getElem, List.getElem_drop]

theorem beforeGap_mem {word : List Junction} {g p : Fin (word.length + 1)} :
    p ∈ (beforeGap word g).columns ↔ p.val ≤ g.val := by
  have bound := Nat.le_of_lt_succ g.isLt
  simp [mem_columns_iff_bounds, beforeGap, List.length_take, Nat.min_eq_left bound]

theorem afterGap_mem {word : List Junction} {g p : Fin (word.length + 1)} :
    p ∈ (afterGap word g).columns ↔ g.val ≤ p.val := by
  have bound := Nat.le_of_lt_succ g.isLt
  simp [mem_columns_iff_bounds, afterGap, List.length_drop, Nat.add_sub_of_le bound, Nat.le_of_lt_succ p.isLt]

/-- Retain a smaller set of columns of a partial order without
altering any wall coordinates. -/
def _root_.MapFolding.TunnelInsertion.PartialWallOrder.restrictTo {first : Bool} {word : Fin n → Junction}
    {columns retained : Finset (Fin (n + 1))} (order : PartialWallOrder first word columns)
    (subset : retained ⊆ columns) : PartialWallOrder first word retained :=
  ⟨order.coord, fun _ hp _ hq => order.distinct (subset hp) (subset hq),
    fun p hp => order.ordered p (subset hp), fun hp hq => order.laminar (subset hp) (subset hq),
    fun j h => order.step j ⟨subset h.1, subset h.2⟩,
    fun j k hj hk => order.links j k ⟨subset hj.1, subset hj.2⟩ ⟨subset hk.1, subset hk.2⟩⟩

/-- A fold of the subword supplies a partial order on the corresponding
interval of the original word for either initial phase. -/
theorem exists_partial_wall_order_of_flatFoldable {first : Bool} {word : Fin n → Junction}
    (folded : FlatFoldable (Assignment.fromJunctions first (interval.letters word))) :
    Nonempty (PartialWallOrder first word interval.columns) := by
  let phase := tunnelPhase first word (interval.gap 0)
  have folded' : FlatFoldable (Assignment.fromJunctions phase (interval.letters word)) := by
    apply (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode phase (interval.letters word))).mpr
    exact (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first (interval.letters word))).mp folded
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded'
  obtain ⟨order, _⟩ := interval.exists_partial_wall_order layout
  exact ⟨order⟩

end JunctionInterval

end MapFolding
