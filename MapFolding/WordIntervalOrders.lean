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

/-- The injection used to place subword columns in the original word. -/
def gapEmbedding : Fin (length + 1) ↪ Fin (n + 1) :=
  ⟨interval.gap, fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

/-- The columns retained by the subword, including its two end gaps. -/
def columns : Finset (Fin (n + 1)) :=
  Finset.univ.map interval.gapEmbedding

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

/-- Include a subword wall at its original gap index. -/
def wall (p : Wall length) : Wall n :=
  (p.1, interval.gap p.2)

private theorem link_at (word : Fin n → Junction) (j : Fin length) (a : Bool) :
    link word (interval.junction j) a = Prod.map interval.wall interval.wall (link (interval.letters word) j a) := by
  simp [link, wall, letters, interval.gap_castSucc, interval.gap_succ]

private theorem junction_of_retained_image {retained : Finset (Column length)} {j : Fin n}
    (kept : RetainedCut (retained.map interval.gapEmbedding) j) :
    ∃ k, interval.junction k = j ∧ RetainedCut retained k := by
  have subset : retained.map interval.gapEmbedding ⊆ interval.columns := by
    intro p pm
    obtain ⟨q, _, eq⟩ := Finset.mem_map.mp pm
    exact interval.mem_columns.mpr ⟨q, eq⟩
  obtain ⟨k, rfl⟩ := interval.junction_of_retained ⟨subset kept.1, subset kept.2⟩
  change interval.gapEmbedding k.castSucc ∈ _ ∧ interval.gapEmbedding k.succ ∈ _ at kept
  refine ⟨k, rfl, ?_⟩
  change k.castSucc ∈ retained ∧ k.succ ∈ retained
  simpa only [Finset.mem_map'] using kept

/-- Transport a partial order of a subword component to its original
indices. This preserves coordinates and exposure, with the folded-side
parity translated by the starting index of the subword. -/
theorem exists_transferred_partial_wall_order {first : Bool} {word : Fin n → Junction}
    {retained : Finset (Column length)}
    (layout : PartialWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word) retained) :
    ∃ result : PartialWallOrder first word (retained.map interval.gapEmbedding),
      (∀ p : Wall length, p.2 ∈ retained → result.coord (interval.wall p) = layout.coord p) ∧
      ∀ (j : Fin length) (p : Wall length), p.2 ∈ retained → layout.Exposed (j.val % 2) p →
        result.Exposed ((interval.junction j).val % 2) (interval.wall p) := by
  classical
  let cols := retained.map interval.gapEmbedding
  let coord (p : Wall n) : Nat :=
    if hp : p.2 ∈ cols then layout.coord (p.1, Classical.choose (Finset.mem_map.mp hp)) else 0
  have onGap (p : Wall length) (pm : p.2 ∈ retained) : coord (interval.wall p) = layout.coord p := by
    have mem : interval.gap p.2 ∈ cols := Finset.mem_map.mpr ⟨_, pm, rfl⟩
    have eq : Classical.choose (Finset.mem_map.mp mem) = p.2 :=
      interval.gapEmbedding.injective (Classical.choose_spec (Finset.mem_map.mp mem)).2
    simp only [coord, dite_eq_left mem, wall, eq]
  have tunnel (p : Fin (length + 1)) (pm : p ∈ retained) :
      coordinateInterval coord (interval.gap p) = coordinateInterval layout.coord p :=
    Prod.ext (onGap (false, p) pm) (onGap (true, p) pm)
  have linkMem (j : Fin length) (kept : RetainedCut retained j) (a : Bool) :
      (link (interval.letters word) j a).1.2 ∈ retained ∧
        (link (interval.letters word) j a).2.2 ∈ retained := kept
  have same (j k : Fin length) (parity : (interval.junction j).val % 2 = (interval.junction k).val % 2) :
      j.val % 2 = k.val % 2 := by
    change (interval.start + j.val) % 2 = (interval.start + k.val) % 2 at parity
    omega
  let result : PartialWallOrder first word cols := ⟨coord, by
    rintro ⟨a, p⟩ pm ⟨b, q⟩ qm eq
    obtain ⟨u, up, rfl⟩ := Finset.mem_map.mp (show _ ∈ cols from pm)
    obtain ⟨v, vp, rfl⟩ := Finset.mem_map.mp (show _ ∈ cols from qm)
    exact congrArg interval.wall (layout.distinct up vp ((onGap (a, u) up).symm.trans (eq.trans (onGap (b, v) vp)))), by
    intro p pm
    obtain ⟨u, up, rfl⟩ := Finset.mem_map.mp pm
    exact (onGap (false, u) up).trans_lt ((layout.ordered u up).trans_eq (onGap (true, u) up).symm), by
    intro p q pm qm ne
    obtain ⟨u, up, rfl⟩ := Finset.mem_map.mp pm
    obtain ⟨v, vp, rfl⟩ := Finset.mem_map.mp qm
    change LaminarTunnels (coordinateInterval coord (interval.gap u)) (coordinateInterval coord (interval.gap v))
    rw [tunnel u up, tunnel v vp]
    exact layout.laminar up vp (fun eq => ne (congrArg interval.gap eq)), by
    intro j kept
    obtain ⟨u, rfl, keptU⟩ := interval.junction_of_retained_image kept
    rw [← interval.gap_castSucc, ← interval.gap_succ, ← interval.phase_at, tunnel _ keptU.1, tunnel _ keptU.2]
    exact layout.step u keptU, by
    intro j k jm km ne parity a b
    obtain ⟨u, rfl, keptU⟩ := interval.junction_of_retained_image jm
    obtain ⟨v, rfl, keptV⟩ := interval.junction_of_retained_image km
    have h := layout.links u v keptU keptV (fun eq => ne (congrArg interval.junction eq)) (same u v parity) a b
    rw [interval.link_at, interval.link_at]
    simpa only [linkCrosses, Prod.map_fst, Prod.map_snd, onGap _ (linkMem u keptU a).1, onGap _ (linkMem u keptU a).2,
      onGap _ (linkMem v keptV b).1, onGap _ (linkMem v keptV b).2] using h⟩
  refine ⟨result, onGap, ?_⟩
  intro j p pm exposed k kept parity b
  obtain ⟨v, rfl, keptV⟩ := interval.junction_of_retained_image kept
  have h := exposed v keptV (same v j parity) b
  change ¬ BetweenWalls (coord (link word (interval.junction v) b).1)
    (coord (link word (interval.junction v) b).2) (coord (interval.wall p))
  rw [interval.link_at]
  simpa only [Prod.map_fst, Prod.map_snd, onGap _ (linkMem v keptV b).1, onGap _ (linkMem v keptV b).2,
    onGap p pm] using h

/-- A wall order on the subword gives a partial order with the same
ranks for all walls of the subword. -/
theorem exists_partial_wall_order {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word)) :
    ∃ order : PartialWallOrder first word interval.columns,
      ∀ p : Wall length, order.coord (interval.wall p) = (layout.wallRank p).val := by
  let walls : PartialWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word) Finset.univ :=
    ⟨fun p => (layout.wallRank p).val, fun _ _ _ _ eq => layout.distinct (Fin.ext eq),
      fun p _ => layout.ordered p, fun _ _ ne => layout.laminar ne,
      fun j _ => layout.step j, fun j k _ _ => layout.links j k⟩
  obtain ⟨result, compare, _⟩ := interval.exists_transferred_partial_wall_order walls
  exact ⟨result, fun p => compare p (Finset.mem_univ _)⟩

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
