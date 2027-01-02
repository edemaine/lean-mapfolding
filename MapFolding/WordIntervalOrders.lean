import MapFolding.TunnelInsertion
import MapFolding.WordReversal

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

/-- Restrict a partial wall order to the consecutive columns of a
subword and renumber those columns from zero. -/
def restrictPartialWallOrder {first : Bool} {word : Fin n → Junction}
    (old : PartialWallOrder first word interval.columns) :
    PartialWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word) Finset.univ where
  coord p := old.coord (interval.wall p)
  distinct := by
    rintro ⟨a, p⟩ _ ⟨b, q⟩ _ same
    have eq := old.distinct (interval.gap_mem p) (interval.gap_mem q) same
    have left : a = b := congrArg (fun p : Wall n => p.1) eq
    have right : interval.gap p = interval.gap q := congrArg (fun p : Wall n => p.2) eq
    exact Prod.ext left (interval.gapEmbedding.injective right)
  ordered p _ := old.ordered _ (interval.gap_mem p)
  laminar _ _ ne := old.laminar (interval.gap_mem _) (interval.gap_mem _)
    (fun eq => ne (interval.gapEmbedding.injective eq))
  step j _ := by
    have left : (interval.junction j).castSucc ∈ interval.columns := interval.gap_castSucc j ▸ interval.gap_mem _
    have right : (interval.junction j).succ ∈ interval.columns := interval.gap_succ j ▸ interval.gap_mem _
    have original := old.step (interval.junction j) ⟨left, right⟩
    rw [← interval.gap_castSucc, ← interval.gap_succ] at original
    rw [interval.phase_at]
    exact original
  links j k _ _ ne parity a b := by
    have kept (p : Fin length) : RetainedCut interval.columns (interval.junction p) :=
      ⟨interval.gap_castSucc p ▸ interval.gap_mem _, interval.gap_succ p ▸ interval.gap_mem _⟩
    have distinct : interval.junction j ≠ interval.junction k := by
      intro eq
      apply ne
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val eq)
    have side : (interval.junction j).val % 2 = (interval.junction k).val % 2 := by
      change (interval.start + j.val) % 2 = (interval.start + k.val) % 2
      omega
    have original := old.links _ _ (kept j) (kept k) distinct side a b
    rw [interval.link_at, interval.link_at] at original
    exact original

/-- Exposure to links retained in an interval transports to the same
wall after renumbering, with the interval's starting parity removed. -/
theorem restrictPartialWallOrder_exposed {first : Bool} {word : Fin n → Junction}
    (old : PartialWallOrder first word interval.columns) {side : Nat} {p : Wall length}
    (exposed : old.Exposed ((interval.start + side) % 2) (interval.wall p)) :
    (interval.restrictPartialWallOrder old).Exposed side p := by
  intro j _ parity a
  have kept : RetainedCut interval.columns (interval.junction j) :=
    ⟨interval.gap_castSucc j ▸ interval.gap_mem _, interval.gap_succ j ▸ interval.gap_mem _⟩
  have atSide : (interval.junction j).val % 2 = (interval.start + side) % 2 := by
    change (interval.start + j.val) % 2 = (interval.start + side) % 2
    omega
  have original := exposed (interval.junction j) kept atSide a
  simp only [interval.link_at, Prod.map_fst, Prod.map_snd] at original
  exact original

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
theorem exists_transferred_partial_wall_order_for_side {first : Bool} {word : Fin n → Junction}
    {retained : Finset (Column length)}
    (layout : PartialWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word) retained) :
    ∃ result : PartialWallOrder first word (retained.map interval.gapEmbedding),
      (∀ p : Wall length, p.2 ∈ retained → result.coord (interval.wall p) = layout.coord p) ∧
      ∀ (side : Nat) (p : Wall length), p.2 ∈ retained → layout.Exposed (side % 2) p →
        result.Exposed ((interval.start + side) % 2) (interval.wall p) := by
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
  intro side p pm exposed k kept parity b
  obtain ⟨v, rfl, keptV⟩ := interval.junction_of_retained_image kept
  have parityV : v.val % 2 = side % 2 := by
    change (interval.start + v.val) % 2 = (interval.start + side) % 2 at parity
    omega
  have h := exposed v keptV parityV b
  change ¬ BetweenWalls (coord (link word (interval.junction v) b).1)
    (coord (link word (interval.junction v) b).2) (coord (interval.wall p))
  rw [interval.link_at]
  simpa only [Prod.map_fst, Prod.map_snd, onGap _ (linkMem v keptV b).1, onGap _ (linkMem v keptV b).2,
    onGap p pm] using h

/-- An exposed wall on a subword's cut remains exposed after shifting
the subword to its interval. -/
theorem exists_transferred_partial_wall_order {first : Bool} {word : Fin n → Junction}
    {retained : Finset (Column length)}
    (layout : PartialWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word) retained) :
    ∃ result : PartialWallOrder first word (retained.map interval.gapEmbedding),
      (∀ p : Wall length, p.2 ∈ retained → result.coord (interval.wall p) = layout.coord p) ∧
      ∀ (j : Fin length) (p : Wall length), p.2 ∈ retained → layout.Exposed (j.val % 2) p →
        result.Exposed ((interval.junction j).val % 2) (interval.wall p) := by
  obtain ⟨result, coords, exposed⟩ := interval.exists_transferred_partial_wall_order_for_side layout
  exact ⟨result,coords,fun j => exposed j.val⟩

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

/-- Restrict an order to a subword whose final walls are exposed
among the retained links on the page of its next cut. -/
theorem exists_layout_with_terminal_page_preserving_order
    {first : Bool} {word : Fin n → Junction}
    (old : PartialWallOrder first word interval.columns)
    (free : ∀ a : Bool, old.Exposed ((interval.start + length) % 2)
      (interval.wall (a, Fin.last length))) :
    ∃ p : TunnelWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word),
      p.TerminalPageExposed ∧
        ∀ a b : Wall length, p.wallRank a < p.wallRank b ↔ old.coord (interval.wall a) < old.coord (interval.wall b) := by
  let reduced := interval.restrictPartialWallOrder old
  obtain ⟨p,compare⟩ := reduced.complete (fun q => Finset.mem_univ q)
  refine ⟨p, (fun k side a b => ?_), ?_⟩
  let full := PartialWallOrder.restrict p Finset.univ
  have same : SameComparisons Finset.univ full.coord reduced.coord := compare
  have incoming : old.Exposed ((interval.start + length % 2) % 2)
      (interval.wall (a, Fin.last length)) := by
    rw [show (interval.start + length % 2) % 2 = (interval.start + length) % 2 by omega]
    exact free a
  have shown := (same.exposed_iff (Finset.mem_univ (Fin.last length)) (length % 2)).mpr
    (interval.restrictPartialWallOrder_exposed old incoming)
  exact shown k ⟨Finset.mem_univ _,Finset.mem_univ _⟩ side b
  intro a b
  exact compare (Finset.mem_univ _) (Finset.mem_univ _)

/-- Restrict an order to a subword whose final walls are exposed
among the retained links on the page of its next cut. -/
theorem exists_layout_with_terminal_page
    {first : Bool} {word : Fin n → Junction}
    (old : PartialWallOrder first word interval.columns)
    (free : ∀ a : Bool, old.Exposed ((interval.start + length) % 2)
      (interval.wall (a, Fin.last length))) :
    ∃ p : TunnelWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word),
      p.TerminalPageExposed := by
  obtain ⟨layout, exposed, _⟩ := interval.exists_layout_with_terminal_page_preserving_order old free
  exact ⟨layout, exposed⟩

/-- If the next tunnel encloses an entire interval, the interval has
a layout whose terminal walls are exposed to the next folded side. -/
theorem exists_layout_with_terminal_page_of_enclosing_next_preserving_order
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (j : Fin n) (atEnd : interval.start + length = j.val)
    (encloses : ∀ q ∈ interval.columns,
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank j.succ)) :
    ∃ p : TunnelWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word),
      p.TerminalPageExposed ∧
        ∀ a b : Wall length, p.wallRank a < p.wallRank b ↔
          layout.wallRank (interval.wall a) < layout.wallRank (interval.wall b) := by
  let old := PartialWallOrder.restrict layout interval.columns
  have endGap : interval.gap (Fin.last length) = j.castSucc := Fin.ext atEnd
  have page (a : Bool) : old.Exposed ((interval.start + length) % 2)
      (interval.wall (a, Fin.last length)) := by
    intro k kept side b
    have different : k ≠ j := by
      intro eq
      subst k
      have bound := (interval.mem_columns_iff_bounds.mp kept.2).2
      change j.val + 1 ≤ interval.start + length at bound
      omega
    have parity : k.val % 2 = j.val % 2 := side.trans (congrArg (· % 2) atEnd)
    have linkFree := layout.link_endpoints_between_iff different parity b a
    change ¬ BetweenWalls (layout.wallRank (b,k.castSucc)).val
      (layout.wallRank (b ^^ (word k).switchWalls,k.succ)).val
      (layout.wallRank (a,interval.gap (Fin.last length))).val
    rw [endGap, linkFree]
    have limits (q : Fin (n+1)) (mem : q ∈ interval.columns) (a : Bool) :
        (layout.wallRank (false,j.succ)).val < (layout.wallRank (a,q)).val ∧
        (layout.wallRank (a,q)).val < (layout.wallRank (true,j.succ)).val := by
      obtain ⟨lo,hi⟩ := encloses q mem
      have order : (layout.wallRank (false,q)).val < (layout.wallRank (true,q)).val := layout.ordered q
      cases a
      · exact ⟨lo,order.trans hi⟩
      · exact ⟨lo.trans order,hi⟩
    have left := limits k.castSucc kept.1 b
    have right := limits k.succ kept.2 (b ^^ (word k).switchWalls)
    cases a ^^ (word j).switchWalls
    · exact fun h => h.elim (fun p => left.1.not_gt p.1) (fun p => right.1.not_gt p.1)
    · exact fun h => h.elim (fun p => right.2.not_gt p.2) (fun p => left.2.not_gt p.2)
  exact interval.exists_layout_with_terminal_page_preserving_order old page

/-- If the next tunnel encloses an entire interval, the interval has
a layout whose terminal walls are exposed to the next folded side. -/
theorem exists_layout_with_terminal_page_of_enclosing_next
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (j : Fin n) (atEnd : interval.start + length = j.val)
    (encloses : ∀ q ∈ interval.columns,
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank j.succ)) :
    ∃ p : TunnelWallOrder (tunnelPhase first word (interval.gap 0)) (interval.letters word),
      p.TerminalPageExposed := by
  obtain ⟨prefixOrder, exposed, _⟩ :=
    interval.exists_layout_with_terminal_page_of_enclosing_next_preserving_order layout j atEnd encloses
  exact ⟨prefixOrder, exposed⟩

/-- A prefix enclosed by the next tunnel can be extracted with both
terminal walls exposed on the next folded side. -/
theorem _root_.MapFolding.TunnelWallOrder.exists_prefix_with_terminal_page
    {u v : List Junction} {j : Junction} {first : Bool}
    (layout : TunnelWallOrder first (u ++ j :: v).get)
    (encloses : ∀ (q : Fin ((u ++ j :: v).length + 1)), q.val ≤ u.length →
      InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank ⟨u.length + 1, by simp⟩)) :
    ∃ prefixOrder : TunnelWallOrder first u.get, prefixOrder.TerminalPageExposed := by
  let leading : JunctionInterval (u ++ j :: v).length u.length :=
    ⟨0, by simp⟩
  let cut : Fin (u ++ j :: v).length := ⟨u.length, by simp⟩
  have letters : leading.letters (u ++ j :: v).get = u.get := by
    funext i
    simpa only [letters, Function.comp_apply, junction, leading, List.get_eq_getElem, Nat.zero_add] using
      (List.getElem_append_left (as := u) (bs := j :: v) i.isLt)
  have phase : tunnelPhase first (u ++ j :: v).get (leading.gap 0) = first := by
    change tunnelPhase first (u ++ j :: v).get 0 = first
    exact tunnelPhase_zero _ _
  have inside (q : Fin ((u ++ j :: v).length + 1)) (mem : q ∈ leading.columns) :
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank cut.succ) :=
    encloses q (by simpa [leading] using (leading.mem_columns_iff_bounds.mp mem).2)
  have prefixOrder := leading.exists_layout_with_terminal_page_of_enclosing_next layout cut (by simp [leading, cut]) inside
  rwa [phase, letters] at prefixOrder

end JunctionInterval

/-- If the prefix links on the next page leave the split walls exposed,
restricting to the prefix gives a terminally exposed wall order. -/
theorem TunnelWallOrder.exists_exposed_prefix
    {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first (u ++ v).get)
    (free : ∀ (k : Fin (u ++ v).length), k.val < u.length →
      k.val % 2 = u.length % 2 → ∀ a b : Bool,
      let e := link (u ++ v).get k b
      ¬ BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (a, ⟨u.length, by simp; omega⟩)).val) :
    ∃ p : TunnelWallOrder first u.get, p.TerminalPageExposed := by
  let leading : JunctionInterval (u ++ v).length u.length := ⟨0, by simp⟩
  have letters : leading.letters (u ++ v).get = u.get := by
    funext i
    simpa only [JunctionInterval.letters, Function.comp_apply, JunctionInterval.junction, leading,
      List.get_eq_getElem, Nat.zero_add] using (List.getElem_append_left (as := u) (bs := v) i.isLt)
  have phase : tunnelPhase first (u ++ v).get (leading.gap 0) = first := tunnelPhase_zero _ _
  let old := PartialWallOrder.restrict layout leading.columns
  have openPage (a : Bool) : old.Exposed ((leading.start + u.length) % 2)
      (leading.wall (a, Fin.last u.length)) := by
    intro k kept side b
    have bound := (leading.mem_columns_iff_bounds.mp kept.2).2
    simp only [Fin.val_succ, leading, Nat.zero_add] at bound
    have endGap : leading.gap (Fin.last u.length) =
        (⟨u.length, by simp; omega⟩ : Fin ((u ++ v).length + 1)) := Fin.ext (by simp [leading, JunctionInterval.gap])
    simpa only [old, PartialWallOrder.restrict, JunctionInterval.wall, endGap] using
      free k (by omega) (by simpa [leading] using side) a b
  have result := leading.exists_layout_with_terminal_page old openPage
  rwa [phase, letters] at result

/-- Reversing the traversal of a list word preserves its tunnel ranks
at the reflected column indices. -/
theorem exists_reverseWord_with_ranks {w v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) (read : reverseWord w = v) :
    ∃ reversed : TunnelWallOrder (tunnelPhase first w.get (Fin.last w.length)) v.get,
      ∀ a (i : Fin (w.length + 1)),
        (reversed.wallRank (a, i.rev.cast (by rw [← read, reverseWord_length]))).val =
          (layout.wallRank (a, i)).val := by
  subst v
  let v := reverseWord w
  let phase := tunnelPhase first w.get (Fin.last w.length)
  have len : v.length = w.length := reverseWord_length w
  have letters : (fun j : Fin w.length => v.get (j.cast len.symm)) =
      fun j => (w.get j.rev).reverseTurn := by
    funext j
    simp only [v, reverseWord, List.get_eq_getElem, List.getElem_map, List.getElem_reverse, Fin.val_rev]
    congr 2
    change w.length - 1 - j.val = w.length - (j.val + 1)
    omega
  have transfer {m : Nat} (length : m = w.length) (labels : Fin m → Junction)
      (source : ∃ r : TunnelWallOrder phase (fun j : Fin w.length => labels (j.cast length.symm)),
        ∀ a (i : Fin (w.length + 1)), (r.wallRank (a, i.rev)).val = (layout.wallRank (a, i)).val) :
      ∃ r : TunnelWallOrder phase labels, ∀ a (i : Fin (w.length + 1)),
        (r.wallRank (a, i.rev.cast (congrArg (· + 1) length.symm))).val = (layout.wallRank (a, i)).val := by
    subst m
    exact source
  apply transfer len v.get
  rw [letters]
  exact ⟨layout.reverse, fun a i => by simp [TunnelWallOrder.reverse]⟩

/-- The two walls at a split are exposed to prefix links on their
next folded side and to suffix links on the opposite folded side. -/
def TunnelWallOrder.SplitPageExposedAt {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) (p : Fin (n + 1)) : Prop :=
  ∀ (k : Fin n),
    (k.val < p.val ∧ k.val % 2 = p.val % 2) ∨
      (p.val ≤ k.val ∧ k.val % 2 = (p.val + 1) % 2) →
    ∀ a b : Bool,
      let e := link word k b
      ¬ BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (a, p)).val

/-- The factor boundary is exposed when traversed towards it from
either end. -/
def TunnelWallOrder.SplitPageExposed {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first (u ++ v).get) : Prop :=
  layout.SplitPageExposedAt ⟨u.length, by simp; omega⟩

/-- The initial walls are free on the page opposite the first cut. -/
def TunnelWallOrder.InitialPageExposed {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) : Prop :=
  ∀ k : Fin n, k.val % 2 = 1 → ∀ a b,
    let e := link word k b
    ¬ BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (a,0)).val

private theorem flip_wall_phase {n : Nat} (first : Bool) (word : Fin n → Junction) (i : Fin (n + 1)) :
    tunnelPhase (!first) word i = !(tunnelPhase first word i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [tunnelPhase_succ,tunnelPhase_succ,ih]
    cases tunnelPhase first word j.castSucc <;> cases (word j).switchWalls <;> rfl

private def flipWallRanks {n : Nat} (rank : Wall n → Fin (2 * (n + 1))) (p : Wall n) :
    Fin (2 * (n + 1)) :=
  (rank (!p.1,p.2)).rev

/-- Turning a wall order over preserves tunnel containment and exchanges
the two wall names at each column. -/
def TunnelWallOrder.flip {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) : TunnelWallOrder (!first) word where
  wallRank := flipWallRanks layout.wallRank
  distinct := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have same := layout.distinct (Fin.rev_injective eq)
    simpa using same
  ordered i := Fin.rev_lt_rev.mpr (layout.ordered i)
  laminar ne := by
    have h := layout.laminar ne
    simp only [BelowTunnel,InsideTunnel,wallInterval,flipWallRanks,Bool.not_false,Bool.not_true,
      ← Fin.lt_def,Fin.rev_lt_rev] at h ⊢
    tauto
  step j := by
    have h := layout.step j
    rw [flip_wall_phase]
    cases label : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
      simpa only [label,phase,TunnelStep,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
        BelowTunnel,InsideTunnel,wallInterval,flipWallRanks,← Fin.lt_def,Fin.rev_lt_rev,and_comm] using h
  links j k ne parity a b := by
    have h := layout.links j k ne parity (!a) (!b)
    have xorNot (a b : Bool) : ((!a) ^^ b) = !(a ^^ b) := by cases a <;> cases b <;> rfl
    rw [xorNot a (word j).switchWalls, xorNot b (word k).switchWalls] at h
    simp only [flipWallRanks,Alternates,Fin.val_rev] at h ⊢
    have bound (p : Wall n) := (layout.wallRank p).isLt
    have := bound (!a,j.castSucc)
    have := bound (!(a ^^ (word j).switchWalls),j.succ)
    have := bound (!b,k.castSucc)
    have := bound (!(b ^^ (word k).switchWalls),k.succ)
    omega

theorem TunnelWallOrder.InitialPageExposed.flip {n : Nat} {word : Fin n → Junction} {first : Bool}
    {layout : TunnelWallOrder first word} (free : layout.InitialPageExposed) : layout.flip.InitialPageExposed := by
  intro k parity a b
  have h := free k parity (!a) (!b)
  have xorNot (a b : Bool) : ((!a) ^^ b) = !(a ^^ b) := by cases a <;> cases b <;> rfl
  change ¬ BetweenWalls (layout.flip.wallRank (b,k.castSucc)).val
    (layout.flip.wallRank (b ^^ (word k).switchWalls,k.succ)).val (layout.flip.wallRank (a,0)).val
  change ¬ BetweenWalls (layout.wallRank (!b,k.castSucc)).val
    (layout.wallRank ((!b) ^^ (word k).switchWalls,k.succ)).val (layout.wallRank (!a,0)).val at h
  rw [xorNot b (word k).switchWalls] at h
  simp only [TunnelWallOrder.flip, flipWallRanks, Fin.val_rev, BetweenWalls] at h ⊢
  have := (layout.wallRank (!b,k.castSucc)).isLt
  have := (layout.wallRank (!(b ^^ (word k).switchWalls),k.succ)).isLt
  have := (layout.wallRank (!a,0)).isLt
  omega

/-- Turning over a wall order preserves tunnel nesting. -/
theorem TunnelWallOrder.inside_flip_iff {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) (p q : Fin (n + 1)) :
    InsideTunnel (wallInterval layout.flip.wallRank p) (wallInterval layout.flip.wallRank q) ↔
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q) := by
  simp only [TunnelWallOrder.flip, InsideTunnel, wallInterval, flipWallRanks, Bool.not_false,
    Bool.not_true, ← Fin.lt_def, Fin.rev_lt_rev, and_comm]

/-- Reversing the traversal preserves the ranks and turns terminal
exposure into initial exposure. -/
theorem TunnelWallOrder.exists_initialPageExposed_reverseWord_with_ranks
    {w v : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    (free : layout.TerminalPageExposed) (reversed : reverseWord w = v) :
    ∃ result : TunnelWallOrder (tunnelPhase first w.get (Fin.last w.length)) v.get,
      result.InitialPageExposed ∧ ∀ (a : Bool) (i : Fin (w.length + 1)),
        (result.wallRank (a, i.rev.cast (congrArg (· + 1) (reversed ▸ reverseWord_length w).symm))).val =
          (layout.wallRank (a, i)).val := by
  subst v
  let initial := tunnelPhase first w.get (Fin.last w.length)
  have exposed : layout.reverse.InitialPageExposed := by
    intro j side a b
    have parity : j.rev.val % 2 = w.length % 2 := by
      simp only [Fin.val_rev]
      have valid := j.isLt
      omega
    have old := free j.rev parity a (b ^^ (w.get j.rev).switchWalls)
    change ¬ BetweenWalls (layout.wallRank (b,j.castSucc.rev)).val
      (layout.wallRank (b ^^ (w.get j.rev).reverseTurn.switchWalls,j.succ.rev)).val
      (layout.wallRank (a,(0 : Fin (w.length + 1)).rev)).val
    change ¬ BetweenWalls (layout.wallRank (b ^^ (w.get j.rev).switchWalls,j.rev.castSucc)).val
      (layout.wallRank ((b ^^ (w.get j.rev).switchWalls) ^^ (w.get j.rev).switchWalls,j.rev.succ)).val
      (layout.wallRank (a,Fin.last w.length)).val at old
    rw [Fin.rev_castSucc,Fin.rev_succ,Fin.rev_zero,Junction.switchWalls_reverseTurn]
    rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at old
    exact fun h => old (Or.symm h)
  let v := reverseWord w
  have length : v.length = w.length := reverseWord_length w
  have read : (fun j : Fin w.length => v.get (j.cast length.symm)) =
      fun j => (w.get j.rev).reverseTurn := by
    funext j
    simp only [v,reverseWord,List.get_eq_getElem,List.getElem_map,List.getElem_reverse,Fin.val_rev]
    congr 2
    change w.length - 1 - j.val = w.length - (j.val + 1)
    omega
  have transport {m : Nat} (len : m = w.length) (labels : Fin m → Junction)
      (source : ∃ r : TunnelWallOrder initial (fun j : Fin w.length => labels (j.cast len.symm)),
        r.InitialPageExposed ∧ ∀ (a : Bool) (i : Fin (w.length + 1)),
          (r.wallRank (a, i.rev)).val = (layout.wallRank (a, i)).val) :
      ∃ r : TunnelWallOrder initial labels, r.InitialPageExposed ∧ ∀ (a : Bool) (i : Fin (w.length + 1)),
        (r.wallRank (a, i.rev.cast (congrArg (· + 1) len.symm))).val = (layout.wallRank (a, i)).val := by
    subst m
    exact source
  apply transport length v.get
  rw [read]
  exact ⟨layout.reverse, exposed, fun a i => by simp [TunnelWallOrder.reverse]⟩

/-- Reversing the traversal turns terminal exposure into initial
exposure. Turning the stack over gives either starting seam phase. -/
theorem TunnelWallOrder.exists_initialPageExposed_reverseWord
    {w : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    (free : layout.TerminalPageExposed) (phase : Bool) :
    ∃ result : TunnelWallOrder phase (reverseWord w).get, result.InitialPageExposed := by
  let initial := tunnelPhase first w.get (Fin.last w.length)
  obtain ⟨result, free', _⟩ := layout.exists_initialPageExposed_reverseWord_with_ranks free rfl
  by_cases eq : phase = initial
  · subst phase
    exact ⟨result,free'⟩
  · have flipPhase : phase = !initial := by cases phase <;> cases h : initial <;> simp_all
    subst phase
    exact ⟨result.flip,free'.flip⟩

/-- A split exposed on the two folded sides gives terminally
exposed wall orders for both factors traversed towards the split. -/
theorem TunnelWallOrder.exists_exposed_factors
    {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first (u ++ v).get) (free : layout.SplitPageExposed) :
    (∃ l : TunnelWallOrder first u.get, l.TerminalPageExposed) ∧
    (∃ phase, ∃ r : TunnelWallOrder phase (reverseWord v).get, r.TerminalPageExposed) := by
  refine ⟨layout.exists_exposed_prefix (fun k bound side => free k (.inl ⟨bound,side⟩)), ?_⟩
  let w := u ++ v
  let back := reverseWord v ++ reverseWord u
  have read : reverseWord w = back := reverseWord_append u v
  obtain ⟨reversed,compare⟩ := exists_reverseWord_with_ranks layout read
  have length : back.length = w.length := read ▸ reverseWord_length w
  have lengths : back.length + 1 = w.length + 1 := congrArg (· + 1) length
  have ranks (a : Bool) (q : Fin (back.length + 1)) :
      (reversed.wallRank (a,q)).val = (layout.wallRank (a,(q.cast lengths).rev)).val := by
    have same := compare a (q.cast lengths).rev
    simpa only [Fin.rev_rev, Fin.cast_cast, Fin.cast_eq_self] using same
  refine ⟨_,reversed.exists_exposed_prefix (fun j bound side a b => ?_)⟩
  let k : Fin w.length := (j.cast length).rev
  have atSuffix : u.length ≤ k.val := by
    simp only [k, Fin.val_rev, Fin.val_cast, w, List.length_append, reverseWord_length] at bound ⊢
    omega
  have atPage : k.val % 2 = (u.length + 1) % 2 := by
    simp only [k, Fin.val_rev, Fin.val_cast, w, List.length_append, reverseWord_length] at bound side ⊢
    omega
  have label : back.get j = (w.get k).reverseTurn := by
    have getReindex (x y : List Junction) (eq : x = y) (i : Fin y.length) :
        y.get i = x.get (i.cast (congrArg List.length eq.symm)) := by
      subst y
      rfl
    rw [getReindex _ _ read j]
    simp only [reverseWord, List.get_eq_getElem, List.getElem_map, List.getElem_reverse, k, Fin.val_rev]
    congr 2
    change w.length - 1 - j.val = w.length - (j.val + 1)
    omega
  have left : (j.castSucc.cast lengths).rev = k.succ := by
    apply Fin.ext
    have hj : j.val < w.length := by rw [← length]; exact j.isLt
    simp only [Fin.val_rev,Fin.val_cast,Fin.val_castSucc,Fin.val_succ,k]
    omega
  have right : (j.succ.cast lengths).rev = k.castSucc := by
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_cast,Fin.val_castSucc,Fin.val_succ,k]
    omega
  have split : ((⟨(reverseWord v).length, by simp [back]; omega⟩ : Fin (back.length + 1)).cast lengths).rev =
      (⟨u.length, by simp [w]; omega⟩ : Fin (w.length + 1)) := by
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_cast, reverseWord_length, w, List.length_append]
    omega
  have old := free k (.inr ⟨atSuffix,atPage⟩) a (b ^^ (w.get k).switchWalls)
  change ¬ BetweenWalls (reversed.wallRank (b,j.castSucc)).val
    (reversed.wallRank (b ^^ (back.get j).switchWalls,j.succ)).val
    (reversed.wallRank (a,⟨(reverseWord v).length, by simp [back]; omega⟩)).val
  rw [ranks, ranks, ranks, left, right, split, label, Junction.switchWalls_reverseTurn]
  change ¬ BetweenWalls (layout.wallRank (b ^^ (w.get k).switchWalls,k.castSucc)).val
    (layout.wallRank ((b ^^ (w.get k).switchWalls) ^^ (w.get k).switchWalls,k.succ)).val
    (layout.wallRank (a,⟨u.length, by simp; omega⟩)).val at old
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at old
  intro crossed
  exact old (Or.symm crossed)

private def splitWord : List Junction := [.north,.north,.north,.north,.east,.north,.west]

private def splitRank : Ranking 8 := fun (row,col) =>
  if row = 0 then ([11,12,10,13,9,4,6,5] : List (Fin 16)).get col
  else ([0,15,1,14,2,3,7,8] : List (Fin 16)).get col

private def splitLayout : TunnelWallOrder false splitWord.get :=
  TunnelWallOrder.ofStack
    ((checkStack_iff (Assignment.fromJunctions false splitWord.get) splitRank).mp (by decide))

private def alternateRank : Ranking 8 := fun (row,col) =>
  if row = 0 then ([11,12,9,14,7,2,4,3] : List (Fin 16)).get col
  else ([10,13,8,15,0,1,5,6] : List (Fin 16)).get col

private def alternateLayout : TunnelWallOrder false splitWord.get :=
  TunnelWallOrder.ofStack
    ((checkStack_iff (Assignment.fromJunctions false splitWord.get) alternateRank).mp (by decide))

/-- NNNNENW has a valid wall order with every split blocked
and another valid wall order exposing both sides of gap 4. -/
theorem nnnnenw_exposed_split_depends_on_wall_order :
    let w : List Junction := [.north,.north,.north,.north,.east,.north,.west]
    (∃ layout : TunnelWallOrder false w.get, ∀ p, ¬ layout.SplitPageExposedAt p) ∧
    (∃ layout : TunnelWallOrder false w.get, layout.SplitPageExposedAt 4) := by
  refine ⟨⟨splitLayout,?_⟩,⟨alternateLayout,?_⟩⟩
  · unfold TunnelWallOrder.SplitPageExposedAt BetweenWalls
    decide
  · unfold TunnelWallOrder.SplitPageExposedAt BetweenWalls
    decide

/-- The tunnels after a west turn and before an east turn expose
both flanking words when each of those tunnels encloses its flank. -/
theorem TunnelWallOrder.exists_exposed_prefixes_of_enclosing_turns
    {u middle v : List Junction} {first : Bool} :
    let w := u ++ .west :: (middle ++ .east :: reverseWord v)
    ∀ layout : TunnelWallOrder first w.get,
      (∀ q : Fin (w.length + 1), q.val ≤ u.length →
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + 1, by simp [w]⟩)) →
      (∀ q : Fin (w.length + 1), u.length + middle.length + 2 ≤ q.val →
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + middle.length + 1, by simp [w]; omega⟩)) →
      (∃ l : TunnelWallOrder first u.get, l.TerminalPageExposed) ∧
      (∃ phase, ∃ r : TunnelWallOrder phase v.get, r.TerminalPageExposed) := by
  intro w layout left right
  let cap : Fin (w.length + 1) := ⟨u.length + middle.length + 1, by simp [w]; omega⟩
  have reverseCons (j : Junction) (rest : List Junction) :
      reverseWord (j :: rest) = reverseWord rest ++ [j.reverseTurn] := by
    exact reverseWord_append [j] rest
  have read : reverseWord w = v ++ .west :: (reverseWord middle ++ .east :: reverseWord u) := by
    simp only [w, reverseWord_append, reverseCons, reverseWord_reverseWord, Junction.reverseTurn,
      List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨reversed, compare⟩ := exists_reverseWord_with_ranks layout read
  let back := v ++ .west :: (reverseWord middle ++ .east :: reverseWord u)
  have length : back.length + 1 = w.length + 1 := by
    simp only [back, w, List.length_append, List.length_cons, reverseWord_length]
    omega
  let mirror : Fin (back.length + 1) := cap.rev.cast length.symm
  have atCap : mirror.val = v.length + 1 := by
    simp only [mirror, Fin.val_cast, Fin.val_rev, cap, w, List.length_append,
      List.length_cons, reverseWord_length]
    omega
  have ranks (k : Fin (back.length + 1)) (a : Bool) :
      (reversed.wallRank (a, k)).val =
        (layout.wallRank (a, (k.cast length).rev)).val := by
    let q := (k.cast length).rev
    have hk : q.rev.cast length.symm = k := by simp [q]
    have rank := compare a q
    exact (congrArg (fun i => (reversed.wallRank (a,i)).val) hk).symm.trans rank
  refine ⟨layout.exists_prefix_with_terminal_page left, ?_⟩
  refine ⟨_, reversed.exists_prefix_with_terminal_page (fun k bound => ?_)⟩
  let q := (k.cast length).rev
  have inRight : u.length + middle.length + 2 ≤ q.val := by
    simp only [q, Fin.val_rev, Fin.val_cast, w, List.length_append, List.length_cons, reverseWord_length]
    omega
  have capIndex : (mirror.cast length).rev = cap := by simp [mirror]
  have capEq : (⟨v.length + 1, by simp [back]⟩ : Fin (back.length + 1)) = mirror :=
    Fin.ext atCap.symm
  change InsideTunnel (wallInterval reversed.wallRank k)
    (wallInterval reversed.wallRank (⟨v.length + 1, by simp [back]⟩ : Fin (back.length + 1)))
  rw [capEq]
  simpa only [InsideTunnel, wallInterval, ranks, capIndex] using right q inRight

/-- An enclosing tunnel between a west and an east turn exposes the
terminal walls of both flanking words when read towards that tunnel. -/
theorem TunnelWallOrder.exists_exposed_prefixes_of_enclosing_peak
    {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first (u ++ .west :: .east :: reverseWord v).get)
    (encloses : ∀ q ≠ (⟨u.length + 1, by simp⟩ : Fin ((u ++ .west :: .east :: reverseWord v).length + 1)),
      InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank ⟨u.length + 1, by simp⟩)) :
    (∃ l : TunnelWallOrder first u.get, l.TerminalPageExposed) ∧
    (∃ phase, ∃ r : TunnelWallOrder phase v.get, r.TerminalPageExposed) := by
  apply TunnelWallOrder.exists_exposed_prefixes_of_enclosing_turns (middle := []) layout
  · intro q bound
    apply encloses q
    intro eq
    have same : q.val = u.length + 1 := congrArg Fin.val eq
    omega
  · intro q bound
    have different : q ≠ (⟨u.length + 1, by simp⟩ : Fin ((u ++ .west :: .east :: reverseWord v).length + 1)) := by
      intro eq
      have same : q.val = u.length + 1 := congrArg Fin.val eq
      simp only [List.length_nil, Nat.add_zero] at bound
      omega
    simpa only [List.length_nil, Nat.add_zero] using encloses q different

end MapFolding
