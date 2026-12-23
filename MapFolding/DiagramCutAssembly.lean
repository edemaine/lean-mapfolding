import MapFolding.WallInterleaving
import MapFolding.StackRayCoordinates
import MapFolding.SegmentGlue
import MapFolding.TunnelInsertion
import Mathlib.Tactic.FinCases

/-! A cut between marker abscissas may pass through several segments.
The tunnels for these segments are common to the two partial stacks. Their
wall orders agree because the segments overlap at the cut. -/

namespace MapFolding.DiagramCut

open GluingCandidate StackAssembly

variable {word : List Junction} {x : WordPoint word → Nat} {cut : Nat}

/-- The gap has positive length on the specified side of the cut. -/
def HasGap (x : WordPoint word → Nat) (cut : Nat) (side : Bool)
    (i : Fin (word.length + 1)) : Prop :=
  if side then cut < x (gapRight word i) else x (gapLeft word i) < cut

instance (s : Bool) (p : Fin (word.length + 1)) : Decidable (HasGap x cut s p) := by
  unfold HasGap
  split <;> infer_instance

/-- A gap has a piece in each half-plane when its interior contains the cut. -/
def Straddles (x : WordPoint word → Nat) (cut : Nat) (i : Fin (word.length + 1)) : Prop :=
  x (gapLeft word i) < cut ∧ cut < x (gapRight word i)

instance (i : Fin (word.length + 1)) : Decidable (Straddles x cut i) := by
  unfold Straddles
  infer_instance

theorem straddling_overlap {i j : Fin (word.length + 1)}
    (hi : Straddles x cut i) (hj : Straddles x cut j) : GapOverlap x i j :=
  ⟨hi.1.trans hj.2, hj.1.trans hi.2⟩

/-- Overlapping gaps have positive-length pieces together on some side. -/
theorem overlap_has_common_piece (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    {i j : Fin (word.length + 1)} (overlap : GapOverlap x i j) :
    ∃ s, HasGap x cut s i ∧ HasGap x cut s j := by
  by_cases right : cut < x (gapRight word i) ∧ cut < x (gapRight word j)
  · exact ⟨true, right⟩
  · have wi := ordered i
    have wj := ordered j
    exact ⟨false, show x (gapLeft word i) < cut ∧ x (gapLeft word j) < cut by
      unfold GapOverlap at overlap
      omega⟩

/-- The side of a word junction is determined by its marker abscissa. -/
def junctionSide (x : WordPoint word → Nat) (cut : Nat) (j : Fin word.length) : Bool :=
  decide (cut < x (markerPoint j))

/-- A cut away from the markers keeps both gaps of each junction on
the marker's side. -/
theorem junction_gaps {j : Fin word.length} (away : x (markerPoint j) ≠ cut)
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g)) :
    HasGap x cut (junctionSide x cut j) j.castSucc ∧ HasGap x cut (junctionSide x cut j) j.succ := by
  have gapEnds (g : Fin (word.length + 1)) (adj : markerPoint j = g.castSucc ∨ markerPoint j = g.succ) :
      x (gapLeft word g) ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapRight word g) := by
    rcases adj with eq | eq <;> rw [eq]
    all_goals
      have positive := ordered g
      cases heading : goingRight word g.val <;> simp [gapLeft, gapRight, heading] at positive ⊢ <;> omega
  have l := gapEnds j.castSucc (Or.inr rfl)
  have r := gapEnds j.succ (Or.inl rfl)
  by_cases s : cut < x (markerPoint j)
  · simp [junctionSide, HasGap, s, s.trans_le l.2, s.trans_le r.2]
  · have west : x (markerPoint j) < cut := lt_of_le_of_ne (le_of_not_gt s) away
    simp [junctionSide, HasGap, s, l.1.trans_lt west, r.1.trans_lt west]

/-- A cut between word markers avoids every ray mark in the drawn runs. -/
theorem clearCut_drawWord {height : RunIndex word → Nat} (order : RayDiagram.WordDrawingOrder x height)
    (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut) :
    RayDiagram.ClearCut (RayDiagram.drawWord x height) cut := by
  intro r mem mark marked
  obtain ⟨j, color, _, _, same⟩ := RayDiagram.drawWord_mark_origin_of_order order mem marked
  have atX : mark.1 = x (markerPoint j) := congrArg Prod.fst same
  exact atX.symm ▸ away j

/-- Different gaps overlapping at an interior abscissa are on different runs. -/
theorem gap_run_ne_of_overlap (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    {i j : Fin (word.length + 1)} (distinct : i ≠ j) (overlap : GapOverlap x i j) :
    gapRun word i ≠ gapRun word j := by
  have noOverlap {a b : Fin (word.length + 1)} (before : a < b) (eq : gapRun word a = gapRun word b)
      (overlap : GapOverlap x a b) : False := by
    have coord := Horizontal.weak_order_on_run_of_gaps ordered (congrArg Fin.val eq)
      (s := a.succ) (u := b.castSucc) (Nat.le_succ _) (Nat.le_succ _) before
    have dir : goingRight word a.val = goingRight word b.val :=
      congrArg (fun r : RunIndex word => r.val % 2 == 0) eq
    unfold GapOverlap gapLeft gapRight at overlap
    rw [← dir] at overlap
    cases heading : goingRight word a.val <;>
      simp [heading] at overlap coord <;> omega
  intro eq
  rcases lt_or_gt_of_ne distinct with before | after
  · exact noOverlap before eq overlap
  · exact noOverlap after eq.symm overlap.symm

/-- Partial tunnel layouts on the two sides of a cut. Each component
uses the phases and the folded sides of the original word. -/
structure Orders (first : Bool) (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (cut : Nat) where
  rank : Bool → WallRanks word.length
  ordered : ∀ s i, HasGap x cut s i → rank s (false, i) < rank s (true, i)
  laminar : ∀ s {i j}, HasGap x cut s i → HasGap x cut s j → i ≠ j →
    LaminarTunnels (wallInterval (rank s) i) (wallInterval (rank s) j)
  contains : ∀ s {i j}, HasGap x cut s i → HasGap x cut s j →
    height (gapRun word i) < height (gapRun word j) → GapOverlap x i j →
    InsideTunnel (wallInterval (rank s) i) (wallInterval (rank s) j)
  step : ∀ j : Fin word.length,
    let s := junctionSide x cut j
    TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (wallInterval (rank s) j.castSucc) (wallInterval (rank s) j.succ)
  links : ∀ j k : Fin word.length, j ≠ k → j.val % 2 = k.val % 2 →
    junctionSide x cut j = junctionSide x cut k → ∀ a b : Bool,
    ¬ linkCrosses (fun p => (rank (junctionSide x cut j) p).val) (link word.get j a) (link word.get k b)

/-- The columns retained on one side of the cut. -/
def pieceColumns (side : Bool) : Finset (Fin (word.length + 1)) :=
  Finset.univ.filter fun p => HasGap x cut side p

@[simp] theorem mem_pieceColumns {s : Bool} {p : Fin (word.length + 1)} :
    p ∈ pieceColumns (x := x) (cut := cut) s ↔ HasGap x cut s p := by
  simp [pieceColumns]

/-- Partial wall orders on the original columns supply cut orders,
preserving the rank of every retained wall. -/
theorem Orders.of_partial_wall_orders {first : Bool} {height : RunIndex word → Nat}
    (width : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut)
    (wall : ∀ s, TunnelInsertion.PartialWallOrder first word.get (pieceColumns (x := x) (cut := cut) s))
    (bounded : ∀ s (p : Wall word.length), HasGap x cut s p.2 →
      (wall s).coord p < 2 * (word.length + 1))
    (nested : ∀ s {p q}, HasGap x cut s p → HasGap x cut s q →
      height (gapRun word p) < height (gapRun word q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval (wall s).coord p) (coordinateInterval (wall s).coord q)) :
    ∃ orders : Orders first x height cut,
      ∀ s (p : Wall word.length), HasGap x cut s p.2 → (orders.rank s p).val = (wall s).coord p := by
  let rank (s) (p : Wall word.length) : Fin (2 * (word.length + 1)) :=
    ⟨(wall s).coord p % (2 * (word.length + 1)), Nat.mod_lt _ (by omega)⟩
  have value (s) (p : Wall word.length) (pm : HasGap x cut s p.2) :
      (rank s p).val = (wall s).coord p := Nat.mod_eq_of_lt (bounded s p pm)
  have interval (s) (p : Fin (word.length + 1)) (pm : HasGap x cut s p) :
      wallInterval (rank s) p = coordinateInterval (wall s).coord p :=
    Prod.ext (value s (false, p) pm) (value s (true, p) pm)
  have kept (j : Fin word.length) : TunnelInsertion.RetainedCut
      (pieceColumns (x := x) (cut := cut) (junctionSide x cut j)) j :=
    let h := junction_gaps (away j) width
    ⟨mem_pieceColumns.mpr h.1, mem_pieceColumns.mpr h.2⟩
  refine ⟨⟨rank, ?_, ?_, ?_, ?_, ?_⟩, value⟩
  · intro s p pm
    simpa only [Fin.lt_def, value s (false, p) pm, value s (true, p) pm] using
      (wall s).ordered p (mem_pieceColumns.mpr pm)
  · intro s p q pm qm ne
    rw [interval s p pm, interval s q qm]
    exact (wall s).laminar (mem_pieceColumns.mpr pm) (mem_pieceColumns.mpr qm) ne
  · intro s p q pm qm low overlap
    rw [interval s p pm, interval s q qm]
    exact nested s pm qm low overlap
  · intro j
    have h := junction_gaps (away j) width
    dsimp only
    rw [interval _ _ h.1, interval _ _ h.2]
    exact (wall _).step j (kept j)
  · intro j k ne parity same a b
    obtain ⟨jl, jr⟩ := junction_gaps (away j) width
    obtain ⟨kl, kr⟩ := junction_gaps (away k) width
    rw [← same] at kl kr
    have sameCut : TunnelInsertion.RetainedCut
        (pieceColumns (x := x) (cut := cut) (junctionSide x cut j)) k := same.symm ▸ kept k
    simpa only [linkCrosses, value _ (link word.get j a).1 jl, value _ (link word.get j a).2 jr,
      value _ (link word.get k b).1 kl, value _ (link word.get k b).2 kr] using
      (wall (junctionSide x cut j)).links j k (kept j) sameCut ne parity a b

namespace Orders

variable {first : Bool} {height : RunIndex word → Nat} (orders : Orders first x height cut)

private theorem rank_injective_in_piece {s : Bool} {p q : Wall word.length}
    (hp : HasGap x cut s p.2) (hq : HasGap x cut s q.2)
    (same : orders.rank s p = orders.rank s q) : p = q := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  by_cases eq : i = j
  · subst j
    have ordered := orders.ordered s i hp
    cases a <;> cases b <;> simp_all
  · have neq := (orders.laminar s hp hq eq).wall_ne (orders.ordered s i hp) (orders.ordered s j hq) a b
    cases a <;> cases b <;> exact (neq (congrArg Fin.val same)).elim

/-- The height order of overlapping gaps fixes both partial orders on
every pair of common walls. -/
theorem common_wall_order (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height) {p q : Wall word.length}
    (hp : Straddles x cut p.2) (hq : Straddles x cut q.2) :
    orders.rank false p < orders.rank false q ↔ orders.rank true p < orders.rank true q := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  have oi (s : Bool) : HasGap x cut s i := by cases s; exact hp.1; exact hp.2
  have oj (s : Bool) : HasGap x cut s j := by cases s; exact hq.1; exact hq.2
  have orderI (s : Bool) := orders.ordered s i (oi s)
  have orderJ (s : Bool) := orders.ordered s j (oj s)
  by_cases equal : i = j
  · subst j
    cases a <;> cases b <;>
      simp [orderI, not_lt_of_ge (orderI false).le, not_lt_of_ge (orderI true).le]
  · have overlap := straddling_overlap hp hq
    have different := fun eq => gap_run_ne_of_overlap ordered equal overlap (injective eq)
    rcases lt_or_gt_of_ne different with before | after
    · have inside (s : Bool) := orders.contains s (oi s) (oj s) before overlap
      have l := inside false
      have r := inside true
      have ol := orderI false
      have or := orderI true
      cases a <;> cases b <;> simp only [InsideTunnel, wallInterval, Fin.lt_def] at l r ol or ⊢ <;> omega
    · have inside (s : Bool) := orders.contains s (oj s) (oi s) after overlap.symm
      have l := inside false
      have r := inside true
      have ol := orderJ false
      have or := orderJ true
      cases a <;> cases b <;> simp only [InsideTunnel, wallInterval, Fin.lt_def] at l r ol or ⊢ <;> omega

/-- Shared columns contribute both walls to the amalgamation. -/
def amalgamation (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height) :
    WallAmalgamation (Wall word.length) (2 * (word.length + 1)) where
  common := Finset.univ.filter fun p => Straddles x cut p.2
  owner p := decide (cut ≤ x (gapLeft word p.2))
  rank := orders.rank
  distinct := by
    intro s p q hp hq eq
    have piece (u : Wall word.length) (mem : u ∈ (Finset.univ : Finset (Wall word.length)).filter
        (fun p => Straddles x cut p.2) ∨
        decide (cut ≤ x (gapLeft word u.2)) = s) : HasGap x cut s u.2 := by
      have width := ordered u.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at mem
      cases s
      · rcases mem with shared | left
        · exact shared.1
        · exact lt_of_not_ge (of_decide_eq_false left)
      · rcases mem with shared | right
        · exact shared.2
        · exact (of_decide_eq_true right).trans_lt width
    exact orders.rank_injective_in_piece (piece p hp) (piece q hq) eq
  agree := by
    intro p hp q hq
    exact orders.common_wall_order ordered injective (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2

theorem amalgamation_in_piece (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height) {s : Bool} {p : Wall word.length} (here : HasGap x cut s p.2) :
    (orders.amalgamation ordered injective).InPiece s p := by
  cases s
  · right
    exact decide_eq_false (not_le.mpr here)
  · by_cases right : cut ≤ x (gapLeft word p.2)
    · exact Or.inr (decide_eq_true right)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge right, here⟩)

theorem amalgamation_in_piece_iff (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height) {s : Bool} {p : Wall word.length} :
    (orders.amalgamation ordered injective).InPiece s p ↔ HasGap x cut s p.2 := by
  refine ⟨?_, orders.amalgamation_in_piece ordered injective⟩
  change ((p ∈ (orders.amalgamation ordered injective).common) ∨
    decide (cut ≤ x (gapLeft word p.2)) = s) → _
  intro here
  have shared (h : p ∈ (orders.amalgamation ordered injective).common) : Straddles x cut p.2 :=
    (Finset.mem_filter.mp h).2
  cases s
  · rcases here with both | owner
    · exact (shared both).1
    · exact lt_of_not_ge (of_decide_eq_false owner)
  · rcases here with both | owner
    · exact (shared both).2
    · exact (of_decide_eq_true owner).trans_lt (ordered p.2)

variable (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
  (injective : Function.Injective height) (priority : Nat → Bool)

/-- The combined tunnel intervals at a cut. -/
def combinedInterval (i : Fin (word.length + 1)) : Nat × Nat :=
  coordinateInterval ((orders.amalgamation ordered injective).coordinate priority) i

private theorem compare {s : Bool} {p q : Wall word.length}
    (hp : HasGap x cut s p.2) (hq : HasGap x cut s q.2) :
    (orders.amalgamation ordered injective).coordinate priority p <
      (orders.amalgamation ordered injective).coordinate priority q ↔
        (orders.rank s p).val < (orders.rank s q).val :=
  (orders.amalgamation ordered injective).coordinate_lt_in_piece priority
    (orders.amalgamation_in_piece ordered injective hp) (orders.amalgamation_in_piece ordered injective hq)

private theorem compare_of_extension {f : Wall word.length → Nat}
    (extension : (orders.amalgamation ordered injective).Extends f)
    {s : Bool} {p q : Wall word.length} (hp : HasGap x cut s p.2) (hq : HasGap x cut s q.2) :
    f p < f q ↔ (orders.rank s p).val < (orders.rank s q).val :=
  extension s (orders.amalgamation_in_piece ordered injective hp) (orders.amalgamation_in_piece ordered injective hq)

private theorem inside_iff_of_extension {f : Wall word.length → Nat}
    (extension : (orders.amalgamation ordered injective).Extends f)
    {s : Bool} {i j : Fin (word.length + 1)} (hi : HasGap x cut s i) (hj : HasGap x cut s j) :
    InsideTunnel (coordinateInterval f i) (coordinateInterval f j) ↔
      InsideTunnel (wallInterval (orders.rank s) i) (wallInterval (orders.rank s) j) := by
  simp only [coordinateInterval, InsideTunnel, wallInterval,
    orders.compare_of_extension ordered injective extension (p := (false, j)) (q := (false, i)) hj hi,
    orders.compare_of_extension ordered injective extension (p := (true, i)) (q := (true, j)) hi hj]

private theorem below_iff_of_extension {f : Wall word.length → Nat}
    (extension : (orders.amalgamation ordered injective).Extends f)
    {s : Bool} {i j : Fin (word.length + 1)} (hi : HasGap x cut s i) (hj : HasGap x cut s j) :
    BelowTunnel (coordinateInterval f i) (coordinateInterval f j) ↔
      BelowTunnel (wallInterval (orders.rank s) i) (wallInterval (orders.rank s) j) := by
  simp only [coordinateInterval, BelowTunnel, wallInterval,
    orders.compare_of_extension ordered injective extension (p := (true, i)) (q := (false, j)) hi hj]

private theorem priority_extends :
    (orders.amalgamation ordered injective).Extends ((orders.amalgamation ordered injective).coordinate priority) := by
  intro s p q hp hq
  exact (orders.amalgamation ordered injective).coordinate_lt_in_piece priority hp hq

theorem combined_inside_iff {s : Bool} {i j : Fin (word.length + 1)}
    (hi : HasGap x cut s i) (hj : HasGap x cut s j) :
    InsideTunnel (orders.combinedInterval ordered injective priority i)
      (orders.combinedInterval ordered injective priority j) ↔
        InsideTunnel (wallInterval (orders.rank s) i) (wallInterval (orders.rank s) j) :=
  orders.inside_iff_of_extension ordered injective (orders.priority_extends ordered injective priority) hi hj

private theorem combined_below_iff {s : Bool} {i j : Fin (word.length + 1)}
    (hi : HasGap x cut s i) (hj : HasGap x cut s j) :
    BelowTunnel (orders.combinedInterval ordered injective priority i)
      (orders.combinedInterval ordered injective priority j) ↔
        BelowTunnel (wallInterval (orders.rank s) i) (wallInterval (orders.rank s) j) :=
  orders.below_iff_of_extension ordered injective (orders.priority_extends ordered injective priority) hi hj

private theorem combined_laminar_of_common_piece {s : Bool} {i j : Fin (word.length + 1)}
    (hi : HasGap x cut s i) (hj : HasGap x cut s j) (different : i ≠ j) :
    LaminarTunnels (orders.combinedInterval ordered injective priority i)
      (orders.combinedInterval ordered injective priority j) := by
  simpa only [LaminarTunnels, orders.combined_below_iff ordered injective priority hi hj,
    orders.combined_below_iff ordered injective priority hj hi,
    orders.combined_inside_iff ordered injective priority hi hj,
    orders.combined_inside_iff ordered injective priority hj hi] using orders.laminar s hi hj different

private theorem owner_has_gap (i : Fin (word.length + 1)) :
    HasGap x cut ((orders.amalgamation ordered injective).owner (false, i)) i := by
  change HasGap x cut (decide (cut ≤ x (gapLeft word i))) i
  by_cases h : cut ≤ x (gapLeft word i)
  · simp [HasGap, h, h.trans_lt (ordered i)]
  · simp [HasGap, h, lt_of_not_ge h]

private theorem straddles_has_gap {i : Fin (word.length + 1)} (shared : Straddles x cut i) (s : Bool) :
    HasGap x cut s i := by
  cases s
  · exact shared.1
  · exact shared.2

private theorem mixed_owners {i j : Fin (word.length + 1)}
    (mixed : ¬ ∃ s, HasGap x cut s i ∧ HasGap x cut s j) :
    ¬ Straddles x cut i ∧ ¬ Straddles x cut j ∧
      (orders.amalgamation ordered injective).owner (false, i) ≠
        (orders.amalgamation ordered injective).owner (false, j) := by
  have hi := orders.owner_has_gap ordered injective i
  have hj := orders.owner_has_gap ordered injective j
  exact ⟨fun shared => mixed ⟨_, straddles_has_gap shared _, hj⟩,
    fun shared => mixed ⟨_, hi, straddles_has_gap shared _⟩,
    fun equal => mixed ⟨_, hi, equal ▸ hj⟩⟩

private theorem combined_ordered (i : Fin (word.length + 1)) :
    (orders.amalgamation ordered injective).coordinate priority (false, i) <
      (orders.amalgamation ordered injective).coordinate priority (true, i) := by
  have here := orders.owner_has_gap ordered injective i
  exact (orders.compare ordered injective priority (p := (false, i)) (q := (true, i)) here here).mpr
    (orders.ordered _ i here)

private theorem internal_links_of_extension {f : Wall word.length → Nat}
    (extension : (orders.amalgamation ordered injective).Extends f) {j k : Fin word.length}
    (pair : junctionSide x cut j = junctionSide x cut k)
    (awayJ : x (markerPoint j) ≠ cut) (awayK : x (markerPoint k) ≠ cut) (a b : Bool) :
    linkCrosses f (link word.get j a) (link word.get k b) ↔
      linkCrosses (fun p => (orders.rank (junctionSide x cut j) p).val) (link word.get j a) (link word.get k b) := by
  let s := junctionSide x cut j
  obtain ⟨jl, jr⟩ := junction_gaps awayJ ordered
  obtain ⟨kl, kr⟩ := junction_gaps awayK ordered
  rw [← pair] at kl kr
  exact alternates_of_comparisons (α := {p : Wall word.length // HasGap x cut s p.2})
    (fun p q => orders.compare_of_extension ordered injective extension p.property q.property)
    ⟨(link word.get j a).1, jl⟩ ⟨(link word.get j a).2, jr⟩
    ⟨(link word.get k b).1, kl⟩ ⟨(link word.get k b).2, kr⟩

/-- The tunnel and link constraints between the two pieces of a cut. -/
structure MixedChecks (x : WordPoint word → Nat) (cut : Nat) (coord : Wall word.length → Nat) : Prop where
  laminar : ∀ i j, (¬ ∃ s, HasGap x cut s i ∧ HasGap x cut s j) →
    LaminarTunnels (coordinateInterval coord i) (coordinateInterval coord j)
  links : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
    junctionSide x cut j ≠ junctionSide x cut k → ∀ a b,
    ¬ linkCrosses coord (link word.get j a) (link word.get k b)

/-- Mixed checks are invariant under changes of coordinates that preserve
all wall comparisons. -/
theorem MixedChecks.congr {f g : Wall word.length → Nat} (mixed : MixedChecks x cut f)
    (compare : ∀ p q, f p < f q ↔ g p < g q) : MixedChecks x cut g := by
  constructor
  · intro i j apart
    simpa only [LaminarTunnels, coordinateInterval, BelowTunnel, InsideTunnel, compare] using mixed.laminar i j apart
  · intro j k parity apart p q
    exact (not_congr (alternates_of_comparisons compare _ _ _ _)).mp (mixed.links j k parity apart p q)

private theorem exists_layout_of_extension {f : Wall word.length → Nat}
    (extension : (orders.amalgamation ordered injective).Extends f) (distinct : Function.Injective f)
    (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut) (mixed : MixedChecks x cut f) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ p q, layout.wallRank p < layout.wallRank q ↔ f p < f q := by
  have wallOrder (i : Fin (word.length + 1)) : f (false, i) < f (true, i) := by
    have inOwner := orders.owner_has_gap ordered injective i
    exact (orders.compare_of_extension ordered injective extension
      (p := (false, i)) (q := (true, i)) inOwner inOwner).mpr (orders.ordered _ i inOwner)
  have laminar {i j : Fin (word.length + 1)} (different : i ≠ j) :
      LaminarTunnels (coordinateInterval f i) (coordinateInterval f j) := by
    by_cases together : ∃ s, HasGap x cut s i ∧ HasGap x cut s j
    · obtain ⟨s, hi, hj⟩ := together
      simpa only [LaminarTunnels, orders.below_iff_of_extension ordered injective extension hi hj,
        orders.below_iff_of_extension ordered injective extension hj hi,
        orders.inside_iff_of_extension ordered injective extension hi hj,
        orders.inside_iff_of_extension ordered injective extension hj hi] using orders.laminar s hi hj different
    · exact mixed.laminar i j together
  have steps (j : Fin word.length) : TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval f j.castSucc) (coordinateInterval f j.succ) := by
    obtain ⟨left, right⟩ := junction_gaps (away j) ordered
    have localStep := orders.step j
    dsimp only at localStep
    cases letter : word.get j <;> cases phase : tunnelPhase first word.get j.castSucc <;>
      simpa only [letter, phase, TunnelStep, orders.below_iff_of_extension ordered injective extension left right,
        orders.below_iff_of_extension ordered injective extension right left,
        orders.inside_iff_of_extension ordered injective extension left right,
        orders.inside_iff_of_extension ordered injective extension right left] using localStep
  have links (j k : Fin word.length) (different : j ≠ k) (parity : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses f (link word.get j a) (link word.get k b) := by
    by_cases same : junctionSide x cut j = junctionSide x cut k
    · exact (not_congr (orders.internal_links_of_extension ordered injective extension same (away j) (away k) a b)).mpr
        (orders.links j k different parity same a b)
    · exact mixed.links j k parity same a b
  obtain ⟨layout, compareRanks⟩ := exists_wall_order_of_coordinates f distinct wallOrder laminar steps links
  refine ⟨layout, ?_, compareRanks⟩
  intro i j below overlap
  obtain ⟨s, hi, hj⟩ := overlap_has_common_piece (cut := cut) ordered overlap
  have inside := (orders.inside_iff_of_extension ordered injective extension hi hj).mpr
    (orders.contains s hi hj below overlap)
  exact ⟨(compareRanks (false, j) (false, i)).mpr inside.1,
    (compareRanks (true, i) (true, j)).mpr inside.2⟩

/-- An interleaving that passes the mixed checks reconstructs a stack.
All local steps and all overlap nesting come from the partial orders. -/
theorem exists_layout_of_interleaving {width : Nat}
    (merge : (orders.amalgamation ordered injective).Interleaving width)
    (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut) (mixed : MixedChecks x cut merge.coordinate) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ s (p q : Wall word.length), HasGap x cut s p.2 → HasGap x cut s q.2 →
        (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q) := by
  obtain ⟨layout, nesting, compare⟩ :=
    orders.exists_layout_of_extension ordered injective merge.extends_order merge.coordinate_injective away mixed
  exact ⟨layout, nesting, fun s p q hp hq =>
    (compare p q).trans (orders.compare_of_extension ordered injective merge.extends_order hp hq)⟩

/-- For fixed partial orders, the mixed checks on interleavings are both
necessary and sufficient for a compatible stack extending those orders. -/
theorem layout_iff_interleaving (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut) :
    (∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ s (p q : Wall word.length), HasGap x cut s p.2 → HasGap x cut s q.2 →
        (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q)) ↔
      ∃ merge : (orders.amalgamation ordered injective).Interleaving (2 * (word.length + 1)),
        MixedChecks x cut merge.coordinate := by
  constructor
  · rintro ⟨layout, _, preserves⟩
    let a := orders.amalgamation ordered injective
    have extension : a.Extends (fun p => (layout.wallRank p).val) := by
      intro s p q hp hq
      exact preserves s p q ((orders.amalgamation_in_piece_iff ordered injective).mp hp)
        ((orders.amalgamation_in_piece_iff ordered injective).mp hq)
    let merge := a.interleavingOfExtension layout.wallRank layout.distinct extension
    have compare (p q : Wall word.length) :
        merge.coordinate p < merge.coordinate q ↔ (layout.wallRank p).val < (layout.wallRank q).val :=
      a.interleavingOfExtension_lt_iff layout.wallRank layout.distinct extension p q
    refine ⟨merge, ⟨?_, ?_⟩⟩
    · intro i j apart
      have different : i ≠ j := by
        rintro rfl
        have here := orders.owner_has_gap ordered injective i
        exact apart ⟨_, here, here⟩
      simpa only [LaminarTunnels, coordinateInterval, wallInterval, BelowTunnel, InsideTunnel, compare]
        using layout.laminar different
    · intro j k parity apart p q
      have different : j ≠ k := fun eq => apart (congrArg (junctionSide x cut) eq)
      exact (not_congr (alternates_of_comparisons compare _ _ _ _)).mpr (layout.links j k different parity p q)
  · rintro ⟨merge, mixed⟩
    exact orders.exists_layout_of_interleaving ordered injective merge away mixed

/-- Cross comparisons need only the monotonicity conditions within each
common-wall interval and the mixed tunnel and link checks. -/
theorem layout_iff_crossComparisons (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut) :
    (∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ s (p q : Wall word.length), HasGap x cut s p.2 → HasGap x cut s q.2 →
        (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q)) ↔
      ∃ choices : (orders.amalgamation ordered injective).CrossComparisons,
        MixedChecks x cut choices.interleaving.coordinate := by
  constructor
  · intro existsLayout
    obtain ⟨merge, mixed⟩ := (orders.layout_iff_interleaving ordered injective away).mp existsLayout
    refine ⟨merge.crossComparisons, mixed.congr fun p q => ?_⟩
    exact ((merge.crossComparisons.interleaving_coordinate_lt_iff p q).trans
      (merge.crossComparisons_precedes_iff p q)).symm
  · rintro ⟨choices, mixed⟩
    exact orders.exists_layout_of_interleaving ordered injective choices.interleaving away mixed

/-- The block-priority special case of reconstruction by interleaving. -/
theorem exists_layout (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut)
    (mixedLaminar : ∀ i j, (¬ ∃ s, HasGap x cut s i ∧ HasGap x cut s j) →
      LaminarTunnels (orders.combinedInterval ordered injective priority i)
        (orders.combinedInterval ordered injective priority j))
    (mixedLinks : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
      junctionSide x cut j ≠ junctionSide x cut k → ∀ a b,
      ¬ linkCrosses ((orders.amalgamation ordered injective).coordinate priority)
        (link word.get j a) (link word.get k b)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ s (p q : Wall word.length), HasGap x cut s p.2 → HasGap x cut s q.2 →
        (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q) :=
  orders.exists_layout_of_interleaving ordered injective
    ((orders.amalgamation ordered injective).priorityInterleaving priority) away ⟨mixedLaminar, mixedLinks⟩

/-- Place the two pieces in opposite orders below and above the lower
wall of the innermost common tunnel. -/
def nestedPriority (inner : Fin (word.length + 1)) (slotIndex : Nat) : Bool :=
  decide ((orders.amalgamation ordered injective).slot (false, inner) < slotIndex)

/-- With opposite priorities around the common nest, tunnels in different
pieces are automatically laminar. An exclusive tunnel that encloses any
common wall encloses the innermost common tunnel. Otherwise its two walls
occupy a single interval between common walls. -/
theorem mixed_laminar_of_nestedPriority {inner : Fin (word.length + 1)}
    (innerShared : Straddles x cut inner)
    (innermost : ∀ {k}, Straddles x cut k → inner ≠ k →
      height (gapRun word inner) < height (gapRun word k))
    {i j : Fin (word.length + 1)} (mixed : ¬ ∃ s, HasGap x cut s i ∧ HasGap x cut s j) :
    LaminarTunnels (orders.combinedInterval ordered injective (orders.nestedPriority ordered injective inner) i)
      (orders.combinedInterval ordered injective (orders.nestedPriority ordered injective inner) j) := by
  let a := orders.amalgamation ordered injective
  let preferred := orders.nestedPriority ordered injective inner
  let c := a.coordinate preferred
  let low (k : Fin (word.length + 1)) := c (false, k)
  let high (k : Fin (word.length + 1)) := c (true, k)
  have width (k : Fin (word.length + 1)) : low k < high k :=
    orders.combined_ordered ordered injective preferred k
  have inCommon (b : Bool) (k : Fin (word.length + 1)) : (b, k) ∈ a.common ↔ Straddles x cut k := by
    simp [a, amalgamation]
  have bounds {k : Fin (word.length + 1)} (shared : Straddles x cut k) :
      low k ≤ low inner ∧ high inner ≤ high k := by
    by_cases same : inner = k
    · simp [same]
    · have l := straddles_has_gap innerShared false
      have r := straddles_has_gap shared false
      have inc := (orders.combined_inside_iff ordered injective preferred l r).mpr
        (orders.contains false l r (innermost shared same) (straddling_overlap innerShared shared))
      exact ⟨inc.1.le, inc.2.le⟩
  have withShared {u k : Fin (word.length + 1)} (privateU : ¬ Straddles x cut u) (shared : Straddles x cut k) :
      LaminarTunnels (low u, high u) (low k, high k) := by
    have here := orders.owner_has_gap ordered injective u
    exact orders.combined_laminar_of_common_piece ordered injective preferred here
      (straddles_has_gap shared _) (fun equal => privateU (equal ▸ shared))
  have containsShared {u k : Fin (word.length + 1)} (privateU : ¬ Straddles x cut u) (shared : Straddles x cut k)
      (b : Bool) (inU : low u < c (b, k) ∧ c (b, k) < high u) : low u < low k ∧ high k < high u := by
    have nest := withShared privateU shared
    unfold LaminarTunnels BelowTunnel InsideTunnel at nest
    have wk := width k
    cases b
    · change low u < low k ∧ low k < high u at inU
      omega
    · change low u < high k ∧ high k < high u at inU
      omega
  have insideShared {u k : Fin (word.length + 1)} (privateU : ¬ Straddles x cut u) (shared : Straddles x cut k)
      (b : Bool) (inK : low k < c (b, u) ∧ c (b, u) < high k) : low k < low u ∧ high u < high k := by
    have nest := withShared privateU shared
    unfold LaminarTunnels BelowTunnel InsideTunnel at nest
    have wu := width u
    cases b
    · change low k < low u ∧ low u < high k at inK
      omega
    · change low k < high u ∧ high u < high k at inK
      omega
  have sameSlot {u : Fin (word.length + 1)} (privateU : ¬ Straddles x cut u)
      (noInner : ¬ (low u < low inner ∧ high inner < high u)) :
      a.slot (false, u) = a.slot (true, u) := by
    have wu := width u
    rcases lt_or_eq_of_le (a.slot_le_of_coordinate_lt wu) with separated | eq
    · obtain ⟨⟨b, k⟩, sharedWall, inside⟩ :=
        (a.slot_lt_iff_common_between preferred
          ((not_congr (inCommon false u)).mpr privateU)
          ((not_congr (inCommon true u)).mpr privateU) wu).mp separated
      have shared := (inCommon b k).mp sharedWall
      have contains := containsShared privateU shared b inside
      have enclosure := bounds shared
      exact (noInner ⟨contains.1.trans_le enclosure.1, enclosure.2.trans_lt contains.2⟩).elim
    · exact eq
  have noCross {u v : Fin (word.length + 1)} (apart : ¬ ∃ s, HasGap x cut s u ∧ HasGap x cut s v)
      (before : low u < low v) (across : low v < high u) (after : high u < high v) : False := by
    obtain ⟨privateU, privateV, opposite⟩ := orders.mixed_owners ordered injective apart
    by_cases uInner : low u < low inner ∧ high inner < high u
    · by_cases vInner : low v < low inner ∧ high inner < high v
      · have eqLow : a.slot (false, u) = a.slot (false, v) := by
          rcases lt_or_eq_of_le (a.slot_le_of_coordinate_lt before) with separated | eq
          · obtain ⟨⟨b, k⟩, sharedWall, between⟩ :=
              (a.slot_lt_iff_common_between preferred ((not_congr (inCommon false u)).mpr privateU)
                ((not_congr (inCommon false v)).mpr privateV) before).mp separated
            have shared := (inCommon b k).mp sharedWall
            have outer := bounds shared
            have contains := containsShared privateU shared b ⟨between.1, between.2.trans across⟩
            have above : low k < low v := by
              cases b
              · exact between.2
              · exact (width k).trans between.2
            have below : low v < high k := by have positive := width inner; omega
            have inside := insideShared privateV shared false ⟨above, below⟩
            exact (by omega : False).elim
          · exact eq
        have eqHigh : a.slot (true, u) = a.slot (true, v) := by
          rcases lt_or_eq_of_le (a.slot_le_of_coordinate_lt after) with separated | eq
          · obtain ⟨⟨b, k⟩, sharedWall, between⟩ :=
              (a.slot_lt_iff_common_between preferred ((not_congr (inCommon true u)).mpr privateU)
                ((not_congr (inCommon true v)).mpr privateV) after).mp separated
            have shared := (inCommon b k).mp sharedWall
            have outer := bounds shared
            have contains := containsShared privateV shared b ⟨across.trans between.1, between.2⟩
            have below : high u < high k := by
              cases b
              · exact between.1.trans (width k)
              · exact between.1
            have above : low k < high u := by have positive := width inner; omega
            have inside := insideShared privateU shared true ⟨above, below⟩
            exact (by omega : False).elim
          · exact eq
        have lowPref := a.slot_lt_of_coordinate_lt_of_private_common uInner.1
          (Or.inr ⟨(not_congr (inCommon false u)).mpr privateU, (inCommon false inner).mpr innerShared⟩)
        have highPref := a.slot_lt_of_coordinate_lt_of_private_common
          ((width inner).trans uInner.2)
          (Or.inl ⟨(inCommon false inner).mpr innerShared, (not_congr (inCommon true u)).mpr privateU⟩)
        have ownerLow := (a.coordinate_lt_of_opposite_owners preferred opposite).mp before
        have ownerHigh := (a.coordinate_lt_of_opposite_owners preferred
          (show a.owner (true, u) ≠ a.owner (true, v) from opposite)).mp after
        rw [eqLow] at ownerLow lowPref
        rw [eqHigh] at ownerHigh highPref
        simp only [lt_irrefl, false_or, true_and] at ownerLow ownerHigh
        change a.owner (false, u) = decide (a.slot (false, inner) < a.slot (false, v)) at ownerLow
        change a.owner (false, u) = decide (a.slot (false, inner) < a.slot (true, v)) at ownerHigh
        have fst : a.owner (false, u) = false := by
          simpa only [lowPref.not_gt, decide_false] using ownerLow
        have snd : a.owner (false, u) = true := by
          simpa only [highPref, decide_true] using ownerHigh
        simp [fst] at snd
      · exact a.not_between_of_same_slot preferred (sameSlot privateV vInner) rfl
          (show a.owner (false, v) ≠ a.owner (true, u) from Ne.symm opposite) ⟨across, after⟩
    · exact a.not_between_of_same_slot preferred (sameSlot privateU uInner) rfl opposite ⟨before, across⟩
  have reversed : ¬ ∃ s, HasGap x cut s j ∧ HasGap x cut s i := fun h => by
    obtain ⟨s, hj, hi⟩ := h
    exact mixed ⟨s, hi, hj⟩
  obtain ⟨_, _, opposite⟩ := orders.mixed_owners ordered injective mixed
  have ne (a1 a2 : Bool) : c (a1, i) ≠ c (a2, j) := by
    intro eq
    have equal : (a1, i) = (a2, j) := a.coordinate_injective preferred eq
    have sameOwner : a.owner (a1, i) = a.owner (a2, j) := congrArg a.owner equal
    exact opposite sameOwner
  have h₁ := ne false false
  have h₂ := ne false true
  have h₃ := ne true false
  have h₄ := ne true true
  have noFirst : ¬ (low i < low j ∧ low j < high i ∧ high i < high j) :=
    fun h => noCross mixed h.1 h.2.1 h.2.2
  have noSecond : ¬ (low j < low i ∧ low i < high j ∧ high j < high i) :=
    fun h => noCross reversed h.1 h.2.1 h.2.2
  change high i < low j ∨ high j < low i ∨
    (low j < low i ∧ high i < high j) ∨ (low i < low j ∧ high j < high i)
  change low i ≠ low j at h₁
  change low i ≠ high j at h₂
  change high i ≠ low j at h₃
  change high i ≠ high j at h₄
  have wi := width i
  have wj := width j
  omega

/-- Once a cut's innermost common tunnel is known, only mixed crease links
need a further check. -/
theorem exists_layout_of_nestedPriority (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut)
    {inner : Fin (word.length + 1)} (innerShared : Straddles x cut inner)
    (innermost : ∀ {k}, Straddles x cut k → inner ≠ k →
      height (gapRun word inner) < height (gapRun word k))
    (mixedLinks : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
      junctionSide x cut j ≠ junctionSide x cut k → ∀ a b,
      ¬ linkCrosses ((orders.amalgamation ordered injective).coordinate
        (orders.nestedPriority ordered injective inner)) (link word.get j a) (link word.get k b)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ s (p q : Wall word.length), HasGap x cut s p.2 → HasGap x cut s q.2 →
        (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q) :=
  orders.exists_layout ordered injective (orders.nestedPriority ordered injective inner) away
    (fun _ _ => orders.mixed_laminar_of_nestedPriority ordered injective innerShared innermost) mixedLinks

/-- On the assigned geometric side of each folded page, every link
has both endpoints in one open interval between common walls. -/
def LinksClearCommonWalls (protect : Nat → Bool) : Prop :=
  ∀ j : Fin word.length, junctionSide x cut j = protect (j.val % 2) → ∀ b : Bool,
    let e := link word.get j b
    let rank := fun p => (orders.rank (junctionSide x cut j) p).val
    ¬ Straddles x cut e.1.2 ∧ ¬ Straddles x cut e.2.2 ∧
      ∀ w : Wall word.length, Straddles x cut w.2 →
        ¬ TunnelWallOrder.BetweenWalls (rank e.1) (rank e.2) (rank w)

private theorem no_between_of_private_interval {s : Bool} {p q r : Wall word.length}
    (pHere : HasGap x cut s p.2) (qHere : HasGap x cut s q.2)
    (other : HasGap x cut (!s) r.2)
    (privateP : ¬ Straddles x cut p.2) (privateQ : ¬ Straddles x cut q.2)
    (clear : ∀ w : Wall word.length, Straddles x cut w.2 →
      ¬ TunnelWallOrder.BetweenWalls (orders.rank s p).val (orders.rank s q).val
        (orders.rank s w).val) :
    ¬ TunnelWallOrder.BetweenWalls
      ((orders.amalgamation ordered injective).coordinate priority p)
      ((orders.amalgamation ordered injective).coordinate priority q)
      ((orders.amalgamation ordered injective).coordinate priority r) := by
  let a := orders.amalgamation ordered injective
  let c := a.coordinate priority
  have shared (w : Wall word.length) : w ∈ a.common ↔ Straddles x cut w.2 := by
    simp [a, amalgamation]
  have pPrivate : p ∉ a.common := fun h => privateP ((shared p).mp h)
  have qPrivate : q ∉ a.common := fun h => privateQ ((shared q).mp h)
  have sameSlot : a.slot p = a.slot q := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with pq | qp
    · obtain ⟨w, wm, pw, wq⟩ := (a.slot_lt_iff_common_between priority pPrivate qPrivate
        (a.coordinate_lt_of_slot_lt priority pq)).mp pq
      have inBoth := straddles_has_gap ((shared w).mp wm) s
      exact clear w ((shared w).mp wm) (Or.inl
        ⟨(orders.compare ordered injective priority pHere inBoth).mp pw,
          (orders.compare ordered injective priority inBoth qHere).mp wq⟩)
    · obtain ⟨w, wm, qw, wp⟩ := (a.slot_lt_iff_common_between priority qPrivate pPrivate
        (a.coordinate_lt_of_slot_lt priority qp)).mp qp
      have inBoth := straddles_has_gap ((shared w).mp wm) s
      exact clear w ((shared w).mp wm) (Or.inr
        ⟨(orders.compare ordered injective priority qHere inBoth).mp qw,
          (orders.compare ordered injective priority inBoth pHere).mp wp⟩)
  have pOwner : a.owner p = s :=
    (orders.amalgamation_in_piece ordered injective pHere).resolve_left pPrivate
  have qOwner : a.owner q = s :=
    (orders.amalgamation_in_piece ordered injective qHere).resolve_left qPrivate
  by_cases common : r ∈ a.common
  · change ¬ TunnelWallOrder.BetweenWalls (c p) (c q) (c r)
    rintro (⟨pr, rq⟩ | ⟨qr, rp⟩)
    · have before := a.slot_lt_of_coordinate_lt_of_private_common pr (Or.inr ⟨pPrivate, common⟩)
      exact (before.trans_le (a.slot_le_of_coordinate_lt rq)).ne sameSlot
    · have before := a.slot_lt_of_coordinate_lt_of_private_common qr (Or.inr ⟨qPrivate, common⟩)
      exact (before.trans_le (a.slot_le_of_coordinate_lt rp)).ne sameSlot.symm
  · have rOwner : a.owner r = !s :=
      (orders.amalgamation_in_piece ordered injective other).resolve_left common
    have pNe : a.owner p ≠ a.owner r := by rw [pOwner, rOwner]; cases s <;> decide
    have qNe : a.owner q ≠ a.owner r := by rw [qOwner, rOwner]; cases s <;> decide
    exact fun h => h.elim
      (a.not_between_of_same_slot priority sameSlot (pOwner.trans qOwner.symm) pNe)
      (a.not_between_of_same_slot priority sameSlot.symm (qOwner.trans pOwner.symm) qNe)

/-- A wall is exposed in its piece on the given folded page. -/
def PageExposedInPiece (s : Bool) (page : Nat) (p : Wall word.length) : Prop :=
  ∀ j : Fin word.length, junctionSide x cut j = s → j.val % 2 = page → ∀ b,
    let e := link word.get j b
    let rank := fun w => (orders.rank s w).val
    ¬ TunnelWallOrder.BetweenWalls (rank e.1) (rank e.2) (rank p)

private theorem clear_link_misses_other_piece
    (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut)
    {protect : Nat → Bool} (clear : orders.LinksClearCommonWalls protect)
    {j : Fin word.length} (side : junctionSide x cut j = protect (j.val % 2))
    {p : Wall word.length} (other : HasGap x cut (!(junctionSide x cut j)) p.2) (b : Bool) :
    let e := link word.get j b
    let c := (orders.amalgamation ordered injective).coordinate priority
    ¬ TunnelWallOrder.BetweenWalls (c e.1) (c e.2) (c p) := by
  obtain ⟨privateLeft, privateRight, absent⟩ := clear j side b
  obtain ⟨left, right⟩ := junction_gaps (away j) ordered
  exact orders.no_between_of_private_interval ordered injective priority left right other
    privateLeft privateRight absent

include ordered injective in
/-- Separate the two local orders within each open interval between
common walls. An exposed link cannot cross links of the other piece
because its entire interval misses their endpoints. -/
theorem exists_layout_of_links_clear_common_walls
    (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut)
    {protect : Nat → Bool} (clear : orders.LinksClearCommonWalls protect)
    {inner : Fin (word.length + 1)} (innerShared : Straddles x cut inner)
    (innermost : ∀ {k}, Straddles x cut k → inner ≠ k →
      height (gapRun word inner) < height (gapRun word k)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      (∀ s (p q : Wall word.length), HasGap x cut s p.2 → HasGap x cut s q.2 →
        (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q)) ∧
      ∀ {s page p}, HasGap x cut s p.2 → (!s) = protect page → orders.PageExposedInPiece s page p →
        ∀ j : Fin word.length, j.val % 2 = page → ∀ b,
          let e := link word.get j b
          ¬ TunnelWallOrder.BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
            (layout.wallRank p).val := by
  let priority := orders.nestedPriority ordered injective inner
  let c := (orders.amalgamation ordered injective).coordinate priority
  have clearSide (j k : Fin word.length) (different : junctionSide x cut j ≠ junctionSide x cut k)
      (side : junctionSide x cut j = protect (j.val % 2)) (b d : Bool) :
      ¬ linkCrosses c (link word.get j b) (link word.get k d) := by
    let p := link word.get j b
    let q := link word.get k d
    obtain ⟨kLeft, kRight⟩ := junction_gaps (away k) ordered
    have otherSide : junctionSide x cut k = !(junctionSide x cut j) := by
      cases hl : junctionSide x cut j <;> cases hr : junctionSide x cut k <;> simp_all
    rw [otherSide] at kLeft kRight
    have one := orders.clear_link_misses_other_piece ordered injective priority away clear side (p := q.1) kLeft b
    have two := orders.clear_link_misses_other_piece ordered injective priority away clear side (p := q.2) kRight b
    change ¬ TunnelWallOrder.BetweenWalls (c p.1) (c p.2) (c q.1) at one
    change ¬ TunnelWallOrder.BetweenWalls (c p.1) (c p.2) (c q.2) at two
    change ¬ Alternates (c p.1) (c p.2) (c q.1) (c q.2)
    unfold Alternates at ⊢
    unfold TunnelWallOrder.BetweenWalls at one two
    omega
  have mixed : MixedChecks x cut c := by
    refine ⟨fun _ _ => orders.mixed_laminar_of_nestedPriority ordered injective innerShared innermost, ?_⟩
    intro j k parity different b d
    by_cases side : junctionSide x cut j = protect (j.val % 2)
    · exact clearSide j k different side b d
    · have reverseSide : junctionSide x cut k = protect (k.val % 2) := by
        rw [← parity]
        cases h : protect (j.val % 2) <;> cases hj : junctionSide x cut j <;>
          cases hk : junctionSide x cut k <;> simp_all
      have h := clearSide k j different.symm reverseSide d b
      unfold linkCrosses Alternates at *
      exact (not_congr or_comm).mp h
  let merge := (orders.amalgamation ordered injective).priorityInterleaving priority
  obtain ⟨layout, nested, compare⟩ :=
    orders.exists_layout_of_extension ordered injective merge.extends_order merge.coordinate_injective away mixed
  simp only [merge, WallAmalgamation.priorityInterleaving_coordinate] at compare
  have localRank (s : Bool) (p q : Wall word.length) (hp : HasGap x cut s p.2) (hq : HasGap x cut s q.2) :
      (layout.wallRank p).val < (layout.wallRank q).val ↔ (orders.rank s p).val < (orders.rank s q).val :=
    (compare p q).trans (orders.compare ordered injective priority hp hq)
  refine ⟨layout, nested, localRank, ?_⟩
  intro s page p hp opposite exposure j parity b
  let e := link word.get j b
  by_cases same : junctionSide x cut j = s
  · obtain ⟨left, right⟩ := junction_gaps (away j) ordered
    rw [same] at left right
    change ¬ TunnelWallOrder.BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
      (layout.wallRank p).val
    simpa only [TunnelWallOrder.BetweenWalls, localRank s e.1 p left hp, localRank s e.2 p right hp,
      localRank s p e.1 hp left, localRank s p e.2 hp right] using exposure j same parity b
  · have other : junctionSide x cut j = !s := by
      cases s <;> cases hs : junctionSide x cut j <;> simp_all
    have side : junctionSide x cut j = protect (j.val % 2) := by
      rw [other, parity, opposite]
    have hp' : HasGap x cut (!(junctionSide x cut j)) p.2 := by simpa only [other, Bool.not_not] using hp
    have safe := orders.clear_link_misses_other_piece ordered injective priority away clear side hp' b
    change ¬ TunnelWallOrder.BetweenWalls (c e.1) (c e.2) (c p) at safe
    change ¬ TunnelWallOrder.BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
      (layout.wallRank p).val
    simpa only [TunnelWallOrder.BetweenWalls, ← Fin.lt_def, compare] using safe

set_option maxHeartbeats 400000 in
include ordered injective in
/-- Join two pieces when the exterior links are confined to the innermost
shared tunnel. On each page, either the exterior links have private endpoints,
or the interior links have private endpoints and leave the shared walls exposed. -/
theorem exists_layout_of_links_within_inner
    (away : ∀ j : Fin word.length, x (markerPoint j) ≠ cut)
    {inner : Fin (word.length + 1)} (innerShared : Straddles x cut inner)
    (innermost : ∀ {k}, Straddles x cut k → inner ≠ k →
      height (gapRun word inner) < height (gapRun word k))
    (inside : Bool)
    (confined : ∀ j : Fin word.length, junctionSide x cut j = !inside → ∀ b : Bool,
      let e := link word.get j b
      let rank := fun p => (orders.rank (!inside) p).val
      (rank (false, inner) ≤ rank e.1 ∧ rank e.1 ≤ rank (true, inner)) ∧
      (rank (false, inner) ≤ rank e.2 ∧ rank e.2 ≤ rank (true, inner)))
    (separated : ∀ page : Nat,
      (∀ j : Fin word.length, junctionSide x cut j = !inside → j.val % 2 = page →
        j.castSucc ≠ inner ∧ j.succ ≠ inner) ∨
      ((∀ j : Fin word.length, junctionSide x cut j = inside → j.val % 2 = page →
          j.castSucc ≠ inner ∧ j.succ ≠ inner) ∧
        ∀ b : Bool, orders.PageExposedInPiece inside page (b, inner))) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  let priority := orders.nestedPriority ordered injective inner
  let c := (orders.amalgamation ordered injective).coordinate priority
  have member (s : Bool) := straddles_has_gap innerShared s
  have rankLt {s : Bool} {p q : Wall word.length}
      (hp : HasGap x cut s p.2) (hq : HasGap x cut s q.2) :
      c p < c q ↔ (orders.rank s p).val < (orders.rank s q).val :=
    orders.compare ordered injective priority hp hq
  have rankDistinct {s : Bool} {p q : Wall word.length}
      (hp : HasGap x cut s p.2) (hq : HasGap x cut s q.2)
      (eq : (orders.rank s p).val = (orders.rank s q).val) : p = q := by
    apply (orders.amalgamation ordered injective).coordinate_injective priority
    apply le_antisymm
    · exact le_of_not_gt (fun lt => (Nat.ne_of_lt ((rankLt hq hp).mp lt)) eq.symm)
    · exact le_of_not_gt (fun lt => (Nat.ne_of_lt ((rankLt hp hq).mp lt)) eq)
  have width (s : Bool) : (orders.rank s (false, inner)).val < (orders.rank s (true, inner)).val :=
    orders.ordered s inner (member s)
  have sharedOutside {s : Bool} (p : Wall word.length) (shared : Straddles x cut p.2)
      (different : p.2 ≠ inner) :
      (orders.rank s p).val < (orders.rank s (false, inner)).val ∨
        (orders.rank s (true, inner)).val < (orders.rank s p).val := by
    have nesting := orders.contains s (member s) (straddles_has_gap shared s)
      (innermost shared different.symm) (straddling_overlap innerShared shared)
    obtain ⟨tag, i⟩ := p
    cases tag
    · exact Or.inl nesting.1
    · exact Or.inr nesting.2
  have interval {s : Bool} {p q t : Wall word.length}
      (pm : HasGap x cut s p.2) (qm : HasGap x cut s q.2) (tm : HasGap x cut (!s) t.2)
      (pInner : p.2 ≠ inner) (qInner : q.2 ≠ inner)
      (pLow : (orders.rank s (false, inner)).val ≤ (orders.rank s p).val)
      (pHigh : (orders.rank s p).val ≤ (orders.rank s (true, inner)).val)
      (qLow : (orders.rank s (false, inner)).val ≤ (orders.rank s q).val)
      (qHigh : (orders.rank s q).val ≤ (orders.rank s (true, inner)).val) :
      ¬ TunnelWallOrder.BetweenWalls (c p) (c q) (c t) := by
    apply orders.no_between_of_private_interval ordered injective priority pm qm tm
    · intro shared
      rcases sharedOutside (s := s) p shared pInner with low | high <;> omega
    · intro shared
      rcases sharedOutside (s := s) q shared qInner with low | high <;> omega
    · intro r shared
      by_cases eq : r.2 = inner
      · obtain ⟨tag, i⟩ := r
        change i = inner at eq
        subst i
        cases tag <;> unfold TunnelWallOrder.BetweenWalls <;> omega
      · rcases sharedOutside (s := s) r shared eq with low | high <;>
          unfold TunnelWallOrder.BetweenWalls <;> omega
  have noCross {p q : Wall word.length × Wall word.length}
      (one : ¬ TunnelWallOrder.BetweenWalls (c p.1) (c p.2) (c q.1))
      (two : ¬ TunnelWallOrder.BetweenWalls (c p.1) (c p.2) (c q.2)) :
      ¬ linkCrosses c p q := by
    unfold TunnelWallOrder.BetweenWalls at one two
    unfold linkCrosses Alternates
    omega
  have mix (j k : Fin word.length) (ji : junctionSide x cut j = inside)
      (ko : junctionSide x cut k = !inside) (samePage : j.val % 2 = k.val % 2)
      (b d : Bool) : ¬ linkCrosses c (link word.get j b) (link word.get k d) := by
    let p := link word.get j b
    let q := link word.get k d
    obtain ⟨pm, pn⟩ := junction_gaps (away j) ordered
    obtain ⟨qm, qn⟩ := junction_gaps (away k) ordered
    rw [ji] at pm pn
    rw [ko] at qm qn
    obtain ⟨⟨qLow, qHigh⟩, ⟨rLow, rHigh⟩⟩ := confined k ko d
    rcases separated (j.val % 2) with privateOut | ⟨privateIn, exposed⟩
    · obtain ⟨qa, qb⟩ := privateOut k ko samePage.symm
      have reverse (t : Wall word.length) (mem : HasGap x cut inside t.2) :=
        interval qm qn (by simpa only [Bool.not_not] using mem : HasGap x cut (!(!inside)) t.2) qa qb qLow qHigh rLow rHigh
      have no := noCross (p := q) (q := p) (reverse p.1 pm) (reverse p.2 pn)
      unfold linkCrosses Alternates at no ⊢
      exact (not_congr or_comm).mp no
    · obtain ⟨pa, pb⟩ := privateIn j ji rfl
      let rank (w : Wall word.length) := (orders.rank inside w).val
      have lowFree : ¬ TunnelWallOrder.BetweenWalls (rank p.1) (rank p.2) (rank (false, inner)) :=
        exposed false j ji rfl b
      have highFree : ¬ TunnelWallOrder.BetweenWalls (rank p.1) (rank p.2) (rank (true, inner)) :=
        exposed true j ji rfl b
      have left : rank p.1 ≠ rank (false, inner) :=
        fun eq => pa (congrArg Prod.snd (rankDistinct pm (member inside) eq))
      have right : rank p.1 ≠ rank (true, inner) :=
        fun eq => pa (congrArg Prod.snd (rankDistinct pm (member inside) eq))
      have inCases : (rank p.1 < rank (false, inner) ∧ rank p.2 < rank (false, inner)) ∨
          (rank (true, inner) < rank p.1 ∧ rank (true, inner) < rank p.2) ∨
          (rank (false, inner) ≤ rank p.1 ∧ rank p.1 ≤ rank (true, inner) ∧
           rank (false, inner) ≤ rank p.2 ∧ rank p.2 ≤ rank (true, inner)) := by
        have good := width inside
        change rank (false, inner) < rank (true, inner) at good
        have differentLow : rank p.2 ≠ rank (false, inner) :=
          fun eq => pb (congrArg Prod.snd (rankDistinct pn (member inside) eq))
        have differentHigh : rank p.2 ≠ rank (true, inner) :=
          fun eq => pb (congrArg Prod.snd (rankDistinct pn (member inside) eq))
        unfold TunnelWallOrder.BetweenWalls at lowFree highFree
        omega
      rcases inCases with ⟨pLow, rLow'⟩ | ⟨pHigh, rHigh'⟩ | ⟨a, b, d, e⟩
      · have a := (rankLt (p := p.1) (q := (false, inner)) pm (member inside)).mpr pLow
        have b := (rankLt (p := p.2) (q := (false, inner)) pn (member inside)).mpr rLow'
        have d : c (false, inner) ≤ c q.1 :=
          le_of_not_gt fun lt => Nat.not_lt_of_ge qLow ((rankLt (p := q.1) (q := (false, inner)) qm (member (!inside))).mp lt)
        have e : c (false, inner) ≤ c q.2 :=
          le_of_not_gt fun lt => Nat.not_lt_of_ge rLow ((rankLt (p := q.2) (q := (false, inner)) qn (member (!inside))).mp lt)
        apply noCross (p := p) (q := q) <;> unfold TunnelWallOrder.BetweenWalls <;> omega
      · have a := (rankLt (p := (true, inner)) (q := p.1) (member inside) pm).mpr pHigh
        have b := (rankLt (p := (true, inner)) (q := p.2) (member inside) pn).mpr rHigh'
        have d : c q.1 ≤ c (true, inner) :=
          le_of_not_gt fun lt => Nat.not_lt_of_ge qHigh ((rankLt (p := (true, inner)) (q := q.1) (member (!inside)) qm).mp lt)
        have e : c q.2 ≤ c (true, inner) :=
          le_of_not_gt fun lt => Nat.not_lt_of_ge rHigh ((rankLt (p := (true, inner)) (q := q.2) (member (!inside)) qn).mp lt)
        apply noCross (p := p) (q := q) <;> unfold TunnelWallOrder.BetweenWalls <;> omega
      · exact noCross (p := p) (q := q)
          (interval pm pn qm pa pb a b d e) (interval pm pn qn pa pb a b d e)
  obtain ⟨layout, nested, _⟩ := orders.exists_layout_of_nestedPriority ordered injective
    away innerShared innermost (by
      intro j k samePage opposite b d
      by_cases ji : junctionSide x cut j = inside
      · have ko : junctionSide x cut k = !inside := Bool.eq_not_iff.mpr (fun eq => opposite (ji.trans eq.symm))
        exact mix j k ji ko samePage b d
      · have jo := Bool.eq_not_iff.mpr ji
        have ki : junctionSide x cut k = inside := by
          by_contra ko
          exact opposite (jo.trans (Bool.eq_not_iff.mpr ko).symm)
        have no := mix k j ki jo samePage.symm d b
        unfold linkCrosses Alternates at no ⊢
        exact (not_congr or_comm).mp no)
  exact ⟨layout, nested⟩

end Orders

/-- Every cut with a common tunnel has an innermost common tunnel, corresponding
to the lowest run met by the cut. -/
theorem exists_innermost (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    {height : RunIndex word → Nat} (injective : Function.Injective height)
    (nonempty : ∃ g, Straddles x cut g) :
    ∃ i, Straddles x cut i ∧
      ∀ {j}, Straddles x cut j → i ≠ j → height (gapRun word i) < height (gapRun word j) := by
  let gaps : Finset (Fin (word.length + 1)) := Finset.univ.filter (Straddles x cut)
  have member {g : Fin (word.length + 1)} : g ∈ gaps ↔ Straddles x cut g := by simp [gaps]
  obtain ⟨g, hg⟩ := nonempty
  obtain ⟨i, mem, lowest⟩ := Finset.exists_min_image gaps (fun k => height (gapRun word k)) ⟨g, member.mpr hg⟩
  have shared := member.mp mem
  refine ⟨i, shared, fun hj ij => ?_⟩
  have distinct : height (gapRun word i) ≠ height (gapRun word _) :=
    fun same => gap_run_ne_of_overlap ordered ij (straddling_overlap shared hj) (injective same)
  exact lt_of_le_of_ne (lowest _ (member.mpr hj)) distinct

private abbrev nnnWord : List Junction := [.north, .north, .north]

private def nnnX (p : WordPoint nnnWord) : Nat := 2 * p.val

private def nnnHeight (_ : RunIndex nnnWord) : Nat := 0

private def nnnRank : WallRanks nnnWord.length := fun (up, i) =>
  if up then ([3, 7, 2, 6] : List (Fin 8)).get i else ([0, 4, 1, 5] : List (Fin 8)).get i

private theorem nnnOrdered : ∀ i, nnnX (gapLeft nnnWord i) < nnnX (gapRight nnnWord i) := by
  decide

private theorem nnnInjectiveHeight : Function.Injective nnnHeight := by
  intro i j _
  change Fin 1 at i j
  exact Subsingleton.elim i j

private theorem nnnStep (j : Fin nnnWord.length) :
    TunnelStep (nnnWord.get j) (tunnelPhase false nnnWord.get j.castSucc)
      (wallInterval nnnRank j.castSucc) (wallInterval nnnRank j.succ) := by
  fin_cases j
  · change nnnRank (true, 0) < nnnRank (false, 1)
    decide
  · change nnnRank (true, 2) < nnnRank (false, 1)
    decide
  · change nnnRank (true, 2) < nnnRank (false, 3)
    decide

private def nnnOrders : Orders false nnnX nnnHeight 3 where
  rank _ := nnnRank
  ordered := by unfold HasGap; decide
  laminar := by unfold HasGap LaminarTunnels BelowTunnel InsideTunnel; decide
  contains := by unfold HasGap nnnHeight GapOverlap InsideTunnel; decide
  step := nnnStep
  links := by unfold linkCrosses; decide

private def nnnAmalgamation := nnnOrders.amalgamation nnnOrdered nnnInjectiveHeight

/-- The two partial orders induced by a valid NNN stack cannot always be
recovered by placing whole pieces in sequence within each common-wall
interval. At this cut neither order of the pieces in the lowest interval
avoids crossing links. -/
theorem nnn_no_interval_priority :
    RayDiagram.check (RayDiagram.drawWord nnnX nnnHeight) = true ∧
    (∃ layout : TunnelWallOrder false nnnWord.get, layout.wallRank = nnnRank) ∧
    ∀ priority, ∃ a, linkCrosses (nnnAmalgamation.coordinate priority) (link nnnWord.get 0 a)
      (link nnnWord.get 2 false) := by
  refine ⟨by decide, ?_, fun priority => ?_⟩
  · have inj : Function.Injective nnnRank := by unfold Function.Injective; decide
    exact ⟨⟨nnnRank, inj, by decide, by unfold BelowTunnel InsideTunnel; decide, nnnStep,
      by decide⟩, rfl⟩
  · let firstLink := link nnnWord.get 0 (!priority 0)
    let secondLink := link nnnWord.get 2 false
    let constant : Nat → Bool := fun _ => priority 0
    refine ⟨!priority 0, ?_⟩
    have slots (b : Bool) : nnnAmalgamation.commonSlots (link nnnWord.get 0 b) secondLink = {0} := by
      cases b <;> decide
    have agrees (k : Nat) (mem : k ∈ nnnAmalgamation.commonSlots firstLink secondLink) :
        priority k = constant k := by
      change k ∈ nnnAmalgamation.commonSlots (link nnnWord.get 0 (!priority 0)) secondLink at mem
      rw [slots] at mem
      rw [Finset.mem_singleton.mp mem]
    have transfer := nnnAmalgamation.linkCrosses_congr firstLink secondLink agrees
    apply transfer.mpr
    dsimp only [firstLink, secondLink, constant]
    cases priority 0 <;> decide

/-- Interleaving does recover the NNN partial orders for which block
priorities fail. -/
theorem nnn_interleaving_exists :
    ∃ merge : nnnAmalgamation.Interleaving 8, Orders.MixedChecks nnnX 3 merge.coordinate := by
  obtain ⟨_, ⟨layout, ranks⟩, _⟩ := nnn_no_interval_priority
  apply (nnnOrders.layout_iff_interleaving nnnOrdered nnnInjectiveHeight (by decide)).mp
  refine ⟨layout, ?_, ?_⟩
  · intro i j below _
    exact (Nat.lt_irrefl 0 below).elim
  · intro s p q _ _
    rw [ranks]
    rfl

end MapFolding.DiagramCut

namespace MapFolding.DiagramCut.TwoTunnelCutExample

open GluingCandidate RayDiagram StackAssembly

private abbrev w : List Junction := [.north, .south, .north, .west, .north, .south, .north]
private def x : WordPoint w → Nat := ([0, 2, 4, 8, 10, 8, 4, 2, 1] : List Nat).get
private def h : RunIndex w → Nat := ([0, 1] : List Nat).get
private theorem drawing : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem injective : Function.Injective h := by unfold Function.Injective; decide

private def ranks (right : Bool) (p : Wall w.length) : Fin (2 * (w.length + 1)) :=
  let (high, column) := p
  let values : List (Fin (2 * (w.length + 1))) :=
    if right then
      if high then [0, 0, 2, 6, 7, 3, 0, 0] else [0, 0, 1, 5, 4, 0, 0, 0]
    else
      if high then [2, 6, 10, 0, 0, 11, 7, 3] else [1, 5, 9, 0, 0, 8, 4, 0]
  values[column.val]!

private def pieces : Orders false x h 5 where
  rank := ranks
  ordered := by unfold HasGap; decide
  laminar := by unfold HasGap LaminarTunnels BelowTunnel InsideTunnel; decide
  contains := by unfold HasGap GapOverlap InsideTunnel; decide
  step := by
    intro j
    fin_cases j <;> unfold TunnelStep <;> dsimp [BelowTunnel, InsideTunnel] <;> decide
  links := by unfold linkCrosses; decide

/-- The cut passes through gaps 2 and 5. The two piece orders assemble
without requiring either shared tunnel's walls to be layer extremes. -/
theorem has_compatible_layout :
    check (drawWord x h) = true ∧
      ∃ layout : TunnelWallOrder false w.get, RespectsTunnelNesting layout x h ∧
      ∀ j : Fin w.length, j.val % 2 = 1 → ∀ a b,
        let e := link w.get j b
        ¬ TunnelWallOrder.BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (a, Fin.last w.length)).val := by
  have clear : pieces.LinksClearCommonWalls (fun page => decide (page = 1)) := by
    unfold Orders.LinksClearCommonWalls Straddles TunnelWallOrder.BetweenWalls
    decide
  have shared : ∀ k : Fin (w.length + 1), Straddles x 5 k ↔ k = 2 ∨ k = 5 := by
    unfold Straddles
    decide
  obtain ⟨layout, nested, _, keep⟩ := pieces.exists_layout_of_links_clear_common_walls drawing.gaps injective
    (by decide) clear ((shared 2).mpr (Or.inl rfl)) (by
      intro k common ne
      rcases (shared k).mp common with rfl | rfl
      · exact (ne rfl).elim
      · decide)
  refine ⟨by decide, layout, nested, ?_⟩
  have terminal : ∀ a : Bool, pieces.PageExposedInPiece false 1 (a, Fin.last w.length) := by
    unfold Orders.PageExposedInPiece TunnelWallOrder.BetweenWalls
    decide
  exact fun j parity a b => keep (s := false) (p := (a, Fin.last w.length))
    (by change HasGap x 5 false (Fin.last w.length); unfold HasGap; decide) (by decide) (terminal a) j parity b

end MapFolding.DiagramCut.TwoTunnelCutExample
