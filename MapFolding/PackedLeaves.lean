import MapFolding.PackedSpans

/-! Canonical coordinates for the horizontal spans of a tunnel forest.
Each innermost tunnel contributes one unit to every ancestor. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {p q : WordPoint w} {a b g : Column w} {j : Fin w.length} {d : Bool}
    {y : WordPoint w → Nat}

def Leaf (s : TunnelWallOrder first w.get) (a : Column w) : Prop :=
  ∀ b, ¬ Inner s b a

local instance (s : TunnelWallOrder first w.get) (i j : Column w) : Decidable (Inner s i j) := by
  unfold Inner InsideTunnel
  infer_instance

local instance (s : TunnelWallOrder first w.get) (i : Column w) : Decidable (Leaf s i) := by
  unfold Leaf
  infer_instance

def leaves (s : TunnelWallOrder first w.get) (g : Column w) : Finset (Column w) :=
  Finset.univ.filter fun a => Leaf s a ∧ (a = g ∨ Inner s a g)

def width (s : TunnelWallOrder first w.get) (g : Column w) := (leaves s g).card

theorem width_pos (s : TunnelWallOrder first w.get) (g : Column w) : 0 < width s g := by
  let branch := Finset.univ.filter fun a => a = g ∨ Inner s a g
  obtain ⟨a,mem,deepest⟩ := Finset.exists_max_image branch (depth s)
    ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩⟩
  have inside := (Finset.mem_filter.mp mem).2
  refine Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,inside⟩⟩
  intro b ba
  exact (depth_lt ba).not_ge (deepest b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Or.inr (inside.elim (fun e => e ▸ ba) (fun ag => ba.trans ag))⟩))

theorem width_le (s : TunnelWallOrder first w.get) (g : Column w) :
    width s g ≤ w.length + 1 := by
  simpa [Column,width] using Finset.card_le_univ (leaves s g)

def past (s : TunnelWallOrder first w.get) (y : WordPoint w → Nat) (p : WordPoint w) :=
  Finset.univ.filter fun a : Column w => Leaf s a ∧ y (gapLeft w a) < y p

def compress (s : TunnelWallOrder first w.get) (y : WordPoint w → Nat) (p : WordPoint w) :=
  (past s y p).card

theorem compress_mono (s : TunnelWallOrder first w.get) (le : y p ≤ y q) :
    compress s y p ≤ compress s y q := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨m,l,e⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨m,l,e.trans_le le⟩

theorem Spans.compress_width (h : Spans s y) (g : Column w) :
    compress s y (gapRight w g) = compress s y (gapLeft w g) + width s g := by
  have bounds {a : Column w} (inside : a = g ∨ Inner s a g) :
      y (gapLeft w g) ≤ y (gapLeft w a) ∧ y (gapLeft w a) < y (gapRight w g) := by
    rcases inside with rfl | i
    · exact ⟨le_rfl,h.gaps _⟩
    · exact ⟨(h.nested i).1,(h.gaps a).trans_le (h.nested i).2⟩
  have decomposition : past s y (gapRight w g) = past s y (gapLeft w g) ∪ leaves s g := by
    ext a
    simp only [past,leaves,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨leaf,lt⟩
      rcases lt_or_ge (y (gapLeft w a)) (y (gapLeft w g)) with less | ge
      · exact .inl ⟨leaf,less⟩
      refine .inr ⟨leaf, or_iff_not_imp_left.mpr fun ne => ?_⟩
      exact (h.chain ne ⟨lt,ge.trans_lt (h.gaps a)⟩).resolve_right (leaf _)
    · rintro (⟨leaf,lt⟩ | ⟨leaf,inside⟩)
      · exact ⟨leaf,lt.trans (h.gaps _)⟩
      · exact ⟨leaf,(bounds inside).2⟩
  have disj : Disjoint (past s y (gapLeft w g)) (leaves s g) := by
    apply Finset.disjoint_left.mpr
    intro a l r
    exact (Finset.mem_filter.mp l).2.2.not_ge (bounds (Finset.mem_filter.mp r).2.2).1
  unfold compress width
  rw [decomposition,Finset.card_union_of_disjoint disj]

theorem Spans.compress_gaps (h : Spans s y) (g : Column w) :
    compress s y (gapLeft w g) < compress s y (gapRight w g) := by
  rw [h.compress_width]
  exact Nat.lt_add_of_pos_right (width_pos s g)

/-- A ray strictly inside a span stays strictly inside after compression.
On either side, its incident gap must lie inside the containing tunnel. -/
theorem Spans.compress_ray (h : Spans s y) (no : ¬ IsStation w p) (inside : InGap y p g) :
    InGap (compress s y) p g := by
  obtain ⟨k,mk,ray⟩ := exists_ray_of_not_station no
  obtain ⟨l,r⟩ := adjacent_ray_gaps k ray
  let a := leftTunnelColumn w k
  let b := rightTunnelColumn w k
  have left : gapRight w a = p := l.trans mk
  have right : gapLeft w b = p := r.trans mk
  have la := h.gaps a
  have lb := h.gaps b
  rw [left] at la
  rw [right] at lb
  have neA : a ≠ g := fun eq =>
    inside.2.ne (congrArg y (left.symm.trans (congrArg (gapRight w) eq)))
  have neB : b ≠ g := fun eq =>
    inside.1.ne (congrArg y ((congrArg (gapLeft w) eq.symm).trans right))
  have ag : Inner s a g := by
    refine (h.chain neA ⟨la.trans inside.2,by rw [left]; exact inside.1⟩).resolve_right fun ga => ?_
    have := (h.nested ga).2
    rw [left] at this
    exact inside.2.not_ge this
  have bg : Inner s b g := by
    refine (h.chain neB ⟨by rw [right]; exact inside.2,inside.1.trans lb⟩).resolve_right fun gb => ?_
    have := (h.nested gb).1
    rw [right] at this
    exact inside.1.not_ge this
  have lo := (compress_mono s (h.nested ag).1).trans_lt (h.compress_gaps a)
  have hi := (h.compress_gaps b).trans_le (compress_mono s (h.nested bg).2)
  exact ⟨left ▸ lo,right ▸ hi⟩

theorem Spans.compressed (h : Spans s y) : Spans s (compress s y) := by
  have reflect {p q} (lt : compress s y p < compress s y q) : y p < y q :=
    lt_of_not_ge fun le => lt.not_ge (compress_mono s le)
  refine ⟨h.compress_gaps,fun ne ov => h.chain ne ⟨reflect ov.1,reflect ov.2⟩,
    fun ab => ⟨compress_mono s (h.nested ab).1,compress_mono s (h.nested ab).2⟩,h.turns,?_⟩
  intro d a b ab no same
  refine h.rays ab no ?_
  by_contra ne
  have bounds := h.nested ab
  have pos := h.gaps a
  have inside : InGap y (edge d a) b := by
    cases d <;> simp only [edge,InGap,Bool.false_eq_true,↓reduceIte] at ne ⊢ <;> omega
  have hit := h.compress_ray no inside
  cases d
  · exact hit.1.ne same.symm
  · exact hit.2.ne same

/-- Walk the word, using the number of leaves below each gap as its
length. The starting offset suffices for every realizable forest. -/
def walk (s : TunnelWallOrder first w.get) : WordPoint w → Nat :=
  Fin.induction (w.length+1) fun g prev =>
    if goingRight w g.val then prev + width s g else prev - width s g

theorem Spans.walk_eq (h : Spans s y) (p : WordPoint w) :
    walk s p + compress s y 0 = w.length + 1 + compress s y p := by
  have bound : compress s y 0 ≤ w.length + 1 := by
    simpa [compress,Column] using Finset.card_le_univ (past s y 0)
  induction p using Fin.induction with
  | zero => rfl
  | succ g ih =>
    have step : walk s g.succ = if goingRight w g.val then walk s g.castSucc + width s g
        else walk s g.castSucc - width s g := Fin.induction_succ ..
    have dist := h.compress_width g
    rw [step]
    cases dir : goingRight w g.val <;>
      simp only [gapLeft,gapRight,dir,Bool.false_eq_true,↓reduceIte] at dist ⊢ <;> omega

theorem Spans.canonical (h : Spans s y) : Spans s (walk s) := by
  have c := h.compressed
  have lt (p q : WordPoint w) : walk s p < walk s q ↔ compress s y p < compress s y q := by
    have := h.walk_eq p
    have := h.walk_eq q
    omega
  refine ⟨fun g => (lt _ _).mpr (c.gaps g), fun ne ov =>
    c.chain ne ⟨(lt _ _).mp ov.1,(lt _ _).mp ov.2⟩, ?_, c.turns, ?_⟩
  · intro a b ab
    exact ⟨le_of_not_gt (mt (lt _ _).mp (c.nested ab).1.not_gt),
      le_of_not_gt (mt (lt _ _).mp (c.nested ab).2.not_gt)⟩
  · intro d a b ab no eq
    apply c.rays ab no
    have := h.walk_eq (edge d a)
    have := h.walk_eq (edge d b)
    omega

/-- For a fixed stack, existence of nested spans requires no coordinate search. -/
theorem spans_iff (s : TunnelWallOrder first w.get) :
    (∃ y, Spans s y) ↔ Spans s (walk s) :=
  ⟨fun ⟨_,h⟩ => h.canonical, fun h => ⟨_,h⟩⟩

theorem solveAssignment_complete_of_walks
    (choose : ∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      TunnelWallOrder false w.get → ∃ s : TunnelWallOrder false w.get, Spans s (walk s))
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_placements ?_ mv folded
  intro w start finish east west old
  obtain ⟨s,h⟩ := choose w start finish east west old
  exact ⟨s,_,h.placement⟩

end MapFolding.RayDiagram.Sweep.Packed
