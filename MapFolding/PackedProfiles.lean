import MapFolding.PackedLevels

/-! A formulation of the span conjecture using only cuts of the
word path, the containment forest, and word levels. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool} {s t : TunnelWallOrder first w.get}
    {u v a b : Column w} {i j : Fin w.length}

variable {g : Column w} {y : WordPoint w → Nat} {p q : WordPoint w}
    {P : WordPoint w → Finset (Column w)}

/-- The bit of a leaf changes on precisely the gaps containing that
leaf. Reading each gap from geometric left to right sets these bits.
The sets of bits at any two points must be comparable by inclusion. -/
structure Profiles (s : TunnelWallOrder first w.get)
    (P : WordPoint w → Finset (Column w)) : Prop where
  chain : ∀ p q, P p ⊆ P q ∨ P q ⊆ P p
  mono : ∀ g, P (gapLeft w g) ⊆ P (gapRight w g)
  diff : ∀ g, P (gapRight w g) \ P (gapLeft w g) = leaves s g

private theorem mem_past : a ∈ past s y p ↔ Leaf s a ∧ y (gapLeft w a) < y p := by
  simp [past]

private theorem mem_leaves : a ∈ leaves s g ↔ Leaf s a ∧ (a = g ∨ Inner s a g) := by
  simp [leaves]

theorem Horizontal.profiles (h : Horizontal s y) : Profiles s (past s y) := by
  have mono {p q} (le : y p ≤ y q) : past s y p ⊆ past s y q := by
    intro a ha
    obtain ⟨l,m⟩ := mem_past.mp ha
    exact mem_past.mpr ⟨l,m.trans_le le⟩
  refine ⟨fun p q => (le_total (y p) (y q)).imp mono mono,fun g => mono (h.gaps g).le,?_⟩
  intro g
  ext a
  rw [Finset.mem_sdiff,mem_past,mem_past,mem_leaves]
  constructor
  · rintro ⟨⟨leaf,lt⟩,no⟩
    have le := le_of_not_gt fun l => no ⟨leaf,l⟩
    exact ⟨leaf,or_iff_not_imp_left.mpr fun ne =>
      (h.chain ne ⟨lt,le.trans_lt (h.gaps a)⟩).resolve_right (leaf _)⟩
  · rintro ⟨leaf,rfl | ag⟩
    · exact ⟨⟨leaf,h.gaps _⟩,fun e => e.2.false⟩
    · exact ⟨⟨leaf,(h.gaps a).trans_le (h.nested ag).2⟩,
        fun e => (h.nested ag).1.not_gt e.2⟩

theorem Profiles.compare (h : Profiles s P) (le : (P p).card ≤ (P q).card) :
    P p ⊆ P q := by
  rcases h.chain p q with sub | rev
  · exact sub
  · exact (Finset.eq_of_subset_of_card_le rev le).symm.subset

theorem Profiles.positive (h : Profiles s P) (g : Column w) :
    (P (gapLeft w g)).card < (P (gapRight w g)).card := by
  have step := Finset.card_sdiff_add_card_eq_card (h.mono g)
  rw [h.diff] at step
  have pos : 0 < (leaves s g).card := width_pos s g
  omega

private theorem witness
    (lt : (P p).card < (P q).card) :
    ∃ a, a ∈ P q ∧ a ∉ P p := by
  obtain ⟨a,m⟩ := Finset.sdiff_nonempty_of_card_lt_card lt
  exact ⟨a,Finset.mem_sdiff.mp m⟩

private theorem leaves_mono (ab : Inner s a b) : leaves s a ⊆ leaves s b := by
  intro g hg
  obtain ⟨leaf,inside⟩ := mem_leaves.mp hg
  exact mem_leaves.mpr ⟨leaf,.inr (inside.elim (fun e => e.symm ▸ ab) (fun ga => ga.trans ab))⟩

theorem Profiles.nested (h : Profiles s P) (ab : Inner s a b) :
    (P (gapLeft w b)).card ≤ (P (gapLeft w a)).card ∧
    (P (gapRight w a)).card ≤ (P (gapRight w b)).card := by
  have sub := leaves_mono ab
  rw [← h.diff,← h.diff] at sub
  obtain ⟨g,m,n⟩ := witness (h.positive a)
  have inB := Finset.mem_sdiff.mp (sub (Finset.mem_sdiff.mpr ⟨m,n⟩))
  have l := (h.chain (gapLeft w b) (gapRight w a)).resolve_right fun e => inB.2 (e m)
  have r := (h.chain (gapLeft w a) (gapRight w b)).resolve_right fun e => n (e inB.1)
  constructor
  · apply Finset.card_le_card
    intro x hx
    exact by_contra fun no => (Finset.mem_sdiff.mp
      (sub (Finset.mem_sdiff.mpr ⟨l hx,no⟩))).2 hx
  · apply Finset.card_le_card
    intro x hx
    by_cases old : x ∈ P (gapLeft w a)
    · exact r old
    · exact (Finset.mem_sdiff.mp (sub (Finset.mem_sdiff.mpr ⟨hx,old⟩))).1

theorem Profiles.horizontal (h : Profiles s P) : Horizontal s (fun p => (P p).card) := by
  refine ⟨h.positive,?_,fun ab => h.nested ab⟩
  intro a b ne ov
  have both : ∃ g, g ∈ leaves s a ∧ g ∈ leaves s b := by
    rw [← h.diff,← h.diff]
    rcases h.chain (gapLeft w a) (gapLeft w b) with l | l <;>
      rcases h.chain (gapRight w a) (gapRight w b) with r | r
    · obtain ⟨g,m,n⟩ := witness ov.2
      exact ⟨g,Finset.mem_sdiff.mpr ⟨m,mt (@l g) n⟩,Finset.mem_sdiff.mpr ⟨r m,n⟩⟩
    · obtain ⟨g,m,n⟩ := witness (h.positive b)
      exact ⟨g,Finset.mem_sdiff.mpr ⟨r m,mt (@l g) n⟩,Finset.mem_sdiff.mpr ⟨m,n⟩⟩
    · obtain ⟨g,m,n⟩ := witness (h.positive a)
      exact ⟨g,Finset.mem_sdiff.mpr ⟨m,n⟩,Finset.mem_sdiff.mpr ⟨r m,mt (@l g) n⟩⟩
    · obtain ⟨g,m,n⟩ := witness ov.1
      exact ⟨g,Finset.mem_sdiff.mpr ⟨r m,n⟩,Finset.mem_sdiff.mpr ⟨m,mt (@l g) n⟩⟩
  obtain ⟨g,l,r⟩ := both
  rcases (mem_leaves.mp l).2 with e | ga
  · subst g
    exact .inl ((mem_leaves.mp r).2.resolve_left ne)
  rcases (mem_leaves.mp r).2 with e | gb
  · subst g; exact .inr ga
  exact LaminarTunnels.containers_comparable (s.laminar ne)
    (show (wallInterval s.wallRank g).1 ≤ (wallInterval s.wallRank g).2
      from Nat.le_of_lt (s.ordered g)) ga gb

/-- The parity of visits to a leaf and its ancestors before point p,
computed in word order, without reference to horizontal coordinates. -/
def parity (s : TunnelWallOrder first w.get) (a : Column w) : WordPoint w → Bool :=
  Fin.induction false fun g bit => bit ^^ decide (a ∈ leaves s g)

local instance (s : TunnelWallOrder first w.get) (g : Column w) : Decidable (Leaf s g) := by
  unfold Leaf Inner InsideTunnel
  infer_instance

def cuts (s : TunnelWallOrder first w.get) (p : WordPoint w) :=
  Finset.univ.filter fun a : Column w =>
    Leaf s a ∧ parity s a p ≠ parity s a (gapLeft w a)

theorem Profiles.parity_step (h : Profiles s P) (a g : Column w) :
    decide (a ∈ P g.succ) = (decide (a ∈ P g.castSucc) ^^ decide (a ∈ leaves s g)) := by
  have sub := @h.mono g a
  have diff := h.diff g
  rw [← diff]
  cases d : goingRight w g.val <;>
    simp only [gapLeft,gapRight,d,↓reduceIte,Bool.false_eq_true] at sub ⊢ <;>
    by_cases l : a ∈ P g.castSucc <;> by_cases r : a ∈ P g.succ <;> simp_all

theorem Profiles.parity_eq (h : Profiles s P) (a : Column w) (p : WordPoint w) :
    decide (a ∈ P p) = (decide (a ∈ P 0) ^^ parity s a p) := by
  induction p using Fin.induction with
  | zero => simp [parity]
  | succ g ih =>
    have step : parity s a g.succ = (parity s a g.castSucc ^^ decide (a ∈ leaves s g)) :=
      Fin.induction_succ ..
    rw [h.parity_step,ih,step,Bool.xor_assoc]

theorem Horizontal.cuts_eq (h : Horizontal s y) : cuts s = past s y := by
  funext p
  ext a
  simp only [cuts,Finset.mem_filter,Finset.mem_univ,true_and,mem_past]
  have test := h.profiles.parity_eq a p
  have base := h.profiles.parity_eq a (gapLeft w a)
  simp only [mem_past,lt_self_iff_false,and_false,decide_false] at test base
  cases start : decide (Leaf s a ∧ y (gapLeft w a) < y 0) <;>
    cases bit : parity s a p <;> by_cases leaf : Leaf s a <;>
    simp [bit,leaf] at test base ⊢ <;> simp_all

theorem spans_iff_profiles (s : TunnelWallOrder first w.get) :
    Spans s (walk s) ↔ Profiles s (cuts s) ∧ BoundaryLevels s := by
  constructor
  · intro h
    exact ⟨h.horizontal.cuts_eq.symm ▸ h.horizontal.profiles,h.boundaryLevels⟩
  · rintro ⟨profiles,levels⟩
    exact (profiles.horizontal.spans levels).canonical

/-- The symmetric difference at a gap is automatic from parity.
If no bit is lost going right, the ordinary difference suffices. -/
theorem cuts_diff_of_mono (h : cuts s (gapLeft w g) ⊆ cuts s (gapRight w g)) :
    cuts s (gapRight w g) \ cuts s (gapLeft w g) = leaves s g := by
  ext a
  have sub := @h a
  have step : parity s a g.succ = (parity s a g.castSucc ^^ decide (a ∈ leaves s g)) :=
    Fin.induction_succ ..
  rw [Finset.mem_sdiff]
  cases d : goingRight w g.val <;>
    simp only [gapLeft,gapRight,d,Bool.false_eq_true,↓reduceIte] at sub ⊢ <;>
    simp only [cuts,Finset.mem_filter,Finset.mem_univ,true_and,step] at sub ⊢ <;>
    by_cases mem : a ∈ leaves s g
  all_goals
    first
    | have leaf := (mem_leaves.mp mem).1
      cases bit : parity s a g.castSucc <;> cases base : parity s a (gapLeft w a) <;>
        simp [mem,leaf,bit,base] at sub ⊢
    | simp [mem]

/-- A negative test now has a witness consisting of a gap, a pair of
word points, or a word step crossing a container boundary. -/
theorem spans_iff_cuts (s : TunnelWallOrder first w.get) :
    Spans s (walk s) ↔
      (∀ g, cuts s (gapLeft w g) ⊆ cuts s (gapRight w g)) ∧
      (∀ p q, cuts s p ⊆ cuts s q ∨ cuts s q ⊆ cuts s p) ∧ BoundaryLevels s := by
  rw [spans_iff_profiles]
  exact ⟨fun h => ⟨h.1.mono,h.1.chain,h.2⟩,
    fun ⟨mono,chain,levels⟩ => ⟨⟨chain,mono,fun g => cuts_diff_of_mono (mono g)⟩,levels⟩⟩

theorem solveAssignment_complete_of_profiles
    (optimal : ∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      ∀ s : TunnelWallOrder false w.get, Best s →
        (∀ g, cuts s (gapLeft w g) ⊆ cuts s (gapRight w g)) ∧
        (∀ p q, cuts s p ⊆ cuts s q ∨ cuts s q ⊆ cuts s p) ∧ BoundaryLevels s)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_best ?_ mv folded
  intro w start finish east west s best
  exact (spans_iff_cuts s).mpr (optimal w start finish east west s best)

end MapFolding.RayDiagram.Sweep.Packed
