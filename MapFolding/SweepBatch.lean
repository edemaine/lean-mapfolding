import MapFolding.SweepMirror

/-! Draw the links of a ray column simultaneously. Every old tip is
in the face of the parent and every new tip goes into the same empty
slot. The order reversal makes the new links nested. -/

namespace MapFolding.RayDiagram.Sweep.Book.Mirror

open RayMatching

variable {B : Pages} {a f g z : Frame} {l u x y : ℚ} {L : List Frame}
    {n : Int} {r : Ray} {p : Bool} (m : Mirror a l u)

private def seams (L : List Frame) : Sheet :=
  fun x y => ∃ b ∈ L, x = (m.copy b).lo ∧ y = (m.copy b).hi

private def joins (L : List Frame) (p q : Bool) : Sheet :=
  fun x y => q = p ∧ ∃ b ∈ L, ∃ d, x = b.tip d ∧ y = m.pos (b.tip d)

private def pins (L : List Frame) : Finset ℚ :=
  (L.map fun b => (m.copy b).lo).toFinset ∪ (L.map fun b => (m.copy b).hi).toFinset

private theorem pin_iff : x ∈ m.pins L ↔ ∃ b ∈ L, ∃ d, x = (m.copy b).tip d := by
  simp only [pins, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨b, hb, false, rfl⟩
    · exact ⟨b, hb, true, rfl⟩
  · rintro ⟨b, hb, d, rfl⟩
    cases d
    · exact .inl ⟨b, hb, rfl⟩
    · exact .inr ⟨b, hb, rfl⟩

private theorem seam_flat (mv : Moving B z a L) (s : Slot B l u) :
    Flat (fun x y => B.seam x y ∨ m.seams L x y) := by
  apply B.seams.add
  · rintro _ _ ⟨b, hb, rfl, rfl⟩ _ _ ⟨c, hc, rfl, rfl⟩
    change Between (m.pos c.hi) (m.pos c.lo) (m.pos b.hi) ↔
      Between (m.pos c.hi) (m.pos c.lo) (m.pos b.lo)
    rw [m.between, m.between, between_swap c.hi c.lo, between_swap c.hi c.lo]
    exact (B.seams (mv.seam b hb) (mv.seam c hc)).symm
  · rintro _ _ ⟨b, hb, rfl, rfl⟩
    obtain ⟨left, right⟩ := m.loc mv hb false
    obtain ⟨left', right'⟩ := m.loc mv hb true
    exact ⟨s.free B.seam_mem left right, s.free B.seam_mem left' right',
      s.middle B.seam_mem left right left' right'⟩

private theorem nested (side : Bool)
    (px : Past a side (m.pos x)) (py : Past a side (m.pos y))
    (cx : a.Covers x) (cy : a.Covers y) :
    Between y (m.pos y) x ↔ Between y (m.pos y) (m.pos x) := by
  have cmp := m.reverse x y
  have cmp' := m.reverse y x
  have ord : a.lo < a.hi := a.ord
  unfold Frame.Covers at cx cy
  unfold Between
  cases side <;> simp only [Past, Bool.false_eq_true, ↓reduceIte] at px py <;> grind

private theorem links_flat (mv : Moving B z a L) (s : Landing B f n z a r l u) (q : Bool) :
    Flat (fun x y => B.link q x y ∨ m.joins L z.page q x y) := by
  apply (B.links q).add
  · rintro _ _ ⟨_, b, hb, d, rfl, rfl⟩ _ _ ⟨_, c, hc, e, rfl, rfl⟩
    have cb := mv.cover b hb d
    have cc := mv.cover c hc e
    exact m.nested (highSide z.page r) (s.past (m.place cb).1 (m.place cb).2)
      (s.past (m.place cc).1 (m.place cc).2) cb cc
  · rintro _ _ ⟨rfl, b, hb, d, rfl, rfl⟩
    obtain ⟨lt, gt⟩ := m.place (mv.cover b hb d)
    exact ⟨mv.free b hb d, s.slot.free (B.link_mem _) lt gt,
      (mv.reach b hb d).symm.trans (s.reach lt gt)⟩

private theorem in_pins (mv : Moving B z a L) (b : Frame) (hb : b ∈ L) (d : Bool) :
    b.tip d ∈ B.pins := by
  have both := B.seam_mem (mv.seam b hb)
  cases d
  · exact both.1
  · exact both.2

/-- Insert exactly the new seams on the seam page and the tip-to-tip
links on the old outgoing page. -/
theorem draw (mv : Moving B z a L) (s : Landing B f n z a r l u) :
    ∃ C, Added B C a z.page l u ∧
      ∀ b ∈ L, Fresh B C (m.copy b) ∧ Shifted C r b (m.copy b) := by
  let C : Pages := {
    pins := B.pins ∪ m.pins L
    seam := fun x y => B.seam x y ∨ m.seams L x y
    link := fun q x y => B.link q x y ∨ m.joins L z.page q x y
    seams := m.seam_flat mv s.slot
    links := m.links_flat mv s
    seam_mem := by
      rintro x y (h | ⟨b, hb, rfl, rfl⟩)
      · exact ⟨Finset.mem_union_left _ (B.seam_mem h).1, Finset.mem_union_left _ (B.seam_mem h).2⟩
      · exact ⟨Finset.mem_union_right _ ((m.pin_iff).mpr ⟨b, hb, false, rfl⟩),
          Finset.mem_union_right _ ((m.pin_iff).mpr ⟨b, hb, true, rfl⟩)⟩
    link_mem := by
      rintro q x y (h | ⟨_, b, hb, d, rfl, rfl⟩)
      · exact ⟨Finset.mem_union_left _ (B.link_mem q h).1, Finset.mem_union_left _ (B.link_mem q h).2⟩
      · refine ⟨Finset.mem_union_left _ (in_pins mv b hb d),
          Finset.mem_union_right _ (m.pin_iff.mpr ⟨b, hb, !d, ?_⟩)⟩
        simp only [copy, Bool.not_not]
  }
  refine ⟨C, ?_, ?_⟩
  · refine ⟨⟨Finset.subset_union_left, fun _ _ h => Or.inl h, fun _ _ _ h => Or.inl h⟩, ?_, ?_, ?_⟩
    · intro x h old
      obtain ⟨b, hb, d, rfl⟩ := m.pin_iff.mp ((Finset.mem_union.mp h).resolve_left old)
      exact m.loc mv hb d
    · intro x y h old
      obtain ⟨b, hb, rfl, rfl⟩ := Or.resolve_left h old
      exact ⟨m.loc mv hb false, m.loc mv hb true⟩
    · intro q x y h old
      obtain ⟨eq, b, hb, d, rfl, rfl⟩ := Or.resolve_left h old
      exact ⟨eq, mv.cover b hb d, m.place (mv.cover b hb d)⟩
  · intro b hb
    refine ⟨⟨Or.inr ⟨b, hb, rfl, rfl⟩, fun d =>
      s.slot.unused (m.loc mv hb d).1 (m.loc mv hb d).2⟩, rfl, ?_, ?_⟩
    · rw [mv.page b hb]
      have lo := s.past (m.loc mv hb false).1 (m.loc mv hb false).2
      have hi := s.past (m.loc mv hb true).1 (m.loc mv hb true).2
      unfold Past at lo hi
      split
      · rename_i e
        simp only [e, ↓reduceIte] at lo
        exact (mv.cover b hb true).2.trans_lt lo
      · rename_i e
        simp only [e] at hi
        exact hi.trans_le (mv.cover b hb false).1
    · intro d
      refine Or.inl (Or.inr ⟨mv.page b hb, b, hb, d, rfl, ?_⟩)
      simp only [copy, Bool.not_not]

end MapFolding.RayDiagram.Sweep.Book.Mirror
