import MapFolding.PackedBandOrder

/-! Boundary order along two disjoint visits. Summing over the two
strands detects descendants. Keeping the strands separate also detects
the side of a disjoint contact. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k m l : Fin w.length} {B : Column w → Prop}
    {a b c x y u v : Column w}
    {n p : Fin w.length} {z r : Column w} {d : Bool}

private theorem sum_bits_iff (g : BandGate B j y) (gate : BandGate B k a)
    (jk : j ≠ k) (f : Bool) :
    bandBit s j y k a false f + bandBit s j y k a true f = 1 ↔ BandUnder s k a j y := by
  by_cases page : j.val % 2 = k.val % 2
  · simp only [bandBit, BandUnder, page.symm, true_and, ↓reduceIte]
    let P : Nat → ZMod 2 := fun u => if u < strandWall s f a then 1 else 0
    change P (strandWall s false y) + P (strandWall s true y) = 1 ↔ _
    rw [← two_walls_eq_strands s y P]
    have ord : wallAt s false y < wallAt s true y := s.ordered y
    have ne : wallAt s true y ≠ strandWall s f a := wall_diff s (g.distinct gate jk page) _ _
    have test : BetweenWalls (wallAt s false y) (wallAt s true y) (strandWall s f a) ↔
        Inner s a y := wall_inside_iff s a y _
    rw [← test]
    simp only [P, BetweenWalls]
    split_ifs <;> simp <;> omega
  · simp [bandBit, BandUnder, page, Ne.symm page]

private theorem band_xor {a b c d : ZMod 2}
    (ab : a = 1) (nb : b ≠ 1) (eq : a + b = c + d) : (c = 1 ∧ d ≠ 1) ∨ (d = 1 ∧ c ≠ 1) := by
  revert a b c d; decide

private theorem sum_shuffle {a b c d e f g h : ZMod 2}
    (p : a + c = e + g) (q : b + d = f + h) : a + b + (c + d) = e + f + (g + h) := by
  rw [add_add_add_comm, p, q, add_add_add_comm]

theorem BandPair.transport (h : BandPair B j m y v) (g : BandPair B k l a b)
    (band : WallBand s B) (ap : BandApart s j y m v) (ca : BandUnder s k a j y) :
    BandUnder s l b j y ∨ BandUnder s l b m v := by
  have jk : j ≠ k := by
    rintro rfl
    exact ca.2.asymm ((h.left.unique_col g.left) ▸ ca.2)
  have mk : m ≠ k := by
    rintro rfl
    have eq := h.right.unique_col g.left
    exact (ap ca.1.symm).2 (.inr (eq.symm ▸ ca.2))
  obtain ⟨jl, ml⟩ := h.possible_mates g jk mk
  have eq := h.strands g band jk jl mk ml
  have e := sum_shuffle (eq false false) (eq true false)
  have aa := (sum_bits_iff h.left g.left jk false).mpr ca
  have bb := mt (sum_bits_iff h.right g.left mk false).mp (ap.exclusive ca)
  rcases band_xor aa bb e with l | r
  · exact .inl ((sum_bits_iff h.left g.right jl false).mp l.1)
  · exact .inr ((sum_bits_iff h.right g.right ml false).mp r.1)

private theorem bit_flank (p : j.val % 2 = k.val % 2) (ne : y ≠ a) :
    (∀ t f, bandBit s j y k a t f = if d then 1 else 0) ↔ Flank s d y a := by
  simp only [bandBit, ite_eq_left p]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := strand_both s y d
    obtain ⟨f,hf⟩ := strand_both s a (!d)
    have q := h t f
    rw [ht,hf] at q
    have neq := wall_diff s ne d (!d)
    cases d <;> simp only [Flank,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at q neq ⊢
    · by_contra no
      rw [ite_eq_left (by omega)] at q
      exact one_ne_zero q
    · by_contra no
      rw [ite_eq_right no] at q
      exact zero_ne_one q
  · intro h t f
    have by' := (show Under s y y from .inl rfl).bounds (tunnelPhase t w.get y)
    have ba := (show Under s a a from .inl rfl).bounds (tunnelPhase f w.get a)
    unfold strandWall
    change wallAt s false y ≤ _ ∧ _ ≤ _ at by'
    change wallAt s false a ≤ _ ∧ _ ≤ _ at ba
    cases d <;> simp only [Flank,Bool.false_eq_true,↓reduceIte] at h ⊢
    · exact ite_eq_right (by omega)
    · exact ite_eq_left (by omega)

private theorem aside_bit (ap : BandApart s j y m v) (ca : BandUnder s k a j y)
    (cb : BandUnder s l b m v) (t f : Bool) :
    bandBit s k a l b t f = if j.val % 2 = m.val % 2 ∧ depth s y < depth s v then 1 else 0 := by
  simp only [bandBit, ca.1, cb.1]
  by_cases pg : j.val % 2 = m.val % 2
  · simp only [pg, ↓reduceIte, true_and]
    rcases lt_or_gt_of_ne ((depth_inj s).ne (ap pg).ne) with lt | gt
    · have ord : strandWall s t a < strandWall s f b :=
        (ap pg).order (.inr ca.2) (.inr cb.2) _ _ lt
      rw [ite_eq_left ord, ite_eq_left lt]
    · have rev : strandWall s f b < strandWall s t a :=
        (ap pg).symm.order (.inr cb.2) (.inr ca.2) _ _ gt
      rw [ite_eq_right (not_lt.mpr rev.le), ite_eq_right (not_lt.mpr gt.le)]
  · simp [pg]

/-- Follow a second visit from one side of the first. On return to
the starting contact it must still be on the same side. -/
theorem BandPair.return_side (g : BandPair B k l a b) (h : BandPair B i n c z)
    (band : WallBand s B) (ap : BandApart s j y m v)
    (ca : BandUnder s k a j y) (cb : BandUnder s l b m v)
    (cc : BandUnder s i c j y) (cz : BandUnder s n z j y)
    (fl : Flank s d a c) : Flank s d a z := by
  have ki : k ≠ i := fun eq => by
    subst i
    exact fl.apart.ne (g.left.unique_col h.left)
  have li : l ≠ i := by
    rintro rfl
    obtain rfl := g.right.unique_col h.left
    exact ap.exclusive cc cb
  obtain ⟨kn,ln⟩ := g.possible_mates h ki li
  have page := ca.1.trans cz.1.symm
  refine (bit_flank page (g.left.distinct h.right kn page)).mp ?_
  intro t f
  have eq := g.strands h band ki kn li ln t f
  rw [aside_bit ap.symm cb cc, aside_bit ap.symm cb cz] at eq
  rw [← add_right_cancel eq]
  exact (bit_flank (ca.1.trans cc.1.symm) fl.apart.ne).mpr fl t f

/-- If both visits go through, disjointness of their starting contacts
forces disjointness of their final contacts. -/
theorem BandPair.across_side (g : BandPair B k l a b) (h : BandPair B i n c z)
    (band : WallBand s B) (ap : BandApart s j y m v)
    (ca : BandUnder s k a j y) (cb : BandUnder s l b m v)
    (cc : BandUnder s i c j y) (cz : BandUnder s n z m v)
    (fl : Flank s d a c) : Separate s b z := by
  have ki : k ≠ i := fun eq => by
    subst i
    exact fl.apart.ne (g.left.unique_col h.left)
  have li : l ≠ i := by
    rintro rfl
    obtain rfl := g.right.unique_col h.left
    exact ap.exclusive cc cb
  obtain ⟨kn,ln⟩ := g.possible_mates h ki li
  have page := cb.1.trans cz.1.symm
  have eq : ∀ t f, bandBit s l b n z t f = bandBit s l b n z false false := by
    intro t f
    have l₁ := g.strands h band ki kn li ln t f
    have l₂ := g.strands h band ki kn li ln false false
    have side := (bit_flank (ca.1.trans cc.1.symm) fl.apart.ne).mpr fl
    rw [aside_bit ap.symm cb cc, aside_bit ap ca cz, side] at l₁ l₂
    exact add_left_cancel (l₁.symm.trans l₂)
  have ex : ∃ e : Bool, bandBit s l b n z false false = if e then 1 else 0 := by
    unfold bandBit
    rw [ite_eq_left page]
    split <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩
  obtain ⟨e,he⟩ := ex
  exact ((bit_flank (d := e) page (g.right.distinct h.right ln page)).mp
    fun t f => (eq t f).trans he).apart

end MapFolding.RayDiagram.Sweep.Packed
