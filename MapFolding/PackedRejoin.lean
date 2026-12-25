import MapFolding.PackedInsert

/-! Check the row links of a word rejoined at a terminal ray. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

variable {r : NewRank w} {t : Nat}

namespace BlockInsertion

theorem wall_ne (h : BlockInsertion s A t r) (ne : a ≠ b) (d f : Bool) :
    atRank r d a ≠ atRank r f b := fun eq => ne (congrArg Prod.snd (h.inj (Fin.ext eq)))

theorem fixed (h : BlockInsertion s A t r) (na : ¬ A a) (nb : ¬ A b) (nc : ¬ A c) (d f l : Bool) :
    BetweenWalls (atRank r d a) (atRank r f b) (atRank r l c) ↔
      BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s l c) := by
  simp only [BetweenWalls,h.same na nc,h.same nc nb,h.same nb nc,h.same nc na]

theorem beyond (h : BlockInsertion s A t r) (ma : A a) (mb : A b) (nc : ¬ A c) (d f l : Bool) :
    ¬ BetweenWalls (atRank r d a) (atRank r f b) (atRank r l c) := by
  simp only [BetweenWalls,h.reverse ma nc,h.reverse mb nc,h.cross nc ma,h.cross nc mb]
  omega

theorem uniform (h : BlockInsertion s A t r) (na : ¬ A a) (nb : ¬ A b) (mc : A c) (d f l : Bool) :
    BetweenWalls (atRank r d a) (atRank r f b) (atRank r l c) ↔
      (wallAt s d a < t ∧ t ≤ wallAt s f b) ∨ (wallAt s f b < t ∧ t ≤ wallAt s d a) := by
  rw [BetweenWalls,h.reverse mc na,h.reverse mc nb,h.cross na mc,h.cross nb mc]

theorem adjacent (h : BlockInsertion s A (slot s x y) r)
    (na : ¬ A a) (nb : ¬ A b) (mx : A x) (ay : a ≠ y) (by' : b ≠ y) (d f l : Bool) :
    BetweenWalls (atRank r d a) (atRank r f b) (atRank r l x) ↔
      BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s false y) ∧ wallAt s false x < wallAt s false y ∨
      BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s true y) ∧ ¬ wallAt s false x < wallAt s false y := by
  rw [h.uniform na nb mx]
  have := wall_diff s ay d false
  have := wall_diff s by' f false
  have := wall_diff s ay d true
  have := wall_diff s by' f true
  unfold slot BetweenWalls
  split <;> omega

private theorem joined (h : BlockInsertion s A (slot s x y) r) (cut : WordCut i x y A)
    (term : TerminalRay s i) (fit : PieceFits first A i x r)
    (ne : k ≠ i) (page : k.val % 2 = i.val % 2) (d l m : Bool) :
    BetweenWalls (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r l x) ↔
    BetweenWalls (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r m y) := by
  have eq := cut.same (k := k) (.inl ⟨rfl,rfl⟩) ne
  by_cases ma : A k.castSucc
  · exact iff_of_false (fit.clear k ne page ma d l)
      (h.beyond ma (eq.mp ma) cut.right _ _ _)
  · have mb := mt eq.mpr ma
    have ay : k.castSucc ≠ y := fun e => ne (cut.step.unique page.symm (.inl e.symm))
    have by' : k.succ ≠ y := fun e => ne (cut.step.unique page.symm (.inr e.symm))
    rw [h.adjacent ma mb cut.left ay by',h.fixed ma mb cut.right,
      term.face cut.step.reverse ne page d true,term.face cut.step.reverse ne page d m]
    rw [← and_or_left,iff_true_intro (Classical.em _),and_true]

private theorem agree (h : BlockInsertion s A (slot s x y) r) (cut : WordCut i x y A)
    (term : TerminalRay s i) (fit : PieceFits first A i x r)
    (ne : k ≠ i) (diff : k ≠ j) (page : k.val % 2 = j.val % 2) (d l : Bool) :
    BetweenWalls (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r l j.castSucc) ↔
    BetweenWalls (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r (l ^^ (w.get j).switchWalls) j.succ) := by
  by_cases same : j = i
  · subst j
    rcases cut.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.joined cut term fit ne page d _ _
    · exact (h.joined cut term fit ne page d _ _).symm
  have e := cut.same (k := k) (.inl ⟨rfl,rfl⟩) ne
  have b := cut.same (k := j) (.inl ⟨rfl,rfl⟩) same
  by_cases eq : A k.succ ↔ A j.castSucc
  · by_cases mk : A k.castSucc
    · have m := e.mp mk
      exact fit.links k j diff page mk m (eq.mp m) (b.mp (eq.mp m)) d l
    have n := mt e.mpr mk
    have nj := mt eq.mpr n
    rw [h.fixed mk n nj,h.fixed mk n (mt b.mpr nj)]
    exact s.link_between_iff diff page d l
  by_cases ma : A k.castSucc
  · have n : ¬ A j.castSucc := fun m => eq (iff_of_true (e.mp ma) m)
    exact iff_of_false (h.beyond ma (e.mp ma) n _ _ _) (h.beyond ma (e.mp ma) (mt b.mpr n) _ _ _)
  · have m : A j.castSucc := by_contra fun n => eq (iff_of_false (mt e.mpr ma) n)
    rw [h.uniform ma (mt e.mpr ma) m,h.uniform ma (mt e.mpr ma) (b.mp m)]

theorem layout (h : BlockInsertion s A (slot s x y) r) (cut : WordCut i x y A)
    (term : TerminalRay s i) (fit : PieceFits first A i x r) :
    ∃ z : TunnelWallOrder first w.get, z.wallRank = r := by
  refine ⟨⟨r,h.inj,h.ordered fit,fun ne => h.laminar fit ne,h.step cut fit term.1,?_⟩,rfl⟩
  have one {k j : Fin w.length} (ne : k ≠ i) (diff : k ≠ j)
      (page : k.val % 2 = j.val % 2) (d f : Bool) :
      ¬ Alternates (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
        (atRank r f j.castSucc) (atRank r (f ^^ (w.get j).switchWalls) j.succ) := by
    obtain ⟨a,b,c,d'⟩ := separated_cuts diff page
    exact (not_alternates_iff_between_walls (h.wall_ne a _ _) (h.wall_ne b _ _)
      (h.wall_ne c _ _) (h.wall_ne d' _ _)).mpr (h.agree cut term fit ne diff page d f)
  intro k j diff page d f
  by_cases ne : k = i
  · subst k
    intro alt
    exact one diff.symm diff.symm page.symm f d (Or.symm alt)
  · exact one ne diff page d f

end BlockInsertion

theorem Retained.fits (h : Retained s A r) (cut : WordCut i x y A)
    (term : TerminalRay s i) (clear : ¬ Covered s i x A) : PieceFits first A i x r := by
  have cmp {a b} (ma : A a) (mb : A b) := h (iff_of_true ma mb)
  have inside {a b} (ma : A a) (mb : A b) :
      InsideTunnel (wallInterval r a) (wallInterval r b) ↔ Inner s a b :=
    and_congr (cmp mb ma false false) (cmp ma mb true true)
  have fixed {a b c} (ma : A a) (mb : A b) (mc : A c) (d f l : Bool) :
      BetweenWalls (atRank r d a) (atRank r f b) (atRank r l c) ↔
        BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s l c) := by
    simp only [BetweenWalls,cmp ma mc,cmp mc mb,cmp mb mc,cmp mc ma]
  refine ⟨fun a ma => (cmp ma ma false true).mpr (s.ordered a),?_,
    fun _ ma mb => step_of_same (cmp ma mb) (cmp mb ma),?_,?_⟩
  · intro a b ma mb ne
    exact (s.laminar ne).imp (cmp ma mb true false).mpr
      (Or.imp (cmp mb ma true false).mpr (Or.imp (inside ma mb).mpr (inside mb ma).mpr))
  · intro k ne page ma d f
    have mb := (cut.same (k := k) (.inl ⟨rfl,rfl⟩) ne).mp ma
    rw [fixed ma mb cut.left,term.face cut.step ne page]
    exact fun k' => clear ⟨k,ne,page,ma,d,k'⟩
  · intro k j diff page mk nk mj nj d f
    rw [fixed mk nk mj,fixed mk nk nj]
    exact s.link_between_iff diff page d f

end MapFolding.RayDiagram.Sweep.Packed
