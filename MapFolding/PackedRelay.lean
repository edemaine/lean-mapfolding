import MapFolding.PackedCompactPiece

/-! Propagate an exposed rebuilt piece across successive crossings.
Inserting an exposed prefix beside the incoming column of a visit
yields an exposed prefix at the outgoing column without adding splits. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k m : Fin w.length} {d f l : Bool}
    {A B : Column w → Prop} {r r' : NewRank w} {t : Nat}

/-- Split relation evaluated directly on a candidate wall ranking. -/
def SplitAt (w : List Junction) (r : NewRank w) (i j : Fin w.length) : Prop :=
  (w.get i).switchWalls = true ∧ (w.get j).switchWalls = true ∧ i.val % 2 = j.val % 2 ∧
  ((InsideTunnel (wallInterval r i.castSucc) (wallInterval r j.castSucc) ∧
    InsideTunnel (wallInterval r i.succ) (wallInterval r j.succ)) ∨
   (InsideTunnel (wallInterval r i.castSucc) (wallInterval r j.succ) ∧
    InsideTunnel (wallInterval r i.succ) (wallInterval r j.castSucc)))

theorem SplitAt.irrefl : ¬ SplitAt w r i i := by
  rintro ⟨_,_,_,⟨h,_⟩ | ⟨h,u⟩⟩
  · simp only [InsideTunnel,wallInterval] at h; omega
  · simp only [InsideTunnel,wallInterval] at h u; omega

/-- Two wall rankings agree in strict order on all columns in `A`. -/
def SameOn (A : Column w → Prop) (r r' : NewRank w) : Prop :=
  ∀ ⦃a b⦄, A a → A b → ∀ d f, atRank r' d a < atRank r' f b ↔ atRank r d a < atRank r f b

namespace SameOn

theorem inner (h : SameOn A r r') (ma : A a) (mb : A b) :
    InsideTunnel (wallInterval r' a) (wallInterval r' b) ↔
      InsideTunnel (wallInterval r a) (wallInterval r b) :=
  and_congr (h mb ma false false) (h ma mb true true)

theorem between (h : SameOn A r r') (ma : A a) (mb : A b) (mc : A c) (d f l : Bool) :
    BetweenWalls (atRank r' d a) (atRank r' f b) (atRank r' l c) ↔
      BetweenWalls (atRank r d a) (atRank r f b) (atRank r l c) := by
  simp only [BetweenWalls,h ma mc,h mc mb,h mb mc,h mc ma]

theorem fits (h : SameOn A r r') (cut : WordCut i x y A)
    (fit : PieceFits first A i x r) : PieceFits first A i x r' := by
  refine ⟨fun a ma => (h ma ma false true).mpr (fit.ord ma),?_,?_,?_,?_⟩
  · intro a b ma mb ne
    exact (fit.lam ma mb ne).imp (h ma mb true false).mpr
      (Or.imp (h mb ma true false).mpr
        (Or.imp (h.inner ma mb).mpr (h.inner mb ma).mpr))
  · intro k ma mb
    have low : BelowTunnel (wallInterval r' k.castSucc) (wallInterval r' k.succ) ↔
        BelowTunnel (wallInterval r k.castSucc) (wallInterval r k.succ) := h ma mb true false
    have high : BelowTunnel (wallInterval r' k.succ) (wallInterval r' k.castSucc) ↔
        BelowTunnel (wallInterval r k.succ) (wallInterval r k.castSucc) := h mb ma true false
    have in1 := h.inner ma mb
    have in2 := h.inner mb ma
    cases letter : w.get k <;> cases ph : tunnelPhase first w.get k.castSucc <;>
      simpa only [letter,ph,TunnelStep,↓reduceIte,Bool.false_eq_true,low,high,in1,in2]
        using fit.step k ma mb
  · intro k ne page ma d f
    have mb := (cut.same (k := k) (.inl ⟨rfl,rfl⟩) ne).mp ma
    rw [h.between ma mb cut.left]
    exact fit.clear k ne page ma d f
  · intro k m diff page mk nk mj nj d f
    rw [h.between mk nk mj,h.between mk nk nj]
    exact fit.links k m diff page mk nk mj nj d f

theorem split (h : SameOn A r r') (mk : A k.castSucc) (nk : A k.succ)
    (mm : A m.castSucc) (nm : A m.succ) : SplitAt w r' k m ↔ SplitAt w r k m := by
  unfold SplitAt
  rw [h.inner mk mm,h.inner nk nm,h.inner mk nm,h.inner nk mm]

end SameOn

/-- Splice a rebuilt ranking `r` on `A` as a single block at position `t` in `s`. -/
theorem splice_exists (s : TunnelWallOrder first w.get) (r : NewRank w)
    (inj : Function.Injective r) (A : Column w → Prop) (t : Nat) :
    ∃ r', BlockInsertion s A t r' ∧ SameOn A r r' := by
  classical
  let zone := fun a : Walls w => if A a.2 then 1 else if oldRank s a < t then 0 else 2
  let pos := fun a : Walls w => if A a.2 then (r a).val else oldRank s a
  let key := fun a : Walls w => toLex (zone a, pos a)
  have keyInj : Function.Injective key := by
    intro a b eq
    have pair := toLex.injective eq
    have hz : zone a = zone b := congrArg Prod.fst pair
    have hp : pos a = pos b := congrArg Prod.snd pair
    by_cases ma : A a.2 <;> by_cases mb : A b.2
    · simp only [pos,ma,mb,↓reduceIte] at hp
      exact inj (Fin.ext hp)
    · simp only [zone,ma,mb,↓reduceIte] at hz
      split at hz <;> omega
    · simp only [zone,ma,mb,↓reduceIte] at hz
      split at hz <;> omega
    · simp only [pos,ma,mb,↓reduceIte] at hp
      exact s.distinct (Fin.ext hp)
  obtain ⟨r',dist,cmp⟩ := exists_rank_of_coordinates (n := 2*(w.length+1))
    (by simp [Walls,Column,Fintype.card_prod]) keyInj
  have order (a b : Column w) (d f : Bool) :
      atRank r' d a < atRank r' f b ↔ zone (d,a) < zone (f,b) ∨
        zone (d,a) = zone (f,b) ∧ pos (d,a) < pos (f,b) := by
    unfold atRank
    rw [← Fin.lt_def,cmp]
    exact Prod.Lex.toLex_lt_toLex
  refine ⟨r',⟨dist,?_,?_⟩,?_⟩
  · intro a b na nb d f
    rw [order]
    change (if A a then 1 else if wallAt s d a < t then 0 else 2) <
        (if A b then 1 else if wallAt s f b < t then 0 else 2) ∨
      (if A a then 1 else if wallAt s d a < t then 0 else 2) =
        (if A b then 1 else if wallAt s f b < t then 0 else 2) ∧
      (if A a then atRank r d a else wallAt s d a) <
        (if A b then atRank r f b else wallAt s f b) ↔
      wallAt s d a < wallAt s f b
    simp only [na,nb,↓reduceIte]
    split <;> split <;> omega
  · intro a b na mb d f
    rw [order]
    change (if A a then 1 else if wallAt s d a < t then 0 else 2) <
        (if A b then 1 else if wallAt s f b < t then 0 else 2) ∨
      (if A a then 1 else if wallAt s d a < t then 0 else 2) =
        (if A b then 1 else if wallAt s f b < t then 0 else 2) ∧
      (if A a then atRank r d a else wallAt s d a) <
        (if A b then atRank r f b else wallAt s f b) ↔
      wallAt s d a < t
    simp only [na,mb,↓reduceIte]
    split <;> omega
  · intro a b ma mb d f
    rw [order]
    simp [zone,pos,ma,mb,atRank]

namespace BlockInsertion

theorem down (h : BlockInsertion s A t r)
    (ab : InsideTunnel (wallInterval r a) (wallInterval r b)) (mb : A b) : A a := by
  by_contra na
  have lo := (h.reverse mb na false false).mp ab.1
  have hi := (h.cross na mb true true).mp ab.2
  exact hi.not_ge (lo.trans (s.ordered a).le)

theorem near (h : BlockInsertion s A (slot s x y) r) (ma : A a) (nb : ¬ A b) :
    InsideTunnel (wallInterval r a) (wallInterval r b) ↔ Inner s y b := by
  have step : InsideTunnel (wallInterval r a) (wallInterval r b) ↔
      wallAt s false b < slot s x y ∧ slot s x y ≤ wallAt s true b :=
    and_congr (h.cross nb ma false false) (h.reverse ma nb true true)
  rw [step]
  by_cases by' : b = y
  · subst b
    have oy : wallAt s false y < wallAt s true y := s.ordered y
    unfold slot
    split <;> simp only [Inner,InsideTunnel,wallInterval,wallAt] at oy ⊢ <;> omega
  have ln := wall_diff s by' false false
  have rn := wall_diff s by' true true
  have lam := s.laminar by'
  have ob := s.ordered b
  have oy := s.ordered y
  unfold slot
  split <;> simp only [Inner,BelowTunnel,InsideTunnel,wallInterval,wallAt,Fin.lt_def]
    at ln rn lam ob oy ⊢ <;> omega

theorem cut_between_inner (h : BlockInsertion s A (slot s x y) r)
    (mx : A x) (ny : ¬ A y) (nu : ¬ A u) (uy : u ≠ y) (d f l : Bool) :
    BetweenWalls (atRank r d x) (atRank r f y) (atRank r l u) → Inner s u y := by
  rw [BetweenWalls,h.reverse mx nu,h.cross nu mx,h.same nu ny,h.same ny nu,← wall_inside_iff s u y l]
  have oy : wallAt s false y < wallAt s true y := s.ordered y
  have nl := wall_diff s uy l false
  have nr := wall_diff s uy l true
  cases f <;> unfold slot BetweenWalls <;> split <;> omega

theorem no_new_split (h : BlockInsertion s A (slot s x y) r')
    (same : SameOn A r r') (cut : WordCut i x y A)
    (noNew : ∀ ⦃k m⦄, SplitAt w r k m →
      A k.castSucc → A k.succ → A m.castSucc → A m.succ → Split s k m)
    (sp : SplitAt w r' k m) : Split s k m := by
  have dis : ∀ b c, ¬ A b → ¬ A c →
      InsideTunnel (wallInterval r' k.castSucc) (wallInterval r' b) →
      InsideTunnel (wallInterval r' k.succ) (wallInterval r' c) →
      (A k.castSucc ∨ A k.succ) → Inner s y b ∧ Inner s y c := by
    intro b c nb nc kb kc someA
    by_cases eq : k = i
    · subst k
      rcases cut.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨(h.near cut.left nb).mp kb,(h.inner cut.right nc).mp kc⟩
      · exact ⟨(h.inner cut.right nb).mp kb,(h.near cut.left nc).mp kc⟩
    have eqA := cut.same (k := k) (.inl ⟨rfl,rfl⟩) eq
    have mk : A k.castSucc := someA.elim id eqA.mpr
    exact ⟨(h.near mk nb).mp kb,(h.near (eqA.mp mk) nc).mp kc⟩
  by_cases mi : m = i
  · subst m
    have ne : k ≠ i := fun eq => SplitAt.irrefl (eq ▸ sp)
    have eqA := cut.same (k := k) (.inl ⟨rfl,rfl⟩) ne
    have noY {a} (ma : A a) (ay : InsideTunnel (wallInterval r' a) (wallInterval r' y)) : False :=
      Inner.asymm (s := s) ((h.near ma cut.right).mp ay) ((h.near ma cut.right).mp ay)
    exfalso
    rcases cut.step with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rcases sp.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩
      · exact noY (eqA.mp (h.down (hx ▸ a) cut.left)) (hy ▸ b)
      · exact noY (eqA.mpr (h.down (hx ▸ b) cut.left)) (hy ▸ a)
    · rcases sp.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩
      · exact noY (eqA.mpr (h.down (hx ▸ b) cut.left)) (hy ▸ a)
      · exact noY (eqA.mp (h.down (hx ▸ a) cut.left)) (hy ▸ b)
  have eqM := cut.same (k := m) (.inl ⟨rfl,rfl⟩) mi
  by_cases mm : A m.castSucc
  · have nm := eqM.mp mm
    have mk : A k.castSucc ∧ A k.succ := by
      rcases sp.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨h.down a mm,h.down b nm⟩
      · exact ⟨h.down a nm,h.down b mm⟩
    exact noNew ((same.split mk.1 mk.2 mm nm).mp sp) mk.1 mk.2 mm nm
  have nm := mt eqM.mpr mm
  by_cases someA : A k.castSucc ∨ A k.succ
  · exfalso
    have sep : Separate s m.castSucc m.succ :=
      Ends.ray_apart (i := m) (.inl ⟨rfl,rfl⟩) sp.2.1 s
    rcases sp.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩
    · obtain ⟨u,v⟩ := dis _ _ mm nm a b someA
      exact sep.out (.inr u) (.inr v)
    · obtain ⟨u,v⟩ := dis _ _ nm mm a b someA
      exact sep.out (.inr v) (.inr u)
  have nk1 : ¬ A k.castSucc := fun p => someA (.inl p)
  have nk2 : ¬ A k.succ := fun p => someA (.inr p)
  exact ⟨sp.1,sp.2.1,sp.2.2.1,sp.2.2.2.imp
    (And.imp (h.inner nk1 mm).mp (h.inner nk2 nm).mp)
    (And.imp (h.inner nk1 nm).mp (h.inner nk2 mm).mp)⟩

end BlockInsertion

/-- A rebuilt ranking for the piece `A` cut at `i`, exposed at attachment `x`,
introducing no split pairs internal to `A` beyond those already in `s`. -/
structure ExposedPiece (s : TunnelWallOrder first w.get) (A : Column w → Prop)
    (i : Fin w.length) (x : Column w) (r : NewRank w) : Prop where
  inj : Function.Injective r
  fit : PieceFits first A i x r
  noNew : ∀ ⦃k m⦄, SplitAt w r k m →
    A k.castSucc → A k.succ → A m.castSucc → A m.succ → Split s k m

theorem ExposedPiece.of_uncovered
    (clear : ∀ k : Fin w.length, k ≠ i → k.val % 2 = i.val % 2 → A k.castSucc → ∀ d f,
      ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f x)) :
    ExposedPiece s A i x s.wallRank :=
  ⟨s.distinct,⟨fun _ _ => s.ordered _,fun _ _ _ _ ne => s.laminar ne,fun k _ _ => s.step k,
    clear,fun _ _ diff page _ _ _ _ d f => s.link_between_iff diff page d f⟩,
   fun _ _ sp _ _ _ _ => sp⟩

/-- Induction step: propagate an exposed piece across a visit whose internal
row links leave both attachment columns exposed, and whose outgoing column
is not strictly inside the incoming column when both cuts lie on one page. -/
theorem ExposedPiece.relay (h : ExposedPiece s A i x r)
    (cutI : WordCut i x y A) (rayI : (w.get i).switchWalls = true)
    (cutJ : WordCut j u v B) (notA : ¬ A u)
    (exposeIn : ∀ k : Fin w.length, k ≠ i → k ≠ j → B k.castSucc → ¬ A k.castSucc →
      k.val % 2 = i.val % 2 → ∀ d f,
      ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f y))
    (exposeOut : ∀ k : Fin w.length, k ≠ i → k ≠ j → B k.castSucc → ¬ A k.castSucc →
      k.val % 2 = j.val % 2 → ∀ d f,
      ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f u))
    (notInner : i.val % 2 = j.val % 2 → ¬ Inner s u y) :
    ∃ r', ExposedPiece s B j u r' := by
  obtain ⟨r',ins,same⟩ := splice_exists s r h.inj A (slot s x y)
  have fit' : PieceFits first A i x r' := same.fits cutI h.fit
  have linkOne {k m : Fin w.length} (ki : k ≠ i) (kj : k ≠ j) (mj : m ≠ j)
      (diff : k ≠ m) (page : k.val % 2 = m.val % 2)
      (bk : B k.castSucc) (d f : Bool) :
      BetweenWalls (atRank r' d k.castSucc) (atRank r' (d ^^ (w.get k).switchWalls) k.succ)
        (atRank r' f m.castSucc) ↔
      BetweenWalls (atRank r' d k.castSucc) (atRank r' (d ^^ (w.get k).switchWalls) k.succ)
        (atRank r' (f ^^ (w.get m).switchWalls) m.succ) := by
    have eqK := cutI.same (k := k) (.inl ⟨rfl,rfl⟩) ki
    by_cases mi : m = i
    · subst m
      have joined (l1 l2 : Bool) :
          BetweenWalls (atRank r' d k.castSucc) (atRank r' (d ^^ (w.get k).switchWalls) k.succ)
            (atRank r' l1 x) ↔
          BetweenWalls (atRank r' d k.castSucc) (atRank r' (d ^^ (w.get k).switchWalls) k.succ)
            (atRank r' l2 y) := by
        by_cases mk : A k.castSucc
        · exact iff_of_false (fit'.clear k ki page mk d l1)
            (ins.beyond mk (eqK.mp mk) cutI.right _ _ _)
        · have nk := mt eqK.mpr mk
          have ay : k.castSucc ≠ y := fun e => ki (cutI.step.unique page.symm (.inl e.symm))
          have by' : k.succ ≠ y := fun e => ki (cutI.step.unique page.symm (.inr e.symm))
          rw [ins.adjacent mk nk cutI.left ay by',ins.fixed mk nk cutI.right]
          exact iff_of_false (by
            rintro (⟨h1,_⟩ | ⟨h2,_⟩)
            · exact exposeIn k ki kj bk mk page d false h1
            · exact exposeIn k ki kj bk mk page d true h2)
            (exposeIn k ki kj bk mk page d l2)
      rcases cutI.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact joined _ _
      · exact (joined _ _).symm
    have eqM := cutI.same (k := m) (.inl ⟨rfl,rfl⟩) mi
    by_cases mk : A k.castSucc <;> by_cases mm : A m.castSucc
    · exact fit'.links k m diff page mk (eqK.mp mk) mm (eqM.mp mm) d f
    · exact iff_of_false (ins.beyond mk (eqK.mp mk) mm _ _ _)
        (ins.beyond mk (eqK.mp mk) (mt eqM.mpr mm) _ _ _)
    · rw [ins.uniform mk (mt eqK.mpr mk) mm,ins.uniform mk (mt eqK.mpr mk) (eqM.mp mm)]
    · rw [ins.fixed mk (mt eqK.mpr mk) mm,ins.fixed mk (mt eqK.mpr mk) (mt eqM.mpr mm)]
      exact s.link_between_iff diff page d f
  refine ⟨r',ins.inj,⟨fun a _ => ins.ordered fit' a,
    fun a b _ _ ne => ins.laminar fit' ne,
    fun k _ _ => ins.step cutI fit' rayI k,?_ ,?_⟩,
    fun _ _ sp _ _ _ _ => ins.no_new_split same cutI h.noNew sp⟩
  · intro k ne page bk d f
    by_cases ki : k = i
    · subst k
      have uy : u ≠ y := by
        obtain ⟨a1,a2,b1,b2⟩ := separated_cuts ne page
        rcases cutI.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          rcases cutJ.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact b1.symm
        · exact b2.symm
        · exact a1.symm
        · exact a2.symm
      intro bw
      apply notInner page
      rcases cutI.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ins.cut_between_inner cutI.left cutI.right notA uy _ _ _ bw
      · exact ins.cut_between_inner cutI.left cutI.right notA uy _ _ _
          (by unfold BetweenWalls at bw ⊢; exact bw.symm)
    have eqK := cutI.same (k := k) (.inl ⟨rfl,rfl⟩) ki
    by_cases mk : A k.castSucc
    · exact ins.beyond mk (eqK.mp mk) notA _ _ _
    · rw [ins.fixed mk (mt eqK.mpr mk) notA]
      exact exposeOut k ki ne bk mk page d f
  · intro k m diff page bk1 bk2 bm1 bm2 d f
    have kj : k ≠ j := by
      rintro rfl
      rcases cutJ.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact cutJ.right (by assumption)
    have mj : m ≠ j := by
      rintro rfl
      rcases cutJ.step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact cutJ.right (by assumption)
    by_cases ki : k = i
    · subst k
      obtain ⟨a1,a2,b1,b2⟩ := separated_cuts diff page
      rw [← not_alternates_iff_between_walls (ins.wall_ne a1 _ _) (ins.wall_ne a2 _ _)
        (ins.wall_ne b1 _ _) (ins.wall_ne b2 _ _)]
      have swap (p q r' s' : Nat) : Alternates p q r' s' ↔ Alternates r' s' p q := by
        unfold Alternates; exact or_comm
      rw [swap,not_alternates_iff_between_walls (ins.wall_ne a1.symm _ _) (ins.wall_ne b1.symm _ _)
        (ins.wall_ne a2.symm _ _) (ins.wall_ne b2.symm _ _)]
      exact linkOne diff.symm mj kj diff.symm page.symm bm1 f d
    · exact linkOne ki kj mj diff page bk1 d f

/-- Rejoin an exposed piece at a terminal ray to obtain a compact piece. -/
theorem ExposedPiece.compact (h : ExposedPiece s A i x r)
    (cut : WordCut i x y A) (term : TerminalRay s i) :
    ∃ z : TunnelWallOrder first w.get, CompactPiece s z A y := by
  obtain ⟨r',ins,same⟩ := splice_exists s r h.inj A (slot s x y)
  have fit' : PieceFits first A i x r' := same.fits cut h.fit
  obtain ⟨z,eq⟩ := ins.layout cut term fit'
  subst r'
  exact ⟨z,ins.compact cut fun _ _ sp _ _ _ _ => ins.no_new_split same cut h.noNew sp⟩

theorem ExposedPiece.no_cross (h : ExposedPiece s A i x r)
    (cut : WordCut i x y A) (term : TerminalRay s i) (minim : FewestSplits s)
    (pair : Split s k m) :
    (A k.castSucc ↔ A k.succ) ∧ (A k.castSucc ↔ A m.castSucc) ∧ (A m.castSucc ↔ A m.succ) := by
  by_contra bad
  obtain ⟨z,comp⟩ := h.compact cut term
  have crosses : ¬ (A k.castSucc ↔ A k.succ) ∨ ¬ (A k.castSucc ↔ A m.castSucc) ∨
      ¬ (A m.castSucc ↔ A m.succ) := by
    by_cases p : A k.castSucc ↔ A k.succ
    · by_cases q : A k.castSucc ↔ A m.castSucc
      · exact .inr (.inr fun r => bad ⟨p,q,r⟩)
      · exact .inr (.inl q)
    · exact .inl p
  exact (minim z).not_gt (comp.improve cut pair crosses)

/-- Existence of a rebuilt exposed prefix at cut `i` with no new internal splits. -/
def ExposedPrefix (s : TunnelWallOrder first w.get) (i : Fin w.length) : Prop :=
  ∃ r, ExposedPiece s (fun a => a.val ≤ i.val) i i.castSucc r

/-- Existence of a rebuilt exposed suffix at cut `i` with no new internal splits. -/
def ExposedSuffix (s : TunnelWallOrder first w.get) (i : Fin w.length) : Prop :=
  ∃ r, ExposedPiece s (fun a => ¬ a.val ≤ i.val) i i.succ r

theorem ExposedPrefix.of_uncovered
    (clear : ∀ k : Fin w.length, k.val < i.val → k.val % 2 = i.val % 2 → ∀ d f,
      ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f i.castSucc)) :
    ExposedPrefix s i :=
  ⟨s.wallRank,ExposedPiece.of_uncovered fun k ne page le =>
    clear k (lt_of_le_of_ne (by simpa using le) (Fin.val_injective.ne ne)) page⟩

theorem ExposedSuffix.of_uncovered
    (clear : ∀ k : Fin w.length, i.val < k.val → k.val % 2 = i.val % 2 → ∀ d f,
      ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f i.succ)) :
    ExposedSuffix s i :=
  ⟨s.wallRank,ExposedPiece.of_uncovered fun k _ page gt =>
    clear k (by simp only [Fin.val_castSucc] at gt; omega) page⟩

/-- Prefix relay step for `i < j`: propagate an exposed prefix across a visit
from `i + 1` through `j`. -/
theorem ExposedPrefix.relay (h : ExposedPrefix s i) (lt : i.val < j.val)
    (rayI : (w.get i).switchWalls = true)
    (exposeIn : ∀ k : Fin w.length, i.val < k.val → k.val < j.val → k.val % 2 = i.val % 2 →
      ∀ d f, ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f i.succ))
    (exposeOut : ∀ k : Fin w.length, i.val < k.val → k.val < j.val → k.val % 2 = j.val % 2 →
      ∀ d f, ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f j.castSucc))
    (notInner : i.val % 2 = j.val % 2 → ¬ Inner s j.castSucc i.succ) :
    ExposedPrefix s j := by
  obtain ⟨r,hr⟩ := h
  exact hr.relay (WordCut.prefix i) rayI (WordCut.prefix j)
    (by simp only [Fin.val_castSucc]; omega)
    (fun k _ kj bk ak => exposeIn k (by simp only [Fin.val_castSucc] at ak; omega)
      (lt_of_le_of_ne (by simpa using bk) (Fin.val_injective.ne kj)))
    (fun k _ kj bk ak => exposeOut k (by simp only [Fin.val_castSucc] at ak; omega)
      (lt_of_le_of_ne (by simpa using bk) (Fin.val_injective.ne kj)))
    notInner

/-- Suffix relay step for `i < j`: propagate an exposed suffix backwards across
a visit from `i + 1` through `j`. -/
theorem ExposedSuffix.relay (h : ExposedSuffix s j) (lt : i.val < j.val)
    (rayJ : (w.get j).switchWalls = true)
    (exposeIn : ∀ k : Fin w.length, i.val < k.val → k.val < j.val → k.val % 2 = j.val % 2 →
      ∀ d f, ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f j.castSucc))
    (exposeOut : ∀ k : Fin w.length, i.val < k.val → k.val < j.val → k.val % 2 = i.val % 2 →
      ∀ d f, ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s f i.succ))
    (notInner : i.val % 2 = j.val % 2 → ¬ Inner s i.succ j.castSucc) :
    ExposedSuffix s i := by
  obtain ⟨r,hr⟩ := h
  exact hr.relay (WordCut.prefix j).reverse rayJ (WordCut.prefix i).reverse
    (by simp only [Fin.val_succ]; omega)
    (fun k kj _ bk ak => exposeIn k (by simp only [Fin.val_castSucc] at bk; omega)
      (lt_of_le_of_ne (by simp only [Fin.val_castSucc] at ak; omega) (Fin.val_injective.ne kj)))
    (fun k kj _ bk ak => exposeOut k (by simp only [Fin.val_castSucc] at bk; omega)
      (lt_of_le_of_ne (by simp only [Fin.val_castSucc] at ak; omega) (Fin.val_injective.ne kj)))
    (fun p => notInner p.symm)

/-- A terminal ray with an exposed prefix cannot be straddled by any split
in a minimum-split stack. -/
theorem ExposedPrefix.no_straddle (h : ExposedPrefix s j) (term : TerminalRay s j)
    (minim : FewestSplits s) (pair : Split s k m) : ¬ Straddles k j m := by
  obtain ⟨r,hr⟩ := h
  intro span
  obtain ⟨a,b,c⟩ := hr.no_cross (WordCut.prefix j) term minim pair
  unfold Straddles at span
  simp only [Fin.val_castSucc,Fin.val_succ] at a b c
  omega

/-- A terminal ray with an exposed suffix cannot be straddled by any split
in a minimum-split stack. -/
theorem ExposedSuffix.no_straddle (h : ExposedSuffix s i) (term : TerminalRay s i)
    (minim : FewestSplits s) (pair : Split s k m) : ¬ Straddles k i m := by
  obtain ⟨r,hr⟩ := h
  intro span
  obtain ⟨a,b,c⟩ := hr.no_cross (WordCut.prefix i).reverse term minim pair
  unfold Straddles at span
  simp only [Fin.val_castSucc,Fin.val_succ] at a b c
  omega

end MapFolding.RayDiagram.Sweep.Packed
