import MapFolding.PackedGrow

/-! Every ray in an outward construction has an empty tunnel at its
later end. In particular the rebuilt piece has no internal split. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

variable {age : Column w → Nat} {r : NewRank w}

theorem Outward.adj (walk : Outward s A x age)
    (e : Ends k a b) (ma : A a) (mb : A b) :
    age b = age a + 1 ∨ age a = age b + 1 := by
  rcases lt_or_gt_of_ne (walk.inj.ne e.different) with l | l
  · exact .inl (walk.step e ma mb l).1
  · exact .inr (walk.step e.reverse mb ma l).1

namespace Grown

theorem both (h : Grown s A age r) (walk : Outward s A x age)
    (e : Ends k a b) (ma : A a) (mb : A b) (d f : Bool) :
    atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b := by
  rcases lt_or_gt_of_ne (walk.inj.ne e.different) with l | l
  · exact h.local_order walk e ma mb l d f
  have rev := h.local_order walk e.reverse mb ma l f d
  have diff := wall_diff s e.different d f
  have diff' : atRank r d a ≠ atRank r f b :=
    fun eq => e.different (congrArg Prod.snd (h.inj (Fin.ext eq)))
  omega

theorem outside (h : Grown s A age r) (ma : A a) (mb : A b) (mc : A c)
    (ac : age a < age c) (bc : age b < age c) (d f l : Bool) :
    ¬ BetweenWalls (atRank r d a) (atRank r f b) (atRank r l c) := by
  simp only [BetweenWalls,h.cmp ma mc ac,h.cmp mb mc bc,h.rev ma mc ac,h.rev mb mc bc]
  rintro (⟨p,q⟩ | ⟨p,q⟩) <;> exact q p

theorem fits (h : Grown s A age r) (walk : Outward s A x age)
    (cut : WordCut i x y A) : PieceFits first A i x r := by
  refine ⟨h.ord,?_,?_,?_,?_⟩
  · intro a b ma mb ne
    rcases lt_or_gt_of_ne (walk.inj.ne ne) with l | l
    · exact h.lam ma mb l
    · exact LaminarTunnels.symm (h.lam mb ma l)
  · intro k ma mb
    have e : Ends k k.castSucc k.succ := .inl ⟨rfl,rfl⟩
    exact step_of_same (h.both walk e ma mb) (h.both walk e.reverse mb ma)
  · intro k ne page ma d f
    have e : Ends k k.castSucc k.succ := .inl ⟨rfl,rfl⟩
    have mb := (cut.same e ne).mp ma
    have ax : k.castSucc ≠ x := fun eq => ne (cut.step.reverse.unique page.symm (.inl eq.symm))
    have bx : k.succ ≠ x := fun eq => ne (cut.step.reverse.unique page.symm (.inr eq.symm))
    exact h.outside ma mb cut.left (lt_of_le_of_ne (walk.last ma) (walk.inj.ne ax))
      (lt_of_le_of_ne (walk.last mb) (walk.inj.ne bx)) _ _ _
  · intro k j ne page ma mb mu mv d f
    obtain ⟨au,av,bu,bv⟩ := separated_cuts ne page
    have xy := walk.adj (k := k) (.inl ⟨rfl,rfl⟩) ma mb
    have pq := walk.adj (k := j) (.inl ⟨rfl,rfl⟩) mu mv
    have na := walk.inj.ne au
    have nb := walk.inj.ne av
    have nc := walk.inj.ne bu
    have nd := walk.inj.ne bv
    by_cases lt : age k.castSucc < age j.castSucc
    · exact iff_of_false (h.outside ma mb mu lt (by omega) _ _ _)
        (h.outside ma mb mv (by omega) (by omega) _ _ _)
    have ua : age j.castSucc < age k.castSucc := by omega
    have ub : age j.castSucc < age k.succ := by omega
    have va : age j.succ < age k.castSucc := by omega
    have vb : age j.succ < age k.succ := by omega
    simp only [BetweenWalls,h.cmp mu ma ua,h.rev mu ma ua,h.cmp mu mb ub,h.rev mu mb ub,
      h.cmp mv ma va,h.rev mv ma va,h.cmp mv mb vb,h.rev mv mb vb]

theorem empty (h : Grown s A age z.wallRank) (walk : Outward s A x age)
    (e : Ends j a b) (ray : (w.get j).switchWalls = true)
    (ma : A a) (mb : A b) (lt : age a < age b) (mc : A c) : ¬ Inner z c b := by
  intro cb
  have ne : c ≠ b := fun eq => (depth_lt cb).ne (congrArg (depth z) eq.symm)
  rcases lt_or_gt_of_ne (walk.inj.ne ne) with l | l
  · have low := (h.rev mc mb l false false).mp cb.1
    have high := (h.cmp mc mb l true true).mp cb.2
    exact (e.ray_apart ray z).1 (.inr ⟨(h.rev ma mb lt false false).mpr low,
      (h.cmp ma mb lt true true).mpr high⟩)
  · exact h.apart mb mc l cb

theorem no_split (h : Grown s A age z.wallRank) (walk : Outward s A x age)
    (sp : Split z k j) (ma : A k.castSucc) (mb : A k.succ)
    (mu : A j.castSucc) (mv : A j.succ) : False := by
  have e : Ends j j.castSucc j.succ := .inl ⟨rfl,rfl⟩
  rcases lt_or_gt_of_ne (walk.inj.ne e.different) with l | l
  · exact (sp.one_in e.reverse).elim (h.empty walk e sp.2.1 mu mv l ma)
      (h.empty walk e sp.2.1 mu mv l mb)
  · exact (sp.one_in e).elim (h.empty walk e.reverse sp.2.1 mv mu l ma)
      (h.empty walk e.reverse sp.2.1 mv mu l mb)

end Grown

theorem Outward.compact (walk : Outward s A x age) (cut : WordCut i x y A)
    (term : TerminalRay s i) : ∃ z : TunnelWallOrder first w.get, CompactPiece s z A y := by
  obtain ⟨r,h,growth⟩ := grow_exists s A (slot s x y) age
  obtain ⟨z,eq⟩ := h.layout cut term (growth.fits walk cut)
  subst r
  exact ⟨z,h.compact cut fun _ _ sp ma mb mu mv =>
    (growth.no_split walk sp ma mb mu mv).elim⟩

end MapFolding.RayDiagram.Sweep.Packed
