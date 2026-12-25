import MapFolding.PackedBandTurn

/-! Consecutive child-crossing steps inside a forest root `g`.

`CrossChild s g j` records an internal step `j` of tunnel `g` whose two
endpoints lie strictly inside `g` in distinct child subtrees of `g`.
Every such step is a ray, and `CrossChild s g` is downward closed under `Split`.

In a `FewestSplits` stack with `F : Forest s r` and root `r g = g`, whenever
`j` is a `DeepFork` with `CrossChild s g j` and `i` is the next (or previous)
`CrossChild s g` step in word order:
1. The word stays inside the child `c` of `g` entered at `j` throughout the
   entire visit between `j` and `i` (never leaving `c` or `g` early).
2. `i` itself is the exit of `c`, satisfying `¬ LinearBelow s i` and
   `¬ Split s i j`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k m : Fin w.length} {r : Column w → Column w}
    {a b c c1 c2 cx cy g u v x y : Column w}

/-- An internal step `j` of tunnel `g` whose endpoints lie strictly inside `g`
in distinct child subtrees of `g`. -/
def CrossChild (s : TunnelWallOrder first w.get) (g : Column w) (j : Fin w.length) : Prop :=
  Inner s j.castSucc g ∧ Inner s j.succ g ∧
  ∃ c : Column w, ChildOf s c g ∧ Under s j.castSucc c ∧ ¬ Under s j.succ c

/-- A column can lie under at most one child of `g`. -/
theorem ChildOf.unique (h1 : ChildOf s c1 g) (h2 : ChildOf s c2 g)
    (a1 : Under s a c1) (a2 : Under s a c2) : c1 = c2 := by
  rcases a1.compare a2 with le | le
  · rcases le with rfl | lt
    · rfl
    · exact (h1.2 c2 lt h2.1).elim
  · rcases le with rfl | lt
    · rfl
    · exact (h2.2 c1 lt h1.1).elim

namespace CrossChild

/-- Symmetric constructor for `CrossChild` from either orientation `Ends j x y`. -/
theorem of_ends (ej : Ends j x y) (xg : Inner s x g) (yg : Inner s y g)
    (hc : ChildOf s c g) (xc : Under s x c) (nyc : ¬ Under s y c) :
    CrossChild s g j := by
  rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨xg, yg, c, hc, xc, nyc⟩
  · obtain ⟨c', hc', hyc'⟩ := child_above yg
    refine ⟨yg, xg, c', hc', hyc', fun hxc' => ?_⟩
    have heq : c' = c := hc'.unique hc hxc' xc
    exact nyc (heq ▸ hyc')

theorem ends_inner (h : CrossChild s g j) (ej : Ends j x y) :
    Inner s x g ∧ Inner s y g := by
  rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.2.1, h.1⟩

/-- Symmetric two-child decomposition of `CrossChild s g j` for `Ends j x y`. -/
theorem children (h : CrossChild s g j) (ej : Ends j x y) :
    ∃ cx cy : Column w,
      ChildOf s cx g ∧ ChildOf s cy g ∧ cx ≠ cy ∧
      Under s x cx ∧ Under s y cy ∧ ¬ Under s x cy ∧ ¬ Under s y cx := by
  have ⟨xg, yg⟩ := h.ends_inner ej
  obtain ⟨c, hc, h1c, h2c⟩ := h.2.2
  obtain ⟨cx, hcx, hxcx⟩ := child_above xg
  obtain ⟨cy, hcy, hycy⟩ := child_above yg
  have hne : cx ≠ cy := by
    intro eq
    subst eq
    rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2c ((hcx.unique hc hxcx h1c) ▸ hycy)
    · exact h2c ((hcx.unique hc hycy h1c) ▸ hxcx)
  refine ⟨cx, cy, hcx, hcy, hne, hxcx, hycy,
    fun hxcy => hne (hcx.unique hcy hxcx hxcy),
    fun hycx => hne (hcy.unique hcx hycy hycx).symm⟩

theorem not_both_under (h : CrossChild s g j) (hc : ChildOf s c g) :
    ¬ (Under s j.castSucc c ∧ Under s j.succ c) := by
  rintro ⟨h1, h2⟩
  obtain ⟨c0, hc0, h10, h20⟩ := h.2.2
  exact h20 ((hc.unique hc0 h1 h10) ▸ h2)

theorem separate (h : CrossChild s g j) (ej : Ends j x y) : Separate s x y := by
  obtain ⟨cx, cy, hcx, _, _, hxcx, hycy, _, hnycx⟩ := h.children ej
  have ⟨_, yg⟩ := h.ends_inner ej
  exact ((hcx.apart yg hnycx).sub (.inl rfl) hxcx).symm

/-- Every child-crossing step is a ray. -/
theorem ray (h : CrossChild s g j) : (w.get j).switchWalls = true :=
  Ends.is_ray (.inl ⟨rfl, rfl⟩) (h.separate (.inl ⟨rfl, rfl⟩))

/-- Split stability: every split descendant of a `CrossChild s g` ray is also
a `CrossChild s g` ray. -/
theorem of_split (h : CrossChild s g j) (sp : Split s k j) : CrossChild s g k := by
  obtain ⟨cx, cy, hcx, hcy, hne, hxcx, hycy, _, _⟩ := h.children (.inl ⟨rfl, rfl⟩)
  rcases sp.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu1 : Under s k.castSucc cx := Under.trans (.inr h1) hxcx
    have hu2 : Under s k.succ cy := Under.trans (.inr h2) hycy
    exact ⟨hu1.inner hcx.1, hu2.inner hcy.1, cx, hcx, hu1,
      fun h2x => hne (hcx.unique hcy h2x hu2)⟩
  · have hu1 : Under s k.castSucc cy := Under.trans (.inr h1) hycy
    have hu2 : Under s k.succ cx := Under.trans (.inr h2) hxcx
    exact ⟨hu1.inner hcy.1, hu2.inner hcx.1, cy, hcy, hu1,
      fun h2y => hne (hcx.unique hcy hu2 h2y)⟩

/-- Oriented split stability: endpoints strictly inside `x, y` inherit the same
child pair `cx, cy`. -/
theorem split_children (ax : Inner s a x) (by' : Inner s b y)
    (xcx : Under s x cx) (ycy : Under s y cy) :
    Under s a cx ∧ Under s b cy :=
  ⟨Under.trans (.inr ax) xcx, Under.trans (.inr by') ycy⟩

end CrossChild

/-- Any non-linear ray has at least one split descendant. -/
theorem not_linearBelow_has_split (h : ¬ LinearBelow s j) : ∃ k, Split s k j := by
  by_contra no
  exact h fun k _ kj => (no ⟨k, kj⟩).elim

/-- In a `FewestSplits` stack, both endpoints of a branching ray (`¬ LinearBelow`)
share the same forest root. -/
theorem common_root_of_not_linearBelow (F : Forest s r) (minim : FewestSplits s)
    (h : ¬ LinearBelow s j) : r j.castSucc = r j.succ := by
  obtain ⟨k, kj⟩ := not_linearBelow_has_split h
  by_contra cr
  exact F.crossing_unspanned minim cr ⟨k, j, kj, by unfold Straddles; omega⟩

/-- A branching ray leaving a child `c` of a forest root `g` must land strictly
inside `g`, and therefore satisfies `CrossChild s g m`. -/
theorem CrossChild.of_root_fork_exit (F : Forest s r) (rg : r g = g)
    (minim : FewestSplits s) (em : Ends m v u)
    (hray : (w.get m).switchWalls = true) (hfork : ¬ LinearBelow s m)
    (hc : ChildOf s c g) (vc : Under s v c) (nuc : ¬ Under s u c) :
    CrossChild s g m := by
  have hvg : Inner s v g := vc.inner hc.1
  have hrv : r v = g := (F.same (.inr hvg)).trans rg
  have hrootEq : r v = r u := by
    have hcr := common_root_of_not_linearBelow F minim hfork
    rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcr
    · exact hcr.symm
  have hug_under : Under s u g := by
    have hu := F.under u
    rw [← hrootEq, hrv] at hu
    exact hu
  have hsep : Separate s v u := em.ray_apart hray s
  have hug : Inner s u g :=
    hug_under.resolve_left fun eq => hsep.1 (.inr (eq ▸ hvg))
  exact CrossChild.of_ends em hvg hug hc vc nuc

/-- Rightward consecutive child-crossing theorem: inside a forest root `g`,
if `j` is a `DeepFork` with `CrossChild s g j` and `i > j` is the next
`CrossChild s g` step in word order, then `i` is itself a branching ray
(`¬ LinearBelow s i`) not splitting across `j`, and the word remains inside the
child `c` of `g` entered at `j.succ` throughout `InVisit j i`. -/
theorem DeepFork.next_crossChild_right (fork : DeepFork s j) (F : Forest s r)
    (rg : r g = g) (minim : FewestSplits s)
    (hj : CrossChild s g j) (hi : CrossChild s g i) (lt : j.val < i.val)
    (consec : ∀ m : Fin w.length, j.val < m.val → m.val < i.val → ¬ CrossChild s g m) :
    ¬ LinearBelow s i ∧ ¬ Split s i j ∧
      ∀ ⦃c : Column w⦄, ChildOf s c g → Under s j.succ c →
        BandPair (fun a => Under s a c) j i j.succ i.castSucc ∧
        ∀ ⦃a : Column w⦄, InVisit j i a → Under s a c := by
  classical
  have hstep : ∀ ⦃c : Column w⦄, ChildOf s c g → Under s j.succ c →
      ¬ LinearBelow s i ∧ ¬ Split s i j ∧
        BandPair (fun a => Under s a c) j i j.succ i.castSucc ∧
        ∀ ⦃a : Column w⦄, InVisit j i a → Under s a c := by
    intro c hc hyc
    have hnxc : ¬ Under s j.castSucc c := fun h1 => hj.not_both_under hc ⟨h1, hyc⟩
    have hry : r j.succ = g := (F.same (.inr hj.2.1)).trans rg
    let S : Finset (Column w) :=
      Finset.univ.filter fun a => j.succ.val ≤ a.val ∧ a.val ≤ i.succ.val ∧ ¬ Under s a c
    have hne : S.Nonempty := by
      by_cases h1 : Under s i.castSucc c
      · have h2 : ¬ Under s i.succ c := fun h2 => hi.not_both_under hc ⟨h1, h2⟩
        exact ⟨i.succ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp only [Fin.val_succ]; omega, le_rfl, h2⟩⟩
      · exact ⟨i.castSucc, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp only [Fin.val_succ, Fin.val_castSucc]; omega,
           by simp only [Fin.val_succ, Fin.val_castSucc]; omega, h1⟩⟩
    let u : Column w := S.min' hne
    have huMem : u ∈ S := Finset.min'_mem S hne
    have huLo : j.succ.val ≤ u.val := (Finset.mem_filter.mp huMem).2.1
    have huHi : u.val ≤ i.succ.val := (Finset.mem_filter.mp huMem).2.2.1
    have hnu : ¬ Under s u c := (Finset.mem_filter.mp huMem).2.2.2
    have huGt : j.succ.val < u.val := by
      refine lt_of_le_of_ne huLo ?_
      intro eq
      exact hnu (Fin.ext eq ▸ hyc)
    have hmin : ∀ a : Column w, j.succ.val ≤ a.val → a.val < u.val → Under s a c := by
      intro a hlo hhi
      by_contra hna
      have haMem : a ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlo, le_of_lt (lt_of_lt_of_le hhi huHi), hna⟩
      exact Nat.not_lt_of_ge (Finset.min'_le S a haMem) hhi
    let m : Fin w.length := ⟨u.val - 1, by have := u.isLt; omega⟩
    have hum : m.succ = u := Fin.ext (by simp only [m, Fin.val_succ]; omega)
    have hjm : j.val < m.val := by simp only [m, Fin.val_succ] at huGt ⊢; omega
    have hmi : m.val ≤ i.val := by simp only [m, Fin.val_succ] at huHi ⊢; omega
    have hmc : Under s m.castSucc c :=
      hmin m.castSucc (by simp only [m, Fin.val_succ, Fin.val_castSucc] at huGt ⊢; omega)
        (by simp only [m, Fin.val_castSucc, Fin.val_succ] at huGt ⊢; omega)
    have hnmc : ¬ Under s m.succ c := hum ▸ hnu
    have hseg : InRegionSegment (fun a => Under s a c) j.succ m.castSucc := by
      intro a hlo hhi
      exact hmin a (by simp only [Fin.val_succ, Fin.val_castSucc] at hlo ⊢; omega)
        (by simp only [m, Fin.val_succ, Fin.val_castSucc] at hhi huGt ⊢; omega)
    have hpair : BandPair (fun a => Under s a c) j m j.succ m.castSucc :=
      ⟨⟨hyc, j.castSucc, .inr ⟨rfl, rfl⟩, hnxc⟩,
       ⟨hmc, m.succ, .inl ⟨rfl, rfl⟩, hnmc⟩,
       Fin.ne_of_lt hjm, hseg⟩
    have hc' : ChildOf s c (r j.succ) := hry.symm ▸ hc
    obtain ⟨hrayM, hforkM, hnsM⟩ := fork.root_child_next minim (.inl ⟨rfl, rfl⟩) F hc' hpair
    have hmeq : m = i := by
      by_contra hneM
      have hmlti : m.val < i.val := lt_of_le_of_ne hmi (Fin.val_ne_of_ne hneM)
      have hccm : CrossChild s g m :=
        CrossChild.of_root_fork_exit F rg minim (.inl ⟨rfl, rfl⟩) hrayM hforkM hc hmc hnmc
      exact consec m hjm hmlti hccm
    rw [hmeq] at hforkM hnsM hpair hseg
    refine ⟨hforkM, hnsM, hpair, fun a ha => hseg a ?_ ?_⟩
    · have := ha.1; simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega
    · have := ha.2; simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega
  obtain ⟨_, cy, _, hcy, _, _, hycy, _, _⟩ := hj.children (.inl ⟨rfl, rfl⟩)
  obtain ⟨hforkI, hnsI, _, _⟩ := hstep hcy hycy
  exact ⟨hforkI, hnsI, fun _ hc hyc => (hstep hc hyc).2.2⟩

/-- Leftward mirror of `DeepFork.next_crossChild_right`: inside a forest root `g`,
if `j` is a `DeepFork` with `CrossChild s g j` and `i < j` is the previous
`CrossChild s g` step in word order, then `i` satisfies `¬ LinearBelow s i` and
`¬ Split s i j`, and the word remains inside the child `c` of `g` entered at
`j.castSucc` throughout `InVisit i j`. -/
theorem DeepFork.next_crossChild_left (fork : DeepFork s j) (F : Forest s r)
    (rg : r g = g) (minim : FewestSplits s)
    (hi : CrossChild s g i) (hj : CrossChild s g j) (lt : i.val < j.val)
    (consec : ∀ m : Fin w.length, i.val < m.val → m.val < j.val → ¬ CrossChild s g m) :
    ¬ LinearBelow s i ∧ ¬ Split s i j ∧
      ∀ ⦃c : Column w⦄, ChildOf s c g → Under s j.castSucc c →
        BandPair (fun a => Under s a c) j i j.castSucc i.succ ∧
        ∀ ⦃a : Column w⦄, InVisit i j a → Under s a c := by
  classical
  have hstep : ∀ ⦃c : Column w⦄, ChildOf s c g → Under s j.castSucc c →
      ¬ LinearBelow s i ∧ ¬ Split s i j ∧
        BandPair (fun a => Under s a c) j i j.castSucc i.succ ∧
        ∀ ⦃a : Column w⦄, InVisit i j a → Under s a c := by
    intro c hc hyc
    have hnxc : ¬ Under s j.succ c := fun h2 => hj.not_both_under hc ⟨hyc, h2⟩
    have hry : r j.castSucc = g := (F.same (.inr hj.1)).trans rg
    let S : Finset (Column w) :=
      Finset.univ.filter fun a => i.castSucc.val ≤ a.val ∧ a.val ≤ j.castSucc.val ∧ ¬ Under s a c
    have hne : S.Nonempty := by
      by_cases h2 : Under s i.succ c
      · have h1 : ¬ Under s i.castSucc c := fun h1 => hi.not_both_under hc ⟨h1, h2⟩
        exact ⟨i.castSucc, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_rfl, by simp only [Fin.val_castSucc]; omega, h1⟩⟩
      · exact ⟨i.succ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp only [Fin.val_succ, Fin.val_castSucc]; omega,
           by simp only [Fin.val_succ, Fin.val_castSucc]; omega, h2⟩⟩
    let u : Column w := S.max' hne
    have huMem : u ∈ S := Finset.max'_mem S hne
    have huLo : i.castSucc.val ≤ u.val := (Finset.mem_filter.mp huMem).2.1
    have huHi : u.val ≤ j.castSucc.val := (Finset.mem_filter.mp huMem).2.2.1
    have hnu : ¬ Under s u c := (Finset.mem_filter.mp huMem).2.2.2
    have huLt : u.val < j.castSucc.val := by
      refine lt_of_le_of_ne huHi ?_
      intro eq
      exact hnu (Fin.ext eq ▸ hyc)
    have hmax : ∀ a : Column w, u.val < a.val → a.val ≤ j.castSucc.val → Under s a c := by
      intro a hlo hhi
      by_contra hna
      have haMem : a ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_of_lt (lt_of_le_of_lt huLo hlo), hhi, hna⟩
      exact Nat.not_lt_of_ge (Finset.le_max' S a haMem) hlo
    let m : Fin w.length := ⟨u.val, by have := j.isLt; simp only [Fin.val_castSucc] at huLt; omega⟩
    have hum : m.castSucc = u := Fin.ext rfl
    have him : i.val ≤ m.val := by simp only [m, Fin.val_castSucc] at huLo ⊢; exact huLo
    have hmj : m.val < j.val := by simp only [m, Fin.val_castSucc] at huLt ⊢; exact huLt
    have hmc : Under s m.succ c :=
      hmax m.succ (by simp only [m, Fin.val_succ]; omega)
        (by simp only [m, Fin.val_succ, Fin.val_castSucc] at huLt ⊢; omega)
    have hnmc : ¬ Under s m.castSucc c := hum ▸ hnu
    have hseg : InRegionSegment (fun a => Under s a c) j.castSucc m.succ := by
      intro a hlo hhi
      exact hmax a (by simp only [m, Fin.val_succ, Fin.val_castSucc] at hlo huLt ⊢; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc] at hhi ⊢; omega)
    have hpair : BandPair (fun a => Under s a c) j m j.castSucc m.succ :=
      ⟨⟨hyc, j.succ, .inl ⟨rfl, rfl⟩, hnxc⟩,
       ⟨hmc, m.castSucc, .inr ⟨rfl, rfl⟩, hnmc⟩,
       Fin.ne_of_gt hmj, hseg⟩
    have hc' : ChildOf s c (r j.castSucc) := hry.symm ▸ hc
    obtain ⟨hrayM, hforkM, hnsM⟩ := fork.root_child_next minim (.inr ⟨rfl, rfl⟩) F hc' hpair
    have hmeq : m = i := by
      by_contra hneM
      have himlt : i.val < m.val := lt_of_le_of_ne him (Fin.val_ne_of_ne hneM).symm
      have hccm : CrossChild s g m :=
        CrossChild.of_root_fork_exit F rg minim (.inr ⟨rfl, rfl⟩) hrayM hforkM hc hmc hnmc
      exact consec m himlt hmj hccm
    rw [hmeq] at hforkM hnsM hpair hseg
    refine ⟨hforkM, hnsM, hpair, fun a ha => hseg a ?_ ?_⟩
    · have := ha.1; simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega
    · have := ha.2; simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega
  obtain ⟨cx, _, hcx, _, _, hxcx, _, _, _⟩ := hj.children (.inl ⟨rfl, rfl⟩)
  obtain ⟨hforkI, hnsI, _, _⟩ := hstep hcx hxcx
  exact ⟨hforkI, hnsI, fun _ hc hyc => (hstep hc hyc).2.2⟩

theorem DeepFork.not_linearBelow_next_right (fork : DeepFork s j) (F : Forest s r)
    (rg : r g = g) (minim : FewestSplits s)
    (hj : CrossChild s g j) (hi : CrossChild s g i) (lt : j.val < i.val)
    (consec : ∀ m : Fin w.length, j.val < m.val → m.val < i.val → ¬ CrossChild s g m) :
    ¬ LinearBelow s i :=
  (fork.next_crossChild_right F rg minim hj hi lt consec).1

theorem DeepFork.not_linearBelow_next_left (fork : DeepFork s j) (F : Forest s r)
    (rg : r g = g) (minim : FewestSplits s)
    (hi : CrossChild s g i) (hj : CrossChild s g j) (lt : i.val < j.val)
    (consec : ∀ m : Fin w.length, i.val < m.val → m.val < j.val → ¬ CrossChild s g m) :
    ¬ LinearBelow s i :=
  (fork.next_crossChild_left F rg minim hi hj lt consec).1

end MapFolding.RayDiagram.Sweep.Packed
