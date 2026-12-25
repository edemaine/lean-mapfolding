import MapFolding.PackedChildSeries

/-! Barrier lemma for child-crossing forks at a forest root `g`.

1. Between any `DeepFork` child-crossing `j` and any linear child-crossing `i`
   at a root `g` in a `FewestSplits` stack, there must lie a non-deepest
   child-crossing fork `m` (`CrossChild s g m ∧ ¬ LinearBelow s m ∧ ¬ DeepFork s m`).
2. Consequently, any child-crossing fork at `g` forces a nested pair of
   child-crossing forks (`Split s k m` with both `CrossChild s g` and
   `¬ LinearBelow`).
3. In particular, if every child-crossing fork at `g` is a `DeepFork`, then no
   child-crossing at `g` can fork (`∀ j, CrossChild s g j → LinearBelow s j`). -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k m : Fin w.length} {r : Column w → Column w} {g : Column w}

/-- Rightward barrier: between a `DeepFork` child-crossing `j` and a linear
child-crossing `i` (`j < i`) at root `g`, there lies a non-deepest
child-crossing fork `m`. -/
theorem DeepFork.nondeep_fork_between_right (fork : DeepFork s j) (F : Forest s r)
    (rg : r g = g) (minim : FewestSplits s)
    (hj : CrossChild s g j) (hi : CrossChild s g i) (lin : LinearBelow s i)
    (lt : j.val < i.val) :
    ∃ m : Fin w.length, CrossChild s g m ∧ ¬ LinearBelow s m ∧ ¬ DeepFork s m ∧
      j.val < m.val ∧ m.val < i.val := by
  classical
  let S : Finset (Fin w.length) :=
    Finset.univ.filter fun a => j.val ≤ a.val ∧ a.val < i.val ∧ CrossChild s g a ∧ DeepFork s a
  have hSne : S.Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, lt, hj, fork⟩⟩
  let a : Fin w.length := S.max' hSne
  have haMem := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hja : j.val ≤ a.val := haMem.1
  have hai : a.val < i.val := haMem.2.1
  have haCC : CrossChild s g a := haMem.2.2.1
  have haDeep : DeepFork s a := haMem.2.2.2
  let T : Finset (Fin w.length) :=
    Finset.univ.filter fun m => a.val < m.val ∧ m.val ≤ i.val ∧ CrossChild s g m
  have hTne : T.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai, le_rfl, hi⟩⟩
  let m : Fin w.length := T.min' hTne
  have hmMem := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
  have ham : a.val < m.val := hmMem.1
  have hmi : m.val ≤ i.val := hmMem.2.1
  have hmCC : CrossChild s g m := hmMem.2.2
  have hconsec : ∀ c : Fin w.length, a.val < c.val → c.val < m.val → ¬ CrossChild s g c := by
    intro c hac hcm hcc
    have hcT : c ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, le_of_lt (lt_of_lt_of_le hcm hmi), hcc⟩
    exact Nat.not_lt_of_ge (Finset.min'_le T c hcT) hcm
  have hnlm : ¬ LinearBelow s m := haDeep.not_linearBelow_next_right F rg minim haCC hmCC ham hconsec
  have hlt_i : m.val < i.val := lt_of_le_of_ne hmi fun eq => hnlm (Fin.ext eq ▸ lin)
  have hndm : ¬ DeepFork s m := by
    intro hdm
    have hmS : m ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_le_of_lt hja ham), hlt_i, hmCC, hdm⟩
    exact Nat.not_lt_of_ge (Finset.le_max' S m hmS) ham
  exact ⟨m, hmCC, hnlm, hndm, lt_of_le_of_lt hja ham, hlt_i⟩

/-- Leftward barrier: between a linear child-crossing `i` and a `DeepFork`
child-crossing `j` (`i < j`) at root `g`, there lies a non-deepest
child-crossing fork `m`. -/
theorem DeepFork.nondeep_fork_between_left (fork : DeepFork s j) (F : Forest s r)
    (rg : r g = g) (minim : FewestSplits s)
    (hi : CrossChild s g i) (hj : CrossChild s g j) (lin : LinearBelow s i)
    (lt : i.val < j.val) :
    ∃ m : Fin w.length, CrossChild s g m ∧ ¬ LinearBelow s m ∧ ¬ DeepFork s m ∧
      i.val < m.val ∧ m.val < j.val := by
  classical
  let S : Finset (Fin w.length) :=
    Finset.univ.filter fun a => i.val < a.val ∧ a.val ≤ j.val ∧ CrossChild s g a ∧ DeepFork s a
  have hSne : S.Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt, le_rfl, hj, fork⟩⟩
  let a : Fin w.length := S.min' hSne
  have haMem := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hia : i.val < a.val := haMem.1
  have haj : a.val ≤ j.val := haMem.2.1
  have haCC : CrossChild s g a := haMem.2.2.1
  have haDeep : DeepFork s a := haMem.2.2.2
  let T : Finset (Fin w.length) :=
    Finset.univ.filter fun m => i.val ≤ m.val ∧ m.val < a.val ∧ CrossChild s g m
  have hTne : T.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hia, hi⟩⟩
  let m : Fin w.length := T.max' hTne
  have hmMem := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
  have him : i.val ≤ m.val := hmMem.1
  have hma : m.val < a.val := hmMem.2.1
  have hmCC : CrossChild s g m := hmMem.2.2
  have hconsec : ∀ c : Fin w.length, m.val < c.val → c.val < a.val → ¬ CrossChild s g c := by
    intro c hmc hca hcc
    have hcT : c ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_le_of_lt him hmc), hca, hcc⟩
    exact Nat.not_lt_of_ge (Finset.le_max' T c hcT) hmc
  have hnlm : ¬ LinearBelow s m := haDeep.not_linearBelow_next_left F rg minim hmCC haCC hma hconsec
  have hgt_i : i.val < m.val := lt_of_le_of_ne him fun eq => hnlm (Fin.ext eq.symm ▸ lin)
  have hndm : ¬ DeepFork s m := by
    intro hdm
    have hmS : m ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_i, le_of_lt (lt_of_lt_of_le hma haj), hmCC, hdm⟩
    exact Nat.not_lt_of_ge (Finset.min'_le S m hmS) hma
  exact ⟨m, hmCC, hnlm, hndm, hgt_i, lt_of_lt_of_le hma haj⟩

/-- Symmetric barrier: between any `DeepFork` child-crossing `j` and any linear
child-crossing `i` at root `g`, there lies a non-deepest child-crossing fork `m`. -/
theorem DeepFork.nondeep_fork_between (fork : DeepFork s j) (F : Forest s r)
    (rg : r g = g) (minim : FewestSplits s)
    (hj : CrossChild s g j) (hi : CrossChild s g i) (lin : LinearBelow s i) :
    ∃ m : Fin w.length, CrossChild s g m ∧ ¬ LinearBelow s m ∧ ¬ DeepFork s m ∧
      min j.val i.val < m.val ∧ m.val < max j.val i.val := by
  have hne : j ≠ i := fun eq => fork.fork (eq ▸ lin)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with lt | lt
  · obtain ⟨m, hm, hnl, hnd, h1, h2⟩ := fork.nondeep_fork_between_right F rg minim hj hi lin lt
    exact ⟨m, hm, hnl, hnd, by rwa [min_eq_left (le_of_lt lt)], by rwa [max_eq_right (le_of_lt lt)]⟩
  · obtain ⟨m, hm, hnl, hnd, h1, h2⟩ := fork.nondeep_fork_between_left F rg minim hi hj lin lt
    exact ⟨m, hm, hnl, hnd, by rwa [min_eq_right (le_of_lt lt)], by rwa [max_eq_left (le_of_lt lt)]⟩

private theorem nested_fork_of_nondeep (hm : CrossChild s g m)
    (hnl : ¬ LinearBelow s m) (hnd : ¬ DeepFork s m) :
    ∃ k : Fin w.length, CrossChild s g k ∧ Split s k m ∧ ¬ LinearBelow s k := by
  have hex : ∃ k : Fin w.length, Split s k m ∧ ¬ LinearBelow s k := by
    by_contra no
    exact hnd ⟨hnl, fun k km => by_contra fun nlk => no ⟨k, km, nlk⟩⟩
  obtain ⟨k, km, nlk⟩ := hex
  exact ⟨k, hm.of_split km, km, nlk⟩

/-- Any child-crossing fork at a forest root `g` forces a nested pair of
child-crossing forks at `g`. -/
theorem exists_nested_crossChild_fork (F : Forest s r) (rg : r g = g)
    (minim : FewestSplits s) (hj : CrossChild s g j) (hnl : ¬ LinearBelow s j) :
    ∃ m k : Fin w.length, CrossChild s g m ∧ CrossChild s g k ∧
      Split s k m ∧ ¬ LinearBelow s m ∧ ¬ LinearBelow s k := by
  by_cases hdeep : DeepFork s j
  · obtain ⟨k0, k0j⟩ := hdeep.has_split
    obtain ⟨i, _, ij, ti⟩ := terminal_below k0j
    have hi : CrossChild s g i := hj.of_split ij
    have lin : LinearBelow s i := fun _ _ l => (ti.2 _ l).elim
    obtain ⟨m, hm, hnlm, hndm, _, _⟩ := hdeep.nondeep_fork_between F rg minim hj hi lin
    obtain ⟨k, hk, km, hnlk⟩ := nested_fork_of_nondeep hm hnlm hndm
    exact ⟨m, k, hm, hk, km, hnlm, hnlk⟩
  · obtain ⟨k, hk, kj, hnlk⟩ := nested_fork_of_nondeep hj hnl hdeep
    exact ⟨j, k, hj, hk, kj, hnl, hnlk⟩

/-- If every child-crossing fork at a forest root `g` is a `DeepFork`, then no
child-crossing at `g` can fork. -/
theorem crossChild_linearBelow_of_all_deep (F : Forest s r) (rg : r g = g)
    (minim : FewestSplits s)
    (allDeep : ∀ ⦃m : Fin w.length⦄, CrossChild s g m → ¬ LinearBelow s m → DeepFork s m) :
    ∀ ⦃j : Fin w.length⦄, CrossChild s g j → LinearBelow s j := by
  intro j hj
  by_contra hnl
  obtain ⟨m, k, hm, _, km, hnlm, hnlk⟩ := exists_nested_crossChild_fork F rg minim hj hnl
  exact hnlk ((allDeep hm hnlm).below km)

end MapFolding.RayDiagram.Sweep.Packed
