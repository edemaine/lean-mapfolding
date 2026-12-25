import MapFolding.PackedBandBranch

/-! Existence of split branching at deepest forks and below any non-linear ray:
1. `split_rank_lt`: strict increase of `depth s k.castSucc + depth s k.succ`
   along `Split s i j`.
2. `exists_splitChild_above`: every split descendant of `j` lies at or below an
   immediate `SplitChild` of `j`.
3. `DeepFork.splitBranch`: every `DeepFork s j` satisfies `SplitBranch s j`.
4. `exists_deepFork_below` and `exists_splitBranch_of_nonLinear`: every ray
   failing `LinearBelow s j` has a `DeepFork` (hence `SplitBranch`) at or below
   it. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k l : Fin w.length}

/-- Strict monotonicity of the combined endpoint depth along `Split`. -/
theorem split_rank_lt (sp : Split s i j) :
    depth s j.castSucc + depth s j.succ < depth s i.castSucc + depth s i.succ := by
  rcases sp.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Nat.add_lt_add (depth_lt h1) (depth_lt h2)
  · rw [Nat.add_comm (depth s j.castSucc)]
    exact Nat.add_lt_add (depth_lt h1) (depth_lt h2)

/-- Every split descendant `i` of `j` lies at or below an immediate split child
`c` of `j`. -/
theorem exists_splitChild_above (sp : Split s i j) :
    ∃ c : Fin w.length, SplitChild s c j ∧ (i = c ∨ Split s i c) := by
  classical
  let S : Finset (Fin w.length) :=
    Finset.univ.filter fun c => (i = c ∨ Split s i c) ∧ Split s c j
  have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl rfl, sp⟩⟩
  let rank (c : Fin w.length) : Nat := depth s c.castSucc + depth s c.succ
  obtain ⟨c, hcS, hmin⟩ := Finset.exists_min_image S rank hne
  obtain ⟨hic, hcj⟩ := (Finset.mem_filter.mp hcS).2
  refine ⟨c, ⟨hcj, ?_⟩, hic⟩
  intro k hck hkj
  have hik : Split s i k := hic.elim (fun eq => eq ▸ hck) (fun h => h.trans hck)
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hik, hkj⟩
  exact (hmin k hkS).not_gt (split_rank_lt hck)

/-- A branching ray cannot be linear below. -/
theorem SplitBranch.not_linearBelow (h : SplitBranch s j) : ¬ LinearBelow s j := by
  obtain ⟨k, l, hk, hl, hne⟩ := h
  intro lin
  rcases lin hk.1 hl.1 hne with hkl | hlk
  · exact hk.2 l hkl hl.1
  · exact hl.2 k hlk hk.1

/-- Every deepest fork branches into at least two distinct immediate split
children. -/
theorem DeepFork.splitBranch (fork : DeepFork s j) : SplitBranch s j := by
  have hex : ∃ a b : Fin w.length, Split s a j ∧ Split s b j ∧ a ≠ b ∧
      ¬ Split s a b ∧ ¬ Split s b a := by
    by_contra no
    apply fork.fork
    intro a b aj bj ne
    by_contra h
    exact no ⟨a, b, aj, bj, ne, fun h1 => h (.inl h1), fun h2 => h (.inr h2)⟩
  obtain ⟨a, b, aj, bj, hab, nab, nba⟩ := hex
  obtain ⟨k, hk, hak⟩ := exists_splitChild_above aj
  obtain ⟨l, hl, hbl⟩ := exists_splitChild_above bj
  refine ⟨k, l, hk, hl, ?_⟩
  rintro rfl
  rcases hak with rfl | hak <;> rcases hbl with rfl | hbl
  · exact hab rfl
  · exact nba hbl
  · exact nab hak
  · exact (fork.below hk.1 hak hbl hab).elim nab nba

/-- Any ray failing `LinearBelow` has a `DeepFork` at or below it in the split
order. -/
theorem exists_deepFork_below (h : ¬ LinearBelow s j) :
    ∃ k : Fin w.length, (k = j ∨ Split s k j) ∧ DeepFork s k := by
  classical
  let S : Finset (Fin w.length) :=
    Finset.univ.filter fun k => (k = j ∨ Split s k j) ∧ ¬ LinearBelow s k
  have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl rfl, h⟩⟩
  let rank (k : Fin w.length) : Nat := depth s k.castSucc + depth s k.succ
  obtain ⟨k, hkS, hmax⟩ := Finset.exists_max_image S rank hne
  obtain ⟨hkj, hnlk⟩ := (Finset.mem_filter.mp hkS).2
  refine ⟨k, hkj, ⟨hnlk, ?_⟩⟩
  intro m hmk
  by_contra hnlm
  have hmj : Split s m j := hkj.elim (fun eq => eq ▸ hmk) (fun h' => hmk.trans h')
  have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hmj, hnlm⟩
  exact (hmax m hmS).not_gt (split_rank_lt hmk)

/-- Any ray failing `LinearBelow` has a `SplitBranch` at or below it in the
split order. -/
theorem exists_splitBranch_of_nonLinear (h : ¬ LinearBelow s j) :
    ∃ k : Fin w.length, (k = j ∨ Split s k j) ∧ SplitBranch s k := by
  obtain ⟨k, hkj, hdeep⟩ := exists_deepFork_below h
  exact ⟨k, hkj, hdeep.splitBranch⟩

end MapFolding.RayDiagram.Sweep.Packed
