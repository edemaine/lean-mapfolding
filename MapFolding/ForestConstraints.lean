import MapFolding.TunnelForest

/-! Choosing the containment relation before ordering sibling branches.
In a connected set of required containments, a maximal tunnel must
contain every other tunnel in the set. This gives a recursive test for
required and forbidden strict containments. -/

namespace MapFolding.TunnelForest

variable {α : Type*} [DecidableEq α] {required forbidden : α → α → Prop}

/-- An undirected edge of the required containment graph on `s`. -/
def RequirementEdge (required : α → α → Prop) (s : Finset α) (a b : α) : Prop :=
  a ∈ s ∧ b ∈ s ∧ (required a b ∨ required b a)

/-- A nonempty set connected by required containments within the set. -/
def ConnectedRequirements (required : α → α → Prop) (s : Finset α) : Prop :=
  ∃ a ∈ s, ∀ b ∈ s, Relation.ReflTransGen (RequirementEdge required s) a b

/-- A root can contain the remaining tunnels, and has no required
strict container among them. -/
def AdmissibleRoot (required forbidden : α → α → Prop) (s : Finset α) (a : α) : Prop :=
  a ∈ s ∧ (∀ b ∈ s, ¬ required a b) ∧ ∀ b ∈ s, b ≠ a → ¬ forbidden b a

/-- The forest realizes the constraints on `s` and only relates
tunnels in `s`. -/
structure RealizesContainment (forest : TunnelForest α) (required forbidden : α → α → Prop)
    (s : Finset α) : Prop where
  support : ∀ {a b}, forest.inside a b → a ∈ s ∧ b ∈ s
  includes : ∀ {a b}, a ∈ s → b ∈ s → required a b → forest.inside a b
  excludes : ∀ {a b}, a ∈ s → b ∈ s → forbidden a b → ¬ forest.inside a b

namespace RealizesContainment

private theorem add_root {s : Finset α} {r : α} (root : AdmissibleRoot required forbidden s r)
    {forest : TunnelForest α} (old : forest.RealizesContainment required forbidden (s.erase r)) :
    ∃ extended : TunnelForest α, extended.RealizesContainment required forbidden s := by
  let extended : TunnelForest α := {
    inside := fun a b => forest.inside a b ∨ (a ∈ s.erase r ∧ b = r)
    irrefl := by
      intro a h
      rcases h with h | ⟨mem, rfl⟩
      · exact forest.irrefl a h
      · exact (Finset.mem_erase.mp mem).1 rfl
    trans := by
      intro a b c ab bc
      rcases ab with ab | ⟨h, rfl⟩
      · rcases bc with bc | ⟨_, eq⟩
        · exact Or.inl (forest.trans ab bc)
        · exact Or.inr ⟨(old.support ab).1, eq⟩
      · rcases bc with bc | ⟨mem, _⟩
        · exact ((Finset.mem_erase.mp (old.support bc).1).1 rfl).elim
        · exact ((Finset.mem_erase.mp mem).1 rfl).elim
    chain := by
      intro a b c ab ac
      rcases ab with ab | ⟨_, rfl⟩ <;> rcases ac with ac | ⟨_, rfl⟩
      · rcases forest.chain ab ac with eq | bc | cb
        · exact Or.inl eq
        · exact Or.inr (Or.inl (Or.inl bc))
        · exact Or.inr (Or.inr (Or.inl cb))
      · exact Or.inr (Or.inl (Or.inr ⟨(old.support ab).2, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(old.support ac).2, rfl⟩))
      · exact Or.inl rfl }
  refine ⟨extended, ⟨?_, ?_, ?_⟩⟩
  · intro a b ab
    rcases ab with ab | ⟨mem, rfl⟩
    · have ⟨ha, hb⟩ := old.support ab
      exact ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb⟩
    · exact ⟨Finset.mem_of_mem_erase mem, root.1⟩
  · intro a b ha hb ab
    by_cases ar : a = r
    · subst a
      exact (root.2.1 b hb ab).elim
    have aOld := Finset.mem_erase.mpr ⟨ar, ha⟩
    by_cases br : b = r
    · exact Or.inr ⟨aOld, br⟩
    · exact Or.inl (old.includes aOld (Finset.mem_erase.mpr ⟨br, hb⟩) ab)
  · intro a b ha hb excluded ab
    rcases ab with ab | ⟨mem, rfl⟩
    · exact old.excludes (old.support ab).1 (old.support ab).2 excluded ab
    · exact root.2.2 a ha (Finset.mem_erase.mp mem).1 excluded

private theorem disjoint_union {left right : Finset α}
    {L R : TunnelForest α} (hl : L.RealizesContainment required forbidden left)
    (hr : R.RealizesContainment required forbidden right) (disjoint : Disjoint left right)
    (noEdge : ∀ a ∈ left, ∀ b ∈ right, ¬ required a b ∧ ¬ required b a) :
    ∃ merged : TunnelForest α, merged.RealizesContainment required forbidden (left ∪ right) := by
  have apart {a} (ha : a ∈ left) (hb : a ∈ right) : False := Finset.disjoint_left.mp disjoint ha hb
  let merged : TunnelForest α := {
    inside := fun a b => L.inside a b ∨ R.inside a b
    irrefl := fun a h => h.elim (L.irrefl a) (R.irrefl a)
    trans := by
      intro a b c ab bc
      rcases ab with ab | ab <;> rcases bc with bc | bc
      · exact Or.inl (L.trans ab bc)
      · exact (apart (hl.support ab).2 (hr.support bc).1).elim
      · exact (apart (hl.support bc).1 (hr.support ab).2).elim
      · exact Or.inr (R.trans ab bc)
    chain := by
      intro a b c ab ac
      rcases ab with ab | ab <;> rcases ac with ac | ac
      · exact (L.chain ab ac).imp_right (Or.imp Or.inl Or.inl)
      · exact (apart (hl.support ab).1 (hr.support ac).1).elim
      · exact (apart (hl.support ac).1 (hr.support ab).1).elim
      · exact (R.chain ab ac).imp_right (Or.imp Or.inr Or.inr) }
  refine ⟨merged, ⟨?_, ?_, ?_⟩⟩
  · intro a b h
    rcases h with h | h
    · exact ⟨Finset.mem_union_left _ (hl.support h).1, Finset.mem_union_left _ (hl.support h).2⟩
    · exact ⟨Finset.mem_union_right _ (hr.support h).1, Finset.mem_union_right _ (hr.support h).2⟩
  · intro a b ha hb ab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact Or.inl (hl.includes ha hb ab)
    · exact ((noEdge a ha b hb).1 ab).elim
    · exact ((noEdge b hb a ha).2 ab).elim
    · exact Or.inr (hr.includes ha hb ab)
  · intro a b _ _ forbiddenAB h
    rcases h with h | h
    · exact hl.excludes (hl.support h).1 (hl.support h).2 forbiddenAB h
    · exact hr.excludes (hr.support h).1 (hr.support h).2 forbiddenAB h

end RealizesContainment

omit [DecidableEq α] in
private theorem requirement_path_symm {s : Finset α} {a b : α}
    (path : Relation.ReflTransGen (RequirementEdge required s) a b) :
    Relation.ReflTransGen (RequirementEdge required s) b a := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact .head ⟨step.2.1, step.1, step.2.2.symm⟩ ih

private theorem exists_admissible_root {s t : Finset α} (sub : t ⊆ s)
    {forest : TunnelForest α} (layout : forest.RealizesContainment required forbidden s)
    (connected : ConnectedRequirements required t) : ∃ a, AdmissibleRoot required forbidden t a := by
  classical
  let inside (a b : α) := a ∈ t ∧ b ∈ t ∧ forest.inside a b
  have acyclic : Relation.Acyclic inside :=
    ⟨fun a h => forest.inside_acyclic.irrefl a (Relation.TransGen.mono (fun _ _ h => h.2.2) a a h)⟩
  obtain ⟨rank, _, increasing⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_rank acyclic t (fun _ _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨a, aMem, paths⟩ := connected
  obtain ⟨r, rMem, maximal⟩ := Finset.exists_max_image t rank ⟨a, aMem⟩
  have withinRoot {b : α} (path : Relation.ReflTransGen (RequirementEdge required t) r b) :
      forest.Within b r := by
    induction path with
    | refl => exact forest.within_refl _
    | @tail b c _ edge ih =>
      obtain ⟨hb, hc, requiredEdge⟩ := edge
      rcases requiredEdge with bc | cb
      · have nest := layout.includes (sub hb) (sub hc) bc
        rcases forest.within_chain ih (Or.inr nest) with within | reverse
        · exact Or.inl (within.resolve_right (fun rc => (increasing _ _ ⟨rMem, hc, rc⟩).not_ge (maximal _ hc))).symm
        · exact reverse
      · exact forest.within_trans (Or.inr (layout.includes (sub hc) (sub hb) cb)) ih
  refine ⟨r, rMem, ?_, ?_⟩
  · intro b hb requiredRB
    exact (increasing r b ⟨rMem, hb, layout.includes (sub rMem) (sub hb) requiredRB⟩).not_ge (maximal b hb)
  · intro b hb ne forbiddenBR
    have path := (requirement_path_symm (paths r rMem)).trans (paths b hb)
    exact layout.excludes (sub hb) (sub rMem) forbiddenBR ((withinRoot path).resolve_left ne)

/-- Required and forbidden containments on a finite set admit a forest
exactly when every connected induced subset has an admissible root.
It suffices to remove any admissible root of a connected component and
then solve its remaining components independently. -/
theorem exists_forest_iff_admissible_roots (required forbidden : α → α → Prop) (s : Finset α) :
    (∃ forest : TunnelForest α, forest.RealizesContainment required forbidden s) ↔
      ∀ t ⊆ s, ConnectedRequirements required t → ∃ a, AdmissibleRoot required forbidden t a := by
  classical
  refine ⟨fun ⟨forest, layout⟩ _ sub connected => exists_admissible_root sub layout connected, ?_⟩
  induction s using (measure (fun s : Finset α => s.card)).wf.induction with
  | h s ih =>
    intro roots
    by_cases empty : s = ∅
    · subst s
      exact ⟨⟨fun _ _ => False, fun _ h => h, fun h _ => h, fun h _ => h.elim⟩,
        ⟨fun h => h.elim, fun h => (Finset.notMem_empty _ h).elim, fun _ _ _ h => h⟩⟩
    by_cases connected : ConnectedRequirements required s
    · obtain ⟨r, root⟩ := roots s Finset.Subset.rfl connected
      obtain ⟨forest, smaller⟩ := ih (s.erase r) (Finset.card_erase_lt_of_mem root.1)
        (fun t sub => roots t (sub.trans (Finset.erase_subset r s)))
      exact smaller.add_root root
    · obtain ⟨a, aMem⟩ := Finset.ne_empty_iff_nonempty.mp empty
      let component := s.filter fun b => Relation.ReflTransGen (RequirementEdge required s) a b
      have member {b : α} : b ∈ component ↔ b ∈ s ∧ Relation.ReflTransGen (RequirementEdge required s) a b :=
        Finset.mem_filter
      have sub : component ⊆ s := fun _ h => (member.mp h).1
      have proper : component ≠ s := by
        intro eq
        apply connected
        exact ⟨a, aMem, fun b hb => (member.mp (eq.symm ▸ hb)).2⟩
      let rest := s \ component
      have restSub : rest ⊆ s := Finset.sdiff_subset
      have less : component.card < s.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, proper⟩)
      have restLess : rest.card < s.card := by
        change (s \ component).card < s.card
        rw [Finset.card_sdiff_of_subset sub]
        have positive := Finset.card_pos.mpr ⟨a, member.mpr ⟨aMem, .refl⟩⟩
        have nonzero := Finset.card_pos.mpr ⟨a, aMem⟩
        omega
      have apart : Disjoint component rest := by
        exact Finset.disjoint_left.mpr (fun _ hb hr => (Finset.mem_sdiff.mp hr).2 hb)
      have noEdge (p) (hp : p ∈ component) (q) (hq : q ∈ rest) : ¬ required p q ∧ ¬ required q p := by
        have ⟨hpS, path⟩ := member.mp hp
        have ⟨hqS, outside⟩ := Finset.mem_sdiff.mp hq
        have impossible (step : RequirementEdge required s p q) : False :=
          outside (member.mpr ⟨hqS, path.tail step⟩)
        exact ⟨fun pq => impossible ⟨hpS, hqS, Or.inl pq⟩, fun qp => impossible ⟨hpS, hqS, Or.inr qp⟩⟩
      obtain ⟨left, hl⟩ := ih component less (fun t h => roots t (h.trans sub))
      obtain ⟨right, hr⟩ := ih rest restLess (fun t h => roots t (h.trans restSub))
      have union : component ∪ rest = s := Finset.union_sdiff_of_subset sub
      rw [← union]
      exact hl.disjoint_union hr apart noEdge

end MapFolding.TunnelForest
