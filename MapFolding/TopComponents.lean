import MapFolding.DiagramTunnels

/-! The maximal overlap components of a checked ray diagram form an
interval order along the horizontal axis. A junction that moves between
components uses two consecutive components of this order. -/

namespace MapFolding.RayDiagram.Segment

variable {runs : List Run}

/-- A maximal component has no strict container. -/
def IsTop (a : Segment runs) : Prop := ∀ b, a.Within b → a = b

abbrev TopComponent (runs : List Run) := {a : Segment runs // a.IsTop}

private theorem exists_top (valid : check runs = true) (a : Segment runs) :
    ∃ b : TopComponent runs, a.Within b.val := by
  classical
  let ancestors := (all runs).toFinset.filter (a.Within ·)
  have member {b : Segment runs} : b ∈ ancestors ↔ a.Within b := by simp [ancestors, mem_all]
  obtain ⟨b, hb, maximal⟩ := Finset.exists_max_image ancestors height ⟨a, member.mpr (Within.refl a)⟩
  have ab := member.mp hb
  refine ⟨⟨b, fun c bc => ?_⟩, ab⟩
  exact bc.eq_of_height_eq valid (le_antisymm bc.height_le (maximal c (member.mpr (ab.trans bc))))

/-- The maximal overlap component containing a segment. -/
noncomputable def topComponent (valid : check runs = true) (a : Segment runs) : TopComponent runs :=
  Classical.choose (exists_top valid a)

theorem within_topComponent (valid : check runs = true) (a : Segment runs) :
    a.Within (topComponent valid a).val :=
  Classical.choose_spec (exists_top valid a)

theorem topComponent_eq_of_within (valid : check runs = true) {a : Segment runs} {b : TopComponent runs}
    (ab : a.Within b.val) : topComponent valid a = b := by
  apply Subtype.ext
  let c := topComponent valid a
  rcases (within_topComponent valid a).containers_chain ab with cb | bc
  · exact c.property _ cb
  · exact (b.property _ bc).symm

theorem topComponent_eq_iff_common_container (valid : check runs = true) {a b : Segment runs} :
    topComponent valid a = topComponent valid b ↔ ∃ c, a.Within c ∧ b.Within c := by
  constructor
  · intro eq
    exact ⟨(topComponent valid b).val, eq ▸ within_topComponent valid a, within_topComponent valid b⟩
  · rintro ⟨c, ac, bc⟩
    exact (topComponent_eq_of_within valid (ac.trans (within_topComponent valid c))).trans
      (topComponent_eq_of_within valid (bc.trans (within_topComponent valid c))).symm

private theorem top_incomparable {a b : TopComponent runs} (different : a ≠ b) :
    ¬ a.val.Within b.val ∧ ¬ b.val.Within a.val :=
  ⟨fun p => different (Subtype.ext (a.property _ p)), fun p => different (Subtype.ext (b.property _ p).symm)⟩

private theorem top_starts_injective (valid : check runs = true) :
    Function.Injective (fun a : TopComponent runs => a.val.spanLeft) := by
  intro a b eq
  change a.val.spanLeft = b.val.spanLeft at eq
  by_contra different
  obtain ⟨ab, ba⟩ := top_incomparable different
  have ap := a.val.span_nonempty valid
  have bp := b.val.span_nonempty valid
  have sep := spans_separated valid ab ba
  omega

private theorem finite_topComponents (runs : List Run) : Finite (TopComponent runs) := by
  let asMember (a : TopComponent runs) : ↥(all runs).toFinset :=
    ⟨a.val, List.mem_toFinset.mpr (mem_all _)⟩
  exact Finite.of_injective asMember (fun a b eq => by
    apply Subtype.ext
    exact (congrArg Subtype.val eq : (asMember a).val = (asMember b).val))

/-- Consecutive indices for the maximal components, increasing with
their left endpoints. Distinct components containing touching segments
get successive indices. -/
theorem exists_indexed_topComponents (valid : check runs = true) :
    ∃ (m : Nat) (index : TopComponent runs ≃ Fin (m + 1)),
      (∀ a b, index a < index b ↔ a.val.spanLeft < b.val.spanLeft) ∧
      ∀ {a b : Segment runs} {x : Nat}, a.right = x → b.left = x →
        topComponent valid a ≠ topComponent valid b →
        (index (topComponent valid b)).val = (index (topComponent valid a)).val + 1 := by
  classical
  let _ := finite_topComponents runs
  let _ := Fintype.ofFinite (TopComponent runs)
  let _ : Nonempty (TopComponent runs) := ⟨topComponent valid (ofColumn valid 0)⟩
  let m := Fintype.card (TopComponent runs) - 1
  have size : Fintype.card (TopComponent runs) = m + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  obtain ⟨rank, distinct, compare⟩ := exists_rank_of_coordinates size (top_starts_injective valid)
  have surjective : Function.Surjective rank := by
    by_contra notSurjective
    have wrong := Fintype.card_lt_of_injective_not_surjective rank distinct notSurjective
    simpa only [Fintype.card_fin, ← size, lt_self_iff_false] using wrong
  let index := Equiv.ofBijective rank ⟨distinct, surjective⟩
  refine ⟨m, index, compare, ?_⟩
  intro a b x atA atB different
  let A := topComponent valid a
  let B := topComponent valid b
  obtain ⟨AB, BA⟩ := top_incomparable different
  obtain ⟨rightA, leftB⟩ := spans_touch valid (within_topComponent valid a)
    (within_topComponent valid b) x atA atB AB BA
  change A.val.spanRight = x at rightA
  change B.val.spanLeft = x at leftB
  have aSpan := A.val.span_nonempty valid
  have before : rank A < rank B := (compare _ _).mpr (by omega)
  change (rank B).val = (rank A).val + 1
  by_contra skip
  have bound : (rank A).val + 1 < (rank B).val := by omega
  obtain ⟨c, atC⟩ := surjective ⟨(rank A).val + 1, bound.trans (rank B).isLt⟩
  have ac : rank A < rank c := by rw [atC]; exact Nat.lt_succ_self _
  have cb : rank c < rank B := by rw [atC]; exact bound
  have acLeft := (compare _ _).mp ac
  have cbLeft := (compare _ _).mp cb
  have cSpan := c.val.span_nonempty valid
  obtain ⟨Ac, cA⟩ := top_incomparable (fun eq => ac.ne (congrArg rank eq))
  rcases spans_separated valid Ac cA with separated | separated <;> omega

/-- A contact between different maximal components defines a separator
that crosses no gap interior. -/
theorem separates_of_topComponent_touch (valid : check runs = true)
    {a b : Segment runs} {x : Nat} (atA : a.right = x) (atB : b.left = x)
    (different : topComponent valid a ≠ topComponent valid b) (g : Segment runs) :
    g.right ≤ x ∨ x ≤ g.left := by
  let A := topComponent valid a
  let B := topComponent valid b
  let G := topComponent valid g
  obtain ⟨AB, BA⟩ := top_incomparable different
  obtain ⟨rightA, leftB⟩ := spans_touch valid (within_topComponent valid a)
    (within_topComponent valid b) x atA atB AB BA
  change A.val.spanRight = x at rightA
  have aSpan := A.val.span_nonempty valid
  have gBounds := span_bounds (within_topComponent valid g)
  change G.val.spanLeft ≤ g.left ∧ g.right ≤ G.val.spanRight at gBounds
  by_cases same : G = A
  · have bound : g.right ≤ A.val.spanRight := same ▸ gBounds.2
    exact Or.inl (rightA ▸ bound)
  obtain ⟨GA, AG⟩ := top_incomparable same
  rcases spans_separated valid GA AG with separated | separated
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A separator places the segments on its two sides in distinct
maximal overlap components. -/
theorem topComponent_ne_of_separator (valid : check runs = true)
    {a b : Segment runs} {x : Nat} (left : a.right ≤ x) (right : x ≤ b.left)
    (separates : ∀ g : Segment runs, g.right ≤ x ∨ x ≤ g.left) :
    topComponent valid a ≠ topComponent valid b := by
  intro same
  have ab : a.Within (topComponent valid b).val := same ▸ within_topComponent valid a
  have path := ConnectedBelow.trans ab (within_topComponent valid b).symm
  have atLeft := path.stays_left_of left (fun g _ crosses =>
    (separates g).elim (fun h => crosses.2.not_ge h) (fun h => crosses.1.not_ge h))
  have nonempty := b.nonempty valid
  omega

end MapFolding.RayDiagram.Segment
