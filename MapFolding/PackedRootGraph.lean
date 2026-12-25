import MapFolding.PackedPeakCut

/-! In a finite 2-colored graph with at most two endpoints L, R where
every non-endpoint has an incident edge of each color and a potential
`H : V → V → Int` changes at color `p` only at the edge's own endpoints
by `±p`, every vertex has at most one neighbor of each color. -/

namespace MapFolding.RayDiagram.Sweep.Packed

section RootGraph

variable {V : Type*} [DecidableEq V]
  {L R : V} {edge : Nat → V → V → Prop} {H : V → V → Int}

private lemma rootGraph_step_left
    (irrefl : ∀ ⦃p a b⦄, edge p a b → a ≠ b)
    (step : ∀ ⦃p a b⦄, edge p a b → ∀ u,
      H b u - H a u = (p : Int) * ((if b = u then 1 else 0) - (if a = u then 1 else 0)))
    {p : Nat} {a b : V} (e : edge p a b) :
    H b a = H a a - (p : Int) := by
  have h := step e a
  have ne : b ≠ a := (irrefl e).symm
  simp only [ne, ↓reduceIte] at h
  omega

private lemma rootGraph_step_right
    (irrefl : ∀ ⦃p a b⦄, edge p a b → a ≠ b)
    (step : ∀ ⦃p a b⦄, edge p a b → ∀ u,
      H b u - H a u = (p : Int) * ((if b = u then 1 else 0) - (if a = u then 1 else 0)))
    {p : Nat} {a b : V} (e : edge p a b) :
    H a b = H b b - (p : Int) := by
  have h := step e b
  have ne : a ≠ b := irrefl e
  simp only [ne, ↓reduceIte] at h
  omega

private lemma rootGraph_step_other
    (step : ∀ ⦃p a b⦄, edge p a b → ∀ u,
      H b u - H a u = (p : Int) * ((if b = u then 1 else 0) - (if a = u then 1 else 0)))
    {p : Nat} {a b u : V} (e : edge p a b) (ha : a ≠ u) (hb : b ≠ u) :
    H b u = H a u := by
  have h := step e u
  simp only [ha, hb, ↓reduceIte] at h
  omega

variable [Fintype V]

private lemma rootGraph_walk
    (irrefl : ∀ ⦃p a b⦄, edge p a b → a ≠ b)
    (color : ∀ ⦃p a b⦄, edge p a b → p < 2)
    (step : ∀ ⦃p a b⦄, edge p a b → ∀ u,
      H b u - H a u = (p : Int) * ((if b = u then 1 else 0) - (if a = u then 1 else 0)))
    (deg : ∀ v, v ≠ L → v ≠ R → ∀ p, p < 2 → ∃ w, edge p v w)
    (S : Finset V) (a b : V) (p : Nat)
    (hb : b ∉ S) (eab : edge p a b)
    (inv : ∀ x ∈ S, x ≠ a → ∃ y ∈ S, y ≠ x ∧ H b y ≠ H x y) :
    ∃ E : V, (E = L ∨ E = R) ∧ E ∉ S ∧
      ∀ u, (u ∈ S ∨ ∃ y ∈ S, H u y ≠ H b y) → E ≠ u ∧ H E u = H b u := by
  by_cases endp : b = L ∨ b = R
  · refine ⟨b, endp, hb, fun u hu => ⟨?_, rfl⟩⟩
    rcases hu with huS | ⟨y, _, hne⟩
    · exact fun h => hb (h ▸ huS)
    · exact fun h => hne (by rw [h])
  push Not at endp
  have hp : p < 2 := color eab
  let q : Nat := 1 - p
  have hq : q < 2 := by omega
  obtain ⟨c, ebc⟩ := deg b endp.1 endp.2 q hq
  have hcb_val : H c b = H b b - (q : Int) := rootGraph_step_left irrefl step ebc
  have hab_val : H a b = H b b - (p : Int) := rootGraph_step_right irrefl step eab
  have hcS : c ∉ S := by
    intro hc
    by_cases hca : c = a
    · rw [hca] at hcb_val
      omega
    · obtain ⟨y, hyS, hyc, hne⟩ := inv c hc hca
      have hyb : b ≠ y := fun h => hb (h ▸ hyS)
      have hcy : H c y = H b y := rootGraph_step_other step ebc hyb hyc.symm
      exact hne hcy.symm
  have hcb : c ≠ b := (irrefl ebc).symm
  have hcS' : c ∉ insert b S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hcb, hcS⟩
  have inv' : ∀ x ∈ insert b S, x ≠ b → ∃ y ∈ insert b S, y ≠ x ∧ H c y ≠ H x y := by
    intro x hx hxb
    have hxS : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hxb
    by_cases hxa : x = a
    · subst hxa
      refine ⟨b, Finset.mem_insert_self b S, (irrefl eab).symm, ?_⟩
      rw [hcb_val, hab_val]
      omega
    · obtain ⟨y, hyS, hyx, hne⟩ := inv x hxS hxa
      refine ⟨y, Finset.mem_insert_of_mem hyS, hyx, ?_⟩
      have hyb : b ≠ y := fun h => hb (h ▸ hyS)
      have hyc : c ≠ y := fun h => hcS (h ▸ hyS)
      rw [rootGraph_step_other step ebc hyb hyc]
      exact hne
  have hcard : Fintype.card V - (insert b S).card < Fintype.card V - S.card := by
    have h1 : (insert b S).card = S.card + 1 := Finset.card_insert_of_notMem hb
    have h2 : (insert b S).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨E, hELR, hES', hEu⟩ := rootGraph_walk irrefl color step deg (insert b S) b c q hcS' ebc inv'
  refine ⟨E, hELR, fun h => hES' (Finset.mem_insert_of_mem h), ?_⟩
  intro u hu
  rcases hu with huS | ⟨y, hyS, hne⟩
  · have hbu : b ≠ u := fun h => hb (h ▸ huS)
    have hcu : c ≠ u := fun h => hcS (h ▸ huS)
    obtain ⟨hEne, hEeq⟩ := hEu u (.inl (Finset.mem_insert_of_mem huS))
    exact ⟨hEne, hEeq.trans (rootGraph_step_other step ebc hbu hcu)⟩
  · have hbu : b ≠ u := fun h => hne (by rw [h])
    have hyb : b ≠ y := fun h => hb (h ▸ hyS)
    have hyc : c ≠ y := fun h => hcS (h ▸ hyS)
    have hcy : H c y = H b y := rootGraph_step_other step ebc hyb hyc
    have hcu : c ≠ u := fun h => hne (by rw [← h, hcy])
    obtain ⟨hEne, hEeq⟩ := hEu u (.inr ⟨y, Finset.mem_insert_of_mem hyS, by rw [hcy]; exact hne⟩)
    exact ⟨hEne, hEeq.trans (rootGraph_step_other step ebc hbu hcu)⟩
termination_by Fintype.card V - S.card

private lemma rootGraph_reach_any
    (irrefl : ∀ ⦃p a b⦄, edge p a b → a ≠ b)
    (color : ∀ ⦃p a b⦄, edge p a b → p < 2)
    (step : ∀ ⦃p a b⦄, edge p a b → ∀ u,
      H b u - H a u = (p : Int) * ((if b = u then 1 else 0) - (if a = u then 1 else 0)))
    (deg : ∀ v, v ≠ L → v ≠ R → ∀ p, p < 2 → ∃ w, edge p v w)
    {p : Nat} {a b : V} (eab : edge p a b) :
    ∃ E : V, (E = L ∨ E = R) ∧ E ≠ a ∧ H E a = H a a - (p : Int) := by
  have hb : b ∉ ({a} : Finset V) := by
    simp only [Finset.mem_singleton]
    exact (irrefl eab).symm
  have inv : ∀ x ∈ ({a} : Finset V), x ≠ a → ∃ y ∈ ({a} : Finset V), y ≠ x ∧ H b y ≠ H x y := by
    intro x hx hxa
    exact (hxa (Finset.mem_singleton.mp hx)).elim
  obtain ⟨E, hELR, hES, hEu⟩ := rootGraph_walk irrefl color step deg {a} a b p hb eab inv
  refine ⟨E, hELR, fun h => hES (by simp [h]), ?_⟩
  exact (hEu a (.inl (Finset.mem_singleton_self a))).2.trans (rootGraph_step_left irrefl step eab)

private lemma rootGraph_reach_nonend
    (irrefl : ∀ ⦃p a b⦄, edge p a b → a ≠ b)
    (color : ∀ ⦃p a b⦄, edge p a b → p < 2)
    (step : ∀ ⦃p a b⦄, edge p a b → ∀ u,
      H b u - H a u = (p : Int) * ((if b = u then 1 else 0) - (if a = u then 1 else 0)))
    (deg : ∀ v, v ≠ L → v ≠ R → ∀ p, p < 2 → ∃ w, edge p v w)
    {p : Nat} {a b : V} (eab : edge p a b) (hbL : b ≠ L) (hbR : b ≠ R) :
    ∃ E : V, (E = L ∨ E = R) ∧ E ≠ a ∧ E ≠ b ∧
      H E a = H a a - (p : Int) ∧
      H E b = H b b - ((1 - p : Nat) : Int) ∧
      ∀ u, edge p a u → u ≠ b → E ≠ u ∧ H E u = H u u - (p : Int) := by
  have hp : p < 2 := color eab
  let q : Nat := 1 - p
  have hq : q < 2 := by omega
  obtain ⟨c, ebc⟩ := deg b hbL hbR q hq
  have hcb_val : H c b = H b b - (q : Int) := rootGraph_step_left irrefl step ebc
  have hab_val : H a b = H b b - (p : Int) := rootGraph_step_right irrefl step eab
  have hca : c ≠ a := by
    intro h
    rw [h] at hcb_val
    omega
  have hcb : c ≠ b := (irrefl ebc).symm
  have hcS : c ∉ ({a, b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hca, hcb⟩
  have inv : ∀ x ∈ ({a, b} : Finset V), x ≠ b →
      ∃ y ∈ ({a, b} : Finset V), y ≠ x ∧ H c y ≠ H x y := by
    intro x hx hxb
    have hxa : x = a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.resolve_right hxb
    subst hxa
    refine ⟨b, by simp, (irrefl eab).symm, ?_⟩
    rw [hcb_val, hab_val]
    omega
  obtain ⟨E, hELR, hES, hEu⟩ := rootGraph_walk irrefl color step deg {a, b} b c q hcS ebc inv
  have hEa_ne : E ≠ a := fun h => hES (by simp [h])
  have hEb_ne : E ≠ b := fun h => hES (by simp [h])
  have hEa_val : H E a = H a a - (p : Int) := by
    have h1 := (hEu a (.inl (by simp))).2
    have h2 := rootGraph_step_other step ebc (irrefl eab).symm hca
    have h3 := rootGraph_step_left irrefl step eab
    omega
  have hEb_val : H E b = H b b - (q : Int) :=
    (hEu b (.inl (by simp))).2.trans hcb_val
  refine ⟨E, hELR, hEa_ne, hEb_ne, hEa_val, hEb_val, ?_⟩
  intro u eau hub
  have hub_val : H u b = H b b - (p : Int) :=
    (rootGraph_step_other step eau (irrefl eab) hub).trans hab_val
  have hne_ub : H u b ≠ H c b := by omega
  have hcu : c ≠ u := fun h => hne_ub (by rw [h])
  obtain ⟨hEu_ne, hEu_eq⟩ := hEu u (.inr ⟨b, by simp, hne_ub⟩)
  refine ⟨hEu_ne, ?_⟩
  have h1 := rootGraph_step_other step ebc hub.symm hcu
  have h2 := rootGraph_step_other step eab (irrefl eau) hub.symm
  have h3 := rootGraph_step_right irrefl step eau
  omega

/-- In a finite 2-colored graph with distinguished endpoints `L, R`,
every non-endpoint having an incident edge of each color, and a potential
`H` obeying the edge-difference equation, each color has degree at most 1
at every vertex. -/
theorem rootGraph_unique
    (irrefl : ∀ ⦃p a b⦄, edge p a b → a ≠ b)
    (color : ∀ ⦃p a b⦄, edge p a b → p < 2)
    (step : ∀ ⦃p a b⦄, edge p a b → ∀ u,
      H b u - H a u = (p : Int) * ((if b = u then 1 else 0) - (if a = u then 1 else 0)))
    (deg : ∀ v, v ≠ L → v ≠ R → ∀ p, p < 2 → ∃ w, edge p v w) :
    ∀ ⦃p a b c⦄, edge p a b → edge p a c → b = c := by
  intro p a b c eab eac
  by_contra hbc
  have hp : p < 2 := color eab
  have pair : ∃ Eb Ec : V, (Eb = L ∨ Eb = R) ∧ (Ec = L ∨ Ec = R) ∧
      Eb ≠ Ec ∧ Eb ≠ a ∧ Ec ≠ a ∧
      H Eb a = H a a - (p : Int) ∧ H Ec a = H a a - (p : Int) := by
    by_cases hb : b = L ∨ b = R
    · by_cases hc : c = L ∨ c = R
      · exact ⟨b, c, hb, hc, hbc, (irrefl eab).symm, (irrefl eac).symm,
          rootGraph_step_left irrefl step eab, rootGraph_step_left irrefl step eac⟩
      · push Not at hc
        obtain ⟨Ec, hEcLR, hEca, _, hEca_val, _, hEc_other⟩ :=
          rootGraph_reach_nonend irrefl color step deg eac hc.1 hc.2
        exact ⟨b, Ec, hb, hEcLR, (hEc_other b eab hbc).1.symm, (irrefl eab).symm, hEca,
          rootGraph_step_left irrefl step eab, hEca_val⟩
    · push Not at hb
      obtain ⟨Eb, hEbLR, hEba, _, hEba_val, hEbb_val, hEb_other⟩ :=
        rootGraph_reach_nonend irrefl color step deg eab hb.1 hb.2
      by_cases hc : c = L ∨ c = R
      · exact ⟨Eb, c, hEbLR, hc, (hEb_other c eac (Ne.symm hbc)).1, hEba, (irrefl eac).symm,
          hEba_val, rootGraph_step_left irrefl step eac⟩
      · push Not at hc
        obtain ⟨Ec, hEcLR, hEca, _, hEca_val, _, hEc_other⟩ :=
          rootGraph_reach_nonend irrefl color step deg eac hc.1 hc.2
        have hEcb_val := (hEc_other b eab hbc).2
        have hne : Eb ≠ Ec := by
          intro h
          rw [h] at hEbb_val
          omega
        exact ⟨Eb, Ec, hEbLR, hEcLR, hne, hEba, hEca, hEba_val, hEca_val⟩
  obtain ⟨Eb, Ec, hEbLR, hEcLR, hne, hEba, hEca, hEba_val, hEca_val⟩ := pair
  by_cases ha : a = L ∨ a = R
  · rcases ha with rfl | rfl <;> rcases hEbLR with rfl | rfl <;> rcases hEcLR with rfl | rfl <;>
      first | exact hne rfl | exact hEba rfl | exact hEca rfl
  · push Not at ha
    let q : Nat := 1 - p
    have hq : q < 2 := by omega
    obtain ⟨d, ead⟩ := deg a ha.1 ha.2 q hq
    obtain ⟨Ed, hEdLR, _, hEda_val⟩ := rootGraph_reach_any irrefl color step deg ead
    have hdb : Ed ≠ Eb := by
      intro h
      rw [h] at hEda_val
      omega
    have hdc : Ed ≠ Ec := by
      intro h
      rw [h] at hEda_val
      omega
    rcases hEbLR with rfl | rfl <;> rcases hEcLR with rfl | rfl <;> rcases hEdLR with rfl | rfl <;>
      first | exact hne rfl | exact hdb rfl | exact hdc rfl

omit [Fintype V] in
/-- In any nonempty finite subset `T` of vertices of such a 2-colored graph,
some vertex of `T` has no incident edge into `T` of at least one color. -/
theorem rootGraph_missing_color
    (irrefl : ∀ ⦃p a b⦄, edge p a b → a ≠ b)
    (color : ∀ ⦃p a b⦄, edge p a b → p < 2)
    (step : ∀ ⦃p a b⦄, edge p a b → ∀ u,
      H b u - H a u = (p : Int) * ((if b = u then 1 else 0) - (if a = u then 1 else 0)))
    {T : Finset V} (hT : T.Nonempty) :
    ∃ v ∈ T, ∃ p, p < 2 ∧ ∀ w ∈ T, ¬ edge p v w := by
  by_contra h
  push Not at h
  obtain ⟨v₀, hv₀⟩ := hT
  let U := {v : V // v ∈ T}
  let e' : Nat → U → U → Prop := fun p x y => edge p x.1 y.1
  let H' : U → U → Int := fun x y => H x.1 y.1
  let L₀ : U := ⟨v₀, hv₀⟩
  have irrefl' : ∀ ⦃p : Nat⦄ ⦃x y : U⦄, e' p x y → x ≠ y :=
    fun _ _ _ e eq => irrefl e (congrArg Subtype.val eq)
  have color' : ∀ ⦃p : Nat⦄ ⦃x y : U⦄, e' p x y → p < 2 := fun _ _ _ e => color e
  have step' : ∀ ⦃p : Nat⦄ ⦃x y : U⦄, e' p x y → ∀ u : U,
      H' y u - H' x u = (p : Int) * ((if y = u then 1 else 0) - (if x = u then 1 else 0)) := by
    intro p x y e u
    dsimp only [H']
    rw [if_congr (Subtype.ext_iff : y = u ↔ y.1 = u.1) rfl rfl,
        if_congr (Subtype.ext_iff : x = u ↔ x.1 = u.1) rfl rfl]
    exact step e u.1
  have deg' : ∀ x : U, x ≠ L₀ → x ≠ L₀ → ∀ p, p < 2 → ∃ y : U, e' p x y := by
    intro x _ _ p hp
    obtain ⟨w, hwT, e⟩ := h x.1 x.2 p hp
    exact ⟨⟨w, hwT⟩, e⟩
  obtain ⟨w₀, hw₀T, e₀⟩ := h v₀ hv₀ 0 (by decide)
  obtain ⟨E, hEL, hEne, _⟩ :=
    rootGraph_reach_any (L := L₀) (R := L₀) (edge := e') (H := H')
      irrefl' color' step' deg' (a := L₀) (b := ⟨w₀, hw₀T⟩) e₀
  exact hEne (hEL.elim id id)

end RootGraph

end MapFolding.RayDiagram.Sweep.Packed
