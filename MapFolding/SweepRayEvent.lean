import MapFolding.SweepEvents

/-! At an abscissa carrying a ray marker, every point at that abscissa is a ray
marker with the same label, every continuing gap sits strictly above every
changing gap, and the slab transition is a single `Event.rays` batch. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {L R : List (Column w)}

private theorem pairwise_split {α : Type} (p : α → Bool) {rel : α → α → Prop}
    {xs : List α} (hpair : xs.Pairwise rel)
    (hsep : ∀ a ∈ xs, ∀ b ∈ xs, p a = false → p b = true → ¬ rel a b) :
    xs = xs.filter p ++ xs.filter (fun a => !p a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.pairwise_cons] at hpair
    have ih' := ih hpair.2 fun u hu v hv pu pv =>
      hsep u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) pu pv
    cases pa : p a
    · have hnil : xs.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb pb
        exact hsep a List.mem_cons_self b (List.mem_cons_of_mem _ hb) pa pb (hpair.1 b hb)
      simp only [List.filter_cons, pa, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.nil_append, hnil] at ih' ⊢
      exact congrArg (a :: ·) ih'
    · simp only [List.filter_cons, pa, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact congrArg (a :: ·) ih'

private theorem eq_of_pairwise_same_mem {α : Type} {f : α → Nat} {xs ys : List α}
    (hx : xs.Pairwise (fun a b => f b < f a))
    (hy : ys.Pairwise (fun a b => f b < f a))
    (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact (List.not_mem_nil ((hmem b).mpr List.mem_cons_self)).elim
  | cons a as ih =>
    cases ys with
    | nil => exact (List.not_mem_nil ((hmem a).mp List.mem_cons_self)).elim
    | cons b bs =>
      rw [List.pairwise_cons] at hx hy
      have hab : a = b := by
        by_contra hne
        have ha_bs : a ∈ bs := by
          rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha
          · exact (hne rfl).elim
          · exact ha
        have hb_as : b ∈ as := by
          rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb
          · exact (hne rfl).elim
          · exact hb
        exact Nat.lt_asymm (hx.1 b hb_as) (hy.1 a ha_bs)
      subst hab
      have hna : a ∉ as := fun ha => Nat.lt_irrefl _ (hx.1 a ha)
      have hnb : a ∉ bs := fun hb => Nat.lt_irrefl _ (hy.1 a hb)
      congr 1
      refine ih hx.2 hy.2 fun c => ?_
      have hc := hmem c
      simp only [List.mem_cons] at hc
      by_cases hca : c = a
      · subst hca
        exact iff_of_false hna hnb
      · simpa [hca] using hc

private theorem col_eq_leftTunnelColumn {j : Fin w.length} {g : Column w}
    (ray : (w.get j).switchWalls = true) (eq : gapRight w g = markerPoint j) :
    g = leftTunnelColumn w j := by
  have dirStep : goingRight w (j.val + 1) = goingRight w j.val :=
    congrArg (fun r : RunIndex w => r.val % 2 == 0) (ray_same_run j ray).symm
  unfold gapRight at eq
  split at eq
  · rename_i hg
    have hval : g.val = j.val := Nat.succ.inj (congrArg Fin.val eq)
    have hj : goingRight w j.val = true := hval ▸ hg
    simp only [leftTunnelColumn, hj, ↓reduceIte]
    exact Fin.ext hval
  · rename_i hg
    have hgf : goingRight w g.val = false := Bool.eq_false_iff.mpr hg
    have hval : g.val = j.val + 1 := congrArg Fin.val eq
    have hj : goingRight w j.val = false := dirStep.symm.trans (hval ▸ hgf)
    simp only [leftTunnelColumn, hj, Bool.false_eq_true, ↓reduceIte]
    exact Fin.ext hval

private theorem col_eq_rightTunnelColumn {j : Fin w.length} {g : Column w}
    (ray : (w.get j).switchWalls = true) (eq : gapLeft w g = markerPoint j) :
    g = rightTunnelColumn w j := by
  have dirStep : goingRight w (j.val + 1) = goingRight w j.val :=
    congrArg (fun r : RunIndex w => r.val % 2 == 0) (ray_same_run j ray).symm
  unfold gapLeft at eq
  split at eq
  · rename_i hg
    have hval : g.val = j.val + 1 := congrArg Fin.val eq
    have hj : goingRight w j.val = true := dirStep.symm.trans (hval ▸ hg)
    simp only [rightTunnelColumn, hj, ↓reduceIte]
    exact Fin.ext hval
  · rename_i hg
    have hgf : goingRight w g.val = false := Bool.eq_false_iff.mpr hg
    have hval : g.val = j.val := Nat.succ.inj (congrArg Fin.val eq)
    have hj : goingRight w j.val = false := hval ▸ hgf
    simp only [rightTunnelColumn, hj, Bool.false_eq_true, ↓reduceIte]
    exact Fin.ext hval

/-- At any abscissa containing a ray marker, the transition between consecutive
slabs `L` (at `t`) and `R` (at `t + 1`) is a single `Event.rays` batch. -/
theorem ray_event (D : Scene x h) (l : Slab x h t L) (m : Slab x h (t+1) R)
    (hit : ∃ i, AtColumn x t i ∧ (w.get i).switchWalls = true) :
    Event x t L R := by
  classical
  obtain ⟨i₀, hi₀, ray₀⟩ := hit
  have notSt₀ : ¬ IsStation w (markerPoint i₀) :=
    markerPoint_not_station ((switchWalls_eq_isRay i₀).symm.trans ray₀)
  have point_ray : ∀ p : WordPoint w, x p = t →
      ∃ k : Fin w.length, markerPoint k = p ∧ (w.get k).switchWalls = true ∧ AtColumn x t k := by
    intro p hp
    have notSt : ¬ IsStation w p := fun st => notSt₀ (D.stations st (hp.trans hi₀.symm) ▸ st)
    obtain ⟨k, kp, kRay⟩ := exists_ray_of_not_station notSt
    exact ⟨k, kp, kRay, show x (markerPoint k) = t from kp.symm ▸ hp⟩
  have atCol_ray : ∀ j : Fin w.length, AtColumn x t j → (w.get j).switchWalls = true := by
    intro j hj
    obtain ⟨k, kp, kRay, _⟩ := point_ray (markerPoint j) hj
    exact (markerPoint_injective kp) ▸ kRay
  obtain ⟨r, hr₀⟩ : ∃ r : Ray, toRay (w.get i₀) = some r :=
    Option.isSome_iff_exists.mp ((switchWalls_eq_isRay i₀).symm.trans ray₀)
  have atCol_label : ∀ j : Fin w.length, AtColumn x t j → toRay (w.get j) = some r := by
    intro j hj
    have rayJ := atCol_ray j hj
    have hsame : w.get j = w.get i₀ := by
      rcases lt_trichotomy (altitude h j.castSucc) (altitude h i₀.castSucc) with lt | eq | gt
      · exact (aligned_labels_of_matchingRays D.order D.geo.2 ray₀ rayJ lt (hi₀.trans hj.symm)).symm
      · exact congrArg w.get (ray_eq_of_same_height_and_x D.order.gaps D.inj rayJ ray₀ eq (hj.trans hi₀.symm))
      · exact aligned_labels_of_matchingRays D.order D.geo.2 rayJ ray₀ gt (hj.trans hi₀.symm)
    rw [hsame, hr₀]
  have left_iff : ∀ g : Column w,
      (Active x t g ∧ ¬ (x (gapLeft w g) < t ∧ t < x (gapRight w g))) ↔
      ∃ j : Fin w.length, AtColumn x t j ∧ g = leftTunnelColumn w j := by
    intro g
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hnt⟩
      have hrt : x (gapRight w g) = t := by omega
      obtain ⟨j, jp, rayJ, hj⟩ := point_ray (gapRight w g) hrt
      exact ⟨j, hj, col_eq_leftTunnelColumn rayJ jp.symm⟩
    · rintro ⟨j, hj, rfl⟩
      have rayJ := atCol_ray j hj
      have hgr : gapRight w (leftTunnelColumn w j) = markerPoint j := (adjacent_ray_gaps j rayJ).1
      have hord := D.order.gaps (leftTunnelColumn w j)
      have hxt : x (gapRight w (leftTunnelColumn w j)) = t := (congrArg x hgr).trans hj
      exact ⟨⟨hxt ▸ hord, hxt.symm.le⟩, fun h => Nat.lt_irrefl t (hxt ▸ h.2)⟩
  have right_iff : ∀ g : Column w,
      (Active x (t+1) g ∧ ¬ (x (gapLeft w g) < t ∧ t < x (gapRight w g))) ↔
      ∃ j : Fin w.length, AtColumn x t j ∧ g = rightTunnelColumn w j := by
    intro g
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hnt⟩
      have hlt : x (gapLeft w g) = t := by omega
      obtain ⟨j, jp, rayJ, hj⟩ := point_ray (gapLeft w g) hlt
      exact ⟨j, hj, col_eq_rightTunnelColumn rayJ jp.symm⟩
    · rintro ⟨j, hj, rfl⟩
      have rayJ := atCol_ray j hj
      have hgl : gapLeft w (rightTunnelColumn w j) = markerPoint j := (adjacent_ray_gaps j rayJ).2
      have hord := D.order.gaps (rightTunnelColumn w j)
      have hxt : x (gapLeft w (rightTunnelColumn w j)) = t := (congrArg x hgl).trans hj
      exact ⟨⟨by omega, by omega⟩, fun h => Nat.lt_irrefl t (hxt ▸ h.1)⟩
  have through_gt : ∀ g : Column w, (x (gapLeft w g) < t ∧ t < x (gapRight w g)) →
      ∀ j : Fin w.length, AtColumn x t j → altitude h j.castSucc < altitude h g := by
    intro g hg j hj
    have rayJ := atCol_ray j hj
    have hIn : InGap x (markerPoint j) g := by unfold InGap; rw [hj]; exact hg
    exact RayStationStack.through_higher D.order D.inj D.geo.2 rayJ hIn
  let p : Column w → Bool := fun g => decide (x (gapLeft w g) < t ∧ t < x (gapRight w g))
  have hL_split : L = L.filter p ++ L.filter (fun g => !p g) := by
    refine pairwise_split p l.sorted fun a ha b hb pa pb => ?_
    have hta : ¬ (x (gapLeft w a) < t ∧ t < x (gapRight w a)) := by simpa [p] using pa
    have htb : x (gapLeft w b) < t ∧ t < x (gapRight w b) := by simpa [p] using pb
    obtain ⟨j, hj, rfl⟩ := (left_iff a).mp ⟨(l.mem a).mp ha, hta⟩
    have hlt := through_gt b htb j hj
    unfold altitude at hlt ⊢
    rw [← (adjacent_ray_runs j (atCol_ray j hj)).1] at hlt
    exact Nat.lt_asymm hlt
  have hR_split : R = R.filter p ++ R.filter (fun g => !p g) := by
    refine pairwise_split p m.sorted fun a ha b hb pa pb => ?_
    have hta : ¬ (x (gapLeft w a) < t ∧ t < x (gapRight w a)) := by simpa [p] using pa
    have htb : x (gapLeft w b) < t ∧ t < x (gapRight w b) := by simpa [p] using pb
    obtain ⟨j, hj, rfl⟩ := (right_iff a).mp ⟨(m.mem a).mp ha, hta⟩
    have hlt := through_gt b htb j hj
    unfold altitude at hlt ⊢
    rw [← (adjacent_ray_runs j (atCol_ray j hj)).2] at hlt
    exact Nat.lt_asymm hlt
  have hP_eq : L.filter p = R.filter p := by
    refine eq_of_pairwise_same_mem (l.sorted.filter p) (m.sorted.filter p) fun g => ?_
    simp only [List.mem_filter, l.mem, m.mem, p, decide_eq_true_eq, Active]
    omega
  let P := L.filter p
  let Lend := L.filter (fun g => !p g)
  let Rstart := R.filter (fun g => !p g)
  let toIdx : Column w → Fin w.length := fun g =>
    if hq : ∃ j : Fin w.length, AtColumn x t j ∧ g = leftTunnelColumn w j then hq.choose else i₀
  let J : List (Fin w.length) := Lend.map toIdx
  have hleft_eq : J.map (leftTunnelColumn w) = Lend := by
    change (Lend.map toIdx).map (leftTunnelColumn w) = Lend
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Lend]
    refine List.map_congr_left fun g hg => ?_
    have hmemL : Active x t g ∧ ¬ (x (gapLeft w g) < t ∧ t < x (gapRight w g)) := by
      simp only [Lend, List.mem_filter, l.mem, Bool.not_eq_true', p, decide_eq_false_iff_not] at hg
      exact hg
    have hex : ∃ j : Fin w.length, AtColumn x t j ∧ g = leftTunnelColumn w j := (left_iff g).mp hmemL
    simp only [Function.comp_apply, id_eq, toIdx, dite_eq_left hex]
    exact hex.choose_spec.2.symm
  have hJ_mem : ∀ j : Fin w.length, j ∈ J ↔ AtColumn x t j := by
    intro j
    constructor
    · intro hj
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hj
      have hmemL : Active x t g ∧ ¬ (x (gapLeft w g) < t ∧ t < x (gapRight w g)) := by
        simp only [Lend, List.mem_filter, l.mem, Bool.not_eq_true', p, decide_eq_false_iff_not] at hg
        exact hg
      have hex : ∃ k : Fin w.length, AtColumn x t k ∧ g = leftTunnelColumn w k := (left_iff g).mp hmemL
      simp only [toIdx, dite_eq_left hex]
      exact hex.choose_spec.1
    · intro hj
      have hmemL : leftTunnelColumn w j ∈ Lend := by
        obtain ⟨hact, hnt⟩ := (left_iff (leftTunnelColumn w j)).mpr ⟨j, hj, rfl⟩
        simp only [Lend, List.mem_filter, l.mem, Bool.not_eq_true', p, decide_eq_false_iff_not]
        exact ⟨hact, hnt⟩
      have hex : ∃ k : Fin w.length, AtColumn x t k ∧
          leftTunnelColumn w j = leftTunnelColumn w k := ⟨j, hj, rfl⟩
      have heq : toIdx (leftTunnelColumn w j) = j := by
        simp only [toIdx, dite_eq_left hex]
        set k := hex.choose
        obtain ⟨hk, hcol⟩ := hex.choose_spec
        have rayK := atCol_ray k hk
        have rayJ := atCol_ray j hj
        have halt : altitude h k.castSucc = altitude h j.castSucc := by
          unfold altitude
          rw [← (adjacent_ray_runs k rayK).1, ← (adjacent_ray_runs j rayJ).1, hcol]
        exact ray_eq_of_same_height_and_x D.order.gaps D.inj rayK rayJ halt (hk.trans hj.symm)
      exact heq ▸ List.mem_map_of_mem hmemL
  have hJ_nonempty : J ≠ [] := by
    intro hemp
    have : i₀ ∈ J := (hJ_mem i₀).mpr hi₀
    rw [hemp] at this
    exact List.not_mem_nil this
  have hJ_nodup : J.Nodup := by
    have hLend_nodup : Lend.Nodup := l.nodup.filter _
    rw [← hleft_eq] at hLend_nodup
    exact List.Nodup.of_map _ hLend_nodup
  have hJ_label : ∀ j ∈ J, toRay (w.get j) = some r := fun j hj =>
    atCol_label j ((hJ_mem j).mp hj)
  have hright_sorted : (J.map (rightTunnelColumn w)).Pairwise
      (fun a b => altitude h b < altitude h a) := by
    have hLend_sorted : (J.map (leftTunnelColumn w)).Pairwise
        (fun a b => altitude h b < altitude h a) := hleft_eq ▸ (l.sorted.filter _)
    rw [List.pairwise_map] at hLend_sorted ⊢
    refine hLend_sorted.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hlt => ?_
    have ray₁ := atCol_ray j₁ ((hJ_mem j₁).mp hj₁)
    have ray₂ := atCol_ray j₂ ((hJ_mem j₂).mp hj₂)
    have h₁ : altitude h (rightTunnelColumn w j₁) = altitude h (leftTunnelColumn w j₁) := by
      rw [altitude, (adjacent_ray_runs j₁ ray₁).2, ← (adjacent_ray_runs j₁ ray₁).1]
    have h₂ : altitude h (rightTunnelColumn w j₂) = altitude h (leftTunnelColumn w j₂) := by
      rw [altitude, (adjacent_ray_runs j₂ ray₂).2, ← (adjacent_ray_runs j₂ ray₂).1]
    rw [h₁, h₂]
    exact hlt
  have hright_eq : J.map (rightTunnelColumn w) = Rstart := by
    refine eq_of_pairwise_same_mem hright_sorted (m.sorted.filter _) fun g => ?_
    constructor
    · intro hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hact, hnt⟩ := (right_iff (rightTunnelColumn w j)).mpr ⟨j, (hJ_mem j).mp hj, rfl⟩
      simp only [Rstart, List.mem_filter, m.mem, Bool.not_eq_true', p, decide_eq_false_iff_not]
      exact ⟨hact, hnt⟩
    · intro hg
      have hmemR : Active x (t+1) g ∧ ¬ (x (gapLeft w g) < t ∧ t < x (gapRight w g)) := by
        simp only [Rstart, List.mem_filter, m.mem, Bool.not_eq_true', p, decide_eq_false_iff_not] at hg
        exact hg
      obtain ⟨j, hj, rfl⟩ := (right_iff g).mp hmemR
      exact List.mem_map_of_mem ((hJ_mem j).mpr hj)
  have hL_final : L = P ++ J.map (leftTunnelColumn w) := by
    rw [hleft_eq]
    exact hL_split
  have hR_final : R = P ++ J.map (rightTunnelColumn w) := by
    rw [hright_eq]
    change R = L.filter p ++ Rstart
    rw [hP_eq]
    exact hR_split
  rw [hL_final, hR_final]
  exact Event.rays ⟨hJ_nonempty, hJ_nodup, hJ_mem, hJ_label⟩

end MapFolding.RayDiagram.Sweep
