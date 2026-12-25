import MapFolding.SweepEvents

/-! Counter invariant for the left-to-right geometric sweep. At slab `t`,
`counter x h t g` sums the signed rays visible to gap `g` strictly to the left
of `t`, subtracting `indexedVisibleBalance x h g` once `g` has seen at least
one empty slab below it while active (through slab `t` inclusive). -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {g : Column w}

/-- Some active gap lies strictly below `g` on slab `t`. -/
def Occupied (x : WordPoint w → Nat) (h : RunIndex w → Nat) (t : Nat) (g : Column w) : Prop :=
  ∃ a, Active x t a ∧ altitude h a < altitude h g

/-- Some slab `u ≤ t` while `g` is active has no active gap strictly below `g`. -/
def HasEmptySlab (x : WordPoint w → Nat) (h : RunIndex w → Nat) (t : Nat) (g : Column w) : Prop :=
  ∃ u, u ≤ t ∧ Active x u g ∧ ¬ Occupied x h u g

open Classical in
/-- Running signed-ray count visible to `g` strictly before abscissa `t`,
shifted by `-indexedVisibleBalance x h g` starting at the first empty slab
below `g` while `g` is active. -/
noncomputable def counter (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (t : Nat) (g : Column w) : Int :=
  (∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g),
    if x (markerPoint i) < t then signedRay (w.get i) else 0) -
  (if HasEmptySlab x h t g then indexedVisibleBalance x h g else 0)

private theorem hasEmptySlab_succ_iff (occ : Occupied x h (t + 1) g) :
    HasEmptySlab x h (t + 1) g ↔ HasEmptySlab x h t g := by
  constructor
  · rintro ⟨u, hu, act, nocc⟩
    have hne : u ≠ t + 1 := fun eq => nocc (eq ▸ occ)
    exact ⟨u, by omega, act, nocc⟩
  · rintro ⟨u, hu, act, nocc⟩
    exact ⟨u, by omega, act, nocc⟩

theorem counter_end (D : Scene x h) (e : x (gapRight w g) = t) :
    counter x h t g = 0 := by
  classical
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g),
        if x (markerPoint i) < t then signedRay (w.get i) else 0) =
      indexedVisibleBalance x h g := by
    unfold indexedVisibleBalance
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : x (markerPoint i) < t := e ▸ (Finset.mem_filter.mp hi).2.2.1.2
    rw [ite_eq_left hlt]
  unfold counter
  rw [hsum]
  by_cases hempty : HasEmptySlab x h t g
  · rw [ite_eq_left hempty, sub_self]
  · rw [ite_eq_right hempty, sub_zero]
    apply D.balances g
    intro p hlo hhi
    have hact : Active x (x p + 1) g := ⟨by omega, by omega⟩
    have hocc : Occupied x h (x p + 1) g := by
      by_contra hno
      exact hempty ⟨x p + 1, by omega, hact, hno⟩
    obtain ⟨a, ha_act, ha_alt⟩ := hocc
    obtain ⟨hleft, hright⟩ := Horizontal.gap_in_run_span_of_gaps D.order.gaps a
    exact ⟨a, ha_alt, by unfold Active at ha_act; omega, by unfold Active at ha_act; omega⟩

theorem counter_start (D : Scene x h) (e : x (gapLeft w g) = t)
    (occ : Occupied x h (t + 1) g) : counter x h (t + 1) g = 0 := by
  have _ := D
  classical
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g),
        if x (markerPoint i) < t + 1 then signedRay (w.get i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hgt : t < x (markerPoint i) := e ▸ (Finset.mem_filter.mp hi).2.2.1.1
    exact ite_eq_right (by omega)
  have hno : ¬ HasEmptySlab x h (t + 1) g := by
    rintro ⟨u, hu, act, nocc⟩
    have hu_eq : u = t + 1 := by
      unfold Active at act
      omega
    exact nocc (hu_eq ▸ occ)
  unfold counter
  rw [hsum, ite_eq_right hno, sub_zero]

theorem counter_same (D : Scene x h) (occ : Occupied x h (t + 1) g)
    (miss : ∀ j, VisibleToGap x h j g → ¬ AtColumn x t j) :
    counter x h (t + 1) g = counter x h t g := by
  have _ := D
  classical
  unfold counter
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g),
        if x (markerPoint i) < t + 1 then signedRay (w.get i) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g),
        if x (markerPoint i) < t then signedRay (w.get i) else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : x (markerPoint i) ≠ t := miss i (Finset.mem_filter.mp hi).2
    simp only [show x (markerPoint i) < t + 1 ↔ x (markerPoint i) < t by omega]
  rw [hsum, hasEmptySlab_succ_iff occ]

theorem counter_hit (D : Scene x h) (occ : Occupied x h (t + 1) g)
    {j : Fin w.length} (vis : VisibleToGap x h j g) (atj : AtColumn x t j) :
    counter x h (t + 1) g = counter x h t g + signedRay (w.get j) := by
  classical
  have hdiff :
      (∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g),
        if x (markerPoint i) < t + 1 then signedRay (w.get i) else 0) -
      (∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g),
        if x (markerPoint i) < t then signedRay (w.get i) else 0) =
      signedRay (w.get j) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, vis⟩)]
    · have hlt : x (markerPoint j) < t + 1 := by unfold AtColumn at atj; omega
      have hge : ¬ x (markerPoint j) < t := by unfold AtColumn at atj; omega
      rw [ite_eq_left hlt, ite_eq_right hge, sub_zero]
    · intro i hi hne
      have hneX : x (markerPoint i) ≠ t := fun eq =>
        hne (VisibleToGap.eq_of_same_x D.order D.inj
          (Finset.mem_filter.mp hi).2 vis (eq.trans atj.symm))
      simp only [show x (markerPoint i) < t + 1 ↔ x (markerPoint i) < t by omega, sub_self]
  unfold counter
  rw [hasEmptySlab_succ_iff occ]
  omega

end MapFolding.RayDiagram.Sweep
