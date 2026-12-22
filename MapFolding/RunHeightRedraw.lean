import MapFolding.IndexedDiagramSAT
import MapFolding.StackRayCoordinates

/-! Height comparisons between runs with a common abscissa determine
the geometry checks and the tunnel nesting required by a drawing. -/

namespace MapFolding.RayDiagram

open GluingCandidate RayFaceAccounting

variable {w : List Junction} {x : WordPoint w → Nat} {h hs : RunIndex w → Nat}

/-- The closed horizontal span of the run containing an indexed gap. -/
def RunContains (x : WordPoint w → Nat) (g : Fin (w.length + 1)) (t : Nat) : Prop :=
  x (runLeftPoint g).val ≤ t ∧ t ≤ x (runRightPoint g).val

/-- The height comparison stays the same whenever two runs meet a common abscissa. -/
def SameRunHeightOrder (x : WordPoint w → Nat) (h hs : RunIndex w → Nat) : Prop :=
  ∀ ⦃a b : Fin (w.length + 1)⦄ ⦃t : Nat⦄, RunContains x a t → RunContains x b t →
    (h (gapRun w a) < h (gapRun w b) ↔ hs (gapRun w a) < hs (gapRun w b))

private theorem runContains_of_gap_bounds (order : WordDrawingOrder x h) {g : Fin (w.length + 1)}
    {t : Nat} (lo : x (gapLeft w g) ≤ t) (hi : t ≤ x (gapRight w g)) :
    RunContains x g t := by
  have bounds := Horizontal.gap_in_run_span_of_gaps order.gaps g
  exact ⟨bounds.1.trans lo, hi.trans bounds.2⟩

private theorem marker_in_incident_run (order : WordDrawingOrder x h) (j : Fin w.length) :
    RunContains x j.castSucc (x (markerPoint j)) ∧ RunContains x j.succ (x (markerPoint j)) := by
  have ends (p : Fin (w.length + 1)) :
      RunContains x p (x p.castSucc) ∧ RunContains x p (x p.succ) := by
    have wide := order.gaps p
    cases dir : goingRight w p.val <;> constructor <;> apply runContains_of_gap_bounds order <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at wide ⊢ <;> omega
  exact ⟨(ends j.castSucc).2, (ends j.succ).1⟩

namespace SameRunHeightOrder

theorem drawingOrder (same : SameRunHeightOrder x h hs) (order : WordDrawingOrder x h) :
    WordDrawingOrder x hs := by
  refine ⟨order.gaps, ?_, ?_⟩
  · intro j east
    obtain ⟨a, b⟩ := marker_in_incident_run order j
    exact (same b a).mp (order.east j east)
  · intro j west
    obtain ⟨a, b⟩ := marker_in_incident_run order j
    exact (same a b).mp (order.west j west)

theorem visibleToGap_iff (same : SameRunHeightOrder x h hs) (order : WordDrawingOrder x h)
    (j : Fin w.length) (g : Fin (w.length + 1)) :
    VisibleToGap x hs j g ↔ VisibleToGap x h j g := by
  unfold VisibleToGap
  apply and_congr_right
  intro _
  apply and_congr_right
  intro between
  have a := (marker_in_incident_run order j).1
  have b := runContains_of_gap_bounds order between.1.le between.2.le
  refine and_congr (same a b).symm (not_congr ?_)
  apply exists_congr
  intro k
  constructor
  · rintro ⟨low, high, lo, hi⟩
    exact ⟨(same a ⟨lo, hi⟩).mpr low, (same ⟨lo, hi⟩ b).mpr high, lo, hi⟩
  · rintro ⟨low, high, lo, hi⟩
    exact ⟨(same a ⟨lo, hi⟩).mp low, (same ⟨lo, hi⟩ b).mp high, lo, hi⟩

theorem gapCovered_iff (same : SameRunHeightOrder x h hs) (order : WordDrawingOrder x h)
    (g : Fin (w.length + 1)) : GapCovered x hs g ↔ GapCovered x h g := by
  constructor
  · intro cover p lo hi
    obtain ⟨k, low, l, r⟩ := cover p lo hi
    exact ⟨k, (same ⟨l, r.le⟩ (runContains_of_gap_bounds order lo hi.le)).mpr low, l, r⟩
  · intro cover p lo hi
    obtain ⟨k, low, l, r⟩ := cover p lo hi
    exact ⟨k, (same ⟨l, r.le⟩ (runContains_of_gap_bounds order lo hi.le)).mp low, l, r⟩

theorem check (same : SameRunHeightOrder x h hs) (order : WordDrawingOrder x h)
    (injective : Function.Injective h) (newInjective : Function.Injective hs)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : RayDiagram.check (drawWord x h) = true) :
    RayDiagram.check (drawWord x hs) = true := by
  have newOrder := same.drawingOrder order
  obtain ⟨⟨simple, matched⟩, balanced⟩ := (check_iff_indexed_balance order injective).mp checked
  have clear := (indexedConnectorsClear_iff order injective stations).mpr simple
  have oldMatch := (indexedRaysMatch_iff order injective).mpr matched
  apply (check_iff_indexed_balance newOrder newInjective).mpr
  refine ⟨⟨(indexedConnectorsClear_iff newOrder newInjective stations).mp ?_,
    (indexedRaysMatch_iff newOrder newInjective).mp ?_⟩, ?_⟩
  · intro j turn k low high covers
    obtain ⟨a, b⟩ := marker_in_incident_run order j
    apply clear j turn k _ _ covers
    · simpa only [min_lt_iff, same a covers, same b covers] using low
    · simpa only [lt_max_iff, same covers a, same covers b] using high
  · intro j ray k low lo hi
    have atJ := (marker_in_incident_run order j).1
    obtain ⟨i, read, y, coord⟩ := oldMatch j ray k ((same ⟨lo, hi⟩ atJ).mpr low) lo hi
    exact ⟨i, read, congrArg hs (injective y), coord⟩
  · intro g covered
    have before := balanced g ((same.gapCovered_iff order g).mp covered)
    simpa only [indexedVisibleBalance, same.visibleToGap_iff order] using before

theorem on_gap_overlap (same : SameRunHeightOrder x h hs) (order : WordDrawingOrder x h)
    {a b : Fin (w.length + 1)} (overlap : GapOverlap x a b) :
    h (gapRun w a) < h (gapRun w b) ↔ hs (gapRun w a) < hs (gapRun w b) := by
  have aWidth := order.gaps a
  have bWidth := order.gaps b
  exact same (runContains_of_gap_bounds order (le_max_left _ _)
    (max_le aWidth.le overlap.2.le))
    (runContains_of_gap_bounds order (le_max_right _ _) (max_le overlap.1.le bWidth.le))

end SameRunHeightOrder

/-- A run with no higher run at any of its abscissas can be moved to
the top while retaining the order wherever runs meet. -/
theorem exists_highest_run_height_fixing_other_runs (injective : Function.Injective h)
    (q : Fin (w.length + 1))
    (maximal : ∀ p t, RunContains x q t → RunContains x p t →
      h (gapRun w p) ≤ h (gapRun w q)) :
    ∃ hs : RunIndex w → Nat, Function.Injective hs ∧ SameRunHeightOrder x h hs ∧
      (∀ r, r ≠ gapRun w q → hs r = h r) ∧
      ∀ p, gapRun w p ≠ gapRun w q → hs (gapRun w p) < hs (gapRun w q) := by
  classical
  let r := gapRun w q
  let ceiling := (Finset.univ : Finset (RunIndex w)).sup h + 1
  let hs (s : RunIndex w) := if s = r then ceiling else h s
  have bounded (s : RunIndex w) : h s < ceiling :=
    Nat.lt_succ_of_le (Finset.le_sup (f := h) (Finset.mem_univ s))
  have atTop : hs r = ceiling := ite_eq_left rfl
  have retained {s : RunIndex w} (ne : s ≠ r) : hs s = h s := ite_eq_right ne
  refine ⟨hs, ?_, ?_, fun _ => retained, fun p ne => by rw [retained ne, atTop]; exact bounded _⟩
  · intro a b eq
    by_cases ar : a = r <;> by_cases br : b = r
    · exact ar.trans br.symm
    · rw [ar, atTop, retained br] at eq
      exact ((bounded b).ne eq.symm).elim
    · rw [br, retained ar, atTop] at eq
      exact ((bounded a).ne eq).elim
    · rw [retained ar, retained br] at eq
      exact injective eq
  · intro a b t aAt bAt
    by_cases ar : gapRun w a = r <;> by_cases br : gapRun w b = r
    · simp only [ar, br, lt_self_iff_false]
    · have bLo := maximal b t (by
        obtain ⟨l, u⟩ := run_endpoints_eq ar
        simpa only [RunContains, l, u] using aAt) bAt
      rw [ar, atTop, retained br]
      exact iff_of_false (not_lt_of_ge bLo) (not_lt_of_ge (bounded _).le)
    · have aLe := maximal a t (by
        obtain ⟨l, u⟩ := run_endpoints_eq br
        simpa only [RunContains, l, u] using bAt) aAt
      have aLt := lt_of_le_of_ne aLe (fun eq => ar (injective eq))
      rw [br, atTop, retained ar]
      exact iff_of_true aLt (bounded _)
    · rw [retained ar, retained br]

theorem exists_highest_run_height_of_local_maximum (injective : Function.Injective h)
    (q : Fin (w.length + 1))
    (maximal : ∀ p t, RunContains x q t → RunContains x p t →
      h (gapRun w p) ≤ h (gapRun w q)) :
    ∃ hs : RunIndex w → Nat, Function.Injective hs ∧ SameRunHeightOrder x h hs ∧
      ∀ p, gapRun w p ≠ gapRun w q → hs (gapRun w p) < hs (gapRun w q) := by
  obtain ⟨hs, inj, same, _, top⟩ := exists_highest_run_height_fixing_other_runs injective q maximal
  exact ⟨hs, inj, same, top⟩

/-- Raise a run above the other runs below a threshold when it is
already highest wherever it meets those runs. -/
theorem exists_run_height_just_below (injective : Function.Injective h)
    (q : Fin (w.length + 1)) {threshold : Nat} (low : h (gapRun w q) < threshold)
    (maximal : ∀ p t, RunContains x q t → RunContains x p t → h (gapRun w p) < threshold →
      h (gapRun w p) ≤ h (gapRun w q)) :
    ∃ hs : RunIndex w → Nat, Function.Injective hs ∧ SameRunHeightOrder x h hs ∧
      (∀ s, s ≠ gapRun w q → hs s = 2 * h s) ∧ hs (gapRun w q) = 2 * threshold - 1 := by
  classical
  let r := gapRun w q
  let hs (s : RunIndex w) := if s = r then 2 * threshold - 1 else 2 * h s
  have newHeight : hs r = 2 * threshold - 1 := ite_eq_left rfl
  have retained {s : RunIndex w} (ne : s ≠ r) : hs s = 2 * h s := ite_eq_right ne
  refine ⟨hs, ?_, ?_, fun _ => retained, newHeight⟩
  · intro a b eq
    by_cases ar : a = r <;> by_cases br : b = r
    · exact ar.trans br.symm
    · rw [ar, newHeight, retained br] at eq
      omega
    · rw [br, retained ar, newHeight] at eq
      omega
    · rw [retained ar, retained br] at eq
      exact injective (by omega)
  · have comparison {a b : Fin (w.length + 1)} {t : Nat} (ar : gapRun w a = r) (br : gapRun w b ≠ r)
        (aAt : RunContains x a t) (bAt : RunContains x b t) :
        (h (gapRun w a) < h (gapRun w b) ↔ hs (gapRun w a) < hs (gapRun w b)) ∧
        (h (gapRun w b) < h (gapRun w a) ↔ hs (gapRun w b) < hs (gapRun w a)) := by
      have qAt : RunContains x q t := by
        obtain ⟨left, right⟩ := run_endpoints_eq ar
        simpa only [RunContains, left, right] using aAt
      have distinct : h (gapRun w b) ≠ h r := fun eq => br (injective eq)
      rw [ar, newHeight, retained br]
      have lowR : h r < threshold := low
      by_cases lower : h (gapRun w b) < threshold
      · have bLe : h (gapRun w b) ≤ h r := maximal b t qAt bAt lower
        omega
      · omega
    intro a b t aAt bAt
    by_cases ar : gapRun w a = r <;> by_cases br : gapRun w b = r
    · simp only [ar, br, lt_self_iff_false]
    · exact (comparison ar br aAt bAt).1
    · exact (comparison br ar bAt aAt).2
    · rw [retained ar, retained br]
      omega

end MapFolding.RayDiagram
