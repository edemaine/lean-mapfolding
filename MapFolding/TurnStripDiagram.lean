import MapFolding.StackRayCoordinates
import MapFolding.StripStack
import MapFolding.DiagramCompleteness
import MapFolding.SearchCost

/-! An E/W-only map has one gap per run. Peel runs off the centerline
from the start, placing each run at a height extreme and its starting
station outside the abscissas of the remaining runs. -/

namespace MapFolding.RayDiagram

open GluingCandidate RayMatching

private def stripStation {w : List Junction} (s : WordPoint w) : Nat :=
  if s.val % 2 = 0 then s.val else 2 * (w.length + 2) - s.val

private theorem stripStation_extreme {w : List Junction} {s t : WordPoint w}
    (earlier : s.val < t.val) :
    if s.val % 2 = 0 then stripStation s < stripStation t else stripStation t < stripStation s := by
  have hs := s.isLt
  have ht := t.isLt
  unfold stripStation
  split <;> split <;> omega

private theorem stripStation_injective (w : List Junction) : Function.Injective (@stripStation w) := by
  intro s t same
  rcases lt_trichotomy s.val t.val with lt | eq | gt
  · have h := stripStation_extreme lt
    split at h <;> omega
  · exact Fin.ext eq
  · have h := stripStation_extreme gt
    split at h <;> omega

/-- Every E/W-only word has a checked indexed ray diagram. -/
theorem exists_indexed_of_east_west (w : List Junction)
    (onlyEW : ∀ j : Fin w.length, w.get j = .east ∨ w.get j = .west) :
    ∃ (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      WordDrawingOrder x height ∧ Function.Injective height ∧
      (∀ {p q}, IsStation w p → x p = x q → p = q) ∧ check (drawWord x height) = true := by
  have runNumber_eq (i : Nat) (le : i ≤ w.length) : runNumber w i = i := by
    induction i with
    | zero => simp [runNumber]
    | succ i ih =>
      have hi : i < w.length := by omega
      have noRay : toRay (w.get ⟨i, hi⟩) = none := by
        rcases onlyEW ⟨i, hi⟩ with east | west
        · change w[i] = .east at east
          simp [east, toRay]
        · change w[i] = .west at west
          simp [west, toRay]
      change toRay w[i] = none at noRay
      rw [runNumber_step hi, noRay]
      simp [ih (by omega)]
  have count (g : Fin (w.length + 1)) : (gapRun w g).val = g.val :=
    runNumber_eq _ (Nat.le_of_lt_succ g.isLt)
  have gapInjective : Function.Injective (gapRun w) := by
    intro a b eq
    exact Fin.ext ((count a).symm.trans ((congrArg Fin.val eq).trans (count b)))
  let gapOf (r : RunIndex w) : Fin (w.length + 1) :=
    Fin.cast (congrArg (· + 1) (runNumber_eq w.length le_rfl)) r
  let below (j : Fin w.length) : Bool := decide (w.get j = .west)
  let height (r : RunIndex w) : Nat := (stripRank below (gapOf r)).val
  have gapOf_run (g : Fin (w.length + 1)) : gapOf (gapRun w g) = g := Fin.ext (count g)
  have heightInjective : Function.Injective height := by
    intro a b eq
    have same : gapOf a = gapOf b := stripRank_injective below (Fin.ext eq)
    exact Fin.ext (congrArg (fun g : Fin (w.length + 1) => g.val) same)
  have compares {a b : Fin (w.length + 1)} (lt : a.val < b.val) (bound : a.val < w.length) :
      height (gapRun w a) < height (gapRun w b) ↔ w.get ⟨a.val, bound⟩ = .west := by
    simp only [height, gapOf_run, ← Fin.lt_def]
    exact (stripRank_lt_of_lt below lt bound).trans ⟨of_decide_eq_true, decide_eq_true⟩
  let x : WordPoint w → Nat := stripStation
  have stations {p q : WordPoint w} (_ : IsStation w p) (eq : x p = x q) : p = q :=
    stripStation_injective w eq
  have order : WordDrawingOrder x height := by
    constructor
    · intro g
      have direction : goingRight w g.val = (g.val % 2 == 0) :=
        congrArg (fun i : Nat => (i % 2 == 0)) (count g)
      have extreme := stripStation_extreme (s := g.castSucc) (t := g.succ) (by simp)
      by_cases even : g.val % 2 = 0 <;>
        simpa [x, gapLeft, gapRight, direction, even] using extreme
    · intro j east
      have lt := compares (a := j.castSucc) (b := j.succ) (by simp) j.isLt
      exact lt_of_le_of_ne (le_of_not_gt (fun h => by have := lt.mp h; simp_all))
        (fun h => by have := gapInjective (heightInjective h); simp_all [Fin.ext_iff])
    · intro j west
      exact (compares (a := j.castSucc) (b := j.succ) (by simp) j.isLt).mpr west
  have clear : ConnectorsClear (drawWord x height) := by
    intro pair mem r inRuns lower upper
    obtain ⟨j, _, finish, before, after⟩ := drawn_connector_turn order stations mem
    obtain ⟨g, atHeight, start, endRun⟩ := drawWord_run_endpoints inRuns
    rw [before, after, atHeight] at lower upper
    have gAfter : j.val + 1 < g.val := by
      by_contra! early
      rcases lt_trichotomy g.val j.val with lt | same | gt
      · have bound : g.val < w.length := lt.trans j.isLt
        have a := compares (a := g) (b := j.castSucc) lt bound
        have b := compares (a := g) (b := j.succ) (Nat.lt_succ_of_lt lt) bound
        by_cases west : w.get ⟨g.val, bound⟩ = .west
        · have ha := a.mpr west
          have hb := b.mpr west
          omega
        · have ha := le_of_not_gt (mt a.mp west)
          have hb := le_of_not_gt (mt b.mp west)
          omega
      · have eq : g = j.castSucc := Fin.ext same
        rw [eq] at lower upper
        omega
      · have eq : g = j.succ := Fin.ext (by simp; omega)
        rw [eq] at lower upper
        omega
    have startGap := gapInjective (firstRunGap_same g)
    have endGap := gapInjective (lastRunGap_same g)
    rw [startGap] at start
    rw [endGap] at endRun
    have beforeStart := stripStation_extreme (s := markerPoint j) (t := g.castSucc) gAfter
    have beforeEnd := stripStation_extreme (s := markerPoint j) (t := g.succ) (Nat.lt_succ_of_lt gAfter)
    change (if (markerPoint j).val % 2 = 0 then
      x (markerPoint j) < x g.castSucc else x g.castSucc < x (markerPoint j)) at beforeStart
    change (if (markerPoint j).val % 2 = 0 then
      x (markerPoint j) < x g.succ else x g.succ < x (markerPoint j)) at beforeEnd
    rw [Run.covers, Run.left, Run.right, start, endRun, finish]
    split at beforeStart <;> rename_i parity <;> simp only [parity, ite_true, ite_false] at beforeEnd
    · simp [show ¬ min (x g.castSucc) (x g.succ) ≤ x (markerPoint j) by omega]
    · simp [show ¬ x (markerPoint j) ≤ max (x g.castSucc) (x g.succ) by omega]
  have noMarks (r : Run) (mem : r ∈ drawWord x height) : r.marks = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro mark marked
    obtain ⟨j, ray, letter, _, _⟩ := drawWord_mark_origin_of_order order mem marked
    rcases onlyEW j with east | west <;> simp_all [List.get_eq_getElem, toRay]
  have matched : matchingRays (drawWord x height) = true := by
    apply List.all_eq_true.mpr
    intro r mem
    simp [noMarks r mem]
  have balanced : balancedSegments (drawWord x height) = true := by
    apply List.all_eq_true.mpr
    intro r _
    apply List.all_eq_true.mpr
    intro (lo, hi) _
    have zero : visibleBalance (drawWord x height) r lo hi = 0 := by
      unfold visibleBalance
      rw [List.map_congr_left (g := fun _ => (0 : Int)) (fun s mem => by
        simp [noMarks s mem, balanceWhere, RayMatching.balance])]
      simp
    simp [zero]
  exact ⟨x, height, order, heightInjective, stations,
    by simp [check, (simpleCenterline_drawWord_iff_of_order order heightInjective stations).mpr clear,
      matched, balanced]⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

/-- The cached algorithm decides static flat foldability for E/W-only words. -/
theorem solveWordCached_iff_flatFoldable_of_east_west (w : List Junction) (first : Bool)
    (onlyEW : ∀ j : Fin w.length, w.get j = .east ∨ w.get j = .west) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  constructor
  · intro _
    exact flatFoldable_of_east_west first w.get onlyEW
  · intro _
    obtain ⟨x, height, order, _, _, checked⟩ := RayDiagram.exists_indexed_of_east_west w onlyEW
    rw [solveWordCached_eq, ← RayDiagram.word_drawWord_of_order order]
    exact RayDiagram.solveWord_of_diagram checked

end MapFolding.GluingCandidate
