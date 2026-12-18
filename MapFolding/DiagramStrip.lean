import MapFolding.RayDiagram
import MapFolding.GluingCandidate

/-! Verification of Morgan's local edge checks for a finite strip in a
ray diagram. Boundary imbalances are read from the positioned rays. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Two finite runs face each other across the whole horizontal window.
The closed endpoint bounds allow the window to end at a turn. -/
structure Facing (runs : List Run) (top bottom : Run) (left right : Nat) : Prop where
  top_mem : top ∈ runs
  bottom_mem : bottom ∈ runs
  below : bottom.height < top.height
  top_left : top.left ≤ left
  top_right : right ≤ top.right
  bottom_left : bottom.left ≤ left
  bottom_right : right ≤ bottom.right
  clear : ∀ r ∈ runs, bottom.height < r.height → r.height < top.height →
    ∀ x, left < x → x < right → r.covers x = false

namespace Facing

variable {runs : List Run} {top bottom : Run} {left right : Nat}
variable (face : Facing runs top bottom left right)
include face

theorem covers_bottom {x : Nat} (hl : left ≤ x) (hr : x ≤ right) :
    bottom.covers x = true := by
  simp [Run.covers, Nat.le_trans face.bottom_left hl, Nat.le_trans hr face.bottom_right]

private theorem visible_bottom {x : Nat} (hl : left < x) (hr : x < right) :
    visible runs bottom top x = true := by
  have topCovers : top.covers x = true := by
    simp [Run.covers, Nat.le_trans face.top_left (Nat.le_of_lt hl),
      Nat.le_trans (Nat.le_of_lt hr) face.top_right]
  have noIntervening : (runs.any fun r => bottom.height < r.height &&
      r.height < top.height && r.covers x) = false := by
    apply List.any_eq_false.mpr
    intro r hmem bad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bad
    rw [face.clear r hmem bad.1.1 bad.1.2 x hl hr] at bad
    simp at bad
  simp [visible, face.below, topCovers, noIntervening]

omit face in
private theorem unique_height {rs : List Run} (h : (rs.map Run.height).Nodup)
    {r s : Run} (hr : r ∈ rs) (hs : s ∈ rs) (same : r.height = s.height) : r = s := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    have ⟨notMem, tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hr with hre | hr
    · rcases List.mem_cons.mp hs with hse | hs
      · exact hre.trans hse.symm
      · exact False.elim (notMem (by rw [← hre, same]; exact List.mem_map_of_mem hs))
    · rcases List.mem_cons.mp hs with hse | hs
      · exact False.elim (notMem (by rw [← hse, ← same]; exact List.mem_map_of_mem hr))
      · exact ih tail hr hs

private theorem only_bottom_visible (distinct : (runs.map Run.height).Nodup)
    (ordered : ∀ r ∈ runs, r.wellOrdered = true) {r : Run} (hr : r ∈ runs)
    {m : Mark} (hm : m ∈ r.marks) (hl : left < m.1) (hh : m.1 < right)
    (seen : visible runs r top m.1 = true) : r = bottom := by
  unfold visible at seen
  simp only [Bool.and_eq_true, decide_eq_true_eq] at seen
  rcases Nat.lt_trichotomy r.height bottom.height with low | eq | high
  · have bottomInWay : (runs.any fun b => r.height < b.height &&
        b.height < top.height && b.covers m.1) = true :=
      List.any_eq_true.mpr ⟨bottom, face.bottom_mem,
        by simp [low, face.below, face.covers_bottom (Nat.le_of_lt hl) (Nat.le_of_lt hh)]⟩
    rw [bottomInWay] at seen
    simp at seen
  · exact unique_height distinct hr face.bottom_mem eq
  · have inside := r.mark_inside (ordered r hr) hm
    have onRun : r.covers m.1 = true := by
      simp [Run.covers, Nat.le_of_lt inside.1, Nat.le_of_lt inside.2]
    rw [face.clear r hr high seen.1.1 _ hl hh] at onRun
    contradiction

omit face in
private theorem sum_only {f : Run → Int} {rs : List Run} {b : Run}
    (hm : b ∈ rs) (nd : (rs.map Run.height).Nodup)
    (other : ∀ r ∈ rs, r ≠ b → f r = 0) : (rs.map f).sum = f b := by
  induction rs with
  | nil => simp at hm
  | cons a rs ih =>
    have ⟨notMem, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : a = b
    · subst a
      have none : ∀ r ∈ rs, f r = 0 := by
        intro r hr
        apply other r (List.mem_cons_of_mem _ hr)
        intro eq
        subst r
        exact notMem (List.mem_map_of_mem hr)
      have zeros (xs : List Run) (h : ∀ r ∈ xs, f r = 0) : (xs.map f).sum = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp [h x List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      simp [zeros rs none]
    · have inTail := (List.mem_cons.mp hm).resolve_left (Ne.symm eq)
      simp [other a List.mem_cons_self eq,
        ih inTail tail (fun r hr => other r (List.mem_cons_of_mem _ hr))]

/-- Inside a facing strip the visible turn count comes entirely from the
bottom run. The same equality holds on every subinterval of that strip. -/
theorem visibleBalance_eq_of_geometry (distinct : (runs.map Run.height).Nodup)
    (ordered : ∀ r ∈ runs, r.wellOrdered = true) {a b : Nat}
    (ha : left ≤ a) (hb : b ≤ right) :
    visibleBalance runs top a b = gapBalance a b bottom.marks := by
  unfold visibleBalance
  rw [sum_only face.bottom_mem distinct]
  · unfold gapBalance balanceWhere
    apply congrArg (fun xs : List Mark => balance (xs.map Prod.snd))
    apply List.filter_congr
    intro p hp
    by_cases hp' : a < p.1 ∧ p.1 < b
    · simp [hp'.1, hp'.2, face.visible_bottom (Nat.lt_of_le_of_lt ha hp'.1)
        (Nat.lt_of_lt_of_le hp'.2 hb)]
    · rcases not_and_or.mp hp' with ha | hb
      · simp [ha]
      · simp [hb]
  · intro r hr different
    unfold balanceWhere
    suffices r.marks.filter (fun (x, _) => a < x && x < b && visible runs r top x) = [] by
      rw [this]
      rfl
    apply List.filter_eq_nil_iff.mpr
    intro p hp see
    simp only [Bool.and_eq_true, decide_eq_true_eq] at see
    exact different (face.only_bottom_visible distinct ordered hr hp
      (Nat.lt_of_le_of_lt ha see.1.1) (Nat.lt_of_lt_of_le see.1.2 hb) see.2)

theorem visibleBalance_eq (h : check runs = true) {a b : Nat}
    (ha : left ≤ a) (hb : b ≤ right) :
    visibleBalance runs top a b = gapBalance a b bottom.marks :=
  face.visibleBalance_eq_of_geometry (heights_nodup_of_check h) (List.all_eq_true.mp (ordered_of_check h)) ha hb

end Facing

theorem adjacent_iff {α : Type} (xs : List α) (a b : α) :
    (a, b) ∈ xs.zip xs.tail ↔ ∃ before after, xs = before ++ a :: b :: after := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_iff]
      rintro ⟨before, after, eq⟩
      have len := congrArg List.length eq
      simp at len
      omega
    | cons y ys =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | later)
        · exact ⟨[], ys, rfl⟩
        · obtain ⟨before, after, eq⟩ := ih.mp later
          exact ⟨x :: before, after, congrArg (List.cons x) eq⟩
      · rintro ⟨before, after, eq⟩
        cases before with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at eq
          exact Or.inl ⟨eq.1.symm, eq.2.1.symm⟩
        | cons z before =>
          have tailEq := (List.cons.inj eq).2
          exact Or.inr (ih.mpr ⟨before, after, tailEq⟩)

private def window (left right : Nat) (m : Mark) : Bool := left < m.1 && m.1 < right

private theorem window_adjacent {xs : List Mark} {left right : Nat}
    (sorted : xs.Pairwise (fun p q => p.1 < q.1)) {a b : Mark}
    (pair : (a, b) ∈ (xs.filter (window left right)).zip (xs.filter (window left right)).tail) :
    (a, b) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => simp at pair
  | cons x xs ih =>
    obtain ⟨later, tailSorted⟩ := List.pairwise_cons.mp sorted
    by_cases hx : window left right x = true
    · simp only [List.filter_cons_of_pos hx, List.tail_cons] at pair
      cases eq : xs.filter (window left right) with
      | nil => simp [eq] at pair
      | cons y ys =>
        rw [eq] at pair
        rcases List.mem_cons.mp pair with atHead | inTail
        · have isNext : ∃ tail, xs = y :: tail := by
            have hy := List.mem_filter.mp (show y ∈ xs.filter (window left right) by
              rw [eq]; exact List.mem_cons_self)
            cases xs with
            | nil => simp at eq
            | cons z zs =>
              have hz : window left right z = true := by
                by_cases same : y = z
                · exact same ▸ hy.2
                · have yz := (List.mem_cons.mp hy.1).resolve_left same
                  have xz := later z List.mem_cons_self
                  have zy := (List.pairwise_cons.mp tailSorted).1 y yz
                  simp only [window, Bool.and_eq_true, decide_eq_true_eq] at hx hy ⊢
                  exact ⟨Nat.lt_trans hx.1 xz, Nat.lt_trans zy hy.2.2⟩
              have headEq := (List.cons.inj (by simpa only [List.filter_cons_of_pos hz] using eq)).1
              exact ⟨zs, congrArg (fun u => u :: zs) headEq⟩
          obtain ⟨tail, rfl⟩ := isNext
          exact List.mem_cons.mpr (Or.inl atHead)
        · have inZip := ih tailSorted (by simpa only [eq, List.tail_cons, List.zip] using inTail)
          have ⟨before, after, tailEq⟩ := (adjacent_iff xs a b).mp inZip
          exact (adjacent_iff _ _ _).mpr ⟨x :: before, after, congrArg (List.cons x) tailEq⟩
    · simp only [List.filter_cons_of_neg (show ¬ window left right x from hx)] at pair
      have ⟨before, after, tailEq⟩ := (adjacent_iff xs a b).mp (ih tailSorted pair)
      exact (adjacent_iff _ _ _).mpr ⟨x :: before, after, congrArg (List.cons x) tailEq⟩

private theorem Run.segment_of_adjacent_marks {r : Run} {a b : Mark}
    (pair : (a, b) ∈ r.marksLeftToRight.zip r.marksLeftToRight.tail) :
    (a.1, b.1) ∈ r.segments := by
  obtain ⟨before, after, eq⟩ := (adjacent_iff _ _ _).mp pair
  have points :
      (if r.forward then r.points else r.points.reverse) =
        (if r.forward then r.start else r.finish) ::
          r.marksLeftToRight.map Prod.fst ++ [if r.forward then r.finish else r.start] := by
    cases h : r.forward <;>
      simp [h, Run.points, Run.marksLeftToRight, List.reverse_append, List.map_reverse]
  unfold Run.segments
  rw [points]
  apply (adjacent_iff _ _ _).mpr
  refine ⟨(if r.forward then r.start else r.finish) :: before.map Prod.fst,
    after.map Prod.fst ++ [if r.forward then r.finish else r.start], ?_⟩
  rw [eq]
  simp

namespace Facing

variable {runs : List Run} {top bottom : Run} {left right : Nat}
variable (face : Facing runs top bottom left right)

include face in
private theorem internal_balance (h : check runs = true) {a b : Mark}
    (pair : (a, b) ∈ (top.marksLeftToRight.filter (window left right)).zip
      (top.marksLeftToRight.filter (window left right)).tail) :
    gapBalance a.1 b.1 (bottom.marksLeftToRight.filter (window left right)) = 0 := by
  have ordered := top.marks_increasing (List.all_eq_true.mp (ordered_of_check h) top face.top_mem)
  have adj := window_adjacent ordered pair
  have seg := Run.segment_of_adjacent_marks adj
  obtain ⟨ma, mb⟩ := List.of_mem_zip pair
  have wa := (List.mem_filter.mp ma).2
  have wb := (List.mem_filter.mp (List.mem_of_mem_tail mb)).2
  simp only [window, Bool.and_eq_true, decide_eq_true_eq] at wa wb
  have cover := (constrained_iff runs top a.1 b.1).mpr fun x hx hx' =>
    ⟨bottom, face.bottom_mem, face.below, by have := face.bottom_left; omega,
      by have := face.bottom_right; omega⟩
  have g := balance_of_check h face.top_mem seg cover
  rw [face.visibleBalance_eq h (Nat.le_of_lt wa.1) (Nat.le_of_lt wb.2)] at g
  have sliced :
      (bottom.marksLeftToRight.filter (window left right)).filter
          (fun p => a.1 < p.1 && p.1 < b.1) =
        bottom.marksLeftToRight.filter (fun p => a.1 < p.1 && p.1 < b.1) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases hp : a.1 < p.1 ∧ p.1 < b.1
    · simp [window, hp.1, hp.2, Nat.lt_trans wa.1 hp.1, Nat.lt_trans hp.2 wb.2]
    · rcases not_and_or.mp hp with hm | hm <;> simp [hm]
  unfold gapBalance balanceWhere at *
  rw [sliced]
  cases hr : bottom.forward <;>
    simpa [Run.marksLeftToRight, hr, List.filter_reverse, List.map_reverse, balance_reverse] using g

/-- Extract the strip's two words and boundary imbalances from its coordinates. -/
def extract (top bottom : Run) (left right : Nat) : GluingStrip :=
  let tops := top.marksLeftToRight.filter (window left right)
  let bottoms := bottom.marksLeftToRight.filter (window left right)
  ⟨-leading tops bottoms, trailing tops bottoms, tops.map Prod.snd, bottoms.map Prod.snd⟩

/-- A finite edge strip of a valid ray diagram passes the executable greedy
test, with the boundary balances supplied by its drawing. -/
theorem check_extract (face : Facing runs top bottom left right) (h : check runs = true) :
    (extract top bottom left right).check = true := by
  have sorted r (hr : r ∈ runs) := r.marks_increasing (List.all_eq_true.mp (ordered_of_check h) r hr)
  have matchRays := strip_sublist h face.top_mem face.bottom_mem face.below left right
    (fun _ hl hr => face.covers_bottom (Nat.le_of_lt hl) (Nat.le_of_lt hr))
  rw [GluingStrip.check_iff]
  simp only [extract, Int.neg_neg]
  exact positioned_arrangable ((sorted top face.top_mem).sublist List.filter_sublist)
    ((sorted bottom face.bottom_mem).sublist List.filter_sublist) matchRays
    (fun (a, b) hp => face.internal_balance h hp)

end Facing
end MapFolding.RayDiagram
