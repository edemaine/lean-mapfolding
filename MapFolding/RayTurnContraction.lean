import MapFolding.RaySplice
import MapFolding.ValleyObstruction
import MapFolding.RayWireRemap

/-! Contract a chain of three equal turns. An isolated triple supports a
balanced contraction. For a general triple we construct a shortened
diagram with a simple centerline and matching rays. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Four successive runs of the centerline, together with the rest of the
traversal. The three stations of interest are their first three finishes. -/
structure TurnChain where
  before : List Run
  a : Run
  b : Run
  c : Run
  d : Run
  after : List Run

namespace TurnChain

variable (t : TurnChain)

def runs : List Run := t.before ++ t.a :: t.b :: t.c :: t.d :: t.after
private def outside : List Run := t.before ++ t.after
/-- The runs that survive deletion of the middle two runs. -/
def retained : List Run := t.before ++ t.a :: t.d :: t.after
/-- The left endpoint of the span of the three turn stations. -/
def lo : Nat := min t.a.finish (min t.b.finish t.c.finish)
/-- The right endpoint of the span of the three turn stations. -/
def hi : Nat := max t.a.finish (max t.b.finish t.c.finish)
/-- Membership in the closed span of the three turn stations. -/
def inBand (x : Nat) : Prop := t.lo ≤ x ∧ x ≤ t.hi

private instance (x : Nat) : Decidable (t.inBand x) := by unfold inBand; infer_instance

/-- All three connectors have the same sign in the word. -/
def SameTurn : Prop :=
  (t.d.height < t.c.height ∧ t.c.height < t.b.height ∧ t.b.height < t.a.height) ∨
    (t.a.height < t.b.height ∧ t.b.height < t.c.height ∧ t.c.height < t.d.height)

/-- There are no other stations and no markers in the closed span of
the three connectors. -/
def Isolated : Prop :=
  ¬ t.inBand t.a.start ∧ ¬ t.inBand t.d.finish ∧
    (∀ r ∈ t.before ++ t.after, ¬ t.inBand r.start ∧ ¬ t.inBand r.finish) ∧
    (∀ r ∈ t.runs, ∀ m ∈ r.marks, ¬ t.inBand m.1)

private def station : Nat :=
  if t.a.forward then min t.a.finish t.c.finish else max t.a.finish t.c.finish

private def project (x : Nat) : Nat := if t.inBand x then t.station else x
private def adjust (r : Run) : Run := r.reindex t.project id

/-- Delete the middle runs and move the endpoints of the outer runs to
the inward one of the two outer stations. -/
def contract : List Run := t.retained.map t.adjust

private theorem mem_old_iff (r : Run) :
    r ∈ t.runs ↔ r = t.a ∨ r = t.b ∨ r = t.c ∨ r = t.d ∨ r ∈ t.outside := by
  simp only [runs, outside, List.mem_append, List.mem_cons]
  tauto

private theorem mem_retained_iff (r : Run) :
    r ∈ t.retained ↔ r = t.a ∨ r = t.d ∨ r ∈ t.outside := by
  simp only [retained, outside, List.mem_append, List.mem_cons]
  tauto

/-- A retained run is part of the original diagram. -/
theorem retained_old {r : Run} (mem : r ∈ t.retained) : r ∈ t.runs := by
  rw [t.mem_retained_iff] at mem
  rw [t.mem_old_iff]
  tauto

private theorem outside_old {r : Run} (mem : r ∈ t.outside) : r ∈ t.runs :=
  (t.mem_old_iff r).mpr (.inr (.inr (.inr (.inr mem))))

private theorem a_old : t.a ∈ t.runs := (t.mem_old_iff _).mpr (.inl rfl)
private theorem b_old : t.b ∈ t.runs := (t.mem_old_iff _).mpr (.inr (.inl rfl))
private theorem c_old : t.c ∈ t.runs := (t.mem_old_iff _).mpr (.inr (.inr (.inl rfl)))
private theorem d_old : t.d ∈ t.runs := (t.mem_old_iff _).mpr (.inr (.inr (.inr (.inl rfl))))

private theorem a_retained : t.a ∈ t.retained := (t.mem_retained_iff _).mpr (.inl rfl)
private theorem d_retained : t.d ∈ t.retained := (t.mem_retained_iff _).mpr (.inr (.inl rfl))

/-- Two consecutive entries give an adjacent pair of runs. -/
theorem adjacent {α : Type*} (before after : List α) (a b : α) :
    (a, b) ∈ (before ++ a :: b :: after).zip (before ++ a :: b :: after).tail := by
  induction before with
  | nil => simp
  | cons c before ih => cases before <;> simp_all

private theorem ab (checked : check t.runs = true) : joins t.runs t.a t.b = true :=
  joins_of_check checked (adjacent _ _ _ _)

private theorem bc (checked : check t.runs = true) : joins t.runs t.b t.c = true := by
  apply joins_of_check checked
  simpa only [runs, List.append_assoc, List.singleton_append] using
    (adjacent (t.before ++ [t.a]) (t.d :: t.after) t.b t.c)

private theorem cd (checked : check t.runs = true) : joins t.runs t.c t.d = true := by
  apply joins_of_check checked
  simpa only [runs, List.append_assoc, List.cons_append, List.nil_append] using
    (adjacent (t.before ++ [t.a, t.b]) t.after t.c t.d)

/-- The three joins identify their incident endpoints and reverse traversal. -/
theorem links (checked : check t.runs = true) :
    t.a.finish = t.b.start ∧ t.b.finish = t.c.start ∧ t.c.finish = t.d.start ∧
    t.b.forward = !t.a.forward ∧ t.c.forward = t.a.forward ∧ t.d.forward = !t.a.forward := by
  have joinedAB := t.ab checked
  have joinedBC := t.bc checked
  have joinedCD := t.cd checked
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at joinedAB joinedBC joinedCD
  have bd : t.b.forward = !t.a.forward := by
    have h := joinedAB.1.2
    cases aa : t.a.forward <;> cases bb : t.b.forward <;> simp_all
  have cd : t.c.forward = !t.b.forward := by
    have h := joinedBC.1.2
    cases bb : t.b.forward <;> cases cc : t.c.forward <;> simp_all
  have dd : t.d.forward = !t.c.forward := by
    have h := joinedCD.1.2
    cases cc : t.c.forward <;> cases dd : t.d.forward <;> simp_all
  exact ⟨joinedAB.1.1, joinedBC.1.1, joinedCD.1.1, bd, by simp [cd, bd], by simp [dd, cd, bd]⟩

private theorem bands :
    t.inBand t.a.finish ∧ t.inBand t.b.finish ∧ t.inBand t.c.finish ∧ t.inBand t.station := by
  unfold inBand lo hi station
  split_ifs <;> omega

private theorem project_of_outside {x : Nat} (out : ¬ t.inBand x) : t.project x = x := by
  simp [project, out]

private theorem project_of_inside {x : Nat} (inside : t.inBand x) : t.project x = t.station := by
  simp [project, inside]

private theorem outside_of_point {r : Run} (away : ¬ t.inBand r.start ∧ ¬ t.inBand r.finish)
    (isolated : t.Isolated) (mem : r ∈ t.runs) {x : Nat} (point : x ∈ r.points) :
    ¬ t.inBand x := by
  change x ∈ r.start :: (r.marks.map Prod.fst ++ [r.finish]) at point
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at point
  rcases point with rfl | mm | rfl
  · exact away.1
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mm
    exact isolated.2.2.2 r mem m hm
  · exact away.2

private theorem adjust_marks {r : Run} (isolated : t.Isolated) (mem : r ∈ t.runs) :
    (t.adjust r).marks = r.marks := by
  change r.marks.map _ = r.marks
  rw [← List.map_id r.marks]
  conv_lhs => rw [List.map_id]
  apply List.map_congr_left
  intro m hm
  exact Prod.ext (t.project_of_outside (isolated.2.2.2 r mem m hm)) rfl


private theorem inside_points {r : Run} {x : Nat} (retained : r ∈ t.retained)
    (point : x ∈ r.points) (inBand : t.inBand x) (isolated : t.Isolated) :
    (r = t.a ∧ x = t.a.finish) ∨ (r = t.d ∧ x = t.d.start) := by
  have original := t.retained_old retained
  rcases (t.mem_retained_iff r).mp retained with rfl | rfl | out
  · change x ∈ t.a.start :: (t.a.marks.map Prod.fst ++ [t.a.finish]) at point
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at point
    rcases point with rfl | marked | rfl
    · exact (isolated.1 inBand).elim
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp marked
      exact (isolated.2.2.2 t.a original m hm inBand).elim
    · exact .inl ⟨rfl, rfl⟩
  · change x ∈ t.d.start :: (t.d.marks.map Prod.fst ++ [t.d.finish]) at point
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at point
    rcases point with rfl | marked | rfl
    · exact .inr ⟨rfl, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp marked
      exact (isolated.2.2.2 t.d original m hm inBand).elim
    · exact (isolated.2.1 inBand).elim
  · exact (t.outside_of_point (isolated.2.2.1 r out) isolated original point inBand).elim

private theorem local_coordinates {r : Run} (retained : r ∈ t.retained) (same : t.SameTurn)
    (isolated : t.Isolated) : CoordinateOrder [r] t.project id where
  x := by
    intro x y hx hy
    have get (p : Nat) (h : p ∈ abscissas [r]) : p ∈ r.points := by simpa [abscissas] using h
    have station := t.bands.2.2.2
    by_cases xb : t.inBand x <;> by_cases yb : t.inBand y
    · have ax := t.inside_points retained (get x hx) xb isolated
      have ay := t.inside_points retained (get y hy) yb isolated
      have distinct : t.a ≠ t.d := by
        intro eq
        have height := congrArg Run.height eq
        unfold SameTurn at same
        omega
      have eq : x = y := by
        rcases ax with ⟨rx, xx⟩ | ⟨rx, xx⟩ <;> rcases ay with ⟨ry, yy⟩ | ⟨ry, yy⟩
        · exact xx.trans yy.symm
        · exact (distinct (rx.symm.trans ry)).elim
        · exact (distinct (ry.symm.trans rx)).elim
        · exact xx.trans yy.symm
      simp [eq]
    · rw [t.project_of_inside xb, t.project_of_outside yb]
      unfold inBand at xb yb station
      omega
    · rw [t.project_of_outside xb, t.project_of_inside yb]
      unfold inBand at xb yb station
      omega
    · rw [t.project_of_outside xb, t.project_of_outside yb]
  y := by simp

private theorem adjust_ordered {r : Run} (retained : r ∈ t.retained) (same : t.SameTurn)
    (isolated : t.Isolated) :
    (t.adjust r).wellOrdered = r.wellOrdered :=
  (t.local_coordinates retained same isolated).wellOrdered (by simp)

private theorem adjust_segments {r : Run} (retained : r ∈ t.retained) (same : t.SameTurn)
    (isolated : t.Isolated) :
    (t.adjust r).segments = r.segments.map (fun (x, y) => (t.project x, t.project y)) :=
  (t.local_coordinates retained same isolated).segments (by simp)

private theorem adjust_forward {r : Run} (retained : r ∈ t.retained) (same : t.SameTurn)
    (isolated : t.Isolated) :
    (t.adjust r).forward = r.forward := by
  unfold adjust Run.forward
  change decide (t.project r.start < t.project r.finish) = decide (r.start < r.finish)
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact (t.local_coordinates retained same isolated).x (by simp [abscissas, Run.points])
      (by simp [abscissas, Run.points]))

private theorem adjust_height (r : Run) : (t.adjust r).height = r.height := rfl

private theorem adjust_outside {r : Run} (out : r ∈ t.outside) (isolated : t.Isolated) :
    t.adjust r = r := by
  have ends := isolated.2.2.1 r out
  have marks := t.adjust_marks isolated (t.outside_old out)
  have start : (t.adjust r).start = r.start := t.project_of_outside ends.1
  have finish : (t.adjust r).finish = r.finish := t.project_of_outside ends.2
  have height := t.adjust_height r
  cases h : t.adjust r
  cases r
  rw [h] at start finish height marks
  simp only [Run.mk.injEq]
  exact ⟨start, finish, height, marks⟩

private theorem a_start (isolated : t.Isolated) : (t.adjust t.a).start = t.a.start :=
  t.project_of_outside isolated.1
private theorem a_finish : (t.adjust t.a).finish = t.station :=
  t.project_of_inside t.bands.1
private theorem d_start (checked : check t.runs = true) : (t.adjust t.d).start = t.station :=
  t.project_of_inside ((t.links checked).2.2.1 ▸ t.bands.2.2.1)
private theorem d_finish (isolated : t.Isolated) : (t.adjust t.d).finish = t.d.finish :=
  t.project_of_outside isolated.2.1


private theorem ordered_old (checked : check t.runs = true) {r : Run} (mem : r ∈ t.runs) :
    r.wellOrdered = true := List.all_eq_true.mp (ordered_of_check checked) r mem

private theorem band_shape (checked : check t.runs = true) :
    (if t.a.forward then t.lo = t.b.finish ∧ t.lo < t.station
      else t.hi = t.b.finish ∧ t.station < t.hi) := by
  have path := t.links checked
  have bNon := t.b.start_ne_finish (t.ordered_old checked t.b_old)
  have cNon := t.c.start_ne_finish (t.ordered_old checked t.c_old)
  cases f : t.a.forward
  · have bb : t.b.forward = true := by simpa only [f, Bool.not_false] using path.2.2.2.1
    have bDir : t.b.start < t.b.finish := of_decide_eq_true bb
    have cc : t.c.forward = false := path.2.2.2.2.1.trans f
    have cDir : ¬ t.c.start < t.c.finish := of_decide_eq_false cc
    simp only [f, Bool.false_eq_true, ↓reduceIte, hi, station]
    omega
  · have bb : t.b.forward = false := by simpa only [f, Bool.not_true] using path.2.2.2.1
    have bDir : ¬ t.b.start < t.b.finish := of_decide_eq_false bb
    have cc : t.c.forward = true := path.2.2.2.2.1.trans f
    have cDir : t.c.start < t.c.finish := of_decide_eq_true cc
    simp only [f, ↓reduceIte, lo, station]
    omega

private theorem middle_in_band (checked : check t.runs = true) {r : Run} (which : r = t.b ∨ r = t.c)
    {x : Nat} (covers : r.left ≤ x ∧ x ≤ r.right) : t.inBand x := by
  have path := t.links checked
  obtain ⟨a, b, c, _⟩ := t.bands
  rcases which with rfl | rfl
  · unfold Run.left Run.right at covers
    rw [← path.1] at covers
    unfold inBand at *
    omega
  · unfold Run.left Run.right at covers
    rw [← path.2.1] at covers
    unfold inBand at *
    omega

private theorem comparison_outside {x p : Nat} (out : ¬ t.inBand x) :
    (t.project p ≤ x ↔ p ≤ x) ∧ (x ≤ t.project p ↔ x ≤ p) := by
  by_cases inside : t.inBand p
  · rw [t.project_of_inside inside]
    have center := t.bands.2.2.2
    unfold inBand at *
    omega
  · rw [t.project_of_outside inside]
    exact ⟨Iff.rfl, Iff.rfl⟩

private theorem covers_at_outside (r : Run) {x : Nat} (out : ¬ t.inBand x) :
    (t.adjust r).covers x = r.covers x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Run.covers, Run.left, Run.right, Bool.and_eq_true, decide_eq_true_eq,
    min_le_iff, le_max_iff, adjust, Run.reindex, t.comparison_outside out]
  
private theorem half_open_at_outside (r : Run) {x : Nat} (out : x < t.lo ∨ t.hi ≤ x) :
    ((t.adjust r).left ≤ x ∧ x < (t.adjust r).right) ↔ (r.left ≤ x ∧ x < r.right) := by
  have changeLe (p : Nat) : t.project p ≤ x ↔ p ≤ x := by
    by_cases inside : t.inBand p
    · rw [t.project_of_inside inside]
      have center := t.bands.2.2.2
      unfold inBand at *
      omega
    · rw [t.project_of_outside inside]
  have changeLt (p : Nat) : x < t.project p ↔ x < p := by
    simpa only [not_le] using not_congr (changeLe p)
  simp only [Run.left, Run.right, adjust, Run.reindex, min_le_iff, lt_max_iff, changeLe, changeLt]

private theorem outside_covers_band {r : Run} (out : r ∈ t.outside) (isolated : t.Isolated)
    {x y : Nat} (xb : t.inBand x) (yb : t.inBand y) (cover : r.covers x = true) :
    r.left ≤ y ∧ y < r.right := by
  have ends := isolated.2.2.1 r out
  have bounds : r.left ≤ x ∧ x ≤ r.right := by
    obtain ⟨l, h⟩ := Bool.and_eq_true_iff.mp cover
    exact ⟨of_decide_eq_true l, of_decide_eq_true h⟩
  simp only [Run.left, Run.right, inBand] at ends xb yb bounds ⊢
  omega

private theorem unmarked_middle (checked : check t.runs = true) (isolated : t.Isolated)
    {r : Run} (which : r = t.b ∨ r = t.c) : r.marks = [] := by
  have member : r ∈ t.runs := by rcases which with rfl | rfl; exact t.b_old; exact t.c_old
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m marked
  have inside := r.mark_inside (t.ordered_old checked member) marked
  exact isolated.2.2.2 r member m marked
    (t.middle_in_band checked which ⟨inside.1.le, inside.2.le⟩)


private theorem outer_stations_distinct (checked : check t.runs = true) :
    t.a.finish ≠ t.c.finish := by
  have nodup := (RunConnections.of_check checked).stations
  have finishes : (t.runs.map Run.finish).Nodup :=
    List.Nodup.of_append_right (by simpa only [stationAbscissas] using nodup)
  have rest := List.Nodup.of_append_right (by simpa only [runs, List.map_append] using finishes :
    (t.before.map Run.finish ++ (t.a :: t.b :: t.c :: t.d :: t.after).map Run.finish).Nodup)
  simp only [List.map_cons, List.nodup_cons] at rest
  exact fun eq => rest.1 (by simp [eq])

private theorem endpoints_of_direction (r : Run) :
    if r.forward then r.left = r.start ∧ r.right = r.finish
    else r.left = r.finish ∧ r.right = r.start := by
  cases f : r.forward
  · have le : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false f)
    simp [Run.left, Run.right, min_eq_right le, max_eq_left le]
  · have le : r.start ≤ r.finish := Nat.le_of_lt (of_decide_eq_true f)
    simp [Run.left, Run.right, min_eq_left le, max_eq_right le]

private theorem outer_extents (checked : check t.runs = true) :
    if t.a.forward then t.a.right = t.a.finish ∧ t.d.right = t.c.finish
    else t.a.left = t.a.finish ∧ t.d.left = t.c.finish := by
  have da := (t.links checked).2.2.2.2.2
  have ds := (t.links checked).2.2.1
  have aEnds := endpoints_of_direction t.a
  have dEnds := endpoints_of_direction t.d
  cases f : t.a.forward
  · simp only [f, Bool.not_false] at da
    simp only [f, Bool.false_eq_true, ↓reduceIte] at aEnds ⊢
    simp only [da, ↓reduceIte] at dEnds
    exact ⟨aEnds.1, dEnds.1.trans ds.symm⟩
  · simp only [f, Bool.not_true] at da
    simp only [f, ↓reduceIte] at aEnds ⊢
    simp only [da, Bool.false_eq_true, ↓reduceIte] at dEnds
    exact ⟨aEnds.2, dEnds.2.trans ds.symm⟩

private theorem adjust_extents (checked : check t.runs = true) (same : t.SameTurn)
    (isolated : t.Isolated) :
    if t.a.forward then (t.adjust t.a).right = t.station ∧ (t.adjust t.d).right = t.station
    else (t.adjust t.a).left = t.station ∧ (t.adjust t.d).left = t.station := by
  have da := (t.links checked).2.2.2.2.2
  have aDir := t.adjust_forward t.a_retained same isolated
  have dDir := t.adjust_forward t.d_retained same isolated
  rw [da] at dDir
  have aEnds := endpoints_of_direction (t.adjust t.a)
  have dEnds := endpoints_of_direction (t.adjust t.d)
  cases f : t.a.forward
  · simp only [f, Bool.not_false] at aDir dDir
    simp only [aDir, Bool.false_eq_true, ↓reduceIte] at aEnds ⊢
    simp only [dDir, ↓reduceIte] at dEnds
    exact ⟨aEnds.1.trans t.a_finish, dEnds.1.trans (t.d_start checked)⟩
  · simp only [f, Bool.not_true] at aDir dDir
    simp only [aDir, ↓reduceIte] at aEnds ⊢
    simp only [dDir, Bool.false_eq_true, ↓reduceIte] at dEnds
    exact ⟨aEnds.2.trans t.a_finish, dEnds.2.trans (t.d_start checked)⟩

private theorem exterior_probe (checked : check t.runs = true) (same : t.SameTurn)
    (isolated : t.Isolated) :
    ∃ x, t.inBand x ∧ ¬ ((t.adjust t.a).left ≤ x ∧ x < (t.adjust t.a).right) ∧
      ¬ ((t.adjust t.d).left ≤ x ∧ x < (t.adjust t.d).right) := by
  have extents := t.adjust_extents checked same isolated
  cases f : t.a.forward
  · have different := t.outer_stations_distinct checked
    have shape := t.band_shape checked
    simp only [f, Bool.false_eq_true, ↓reduceIte] at extents shape
    have probe : t.lo < t.station := by
      simp only [station, f, Bool.false_eq_true, ↓reduceIte, lo]
      omega
    exact ⟨t.lo, ⟨le_rfl, probe.le.trans t.bands.2.2.2.2⟩,
      by rw [extents.1]; omega, by rw [extents.2]; omega⟩
  · simp only [f, ↓reduceIte] at extents
    exact ⟨t.station, t.bands.2.2.2, by rw [extents.1]; omega, by rw [extents.2]; omega⟩

private theorem middle_covers_outer (checked : check t.runs = true) {x : Nat}
    (lo : t.lo ≤ x) (hi : x < t.hi) :
    (t.a.left ≤ x ∧ x < t.a.right → t.b.left ≤ x ∧ x < t.b.right) ∧
      (t.d.left ≤ x ∧ x < t.d.right → t.c.left ≤ x ∧ x < t.c.right) := by
  have path := t.links checked
  have shape := t.band_shape checked
  have outer := t.outer_extents checked
  have bEnds := endpoints_of_direction t.b
  have cEnds := endpoints_of_direction t.c
  cases f : t.a.forward
  · have bd : t.b.forward = true := by simpa only [f, Bool.not_false] using path.2.2.2.1
    have cd : t.c.forward = false := path.2.2.2.2.1.trans f
    simp only [f, Bool.false_eq_true, ↓reduceIte] at shape outer
    simp only [bd, ↓reduceIte] at bEnds
    simp only [cd, Bool.false_eq_true, ↓reduceIte] at cEnds
    omega
  · have bd : t.b.forward = false := by simpa only [f, Bool.not_true] using path.2.2.2.1
    have cd : t.c.forward = true := path.2.2.2.2.1.trans f
    simp only [f, ↓reduceIte] at shape outer
    simp only [bd, Bool.false_eq_true, ↓reduceIte] at bEnds
    simp only [cd, ↓reduceIte] at cEnds
    omega


private theorem endpoint_band_outer {r : Run} (which : r = t.a ∨ r = t.d)
    (checked : check t.runs = true) (same : t.SameTurn) (isolated : t.Isolated)
    {p : Nat} (point : p ∈ r.points) (pb : t.inBand p) :
    if t.a.forward then p = r.right else p = r.left := by
  have distinct : t.a ≠ t.d := by
    intro eq
    have h := congrArg Run.height eq
    unfold SameTurn at same
    omega
  have extent := t.outer_extents checked
  rcases which with rfl | rfl
  · have hp := t.inside_points t.a_retained point pb isolated
    have eq : p = t.a.finish := by
      rcases hp with h | h
      · exact h.2
      · exact (distinct h.1).elim
    cases f : t.a.forward <;> simp_all
  · have hp := t.inside_points t.d_retained point pb isolated
    have eq : p = t.c.finish := by
      rcases hp with h | h
      · exact (distinct h.1.symm).elim
      · exact h.2.trans (t.links checked).2.2.1.symm
    cases f : t.a.forward <;> simp_all

private theorem own_probe {r : Run} (which : r = t.a ∨ r = t.d)
    (checked : check t.runs = true) (same : t.SameTurn) (isolated : t.Isolated)
    {l h x : Nat} (seg : (l, h) ∈ r.segments) (inside : l ≤ x ∧ x < h)
    (atBand : t.lo ≤ x ∧ x < t.hi) :
    ∃ y, t.inBand y ∧ t.project l ≤ y ∧ y < t.project h := by
  have member : r ∈ t.runs := by rcases which with rfl | rfl; exact t.a_old; exact t.d_old
  have ordered := t.ordered_old checked member
  obtain ⟨lp, hp⟩ := Run.segment_endpoints_mem seg
  obtain ⟨lr, _⟩ := r.point_between_edges ordered lp
  obtain ⟨_, hr⟩ := r.point_between_edges ordered hp
  have shape := t.band_shape checked
  have extent := t.outer_extents checked
  cases f : t.a.forward
  · simp only [f, Bool.false_eq_true, ↓reduceIte] at shape extent
    have side : t.lo ≤ r.left := by
      rcases which with rfl | rfl <;>
        have ha := t.bands.1.1 <;> have hc := t.bands.2.2.1.1 <;> omega
    have lb : t.inBand l := by
      unfold inBand
      omega
    have hOut : ¬ t.inBand h := by
      intro hb
      have eq := t.endpoint_band_outer which checked same isolated hp hb
      simp only [f, Bool.false_eq_true, ↓reduceIte] at eq
      omega
    have probeMem : t.inBand (t.hi - 1) := by
      have bound := t.bands.2.2.2.1
      unfold inBand
      omega
    refine ⟨t.hi - 1, probeMem, ?_⟩
    rw [t.project_of_inside lb, t.project_of_outside hOut]
    unfold inBand at hOut
    omega
  · simp only [f, ↓reduceIte] at shape extent
    have side : r.right ≤ t.hi := by
      rcases which with rfl | rfl <;>
        have ha := t.bands.1.2 <;> have hc := t.bands.2.2.1.2 <;> omega
    have hb : t.inBand h := by
      unfold inBand
      omega
    have lOut : ¬ t.inBand l := by
      intro lb
      have eq := t.endpoint_band_outer which checked same isolated lp lb
      simp only [f, ↓reduceIte] at eq
      omega
    have probeMem : t.inBand t.lo :=
      ⟨le_rfl, t.bands.2.2.2.1.trans t.bands.2.2.2.2⟩
    refine ⟨t.lo, probeMem, ?_⟩
    rw [t.project_of_outside lOut, t.project_of_inside hb]
    unfold inBand at lOut
    omega

private theorem original_coverage_at_probe {r : Run} {l h y x : Nat}
    (covered : constrained t.contract (t.adjust r) (t.project l) (t.project h) = true)
    (probe : t.project l ≤ y ∧ y < t.project h)
    (inBandY : t.inBand y) (inBandX : t.inBand x) (isolated : t.Isolated)
    (outside : ∀ s ∈ t.retained, s.height < r.height →
      (t.adjust s).left ≤ y → y < (t.adjust s).right → s ∈ t.outside) :
    ∃ s ∈ t.runs, s.height < r.height ∧ s.left ≤ x ∧ x < s.right := by
  obtain ⟨s, mem, lower, lo, hi⟩ := (constrained_iff _ _ _ _).mp covered y probe.1 probe.2
  obtain ⟨orig, hm, rfl⟩ := List.mem_map.mp mem
  have outside := outside orig hm lower lo hi
  have unchanged := t.adjust_outside outside isolated
  rw [unchanged] at lo hi
  have covers : orig.covers y = true := by simp [Run.covers, lo, hi.le]
  exact ⟨orig, t.outside_old outside, lower, t.outside_covers_band outside isolated inBandY inBandX covers⟩

private theorem constrained_pullback {r : Run} (mem : r ∈ t.retained) {l h : Nat}
    (seg : (l, h) ∈ r.segments) (checked : check t.runs = true) (same : t.SameTurn)
    (isolated : t.Isolated)
    (covered : constrained t.contract (t.adjust r) (t.project l) (t.project h) = true) :
    constrained t.runs r l h = true := by
  apply (constrained_iff _ _ _ _).mpr
  intro x lx xh
  by_cases atBand : t.lo ≤ x ∧ x < t.hi
  · have xBand : t.inBand x := ⟨atBand.1, atBand.2.le⟩
    obtain ⟨lp, hp⟩ := Run.segment_endpoints_mem seg
    have ordered := t.ordered_old checked (t.retained_old mem)
    have bounds : r.left ≤ x ∧ x < r.right :=
      ⟨(r.point_between_edges ordered lp).1.trans lx, xh.trans_le (r.point_between_edges ordered hp).2⟩
    rcases (t.mem_retained_iff r).mp mem with rfl | rfl | other
    · by_cases high : t.b.height < t.a.height
      · exact ⟨t.b, t.b_old, high, (t.middle_covers_outer checked atBand.1 atBand.2).1 bounds⟩
      · obtain ⟨y, yBand, probe⟩ := t.own_probe (.inl rfl) checked same isolated seg ⟨lx, xh⟩ atBand
        refine t.original_coverage_at_probe covered probe yBand xBand isolated ?_
        intro s hm hs _ _
        rcases (t.mem_retained_iff s).mp hm with rfl | rfl | away
        · omega
        · unfold SameTurn at same
          omega
        · exact away
    · by_cases high : t.c.height < t.d.height
      · exact ⟨t.c, t.c_old, high, (t.middle_covers_outer checked atBand.1 atBand.2).2 bounds⟩
      · obtain ⟨y, yBand, probe⟩ := t.own_probe (.inr rfl) checked same isolated seg ⟨lx, xh⟩ atBand
        refine t.original_coverage_at_probe covered probe yBand xBand isolated ?_
        intro s hm hs _ _
        rcases (t.mem_retained_iff s).mp hm with rfl | rfl | away
        · unfold SameTurn at same
          omega
        · omega
        · exact away
    · obtain ⟨y, yBand, noA, noD⟩ := t.exterior_probe checked same isolated
      have lOut := t.outside_of_point (isolated.2.2.1 r other) isolated (t.outside_old other) lp
      have hOut := t.outside_of_point (isolated.2.2.1 r other) isolated (t.outside_old other) hp
      have probe : t.project l ≤ y ∧ y < t.project h := by
        rw [t.project_of_outside lOut, t.project_of_outside hOut]
        unfold inBand at *
        omega
      refine t.original_coverage_at_probe covered probe yBand xBand isolated ?_
      intro s hm _ sl sh
      rcases (t.mem_retained_iff s).mp hm with rfl | rfl | away
      · exact (noA ⟨sl, sh⟩).elim
      · exact (noD ⟨sl, sh⟩).elim
      · exact away
  · have away : x < t.lo ∨ t.hi ≤ x := by omega
    have projected : t.project l ≤ x ∧ x < t.project h := by
      have get (p : Nat) : t.project p ≤ x ↔ p ≤ x := by
        by_cases inside : t.inBand p
        · rw [t.project_of_inside inside]
          have yBand := t.bands.2.2.2
          unfold inBand at *
          omega
        · rw [t.project_of_outside inside]
      exact ⟨(get l).mpr lx, Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt xh) ((get _).mp h))⟩
    obtain ⟨s, hs, lower, cover⟩ := (constrained_iff _ _ _ _).mp covered x projected.1 projected.2
    obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hs
    exact ⟨orig, t.retained_old ho, lower, (t.half_open_at_outside orig away).mp cover⟩


private theorem retained_sublist : t.retained.Sublist t.runs := by
  apply List.Sublist.append (List.Sublist.refl _)
  exact .cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))

private theorem height_nodup (checked : check t.runs = true) :
    (t.contract.map Run.height).Nodup := by
  simp only [contract, List.map_map, Function.comp_def, adjust_height]
  exact (t.retained_sublist.map Run.height).nodup (heights_nodup_of_check checked)

private theorem missing_middle_outside (checked : check t.runs = true) {x : Nat}
    (out : ¬ t.inBand x) {r : Run} (mem : r ∈ t.runs) (covers : r.covers x = true) :
    r ∈ t.retained := by
  obtain ⟨le, ge⟩ := Bool.and_eq_true_iff.mp covers
  have bounds : r.left ≤ x ∧ x ≤ r.right := ⟨of_decide_eq_true le, of_decide_eq_true ge⟩
  rcases (t.mem_old_iff r).mp mem with rfl | rfl | rfl | rfl | outside
  · exact t.a_retained
  · exact (out (t.middle_in_band checked (.inl rfl) bounds)).elim
  · exact (out (t.middle_in_band checked (.inr rfl) bounds)).elim
  · exact t.d_retained
  · exact (t.mem_retained_iff r).mpr (.inr (.inr outside))

private theorem adjust_visible (checked : check t.runs = true)
    (a r : Run) {x : Nat} (out : ¬ t.inBand x) :
    visible t.contract (t.adjust a) (t.adjust r) x = visible t.runs a r x := by
  have blockers :
      t.contract.any (fun s => a.height < s.height && s.height < r.height && s.covers x) =
        t.runs.any (fun s => a.height < s.height && s.height < r.height && s.covers x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [contract, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨s, ⟨orig, kept, rfl⟩, obstructs⟩
      change (decide (a.height < orig.height) && decide (orig.height < r.height) && (t.adjust orig).covers x) = true at obstructs
      rw [t.covers_at_outside orig out] at obstructs
      exact ⟨orig, t.retained_old kept, obstructs⟩
    · rintro ⟨s, hs, obstructs⟩
      have cov := (Bool.and_eq_true_iff.mp obstructs).2
      refine ⟨t.adjust s, ⟨s, t.missing_middle_outside checked out hs cov, rfl⟩, ?_⟩
      change (decide (a.height < s.height) && decide (s.height < r.height) && (t.adjust s).covers x) = true
      rw [t.covers_at_outside s out]
      exact obstructs
  change (decide (a.height < r.height) && (t.adjust r).covers x &&
      !(t.contract.any fun s => a.height < s.height && s.height < r.height && s.covers x)) =
    (decide (a.height < r.height) && r.covers x &&
      !(t.runs.any fun s => a.height < s.height && s.height < r.height && s.covers x))
  rw [t.covers_at_outside r out, blockers]

private theorem adjust_visibleBalance (checked : check t.runs = true) (isolated : t.Isolated)
    (r : Run) (l h : Nat) :
    visibleBalance t.contract (t.adjust r) (t.project l) (t.project h) =
      visibleBalance t.runs r l h := by
  let oldTerm (s : Run) :=
    balanceWhere (fun m => l < m.1 && m.1 < h && visible t.runs s r m.1) s.marks
  let newTerm (s : Run) :=
    balanceWhere (fun m => t.project l < m.1 && m.1 < t.project h &&
      visible t.contract s (t.adjust r) m.1) s.marks
  have agree (s : Run) (hs : s ∈ t.retained) : newTerm (t.adjust s) = oldTerm s := by
    have old := t.retained_old hs
    unfold newTerm oldTerm
    rw [t.adjust_marks isolated old]
    unfold balanceWhere
    congr 1
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro m hm
    have out := isolated.2.2.2 s old m hm
    have lower : t.project l < m.1 ↔ l < m.1 := by
      simpa only [not_le] using not_congr (t.comparison_outside (p := l) out).2
    have upper : m.1 < t.project h ↔ m.1 < h := by
      simpa only [not_le] using not_congr (t.comparison_outside (p := h) out).1
    simp only [lower, upper, t.adjust_visible checked s r out]
  change (t.contract.map newTerm).sum = (t.runs.map oldTerm).sum
  have terms : t.retained.map (newTerm ∘ t.adjust) = t.retained.map oldTerm :=
    List.map_congr_left agree
  rw [contract, List.map_map, terms]
  have bEmpty := t.unmarked_middle checked isolated (.inl rfl : t.b = t.b ∨ t.b = t.c)
  have cEmpty := t.unmarked_middle checked isolated (.inr rfl : t.c = t.b ∨ t.c = t.c)
  have bz : oldTerm t.b = 0 := by simp [oldTerm, bEmpty, balanceWhere, balance]
  have cz : oldTerm t.c = 0 := by simp [oldTerm, cEmpty, balanceWhere, balance]
  simp [retained, runs, bz, cz]

private theorem adjust_matched (checked : check t.runs = true) (isolated : t.Isolated) :
    matchingRays t.contract = true := by
  simp only [matchingRays, List.all_eq_true]
  intro r hr m hm s hs
  obtain ⟨old, kr, rfl⟩ := List.mem_map.mp hr
  obtain ⟨low, kl, rfl⟩ := List.mem_map.mp hs
  have or := t.retained_old kr
  have ol := t.retained_old kl
  rw [t.adjust_marks isolated or] at hm
  have out := isolated.2.2.2 old or m hm
  rw [t.adjust_height, t.adjust_height, t.covers_at_outside low out, t.adjust_marks isolated ol]
  by_cases test : (decide (low.height < old.height) && low.covers m.1) = true
  · have both := Bool.and_eq_true_iff.mp test
    have found := match_of_check checked or ol hm (of_decide_eq_true both.1) both.2
    simp [test, found]
  · simp [test]

private theorem adjust_balanced (checked : check t.runs = true) (same : t.SameTurn)
    (isolated : t.Isolated) : balancedSegments t.contract = true := by
  simp only [balancedSegments, List.all_eq_true]
  intro r hr p segment
  obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hr
  rw [t.adjust_segments mem same isolated] at segment
  obtain ⟨⟨l, h⟩, oldSeg, rfl⟩ := List.mem_map.mp segment
  cases cov : constrained t.contract (t.adjust old) (t.project l) (t.project h)
  · simp
  · have original := t.constrained_pullback mem oldSeg checked same isolated cov
    have balance := balance_of_check checked (t.retained_old mem) oldSeg original
    simp [t.adjust_visibleBalance checked isolated, balance]

private theorem run_conditions (checked : check t.runs = true) (same : t.SameTurn)
    (isolated : t.Isolated) : RunConditions t.contract := by
  refine ⟨?_, t.height_nodup checked, t.adjust_matched checked isolated, t.adjust_balanced checked same isolated⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨old, kept, rfl⟩ := List.mem_map.mp hr
  rw [t.adjust_ordered kept same isolated]
  exact t.ordered_old checked (t.retained_old kept)


private theorem shortcut_clear {r : Run} (out : r ∈ t.outside) (checked : check t.runs = true)
    (same : t.SameTurn) (isolated : t.Isolated)
    (between : min t.a.height t.d.height < r.height ∧ r.height < max t.a.height t.d.height) :
    r.covers t.station = false := by
  apply Bool.eq_false_iff.mpr
  intro cover
  have bHeight : r.height ≠ t.b.height := by
    intro eq
    have sameRun := List.inj_on_of_nodup_map (heights_nodup_of_check checked) (t.outside_old out) t.b_old eq
    have no := (isolated.2.2.1 _ out).2
    rw [sameRun] at no
    exact no t.bands.2.1
  have cHeight : r.height ≠ t.c.height := by
    intro eq
    have sameRun := List.inj_on_of_nodup_map (heights_nodup_of_check checked) (t.outside_old out) t.c_old eq
    have no := (isolated.2.2.1 _ out).2
    rw [sameRun] at no
    exact no t.bands.2.2.1
  have atA := t.outside_covers_band out isolated t.bands.2.2.2 t.bands.1 cover
  have atB := t.outside_covers_band out isolated t.bands.2.2.2 t.bands.2.1 cover
  have atC := t.outside_covers_band out isolated t.bands.2.2.2 t.bands.2.2.1 cover
  have intermediate :
      (min t.a.height t.b.height < r.height ∧ r.height < max t.a.height t.b.height) ∨
      (min t.b.height t.c.height < r.height ∧ r.height < max t.b.height t.c.height) ∨
      (min t.c.height t.d.height < r.height ∧ r.height < max t.c.height t.d.height) := by
    rcases same with desc | asc <;> omega
  rcases intermediate with h | h | h
  · exact (avoids_connector_of_between (t.ab checked) (t.outside_old out) h) (by simp [atA.1, atA.2.le])
  · exact (avoids_connector_of_between (t.bc checked) (t.outside_old out) h) (by simp [atB.1, atB.2.le])
  · exact (avoids_connector_of_between (t.cd checked) (t.outside_old out) h) (by simp [atC.1, atC.2.le])

private theorem join_shortcut (checked : check t.runs = true) (same : t.SameTurn) (isolated : t.Isolated) :
    joins t.contract (t.adjust t.a) (t.adjust t.d) = true := by
  simp only [joins, t.a_finish, t.d_start checked, beq_self_eq_true, Bool.true_and, adjust_height,
    t.adjust_forward t.a_retained same isolated, t.adjust_forward t.d_retained same isolated]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [(t.links checked).2.2.2.2.2]
    cases t.a.forward <;> rfl
  · apply List.all_eq_true.mpr
    intro r hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    rw [adjust_height]
    rcases (t.mem_retained_iff s).mp hs with rfl | rfl | outside
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      exact Or.inl (decide_eq_false (by omega))
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      exact Or.inl (decide_eq_false (by omega))
    · rw [t.adjust_outside outside isolated]
      by_cases between : min t.a.height t.d.height < s.height ∧ s.height < max t.a.height t.d.height
      · simp [t.shortcut_clear outside checked same isolated between]
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
        exact Or.inl (decide_eq_false between)

private theorem join_preserved {u v : Run} (hu : u ∈ t.retained) (hv : v ∈ t.retained)
    (oldJoin : joins t.runs u v = true) (away : ¬ t.inBand u.finish)
    (same : t.SameTurn) (isolated : t.Isolated) :
    joins t.contract (t.adjust u) (t.adjust v) = true := by
  have previous := oldJoin
  simp only [joins, Bool.and_eq_true] at previous
  have eq := beq_iff_eq.mp previous.1.1
  have outV : ¬ t.inBand v.start := eq ▸ away
  have up : (t.adjust u).finish = u.finish := t.project_of_outside away
  have vp : (t.adjust v).start = v.start := t.project_of_outside outV
  simp only [joins, Bool.and_eq_true, up, vp, adjust_height,
    t.adjust_forward hu same isolated, t.adjust_forward hv same isolated]
  refine ⟨previous.1, ?_⟩
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨old, kept, rfl⟩ := List.mem_map.mp hs
  rw [adjust_height, t.covers_at_outside old away]
  exact List.all_eq_true.mp previous.2 old (t.retained_old kept)

private def adjacentPairs {α : Type*} (l : List α) := l.zip l.tail

private theorem adjacent_split {α : Type*} (before after : List α) (a b : α) :
    adjacentPairs (before ++ a :: b :: after) =
      adjacentPairs (before ++ [a]) ++ (a, b) :: adjacentPairs (b :: after) := by
  induction before with
  | nil => rfl
  | cons c before ih =>
    cases before with
    | nil => rfl
    | cons d rest =>
      simp only [List.cons_append, adjacentPairs, List.tail_cons, List.zip_cons_cons] at ih ⊢
      rw [ih]

private theorem adjacent_map {α β : Type*} (f : α → β) (xs : List α) :
    adjacentPairs (xs.map f) = (adjacentPairs xs).map (Prod.map f f) := by
  simp [adjacentPairs, ← List.map_tail, List.zip_map]

private theorem preceding_member {α : Type*} {before : List α} {a u v : α}
    (mem : (u,v) ∈ adjacentPairs (before ++ [a])) : u ∈ before := by
  induction before with
  | nil => simp [adjacentPairs] at mem
  | cons r rest ih =>
    cases rest with
    | nil => simp_all [adjacentPairs]
    | cons s tail =>
      change (u,v) ∈ (r,s) :: adjacentPairs (s :: (tail ++ [a])) at mem
      exact (List.mem_cons.mp mem).elim
        (fun eq => List.mem_cons.mpr (.inl (congrArg Prod.fst eq)))
        (fun later => List.mem_cons_of_mem _ (ih later))

private theorem contracted_connectors (checked : check t.runs = true) (same : t.SameTurn)
    (isolated : t.Isolated) :
    ∀ u v, (u,v) ∈ adjacentPairs t.contract → joins t.contract u v = true := by
  intro u v mem
  rw [contract, adjacent_map] at mem
  obtain ⟨⟨origU, origV⟩, original, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp eq
  have hu : origU ∈ t.retained := (List.of_mem_zip original).1
  have hv : origV ∈ t.retained := List.mem_of_mem_tail (List.of_mem_zip original).2
  rw [retained, adjacent_split] at original
  rcases List.mem_append.mp original with prior | later
  · have inOld : (origU, origV) ∈ adjacentPairs t.runs := by
      rw [runs, adjacent_split]
      exact List.mem_append_left _ prior
    have beyond : origU ∈ t.outside := List.mem_append_left _ (preceding_member prior)
    exact t.join_preserved hu hv (joins_of_check checked inOld) (isolated.2.2.1 _ beyond).2 same isolated
  · rcases List.mem_cons.mp later with atTurn | after
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp atTurn
      exact t.join_shortcut checked same isolated
    · have sameList : t.runs = (t.before ++ [t.a, t.b]) ++ t.c :: t.d :: t.after := by simp [runs]
      have inOld : (origU, origV) ∈ adjacentPairs t.runs := by
        rw [sameList, adjacent_split]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
      have beyond : origV ∈ t.outside := List.mem_append_right _ (List.of_mem_zip after).2
      have joined := joins_of_check checked inOld
      have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1
      exact t.join_preserved hu hv joined (eq.symm ▸ (isolated.2.2.1 _ beyond).1) same isolated


private theorem contract_eq (isolated : t.Isolated) :
    t.contract = t.before ++ t.adjust t.a :: t.adjust t.d :: t.after := by
  have before : t.before.map t.adjust = t.before := by
    rw [← List.map_id t.before]
    conv_lhs => rw [List.map_id]
    exact List.map_congr_left (fun r hr => t.adjust_outside (List.mem_append_left _ hr) isolated)
  have after : t.after.map t.adjust = t.after := by
    rw [← List.map_id t.after]
    conv_lhs => rw [List.map_id]
    exact List.map_congr_left (fun r hr => t.adjust_outside (List.mem_append_right _ hr) isolated)
  simp only [contract, retained, List.map_append, List.map_cons, before, after]

private theorem stations_sublist (isolated : t.Isolated) :
    (stationAbscissas t.contract).Sublist (stationAbscissas t.runs) := by
  unfold stationAbscissas
  have head : (t.contract.head?.map Run.start).toList = (t.runs.head?.map Run.start).toList := by
    rw [t.contract_eq isolated, runs]
    cases before : t.before
    · simp [t.a_start isolated]
    · rfl
  rw [head, t.contract_eq isolated]
  conv_rhs => rw [runs]
  simp only [List.map_append, List.map_cons, t.a_finish, t.d_finish isolated]
  apply List.Sublist.append (List.Sublist.refl _)
  apply List.Sublist.append (List.Sublist.refl _)
  have station : t.station = t.a.finish ∨ t.station = t.c.finish := by
    unfold station
    split_ifs <;> omega
  rcases station with left | right
  · rw [left]
    exact .cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))
  · rw [right]
    exact .cons _ (.cons _ (List.Sublist.refl _))

/-- Contraction within an isolated span preserves all three ray-diagram
checks. The surviving marks retain their original coordinates. -/
theorem check_contract (checked : check t.runs = true) (same : t.SameTurn)
    (isolated : t.Isolated) : check t.contract = true := by
  have old := RunConnections.of_check checked
  have stations := t.stations_sublist isolated
  have path : RunConnections t.contract := by
    refine ⟨stations.nodup old.stations, t.contracted_connectors checked same isolated, ?_⟩
    intro r hr m hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have original := t.retained_old hs
    rw [t.adjust_marks isolated original] at hm
    exact fun member => old.marks s original m hm (stations.subset member)
  have heading : (t.runs.head?.map Run.forward).getD false = true := by
    have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at center
    exact center.1.1.1.1.1.2
  apply path.check (t.run_conditions checked same isolated)
  rw [t.contract_eq isolated]
  rw [runs] at heading
  cases before : t.before
  · simpa [before, t.adjust_forward t.a_retained same isolated] using heading
  · simpa [before] using heading


private theorem word_cons_two (a b : Run) (after : List Run) :
    word (a :: b :: after) = a.marks.map (fun (_, mark) => if mark = Ray.north then Junction.north else .south) ++
      (if b.height < a.height then Junction.east else .west) :: word (b :: after) := by simp [word]

private theorem word_reindex_columns (runs : List Run) (column : Nat → Nat) :
    word (runs.map (Run.reindex column id)) = word runs := by
  have labels (r : Run) :
      (r.reindex column id).marks.map (fun (_, color) => if color = Ray.north then Junction.north else .south) =
        r.marks.map (fun (_, color) => if color = Ray.north then Junction.north else .south) := by
    change (r.marks.map (fun m => (column m.1, m.2))).map
      (fun (_, color) => if color = Ray.north then Junction.north else .south) = _
    rw [List.map_map]
    rfl
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simpa only [List.map_cons, List.map_nil, word, List.nil_append, List.append_nil] using labels a
    | cons b rest =>
      simp only [List.map_cons, word_cons_two] at ⊢
      simp only [List.map_cons] at ih
      rw [ih, labels]
      rfl

private theorem word_split (before after : List Run) (a b : Run) :
    word (before ++ a :: b :: after) = word (before ++ [a]) ++
      (if b.height < a.height then Junction.east else .west) :: word (b :: after) := by
  induction before with
  | nil => simp [word]
  | cons r rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, word, List.append_assoc]
    | cons s rest =>
      simp only [List.cons_append, word, List.append_assoc] at ih ⊢
      rw [ih]

/-- Redraw the surviving runs after deleting the middle two runs. The
column map can identify the three old turn stations. -/
def redraw (column : Nat → Nat) : List Run := t.retained.map (Run.reindex column id)

/-- The shortened and original words differ only at the three connectors. -/
theorem words_redraw (column : Nat → Nat) (same : t.SameTurn)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = []) :
    ∃ turn : Junction, turn.switchWalls = false ∧
      word t.runs = word (t.before ++ [t.a]) ++ turn :: turn :: turn :: word (t.d :: t.after) ∧
      word (t.redraw column) = word (t.before ++ [t.a]) ++ turn :: word (t.d :: t.after) := by
  have short : word (t.redraw column) = word t.retained := word_reindex_columns _ _
  rw [retained, word_split] at short
  have long := word_split t.before (t.c :: t.d :: t.after) t.a t.b
  rcases same with ⟨dc, cb, ba⟩ | ⟨ab, bc, cd⟩
  · refine ⟨.east, rfl, ?_, ?_⟩
    · simpa only [runs, word, bEmpty, cEmpty, List.map_nil, List.nil_append, List.singleton_append,
        ba, cb, dc, ↓reduceIte] using long
    · simpa only [dc.trans (cb.trans ba), ↓reduceIte] using short
  · refine ⟨.west, rfl, ?_, ?_⟩
    · simpa only [runs, word, bEmpty, cEmpty, List.map_nil, List.nil_append, List.singleton_append,
        Nat.not_lt.mpr ab.le, Nat.not_lt.mpr bc.le, Nat.not_lt.mpr cd.le, ↓reduceIte] using long
    · simpa only [Nat.not_lt.mpr (ab.trans (bc.trans cd)).le, ↓reduceIte] using short

/-- The shortened and original words differ only at the three connectors
when contracting an isolated triple. -/
theorem words_contract (checked : check t.runs = true) (same : t.SameTurn) (isolated : t.Isolated) :
    ∃ turn : Junction, turn.switchWalls = false ∧
      word t.runs = word (t.before ++ [t.a]) ++ turn :: turn :: turn :: word (t.d :: t.after) ∧
      word t.contract = word (t.before ++ [t.a]) ++ turn :: word (t.d :: t.after) := by
  have bEmpty := t.unmarked_middle checked isolated (.inl rfl : t.b = t.b ∨ t.b = t.c)
  have cEmpty := t.unmarked_middle checked isolated (.inr rfl : t.c = t.b ∨ t.c = t.c)
  exact t.words_redraw t.project same bEmpty cEmpty

/-- Columns of the three connectors to be joined by a contraction. -/
abbrev turnColumns : List Nat := [t.a.finish, t.b.finish, t.c.finish]

/-- The three connector stations have distinct columns. -/
theorem turn_columns_nodup (checked : check t.runs = true) : t.turnColumns.Nodup := by
  have finishes : (t.runs.map Run.finish).Nodup :=
    List.Nodup.of_append_right (by simpa only [stationAbscissas] using (RunConnections.of_check checked).stations)
  have tail : (t.a.finish :: t.b.finish :: t.c.finish :: t.d.finish :: t.after.map Run.finish).Nodup :=
    List.Nodup.of_append_right (by simpa only [runs, List.map_append, List.map_cons] using finishes)
  exact (List.Sublist.append (List.Sublist.refl t.turnColumns)
    (List.nil_sublist (t.d.finish :: t.after.map Run.finish))).nodup tail

/-- Join the three turn columns while preserving the order of active
wires at every retained height. The middle runs must be clear of wires. -/
theorem splice_of_clearance (checked : check t.runs = true) (same : t.SameTurn)
    (inventory : WireInventory t.runs)
    (bClear : inventory.ClearAt t.b) (cClear : inventory.ClearAt t.c) :
    Nonempty (WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height) := by
  have pairAB : (t.a, t.b) ∈ t.runs.zip t.runs.tail := adjacent _ _ _ _
  have pairBC : (t.b, t.c) ∈ t.runs.zip t.runs.tail := by
    simpa only [runs, List.append_assoc, List.singleton_append] using (adjacent (t.before ++ [t.a]) _ t.b t.c)
  have pairCD : (t.c, t.d) ∈ t.runs.zip t.runs.tail := by
    simpa only [runs, List.append_assoc, List.cons_append, List.nil_append] using
      (adjacent (t.before ++ [t.a, t.b]) _ t.c t.d)
  obtain ⟨a, ax, aLo, aHi⟩ := inventory.connector _ _ pairAB
  obtain ⟨b, bx, bLo, bHi⟩ := inventory.connector _ _ pairBC
  obtain ⟨c, cx, cLo, cHi⟩ := inventory.connector _ _ pairCD
  have nd := t.turn_columns_nodup checked
  have ab : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [← ax, ← bx, eq])
  have ac : a ≠ c := fun eq => (List.nodup_cons.mp nd).1 (by simp [← ax, ← cx, eq])
  have bc : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    (by simp [← bx, ← cx, eq])
  obtain ⟨left, mid, right, _⟩ := t.links checked
  have bEnds : inventory.column a = t.b.start ∧ inventory.column b = t.b.finish := ⟨ax.trans left, bx⟩
  have cEnds : inventory.column b = t.c.start ∧ inventory.column c = t.c.finish := ⟨bx.trans mid, cx⟩
  rcases same with ⟨dc, cb, ba⟩ | ⟨abUp, bcUp, cdUp⟩
  · obtain ⟨map⟩ := inventory.exists_spliceMap bc.symm ac.symm ab.symm cClear bClear cb
      (cHi.trans (max_eq_left dc.le)) (bLo.trans (min_eq_right cb.le))
      (bHi.trans (max_eq_left cb.le)) (aLo.trans (min_eq_right ba.le))
      (Or.inr cEnds.symm) (Or.inr bEnds.symm)
    refine ⟨⟨map.column, ?_, fun nb nc => map.order nc nb⟩⟩
    intro i j
    simpa only [ax, bx, cx, turnColumns, List.mem_cons, List.not_mem_nil, or_false, or_assoc, or_left_comm, or_comm]
      using map.equality i j
  · simpa only [ax, bx, cx, turnColumns] using
      inventory.exists_spliceMap ab ac bc bClear cClear bcUp
        (aHi.trans (max_eq_right abUp.le)) (bLo.trans (min_eq_left bcUp.le))
        (bHi.trans (max_eq_right bcUp.le)) (cLo.trans (min_eq_left cdUp.le))
        (Or.inl bEnds) (Or.inl cEnds)

/-- The actual wires of a checked diagram are clear at its unmarked runs. -/
theorem exists_spliced_columns (checked : check t.runs = true) (same : t.SameTurn)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = []) :
    ∃ inventory : WireInventory t.runs,
      Nonempty (WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height) := by
  obtain ⟨inventory, supported⟩ := exists_wireInventory checked
  exact ⟨inventory, t.splice_of_clearance checked same inventory
    (fun i live => (supported i).clear_unmarked checked t.b_old bEmpty live.1 live.2)
    (fun i live => (supported i).clear_unmarked checked t.c_old cEmpty live.1 live.2)⟩

private theorem dropped_labels_ne {α : Type*} {lead trail : List α} {b c x : α}
    (nodup : (lead ++ b :: c :: trail).Nodup) (mem : x ∈ lead ++ trail) : x ≠ b ∧ x ≠ c := by
  obtain ⟨_, tail, disjoint⟩ := List.nodup_append'.mp nodup
  rcases List.mem_append.mp mem with early | late
  · exact ⟨fun eq => disjoint early (by simp [eq]), fun eq => disjoint early (by simp [eq])⟩
  · exact ⟨fun eq => (List.nodup_cons.mp tail).1 (by simp [← eq, late]),
      fun eq => (List.nodup_cons.mp (List.nodup_cons.mp tail).2).1 (eq ▸ late)⟩

/-- The retained heights differ from both erased heights. -/
theorem retained_height_ne (checked : check t.runs = true) {r : Run} (hr : r ∈ t.retained) :
    r.height ≠ t.b.height ∧ r.height ≠ t.c.height := by
  apply dropped_labels_ne (lead := t.before.map Run.height ++ [t.a.height])
    (trail := t.d.height :: t.after.map Run.height)
  · simpa only [runs, List.map_append, List.map_cons, List.append_assoc, List.singleton_append]
      using heights_nodup_of_check checked
  · have hm : r.height ∈ t.retained.map Run.height := List.mem_map_of_mem hr
    simpa only [retained, List.map_append, List.map_cons, List.append_assoc, List.singleton_append] using hm

/-- Every point on a run has an active wire at the run height. -/
theorem inventory_point {inventory : WireInventory t.runs} {r : Run} (mem : r ∈ t.runs)
    {x : Nat} (point : x ∈ r.points) : inventory.ActiveAt x r.height := by
  simp only [Run.points, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at point
  rcases point with (rfl | marked) | rfl
  · exact inventory.start_active mem
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp marked
    exact inventory.ray_active_below mem hm le_rfl
  · exact inventory.finish_active mem

/-- The splice map is order preserving on each retained run. -/
theorem redraw_local_order (checked : check t.runs = true) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
    {r : Run} (mem : r ∈ t.retained) : CoordinateOrder [r] map.column id where
  x := by
    intro a b ha hb
    obtain ⟨notB, notC⟩ := t.retained_height_ne checked mem
    exact map.order notB notC
      (t.inventory_point (t.retained_old mem) (by simpa [abscissas] using ha))
      (t.inventory_point (t.retained_old mem) (by simpa [abscissas] using hb))
  y := by simp

private theorem redraw_forward (checked : check t.runs = true) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
    {r : Run} (mem : r ∈ t.retained) : (r.reindex map.column id).forward = r.forward := by
  have order := t.redraw_local_order checked map mem
  simp only [Run.forward, Run.reindex, order.x (by simp [abscissas, Run.points] : r.start ∈ abscissas [r])
    (by simp [abscissas, Run.points] : r.finish ∈ abscissas [r])]

/-- An active wire has the same incidence with a retained run after the splice. -/
theorem redraw_covers (checked : check t.runs = true) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
    {r : Run} (mem : r ∈ t.retained) {x : Nat} (active : inventory.ActiveAt x r.height) :
    (r.reindex map.column id).covers (map.column x) = r.covers x := by
  obtain ⟨notB, notC⟩ := t.retained_height_ne checked mem
  have start := inventory.start_active (t.retained_old mem)
  have finish := inventory.finish_active (t.retained_old mem)
  apply Bool.eq_iff_iff.mpr
  simp only [Run.covers, Run.left, Run.right, Run.reindex, Bool.and_eq_true, decide_eq_true_eq,
    min_le_iff, le_max_iff, map.le_order notB notC start active,
    map.le_order notB notC finish active, map.le_order notB notC active start, map.le_order notB notC active finish]

private theorem turn_column_image {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
    {x : Nat} (inTriple : x ∈ t.turnColumns) : map.column x = map.column t.a.finish := by
  obtain ⟨a, atA, _⟩ := inventory.finish _ t.a_old
  have used : ∃ i, inventory.column i = x := by
    simp only [turnColumns, List.mem_cons, List.not_mem_nil, or_false] at inTriple
    rcases inTriple with rfl | rfl | rfl
    · exact ⟨a, atA⟩
    · obtain ⟨b, eq, _⟩ := inventory.finish _ t.b_old
      exact ⟨b, eq⟩
    · obtain ⟨c, eq, _⟩ := inventory.finish _ t.c_old
      exact ⟨c, eq⟩
  obtain ⟨i, atI⟩ := used
  rw [← atI, ← atA]
  exact (map.equality i a).mpr (Or.inr ⟨atI.symm ▸ inTriple, by simp [atA, turnColumns]⟩)

private theorem retained_head : t.retained.head? = t.runs.head? := by
  cases before : t.before <;> simp [retained, runs, before]

private theorem redraw_stations_split :
    ∃ lead trail : List Nat,
      stationAbscissas t.runs = lead ++ t.b.finish :: t.c.finish :: trail ∧
      stationAbscissas t.retained = lead ++ trail := by
  let lead := (t.runs.head?.map Run.start).toList ++ t.before.map Run.finish ++ [t.a.finish]
  let trail := t.d.finish :: t.after.map Run.finish
  exact ⟨lead, trail,
    by simp only [lead, trail, stationAbscissas, runs, List.map_append, List.map_cons,
      List.append_assoc, List.singleton_append],
    by rw [stationAbscissas, t.retained_head]
       simp only [lead, trail, retained, List.map_append, List.map_cons, List.append_assoc, List.singleton_append]⟩

private theorem used_station {runs : List Run} (inventory : WireInventory runs)
    {x : Nat} (mem : x ∈ stationAbscissas runs) : ∃ i, inventory.column i = x := by
  cases runs with
  | nil => simp [stationAbscissas] at mem
  | cons r rest =>
    simp only [stationAbscissas, List.head?_cons, Option.map_some, Option.toList_some,
      List.singleton_append, List.mem_cons] at mem
    rcases mem with rfl | tail
    · obtain ⟨i, eq, _⟩ := inventory.start r List.mem_cons_self
      exact ⟨i, eq⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp tail
      obtain ⟨i, eq, _⟩ := inventory.finish s hs
      exact ⟨i, eq⟩

private theorem redraw_stations (checked : check t.runs = true) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height) :
    (stationAbscissas (t.redraw map.column)).Nodup ∧
      ∀ r ∈ t.redraw map.column, ∀ m ∈ r.marks, m.1 ∉ stationAbscissas (t.redraw map.column) := by
  obtain ⟨lead, trail, before, after⟩ := t.redraw_stations_split
  have sub : (stationAbscissas t.retained).Sublist (stationAbscissas t.runs) := by
    rw [before, after]
    exact List.Sublist.append (List.Sublist.refl _) (.cons _ (.cons _ (List.Sublist.refl _)))
  have old := RunConnections.of_check checked
  have kept : ∀ x ∈ stationAbscissas t.retained, x ≠ t.b.finish ∧ x ≠ t.c.finish := by
    intro x hx
    exact dropped_labels_ne (before ▸ old.stations) (after ▸ hx)
  have oldTurns : ∀ x ∈ t.turnColumns, x ∈ stationAbscissas t.runs := by
    intro x hx
    apply List.mem_append.mpr
    right
    simp only [turnColumns, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_map_of_mem t.a_old
    · exact List.mem_map_of_mem t.b_old
    · exact List.mem_map_of_mem t.c_old
  have read : stationAbscissas (t.redraw map.column) = (stationAbscissas t.retained).map map.column := by
    unfold redraw
    generalize t.retained = rs
    cases rs <;> simp [stationAbscissas, Run.reindex, List.map_map, Function.comp_def]
  refine ⟨?_, ?_⟩
  · rw [read]
    apply List.Nodup.map_on _ (sub.nodup old.stations)
    intro x hx y hy eq
    obtain ⟨i, xi⟩ := used_station inventory (sub.subset hx)
    obtain ⟨j, yj⟩ := used_station inventory (sub.subset hy)
    have same := (map.equality i j).mp (by rwa [xi, yj])
    rw [xi, yj] at same
    rcases same with xy | ⟨xt, yt⟩
    · exact xy
    · have atA (z : Nat) (hz : z ∈ stationAbscissas t.retained) (ht : z ∈ t.turnColumns) : z = t.a.finish := by
        simpa only [turnColumns, List.mem_cons, List.not_mem_nil, or_false, (kept z hz).1, (kept z hz).2] using ht
      exact (atA x hx xt).trans (atA y hy yt).symm
  · intro r hr m hm hmStation
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    obtain ⟨oldMark, oldMem, rfl⟩ := List.mem_map.mp hm
    rw [read] at hmStation
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp hmStation
    obtain ⟨i, zi⟩ := used_station inventory (sub.subset hz)
    obtain ⟨j, mj, _, _⟩ := inventory.ray s (t.retained_old hs) oldMark oldMem
    change map.column z = map.column oldMark.1 at eq
    have same := (map.equality i j).mp (by simpa only [zi, mj] using eq)
    rw [zi, mj] at same
    rcases same with mz | ⟨_, hmTriple⟩
    · exact old.marks s (t.retained_old hs) oldMark oldMem (mz ▸ sub.subset hz)
    · exact old.marks s (t.retained_old hs) oldMark oldMem (oldTurns _ hmTriple)

private theorem redraw_matching (checked : check t.runs = true) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height) :
    matchingRays (t.redraw map.column) = true := by
  simp only [matchingRays, List.all_eq_true, redraw]
  intro r hr m hm s hs
  obtain ⟨top, topMem, rfl⟩ := List.mem_map.mp hr
  obtain ⟨bottom, bottomMem, rfl⟩ := List.mem_map.mp hs
  obtain ⟨mark, marked, rfl⟩ := List.mem_map.mp hm
  let liftedMark : Mark := (map.column mark.1, mark.2)
  change (if decide (bottom.height < top.height) &&
      (bottom.reindex map.column id).covers (map.column mark.1) then
      (bottom.reindex map.column id).marks.contains liftedMark else true) = true
  by_cases lower : bottom.height < top.height
  · have atBottom := inventory.ray_active_below (t.retained_old topMem) marked lower.le
    rw [t.redraw_covers checked map bottomMem atBottom]
    by_cases covered : bottom.covers mark.1 = true
    · have matched := match_of_check checked (t.retained_old topMem) (t.retained_old bottomMem) marked lower covered
      have membership : liftedMark ∈ (bottom.reindex map.column id).marks := List.mem_map_of_mem matched
      simp [lower, covered, List.contains_eq_mem, membership]
    · simp [lower, Bool.eq_false_iff.mpr covered]
  · simp [lower]

private theorem redraw_connector_old (checked : check t.runs = true) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
    {u v : Run} (up : u ∈ t.retained) (vp : v ∈ t.retained) (adj : (u, v) ∈ adjacentPairs t.runs) :
    joins (t.redraw map.column) (u.reindex map.column id) (v.reindex map.column id) = true := by
  have before := joins_of_check checked adj
  simp only [joins, Bool.and_eq_true, beq_iff_eq] at before
  simp only [joins, Bool.and_eq_true, beq_iff_eq, t.redraw_forward checked map up,
    t.redraw_forward checked map vp]
  refine ⟨⟨congrArg map.column before.1.1, before.1.2⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  change (!(decide (min u.height v.height < s.height ∧ s.height < max u.height v.height) &&
    (s.reindex map.column id).covers (map.column u.finish))) = true
  by_cases between : min u.height v.height < s.height ∧ s.height < max u.height v.height
  · have active := inventory.turn_active adj between.1.le between.2.le
    rw [t.redraw_covers checked map hs active]
    exact List.all_eq_true.mp before.2 s (t.retained_old hs)
  · rw [decide_eq_false between]
    rfl

private theorem redraw_connector_new (checked : check t.runs = true) (same : t.SameTurn)
    {inventory : WireInventory t.runs} (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height) :
    joins (t.redraw map.column) (t.a.reindex map.column id) (t.d.reindex map.column id) = true := by
  simp only [joins, Bool.and_eq_true, beq_iff_eq, t.redraw_forward checked map t.a_retained,
    t.redraw_forward checked map t.d_retained]
  have link := t.links checked
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change map.column t.a.finish = map.column t.d.start
    rw [← link.2.2.1]
    exact (t.turn_column_image map (by simp [turnColumns] : t.c.finish ∈ t.turnColumns)).symm
  · rw [link.2.2.2.2.2]
    cases t.a.forward <;> rfl
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    change (!(decide (min t.a.height t.d.height < s.height ∧ s.height < max t.a.height t.d.height) &&
      (s.reindex map.column id).covers (map.column t.a.finish))) = true
    by_cases between : min t.a.height t.d.height < s.height ∧ s.height < max t.a.height t.d.height
    · obtain ⟨notB, notC⟩ := t.retained_height_ne checked hs
      have onOld : ∃ u v, (u, v) ∈ t.runs.zip t.runs.tail ∧ u.finish ∈ t.turnColumns ∧
          min u.height v.height < s.height ∧ s.height < max u.height v.height := by
        have split : (min t.a.height t.b.height < s.height ∧ s.height < max t.a.height t.b.height) ∨
            (min t.b.height t.c.height < s.height ∧ s.height < max t.b.height t.c.height) ∨
            (min t.c.height t.d.height < s.height ∧ s.height < max t.c.height t.d.height) := by
          rcases same with desc | asc <;> omega
        rcases split with hab | hbc | hcd
        · exact ⟨t.a, t.b, adjacent _ _ _ _, by simp [turnColumns], hab⟩
        · refine ⟨t.b, t.c, ?_, by simp [turnColumns], hbc⟩
          simpa only [runs, List.append_assoc, List.singleton_append] using
            (adjacent (t.before ++ [t.a]) (t.d :: t.after) t.b t.c)
        · refine ⟨t.c, t.d, ?_, by simp [turnColumns], hcd⟩
          simpa only [runs, List.append_assoc, List.cons_append, List.nil_append] using
            (adjacent (t.before ++ [t.a, t.b]) t.after t.c t.d)
      obtain ⟨u, v, adj, member, low, high⟩ := onOld
      have mapped := t.turn_column_image map member
      have away : s.covers u.finish = false := Bool.eq_false_iff.mpr fun yes =>
        avoids_connector_of_between (joins_of_check checked adj) (t.retained_old hs) ⟨low, high⟩
          (by simpa only [Run.covers, Bool.and_eq_true, decide_eq_true_eq] using yes)
      rw [← mapped, t.redraw_covers checked map hs (inventory.turn_active adj low.le high.le), away]
      simp
    · rw [decide_eq_false between]
      rfl

private theorem redraw_connectors (checked : check t.runs = true) (same : t.SameTurn)
    {inventory : WireInventory t.runs} (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height) :
    ∀ u v, (u, v) ∈ adjacentPairs (t.redraw map.column) → joins (t.redraw map.column) u v = true := by
  intro u v mem
  rw [redraw, adjacent_map] at mem
  obtain ⟨⟨U, V⟩, original, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp eq
  have up : U ∈ t.retained := (List.of_mem_zip original).1
  have vp : V ∈ t.retained := List.mem_of_mem_tail (List.of_mem_zip original).2
  rw [retained, adjacent_split] at original
  rcases List.mem_append.mp original with prior | later
  · apply t.redraw_connector_old checked map up vp
    rw [runs, adjacent_split]
    exact List.mem_append_left _ prior
  · rcases List.mem_cons.mp later with atTurn | after
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp atTurn
      exact t.redraw_connector_new checked same map
    · apply t.redraw_connector_old checked map up vp
      have old : t.runs = (t.before ++ [t.a, t.b]) ++ t.c :: t.d :: t.after := by simp [runs]
      rw [old, adjacent_split]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ after)

/-- A splice map preserves centerline simplicity and downward ray matching. -/
theorem redraw_geometry (checked : check t.runs = true) (same : t.SameTurn)
    {inventory : WireInventory t.runs} (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height) :
    GeometryValid (t.redraw map.column) := by
  have ⟨stations, marks⟩ := t.redraw_stations checked map
  have nonempty : (t.redraw map.column).isEmpty = false := by
    simp [redraw, retained]
  have ordered : (t.redraw map.column).all Run.wellOrdered = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [(t.redraw_local_order checked map hs).wellOrdered (by simp)]
    exact t.ordered_old checked (t.retained_old hs)
  have distinct : ((t.redraw map.column).map Run.height).Nodup := by
    simp only [redraw, List.map_map, Function.comp_def, Run.reindex, id_eq]
    exact (t.retained_sublist.map Run.height).nodup (heights_nodup_of_check checked)
  have heading : (t.runs.head?.map Run.forward).getD false = true := by
    have center := (geometryValid_of_check checked).1
    simp only [simpleCenterline, Bool.and_eq_true] at center
    exact center.1.1.1.1.1.2
  have first : (t.redraw map.column).head?.map Run.forward = t.runs.head?.map Run.forward := by
    rw [redraw, List.head?_map, Option.map_map, ← t.retained_head]
    apply Option.map_congr
    intro r hr
    exact t.redraw_forward checked map (List.mem_of_mem_head? hr)
  refine ⟨?_, t.redraw_matching checked map⟩
  simp only [simpleCenterline, nonempty, Bool.not_false, first, heading, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨List.all_eq_true.mp ordered, distinct⟩, stations⟩,
    fun p hp => t.redraw_connectors checked same map p.1 p.2 hp⟩,
    fun r hr m hm => by simp [marks r hr m hm]⟩

/-- For a splice map, the diagram check reduces to segment balance. -/
theorem check_spliceMap_iff_balance (checked : check t.runs = true) (same : t.SameTurn)
    {inventory : WireInventory t.runs} (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height) :
    check (t.redraw map.column) = true ↔ balancedSegments (t.redraw map.column) = true := by
  obtain ⟨simple, matching⟩ := t.redraw_geometry checked same map
  simp [check, simple, matching]

/-- No intervening run meets the column between a marker and a given level. -/
def OpenAbove (runs : List Run) (lower : Run) (x level : Nat) : Prop :=
  ∀ s ∈ runs, lower.height < s.height → s.height < level → s.covers x = false

/-- Visibility is coverage by a higher run with no intervening run. -/
theorem visible_iff_openAbove {runs : List Run} {lower upper : Run} {x : Nat} :
    visible runs lower upper x = true ↔
      lower.height < upper.height ∧ upper.covers x = true ∧ OpenAbove runs lower x upper.height := by
  simp only [visible, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_exists, not_and, OpenAbove]
  constructor
  · rintro ⟨⟨lower, cover⟩, clear⟩
    exact ⟨lower, cover, fun r hr lo hi => clear r hr ⟨lo, hi⟩⟩
  · rintro ⟨lower, cover, clear⟩
    exact ⟨⟨lower, cover⟩, fun r hr h => clear r hr h.1 h.2⟩

/-- Wires that certify the visibility and unconstrained gaps of the surviving runs.
An upward wire reaches the first old ceiling, or every higher run if there is
no ceiling. A downward probe witnesses an unconstrained segment. -/
structure BalanceWires (inventory : WireInventory t.runs) : Prop where
  upward : ∀ s ∈ t.retained, ∀ m ∈ s.marks, ∀ r ∈ t.retained, s.height < r.height →
    OpenAbove t.runs s m.1 r.height → inventory.ActiveAt m.1 r.height
  ceiling : ∀ s ∈ t.retained, ∀ m ∈ s.marks, ∀ r ∈ t.runs,
    visible t.runs s r m.1 = true → r ∈ t.retained
  probe : ∀ r ∈ t.retained, ∀ p ∈ r.segments, constrained t.runs r p.1 p.2 = false →
    ∃ x, p.1 ≤ x ∧ x < p.2 ∧ inventory.ActiveAt x r.height ∧
      ∀ s ∈ t.retained, s.height < r.height → inventory.ActiveAt x s.height ∧ s.covers x = false

private theorem redraw_visible (checked : check t.runs = true) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
    (wires : t.BalanceWires inventory) {s r : Run} (hs : s ∈ t.retained) (hr : r ∈ t.retained)
    {m : Mark} (hm : m ∈ s.marks) :
    visible (t.redraw map.column) (s.reindex map.column id) (r.reindex map.column id) (map.column m.1) =
      visible t.runs s r m.1 := by
  apply Bool.eq_iff_iff.mpr
  rw [visible_iff_openAbove, visible_iff_openAbove]
  change (s.height < r.height ∧ (r.reindex map.column id).covers (map.column m.1) = true ∧
    OpenAbove (t.redraw map.column) (s.reindex map.column id) (map.column m.1) r.height) ↔ _
  have atCover {q : Run} (hq : q ∈ t.retained) (higher : s.height < q.height)
      (clear : OpenAbove t.runs s m.1 q.height) :
      (q.reindex map.column id).covers (map.column m.1) = q.covers m.1 :=
    t.redraw_covers checked map hq (wires.upward s hs m hm q hq higher clear)
  constructor
  · rintro ⟨higher, atNew, clearNew⟩
    have clearOld : OpenAbove t.runs s m.1 r.height := by
      by_contra blocked
      simp only [OpenAbove, not_forall, Bool.not_eq_false] at blocked
      let hits (y : Nat) := ∃ q ∈ t.runs, s.height < q.height ∧ q.height < r.height ∧
        q.covers m.1 = true ∧ q.height = y
      have hit : ∃ y, hits y := by
        obtain ⟨q, hq, h₁, h₂, cov⟩ := blocked
        exact ⟨q.height, q, hq, h₁, h₂, cov, rfl⟩
      obtain ⟨q, hq, h₁, h₂, cov, least⟩ := Nat.find_spec hit
      have clear : OpenAbove t.runs s m.1 q.height := by
        intro z hz above below
        cases atZ : z.covers m.1
        · rfl
        · have lower := Nat.find_min' hit ⟨z, hz, above, below.trans h₂, atZ, rfl⟩
          omega
      have remains := wires.ceiling s hs m hm q hq (visible_iff_openAbove.mpr ⟨h₁, cov, clear⟩)
      have falseNew := clearNew (q.reindex map.column id) (List.mem_map_of_mem remains) h₁ h₂
      rw [atCover remains h₁ clear, cov] at falseNew
      contradiction
    exact ⟨higher, (atCover hr higher clearOld).symm.trans atNew, clearOld⟩
  · rintro ⟨higher, atOld, clearOld⟩
    refine ⟨higher, (atCover hr higher clearOld).trans atOld, ?_⟩
    intro q hq above below
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
    have clear : OpenAbove t.runs s m.1 z.height :=
      fun w hw lo hi => clearOld w hw lo (hi.trans below)
    exact (atCover hz above clear).trans (clearOld z (t.retained_old hz) above below)

private theorem redraw_visibleBalance (checked : check t.runs = true)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = []) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
    (wires : t.BalanceWires inventory) {r : Run} (hr : r ∈ t.retained)
    {l u : Nat} (seg : (l, u) ∈ r.segments) :
    visibleBalance (t.redraw map.column) (r.reindex map.column id) (map.column l) (map.column u) =
      visibleBalance t.runs r l u := by
  let oldTerm (s : Run) :=
    balanceWhere (fun m => l < m.1 && m.1 < u && visible t.runs s r m.1) s.marks
  let newTerm (s : Run) :=
    balanceWhere (fun m => map.column l < m.1 && m.1 < map.column u &&
      visible (t.redraw map.column) s (r.reindex map.column id) m.1) s.marks
  have agree (s : Run) (hs : s ∈ t.retained) : newTerm (s.reindex map.column id) = oldTerm s := by
    simp only [newTerm, oldTerm, Run.reindex, balanceWhere, List.filter_map, List.map_map]
    change balance ((s.marks.filter fun m => map.column l < map.column m.1 &&
      map.column m.1 < map.column u && visible (t.redraw map.column) (s.reindex map.column id)
        (r.reindex map.column id) (map.column m.1)).map Prod.snd) = _
    apply congrArg balance
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro m hm
    rw [t.redraw_visible checked map wires hs hr hm]
    cases seen : visible t.runs s r m.1
    · simp
    · obtain ⟨above, _, clear⟩ := visible_iff_openAbove.mp seen
      have active := wires.upward s hs m hm r hr above clear
      have ⟨noB, noC⟩ := t.retained_height_ne checked hr
      have ends := Run.segment_endpoints_mem seg
      have left := map.order noB noC (t.inventory_point (t.retained_old hr) ends.1) active
      have right := map.order noB noC active (t.inventory_point (t.retained_old hr) ends.2)
      simp [left, right]
  change ((t.redraw map.column).map newTerm).sum = (t.runs.map oldTerm).sum
  have terms : t.retained.map (newTerm ∘ Run.reindex map.column id) =
      t.retained.map oldTerm := List.map_congr_left agree
  rw [redraw, List.map_map, terms]
  have bz : oldTerm t.b = 0 := by simp [oldTerm, bEmpty, balanceWhere, balance]
  have cz : oldTerm t.c = 0 := by simp [oldTerm, cEmpty, balanceWhere, balance]
  simp [retained, runs, bz, cz]

/-- A splice preserving the upward sightlines and the downward probes passes
all ray-diagram checks. -/
theorem check_redraw_of_balanceWires (checked : check t.runs = true) (same : t.SameTurn)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = []) {inventory : WireInventory t.runs}
    (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
    (wires : t.BalanceWires inventory) : check (t.redraw map.column) = true := by
  apply (t.check_spliceMap_iff_balance checked same map).mpr
  simp only [balancedSegments, List.all_eq_true]
  intro r hr p hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  rw [(t.redraw_local_order checked map hs).segments (by simp)] at hp
  obtain ⟨⟨l, u⟩, seg, rfl⟩ := List.mem_map.mp hp
  have covers :
      constrained (t.redraw map.column) (s.reindex map.column id) (map.column l) (map.column u) = true →
        constrained t.runs s l u = true := by
    intro covered
    by_contra old
    have uncovered := Bool.eq_false_iff.mpr old
    obtain ⟨x, lo, hi, atS, below⟩ := wires.probe s hs (l, u) seg uncovered
    obtain ⟨noB, noC⟩ := t.retained_height_ne checked hs
    have ends := Run.segment_endpoints_mem seg
    have left := (map.le_order noB noC (t.inventory_point (t.retained_old hs) ends.1) atS).mpr lo
    have right := (map.order noB noC atS (t.inventory_point (t.retained_old hs) ends.2)).mpr hi
    obtain ⟨low, hLow, lower, hLeft, hRight⟩ := (constrained_iff _ _ _ _).mp covered _ left right
    obtain ⟨oldLow, hOld, rfl⟩ := List.mem_map.mp hLow
    have ⟨atLow, misses⟩ := below oldLow hOld lower
    have contact : (oldLow.reindex map.column id).covers (map.column x) = true := by
      simp [Run.covers, hLeft, hRight.le]
    rw [t.redraw_covers checked map hOld atLow, misses] at contact
    contradiction
  cases cov : constrained (t.redraw map.column) (s.reindex map.column id) (map.column l) (map.column u)
  · simp
  · have zero := balance_of_check checked (t.retained_old hs) seg (covers cov)
    simp [t.redraw_visibleBalance checked bEmpty cEmpty map wires hs seg, zero]

private theorem exists_upper_limits (checked : check t.runs = true)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = []) (inventory : WireInventory t.runs)
    (supported : ∀ i, SupportedWire t.runs (inventory.column i)
      (inventory.layout.low i) (inventory.layout.high i)) :
    ∃ top : Fin inventory.count → Nat,
      (∀ i, inventory.layout.high i ≤ top i) ∧
      (∀ i, inventory.column i ∈ stationAbscissas t.runs → top i = inventory.layout.high i) ∧
      (∀ s ∈ t.retained, ∀ m ∈ s.marks, ∀ r ∈ t.runs, s.height < r.height →
        OpenAbove t.runs s m.1 r.height →
          ∃ i, inventory.column i = m.1 ∧ inventory.layout.low i ≤ r.height ∧ r.height ≤ top i) ∧
      ∀ r ∈ [t.b, t.c], ∀ i, inventory.layout.low i ≤ r.height → r.height ≤ top i →
        r.left < inventory.column i → inventory.column i < r.right →
          top i = r.height ∧
            ∃ s ∈ t.retained, ∃ m ∈ s.marks, m.1 = inventory.column i ∧ visible t.runs s r m.1 = true := by
  classical
  let reaches (i : Fin inventory.count) (r : Run) :=
    ∃ s ∈ t.retained, ∃ m ∈ s.marks, m.1 = inventory.column i ∧
      s.height < r.height ∧ OpenAbove t.runs s m.1 r.height
  let targets (i : Fin inventory.count) := t.runs.toFinset.filter (reaches i)
  let top (i : Fin inventory.count) := max (inventory.layout.high i) ((targets i).sup Run.height)
  refine ⟨top, fun i => le_max_left _ _, ?_, ?_, ?_⟩
  · intro i station
    have empty : targets i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨s, hs, m, hm, col, _, _⟩ := (Finset.mem_filter.mp hr).2
      exact (RunConnections.of_check checked).marks s (t.retained_old hs) m hm (col.symm ▸ station)
    simp [top, empty]
  · intro s hs m hm r hr higher clear
    obtain ⟨i, col, low, _⟩ := inventory.ray s (t.retained_old hs) m hm
    have target : r ∈ targets i := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hr, s, hs, m, hm, col.symm, higher, clear⟩
    exact ⟨i, col, low ▸ Nat.zero_le _, (Finset.le_sup target).trans (le_max_right _ _)⟩
  · intro r hr i lo hi left right
    have erased : r = t.b ∨ r = t.c := by simpa using hr
    have old : r ∈ t.runs := by rcases erased with rfl | rfl; exact t.b_old; exact t.c_old
    -- A wire that already reached this height was clear there before extension.
    have clearActual (empty : r.marks = []) (bound : r.height ≤ inventory.layout.high i) : False :=
      (supported i).clear_unmarked checked old empty lo bound ⟨left, right⟩
    by_cases bound : r.height ≤ inventory.layout.high i
    · rcases erased with rfl | rfl
      · exact (clearActual bEmpty bound).elim
      · exact (clearActual cEmpty bound).elim
    have reachesLevel : r.height ≤ (targets i).sup Run.height := (le_max_iff.mp hi).resolve_left bound
    have nonempty : (targets i).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro empty
      simp [empty] at reachesLevel
      omega
    obtain ⟨q, hq, cap⟩ := Finset.exists_mem_eq_sup (targets i) nonempty Run.height
    obtain ⟨s, hs, m, hm, col, _, clear⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨j, colJ, _, above⟩ := inventory.ray s (t.retained_old hs) m hm
    have eq := inventory.distinct (colJ.trans col)
    subst j
    have higher : s.height < r.height := by omega
    have cov : r.covers m.1 = true := by simp [col, Run.covers, left.le, right.le]
    rcases lt_or_eq_of_le (show r.height ≤ q.height by omega) with below | atQ
    · exact Bool.noConfusion (cov.symm.trans (clear r old higher below))
    · have exposed : visible t.runs s r m.1 = true :=
        visible_iff_openAbove.mpr ⟨higher, cov, atQ.symm ▸ clear⟩
      refine ⟨?_, s, hs, m, hm, col, exposed⟩
      have upperEq : (targets i).sup Run.height = r.height := cap.trans atQ.symm
      simp [top, upperEq, max_eq_right (Nat.lt_of_not_ge bound).le]

private theorem exists_probes (checked : check t.runs = true)
    (spaced : ∀ x ∈ abscissas t.runs, x % 2 = 0)
    (roofs : List Run) (roofMem : ∀ r ∈ roofs, r ∈ t.runs) :
    ∃ probes : List (Nat × Nat), (probes.map Prod.fst).Nodup ∧
      (∀ p ∈ probes, p.1 % 2 = 1 ∧ (∃ r ∈ roofs, r.height = p.2) ∧
        ∀ s ∈ t.runs, s.height < p.2 → s.covers p.1 = false) ∧
      ∀ r ∈ roofs, ∀ p ∈ r.segments, constrained t.runs r p.1 p.2 = false →
        ∃ x, (x, r.height) ∈ probes ∧ p.1 < x ∧ x < p.2 := by
  classical
  let candidates (r : Run) := (Finset.range r.right).filter fun x =>
    x % 2 = 1 ∧ r.left ≤ x ∧ ∀ s ∈ t.runs, s.height < r.height → s.covers x = false
  let pairs := roofs.toFinset.biUnion fun r => (candidates r).image fun x => (x, r.height)
  let probes := pairs.toList
  have probe_iff {p : Nat × Nat} : p ∈ probes ↔
      ∃ r ∈ roofs, r.height = p.2 ∧ p.1 < r.right ∧ p.1 % 2 = 1 ∧ r.left ≤ p.1 ∧
        ∀ s ∈ t.runs, s.height < r.height → s.covers p.1 = false := by
    rw [show p ∈ probes ↔ p ∈ pairs from Finset.mem_toList, Finset.mem_biUnion]
    constructor
    · rintro ⟨r, hr, hp⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨lt, odd, lo, clear⟩ := Finset.mem_filter.mp hx
      exact ⟨r, List.mem_toFinset.mp hr, rfl, Finset.mem_range.mp lt, odd, lo, clear⟩
    · rintro ⟨r, hr, eq, lt, odd, lo, clear⟩
      exact ⟨r, List.mem_toFinset.mpr hr, Finset.mem_image.mpr
        ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, odd, lo, clear⟩, Prod.ext rfl eq⟩⟩
  refine ⟨probes, ?_, ?_, ?_⟩
  · apply List.Nodup.map_on _ (Finset.nodup_toList pairs)
    intro p hp q hq eq
    obtain ⟨r, hr, hR, ltR, _, loR, clearR⟩ := probe_iff.mp hp
    obtain ⟨s, hs, hS, ltS, _, loS, clearS⟩ := probe_iff.mp hq
    have coverR : r.covers p.1 = true := by simp [Run.covers, loR, ltR.le]
    have coverS : s.covers p.1 = true := by simp [eq, Run.covers, loS, ltS.le]
    apply Prod.ext eq
    rcases lt_trichotomy r.height s.height with lt | equal | gt
    · have miss := clearS r (roofMem _ hr) lt
      rw [← eq, coverR] at miss
      contradiction
    · exact hR.symm.trans (equal.trans hS)
    · have miss := clearR s (roofMem _ hs) gt
      rw [coverS] at miss
      contradiction
  · intro p hp
    obtain ⟨r, hr, eq, _, odd, _, clear⟩ := probe_iff.mp hp
    exact ⟨odd, ⟨r, hr, eq⟩, fun s hs lower => clear s hs (eq.symm ▸ lower)⟩
  · intro r hr p hp notCovered
    have failure : ¬ constrained t.runs r p.1 p.2 = true := by simp [notCovered]
    rw [constrained_iff] at failure
    push Not at failure
    obtain ⟨raw, lo, hi, uncovered⟩ := failure
    let x := if raw % 2 = 1 then raw else raw + 1
    have ends := Run.segment_endpoints_mem hp
    have evenUpper := spaced p.2 (List.mem_flatMap.mpr ⟨r, roofMem _ hr, ends.2⟩)
    have odd : x % 2 = 1 := by unfold x; split <;> omega
    have evenLower := spaced p.1 (List.mem_flatMap.mpr ⟨r, roofMem _ hr, ends.1⟩)
    have xLo : p.1 < x := by unfold x; split <;> omega
    have xHi : x < p.2 := by unfold x; split <;> omega
    have ordered := t.ordered_old checked (roofMem _ hr)
    have left := (Run.point_between_edges ordered ends.1).1.trans xLo.le
    have right := xHi.trans_le (Run.point_between_edges ordered ends.2).2
    have clear (s : Run) (hs : s ∈ t.runs) (lower : s.height < r.height) : s.covers x = false := by
      apply Bool.eq_false_iff.mpr
      intro cover
      simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq] at cover
      have evenL : s.left % 2 = 0 := spaced _ (List.mem_flatMap.mpr
        ⟨s, hs, by unfold Run.left; rcases min_choice s.start s.finish with eq | eq <;>
          simp [eq, Run.points]⟩)
      have evenR : s.right % 2 = 0 := spaced _ (List.mem_flatMap.mpr
        ⟨s, hs, by unfold Run.right; rcases max_choice s.start s.finish with eq | eq <;>
          simp [eq, Run.points]⟩)
      have rawLeft : s.left ≤ raw := by
        unfold x at cover
        split at cover <;> omega
      have rawRight := uncovered s hs lower rawLeft
      have rawLe : raw ≤ x := by unfold x; split <;> omega
      omega
    exact ⟨x, probe_iff.mpr ⟨r, hr, rfl, right, odd, left, clear⟩, xLo, xHi⟩

/-- An inventory with all upward sightlines and with downward probes for
the chosen ceilings. A wire in the interior of an erased run ends there.
Such a wire is either a probe or the sightline of a ray that sees the run. -/
structure CeilingWires (inventory : WireInventory t.runs) (probeRoofs : List Run) : Prop where
  upward : ∀ s ∈ t.retained, ∀ m ∈ s.marks, ∀ r ∈ t.runs, s.height < r.height →
    OpenAbove t.runs s m.1 r.height → inventory.ActiveAt m.1 r.height
  probe : ∀ r ∈ probeRoofs, ∀ p ∈ r.segments, constrained t.runs r p.1 p.2 = false →
    ∃ x, p.1 < x ∧ x < p.2 ∧ (∀ y ≤ r.height, inventory.ActiveAt x y) ∧
      ∀ s ∈ t.runs, s.height < r.height → s.covers x = false
  stops : ∀ r ∈ [t.b, t.c], ∀ i, inventory.layout.Active i r.height →
    r.left < inventory.column i → inventory.column i < r.right →
      inventory.layout.high i = r.height ∧
        (r ∈ probeRoofs ∨ ∃ s ∈ t.retained, ∃ m ∈ s.marks,
          m.1 = inventory.column i ∧ visible t.runs s r m.1 = true)

/-- With room for probes at odd columns, every checked diagram has an
inventory that exposes exactly where ceiling wires end at the splice. -/
theorem exists_ceiling_wires (checked : check t.runs = true)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = [])
    (spaced : ∀ x ∈ abscissas t.runs, x % 2 = 0)
    (probeRoofs : List Run) (roofMem : ∀ r ∈ probeRoofs, r ∈ t.runs) :
    ∃ inventory : WireInventory t.runs, t.CeilingWires inventory probeRoofs := by
  obtain ⟨base, supported⟩ := exists_wireInventory checked
  obtain ⟨top, longer, stations, upward, endsAt⟩ :=
    t.exists_upper_limits checked bEmpty cEmpty base supported
  obtain ⟨probes, probeColumns, rays, witnesses⟩ := t.exists_probes checked spaced probeRoofs roofMem
  have used {x low high : Nat} (wire : SupportedWire t.runs x low high) : x ∈ abscissas t.runs := by
    cases wire with
    | ray h hm => exact List.mem_flatMap.mpr ⟨_, h, by simp [Run.points, List.mem_map_of_mem hm]⟩
    | connector adj =>
      exact List.mem_flatMap.mpr ⟨_, (List.of_mem_zip adj).1, by simp [Run.points]⟩
    | start hr => exact List.mem_flatMap.mpr ⟨_, hr, by simp [Run.points]⟩
    | finish hr => exact List.mem_flatMap.mpr ⟨_, hr, by simp [Run.points]⟩
  have fresh (p : Nat × Nat) (hp : p ∈ probes) (i : Fin base.count) : p.1 ≠ base.column i := by
    have odd := (rays p hp).1
    have even := spaced _ (used (supported i))
    omega
  obtain ⟨inventory, active, lasts⟩ := base.exists_extension top longer stations probes probeColumns fresh
  refine ⟨inventory, ?_, ?_, ?_⟩
  · intro s hs m hm r hr up passed
    exact (active _ _).mpr (Or.inl (upward s hs m hm r hr up passed))
  · intro r hr p hp openGap
    obtain ⟨x, probe, lo, hi⟩ := witnesses r hr p hp openGap
    exact ⟨x, lo, hi, fun y below => (active _ _).mpr (Or.inr ⟨(x, r.height), probe, rfl, below⟩),
      (rays _ probe).2.2⟩
  · intro r hr j atR left right
    have erased : r = t.b ∨ r = t.c := by simpa using hr
    have old : r ∈ t.runs := by rcases erased with rfl | rfl; exact t.b_old; exact t.c_old
    rcases (active (inventory.column j) r.height).mp ⟨j, rfl, atR⟩ with
        ⟨i, eq, lo, hi⟩ | ⟨p, hp, eq, hi⟩
    · obtain ⟨endHeight, mark⟩ := endsAt r hr i lo hi (eq ▸ left) (eq ▸ right)
      exact ⟨(lasts.1 j i eq).trans endHeight, Or.inr (eq ▸ mark)⟩
    · obtain ⟨_, ⟨roof, hRoof, atRoof⟩, below⟩ := rays p hp
      have cov : r.covers p.1 = true := by
        rw [eq]
        simp [Run.covers, left.le, right.le]
      rcases lt_or_eq_of_le hi with lower | eqY
      · exact Bool.noConfusion ((below r old lower).symm.trans cov)
      · have same := List.inj_on_of_nodup_map (heights_nodup_of_check checked) old
          (roofMem roof hRoof) (eqY.trans atRoof.symm)
        exact ⟨(lasts.2 j p hp eq).trans eqY.symm, Or.inl (same ▸ hRoof)⟩

/-- In a drawing with even abscissas, the turn triple can be contracted if
every marker's first ceiling survives. The unused odd abscissas supply
probes for the uncovered segments. -/
private theorem exists_checked_redraw_of_ceiling_retained (checked : check t.runs = true) (same : t.SameTurn)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = [])
    (spaced : ∀ x ∈ abscissas t.runs, x % 2 = 0)
    (ceiling : ∀ s ∈ t.retained, ∀ m ∈ s.marks, ∀ r ∈ t.runs,
      visible t.runs s r m.1 = true → r ∈ t.retained) :
    ∃ column, check (t.redraw column) = true := by
  obtain ⟨inventory, data⟩ := t.exists_ceiling_wires checked bEmpty cEmpty spaced
    t.retained (fun _ hr => t.retained_old hr)
  have clear (r : Run) (hr : r ∈ [t.b, t.c]) : inventory.ClearAt r := by
    intro j hj inside
    have remains : r ∈ t.retained := by
      rcases (data.stops r hr j hj inside.1 inside.2).2 with kept | ⟨s, hs, m, hm, _, seen⟩
      · exact kept
      · have old : r ∈ t.runs := by
          rcases (show r = t.b ∨ r = t.c by simpa using hr) with rfl | rfl
          · exact t.b_old
          · exact t.c_old
        exact ceiling s hs m hm r old seen
    have ⟨notB, notC⟩ := t.retained_height_ne checked remains
    rcases (show r = t.b ∨ r = t.c by simpa using hr) with rfl | rfl
    · exact notB rfl
    · exact notC rfl
  have wires : t.BalanceWires inventory := by
    refine ⟨?_, ceiling, ?_⟩
    · intro s hs m hm r hr
      exact data.upward s hs m hm r (t.retained_old hr)
    · intro r hr p hp openGap
      obtain ⟨x, lo, hi, reaches, below⟩ := data.probe r hr p hp openGap
      exact ⟨x, lo.le, hi, reaches _ le_rfl, fun s hs lower =>
        ⟨reaches _ lower.le, below s (t.retained_old hs) lower⟩⟩
  obtain ⟨map⟩ := t.splice_of_clearance checked same inventory
    (clear t.b (by simp)) (clear t.c (by simp))
  exact ⟨map.column, t.check_redraw_of_balanceWires checked same bEmpty cEmpty map wires⟩

/-- Reassign columns on all four runs of the triple and its surroundings. -/
def reindexColumns (f : Nat → Nat) : TurnChain :=
  let reindex := Run.reindex f id
  ⟨t.before.map reindex, reindex t.a, reindex t.b, reindex t.c, reindex t.d, t.after.map reindex⟩

@[simp] theorem runs_reindexColumns (f : Nat → Nat) :
    (t.reindexColumns f).runs = t.runs.map (Run.reindex f id) := by
  simp [runs, reindexColumns]

@[simp] theorem retained_reindexColumns (f : Nat → Nat) :
    (t.reindexColumns f).retained = t.retained.map (Run.reindex f id) := by
  simp [retained, reindexColumns]

/-- Redrawing a reindexed diagram composes the two column maps. -/
theorem redraw_reindexColumns (f g : Nat → Nat) :
    (t.reindexColumns f).redraw g = t.redraw (g ∘ f) := by
  unfold redraw
  rw [t.retained_reindexColumns, List.map_map]
  have composition : Run.reindex g id ∘ Run.reindex f id = Run.reindex (g ∘ f) id := by
    funext r
    simp [Run.reindex, List.map_map, Function.comp_def]
    intros
    rfl
  rw [composition]

/-- Doubling the columns leaves the odd columns free for probes. -/
theorem even_reindexColumns (x : Nat) (hx : x ∈ abscissas (t.reindexColumns (fun y => 2 * y)).runs) :
    x % 2 = 0 := by
  rw [t.runs_reindexColumns, abscissas, List.mem_flatMap] at hx
  obtain ⟨r, hr, mem⟩ := hx
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp hr
  have points : (old.reindex (fun y => 2 * y) id).points = old.points.map (fun y => 2 * y) := by
    simp [Run.points, Run.reindex, List.map_map]
    intros
    rfl
  rw [points] at mem
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem
  simp

/-- Contract a triple of equal turns when no marker first sees either of
the two runs being deleted. Station and marker columns may be reassigned. -/
theorem exists_balanced_redraw_of_ceiling_retained (checked : check t.runs = true) (same : t.SameTurn)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = [])
    (ceiling : ∀ s ∈ t.retained, ∀ m ∈ s.marks, ∀ r ∈ t.runs,
      visible t.runs s r m.1 = true → r ∈ t.retained) :
    ∃ column, check (t.redraw column) = true := by
  let f (x : Nat) := 2 * x
  let widen := Run.reindex f id
  let spread := t.reindexColumns f
  have allRuns : spread.runs = t.runs.map widen := t.runs_reindexColumns f
  have kept : spread.retained = t.retained.map widen := t.retained_reindexColumns f
  have order : CoordinateOrder t.runs f id := ⟨by intro a b _ _; dsimp [f]; omega, by simp⟩
  have valid : check spread.runs = true := by rw [allRuns, order.check_reindex]; exact checked
  have same' : spread.SameTurn := same
  have ceiling' (s : Run) (hs : s ∈ spread.retained) (m : Mark) (hm : m ∈ s.marks)
      (r : Run) (hr : r ∈ spread.runs) (seen : visible spread.runs s r m.1 = true) :
      r ∈ spread.retained := by
    rw [kept] at hs ⊢
    rw [allRuns] at hr
    obtain ⟨oldS, hOldS, rfl⟩ := List.mem_map.mp hs
    obtain ⟨oldR, hOldR, rfl⟩ := List.mem_map.mp hr
    change m ∈ oldS.marks.map (fun m => (f m.1, m.2)) at hm
    obtain ⟨m, hOldM, rfl⟩ := List.mem_map.mp hm
    have column : m.1 ∈ abscissas t.runs := List.mem_flatMap.mpr
      ⟨oldS, t.retained_old hOldS, by simp [Run.points, List.mem_map_of_mem hOldM]⟩
    rw [allRuns, order.visible_reindex (t.retained_old hOldS) hOldR column] at seen
    exact List.mem_map_of_mem (ceiling _ hOldS m hOldM _ hOldR seen)
  obtain ⟨column, contracted⟩ := spread.exists_checked_redraw_of_ceiling_retained valid same'
    (by simp [spread, reindexColumns, Run.reindex, bEmpty]) (by simp [spread, reindexColumns, Run.reindex, cEmpty])
    t.even_reindexColumns ceiling'
  exact ⟨column ∘ f, t.redraw_reindexColumns f column ▸ contracted⟩

/-- Every triple of equal turns admits a shortened drawing satisfying
the centerline and downward-ray matching checks. This construction
allows the retained station and marker columns to be reordered. -/
theorem exists_geometry_redraw (checked : check t.runs = true) (same : t.SameTurn)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = []) :
    ∃ column, GeometryValid (t.redraw column) ∧
      ∃ turn : Junction, turn.switchWalls = false ∧
        word t.runs = word (t.before ++ [t.a]) ++ turn :: turn :: turn :: word (t.d :: t.after) ∧
        word (t.redraw column) = word (t.before ++ [t.a]) ++ turn :: word (t.d :: t.after) := by
  obtain ⟨inventory, ⟨map⟩⟩ := t.exists_spliced_columns checked same bEmpty cEmpty
  refine ⟨map.column, t.redraw_geometry checked same map, ?_⟩
  exact t.words_redraw map.column same bEmpty cEmpty

end TurnChain


/-- A word admits a checked drawing with three equal turns in an isolated
horizontal span. -/
def HasIsolatedTurnChain (w : List Junction) : Prop :=
  ∃ t : TurnChain, word t.runs = w ∧ check t.runs = true ∧ t.SameTurn ∧ t.Isolated

/-- In this checked drawing of NWWW, every shortcut with fixed retained
marks, heights, and exterior endpoints produces an invalid diagram. The
north marker becomes visible to a constrained segment. -/
theorem nwww_requires_coordinate_change :
    let source : List Run := [⟨4, 12, 0, [(8, .north)]⟩, ⟨12, 2, 1, []⟩,
      ⟨2, 10, 2, []⟩, ⟨10, 6, 3, []⟩]
    word source = [.north, .west, .west, .west] ∧ check source = true ∧
      ∀ x : Nat, check [⟨4, x, 0, [(8, .north)]⟩, ⟨x, 6, 3, []⟩] = false := by
  intro source
  refine ⟨by decide, by decide, ?_⟩
  intro x
  apply Bool.eq_false_iff.mpr
  intro checked
  let a : Run := ⟨4, x, 0, [(8, .north)]⟩
  let b : Run := ⟨x, 6, 3, []⟩
  change check [a,b] = true at checked
  have ordered := List.all_eq_true.mp (ordered_of_check checked) a List.mem_cons_self
  have mark := a.mark_inside ordered (show (8, Ray.north) ∈ a.marks by simp [a])
  have far : 8 < x := by
    have h := mark.2
    change 8 < max 4 x at h
    omega
  have segment : (6,x) ∈ b.segments := by
    have hd : ¬ x < 6 := by omega
    simp [b, Run.segments, Run.forward, hd, Run.points]
  have cover : constrained [a,b] b 6 x = true := by
    apply (constrained_iff _ _ _ _).mpr
    intro y lo hi
    exact ⟨a, List.mem_cons_self, by change 0 < 3; decide, by simp [a, Run.left]; omega,
      by simp [a, Run.right]; omega⟩
  have balance := balance_of_check checked (show b ∈ [a,b] by simp) segment cover
  have high : 8 ≤ x := far.le
  have wrong : visibleBalance [a,b] b 6 x = 1 := by
    simp [visibleBalance, visible, a, b, Run.covers, Run.left, Run.right,
      far, high, balanceWhere, RayMatching.balance, Ray.turn]
  omega


/-- For an internal triple in this ENWWWW drawing, contracting the triple
requires changing the order of surviving horizontal coordinates. Changing
the heights alone cannot repair the exposed north ray. -/
theorem enwwww_requires_horizontal_reordering :
    let source : List Run := [⟨10, 14, 1, []⟩, ⟨14, 2, 0, [(6, .north)]⟩,
      ⟨2, 16, 2, []⟩, ⟨16, 8, 3, []⟩, ⟨8, 12, 4, []⟩, ⟨12, 4, 5, []⟩]
    word source = [.east, .north, .west, .west, .west, .west] ∧ check source = true ∧
      ∀ (p q marker stop finish x h₀ h₁ h₂ h₃ : Nat),
        marker < p → p < q → marker < stop → stop ≤ q → h₁ < h₂ → h₂ < h₃ →
        check [⟨p, q, h₀, []⟩, ⟨q, x, h₁, [(marker, .north)]⟩,
          ⟨x, stop, h₂, []⟩, ⟨stop, finish, h₃, []⟩] = false := by
  intro source
  refine ⟨by decide, by decide, ?_⟩
  intro p q marker stop finish x h₀ h₁ h₂ h₃ pm qp sm qs rise firstBelowLast
  let before : Run := ⟨p, q, h₀, []⟩
  let a : Run := ⟨q, x, h₁, [(marker, .north)]⟩
  let d : Run := ⟨x, stop, h₂, []⟩
  let after : Run := ⟨stop, finish, h₃, []⟩
  apply Bool.eq_false_iff.mpr
  intro checked
  change check [before, a, d, after] = true at checked
  have ordered := List.all_eq_true.mp (ordered_of_check checked) a (by simp)
  have inside := a.mark_inside ordered (show (marker, Ray.north) ∈ a.marks by simp [a])
  have low : x < marker := by
    have lower := inside.1
    change min q x < marker at lower
    omega
  have xStop : x < stop := low.trans sm
  have xQ : x ≤ q := xStop.le.trans qs
  have segment : (x, stop) ∈ d.segments := by simp [d, Run.segments, Run.points, Run.forward, xStop]
  have covered : constrained [before, a, d, after] d x stop = true := by
    apply (constrained_iff _ _ _ _).mpr
    intro y lo hi
    exact ⟨a, by simp, rise, by simpa [a, Run.left, min_eq_right xQ] using lo,
      by simpa [a, Run.right, max_eq_left xQ] using hi.trans_le qs⟩
  have zero := balance_of_check checked (show d ∈ [before, a, d, after] by simp) segment covered
  have missP : ¬ p ≤ marker := Nat.not_le_of_lt pm
  have missQ : ¬ q ≤ marker := Nat.not_le_of_lt (pm.trans qp)
  have notBelow : ¬ h₃ < h₂ := by omega
  have wrong : visibleBalance [before, a, d, after] d x stop = 1 := by
    simp [visibleBalance, visible, before, a, d, after, Run.covers, Run.left, Run.right, low, sm,
      low.le, sm.le, xStop.le, rise, missP, missQ, notBelow, balanceWhere,
      RayMatching.balance, Ray.turn]
  omega

end MapFolding.RayDiagram
