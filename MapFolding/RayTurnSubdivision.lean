import MapFolding.ValleyObstruction
import MapFolding.RayTurnBalance
import MapFolding.TurnSubdivision

/-! Subdivision of a ray-diagram connector into three of the same sign.

We space the old abscissas and heights so two new unmarked runs fit next to
the connector. The endpoints may move locally, but the old marks keep their
visibility. An interior probe in each old unit interval ensures that the
new placement only constrains segments that were already constrained. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- The two runs sharing the connector to subdivide. -/
private structure TurnSplit where
  before : List Run
  a : Run
  b : Run
  after : List Run

namespace TurnSplit

variable (split : TurnSplit)

private def old : List Run := split.before ++ split.a :: split.b :: split.after

private def pad (x : Nat) : Nat := 6 * x + 3
private def level (y : Nat) : Nat := 3 * y

private def station : Nat := pad split.a.finish
private def near : Nat := if split.a.forward then split.station - 1 else split.station + 1
private def far : Nat := if split.a.forward then split.station - 2 else split.station + 2
private def height₁ : Nat :=
  if split.a.height < split.b.height then level split.a.height + 1 else level split.a.height - 1
private def height₂ : Nat :=
  if split.a.height < split.b.height then level split.a.height + 2 else level split.a.height - 2

private def move (r : Run) (x : Nat) : Nat :=
  if r = split.b ∧ x = split.b.start then split.near else pad x

private def lift (r : Run) : Run := r.reindex (split.move r) level

private def firstNew : Run := ⟨split.station, split.far, split.height₁, []⟩
private def secondNew : Run := ⟨split.far, split.near, split.height₂, []⟩

private def expanded : List Run :=
  split.before.map split.lift ++ split.lift split.a :: split.firstNew :: split.secondNew ::
    split.lift split.b :: split.after.map split.lift

private theorem mem_lift {r : Run} (h : r ∈ split.old) : split.lift r ∈ split.expanded := by
  simp only [old, List.mem_append, List.mem_cons] at h
  rcases h with h | rfl | rfl | h <;> simp [expanded, *, List.mem_map_of_mem]

private theorem mem_expanded {r : Run} (h : r ∈ split.expanded) :
    (∃ p ∈ split.old, r = split.lift p) ∨ r = split.firstNew ∨ r = split.secondNew := by
  simp only [expanded, List.mem_append, List.mem_cons] at h
  rcases h with left | rfl | rfl | rfl | rfl | right
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp left
    exact Or.inl ⟨p, by simp [old, hp], rfl⟩
  · exact Or.inl ⟨split.a, by simp [old], rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨split.b, by simp [old], rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp right
    exact Or.inl ⟨p, by simp [old, hp], rfl⟩

private theorem adjacent {α : Type*} (before after : List α) (a b : α) :
    (a, b) ∈ (before ++ a :: b :: after).zip (before ++ a :: b :: after).tail := by
  induction before with
  | nil => simp
  | cons c before ih => cases before <;> simp_all

private theorem joined (checked : check split.old = true) : joins split.old split.a split.b = true :=
  joins_of_check checked (adjacent split.before split.after split.a split.b)

private theorem old_start (checked : check split.old = true) : split.b.start = split.a.finish := by
  have h := split.joined checked
  simp only [joins, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp h.1.1).symm

private theorem move_bound {r : Run} (x : Nat) (atStation : split.b.start = split.a.finish) :
    pad x ≤ split.move r x + 1 ∧ split.move r x ≤ pad x + 1 := by
  unfold move near station
  split_ifs <;> simp_all [pad]

private theorem move_strict {r : Run} (atStation : split.b.start = split.a.finish) : StrictMono (split.move r) := by
  intro x y lt
  have hx := split.move_bound (r := r) x atStation
  have hy := split.move_bound (r := r) y atStation
  simp only [pad] at hx hy
  omega

private theorem local_order (r : Run) (atStation : split.b.start = split.a.finish) :
    CoordinateOrder [r] (split.move r) level where
  x := fun _ _ => (split.move_strict atStation).lt_iff_lt
  y := fun _ _ => (by unfold level; omega)

private theorem lifted_ordered (r : Run) (ordered : r.wellOrdered = true)
    (atStation : split.b.start = split.a.finish) : (split.lift r).wellOrdered = true := by
  exact ((split.local_order r atStation).wellOrdered List.mem_cons_self).trans ordered

private theorem shifted_mark {r : Run} (ordered : r.wellOrdered = true) {p : Mark} (mark : p ∈ r.marks) :
    split.move r p.1 = pad p.1 := by
  unfold move
  split
  · rename_i h
    obtain ⟨rfl, h⟩ := h
    have inside := split.b.mark_inside ordered mark
    rw [h] at inside
    exact False.elim (by
      simp only [Run.left, Run.right] at inside
      omega)
  · rfl

private theorem old_mark {r : Run} (ordered : r.wellOrdered = true) :
    (split.lift r).marks = r.marks.map (fun (x, label) => (pad x, label)) := by
  apply List.map_congr_left
  intro p h
  exact Prod.ext (split.shifted_mark ordered h) rfl

private theorem displaced_le {r : Run} {x y : Nat} (away : x ≠ split.b.start)
    (atStation : split.b.start = split.a.finish) :
    (split.move r y ≤ pad x ↔ y ≤ x) ∧ (pad x ≤ split.move r y ↔ x ≤ y) := by
  have bounds := split.move_bound (r := r) y atStation
  simp only [pad] at bounds ⊢
  rcases lt_trichotomy x y with lt | rfl | gt
  · omega
  · have unchanged : split.move r x = pad x := by simp [move, away]
    simp [unchanged, pad]
  · omega

private theorem cover_at_mark {r : Run} {x : Nat} (away : x ≠ split.b.start)
    (atStation : split.b.start = split.a.finish) : (split.lift r).covers (pad x) = r.covers x := by
  have hl := split.displaced_le (r := r) (y := r.start) away atStation
  have hr := split.displaced_le (r := r) (y := r.finish) away atStation
  apply Bool.eq_iff_iff.mpr
  simp only [Run.covers, Run.left, Run.right, lift, Run.reindex, Bool.and_eq_true_iff, decide_eq_true_eq,
    min_le_iff, le_max_iff, hl.1, hl.2, hr.1, hr.2]

private theorem old_memA : split.a ∈ split.old := by simp [old]
private theorem old_memB : split.b ∈ split.old := by simp [old]

private theorem mark_away {r : Run} (checked : check split.old = true) (hr : r ∈ split.old)
    {p : Mark} (hp : p ∈ r.marks) : p.1 ≠ split.b.start := by
  have away := (RunConnections.of_check checked).marks r hr p hp
  rw [split.old_start checked]
  intro eq
  apply away
  rw [eq]
  unfold stationAbscissas
  exact List.mem_append_right _ (List.mem_map_of_mem split.old_memA)

private theorem tiny_span {r : Run} (tiny : r = split.firstNew ∨ r = split.secondNew) :
    split.station ≤ r.left + 2 ∧ r.right ≤ split.station + 2 := by
  rcases tiny with rfl | rfl <;>
    simp only [firstNew, secondNew, Run.left, Run.right, near, far] <;>
    split_ifs <;> omega

private theorem tiny_avoids {r : Run} (tiny : r = split.firstNew ∨ r = split.secondNew)
    {x : Nat} (off : x ≠ split.a.finish) : r.covers (pad x) = false := by
  have ⟨lo, hi⟩ := split.tiny_span tiny
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
  have l : r.left ≤ pad x := of_decide_eq_true hx
  have u : pad x ≤ r.right := of_decide_eq_true hy
  unfold station pad at *
  omega

private theorem tiny_avoids_sample {r : Run} (tiny : r = split.firstNew ∨ r = split.secondNew) (x : Nat) :
    ¬ (r.left ≤ pad x + 3 ∧ pad x + 3 < r.right) := by
  have ⟨lo, hi⟩ := split.tiny_span tiny
  unfold station pad at *
  omega

private theorem sample_compare {r : Run} (atStation : split.b.start = split.a.finish) (x y : Nat) :
    (split.move r y ≤ pad x + 3 ↔ y ≤ x) ∧ (pad x + 3 < split.move r y ↔ x < y) := by
  have bound := split.move_bound (r := r) y atStation
  unfold pad at bound ⊢
  omega

private theorem sample_in_old {r : Run} (atStation : split.b.start = split.a.finish) (x : Nat)
    (covered : (split.lift r).left ≤ pad x + 3 ∧ pad x + 3 < (split.lift r).right) :
    r.left ≤ x ∧ x < r.right := by
  simp only [lift, Run.reindex, Run.left, Run.right, min_le_iff, lt_max_iff] at covered ⊢
  simpa only [(split.sample_compare (r := r) atStation x r.start).1,
    (split.sample_compare (r := r) atStation x r.start).2,
    (split.sample_compare (r := r) atStation x r.finish).1,
    (split.sample_compare (r := r) atStation x r.finish).2] using covered

private theorem visible_lift {r s : Run} {x : Nat} (off : x ≠ split.b.start)
    (atStation : split.b.start = split.a.finish) :
    visible split.expanded (split.lift r) (split.lift s) (pad x) = visible split.old r s x := by
  have offStation : x ≠ split.a.finish := atStation ▸ off
  have blockers :
      split.expanded.any (fun t => (split.lift r).height < t.height &&
        t.height < (split.lift s).height && t.covers (pad x)) =
      split.old.any (fun t => r.height < t.height && t.height < s.height && t.covers x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨t, mem, ⟨lo, hi⟩, covers⟩
      rcases split.mem_expanded mem with ⟨p, hp, rfl⟩ | tiny
      · rw [split.cover_at_mark off atStation] at covers
        exact ⟨p, hp, ⟨by simpa [lift, Run.reindex, level] using lo,
          by simpa [lift, Run.reindex, level] using hi⟩, covers⟩
      · exact Bool.noConfusion (covers.symm.trans (split.tiny_avoids tiny offStation))
    · rintro ⟨p, hp, ⟨lo, hi⟩, covers⟩
      exact ⟨split.lift p, split.mem_lift hp,
        ⟨by simpa [lift, Run.reindex, level] using lo, by simpa [lift, Run.reindex, level] using hi⟩,
        (split.cover_at_mark off atStation).trans covers⟩
  unfold visible
  rw [blockers, split.cover_at_mark off atStation]
  simp [lift, Run.reindex, level]

private theorem matching (checked : check split.old = true) : matchingRays split.expanded = true := by
  have previous := (RunConditions.of_check checked).matched
  have ordered := (RunConditions.of_check checked).ordered
  have atStation := split.old_start checked
  simp only [matchingRays, List.all_eq_true]
  intro upper hu p hp lower hl
  rcases split.mem_expanded hu with ⟨r, hr, rfl⟩ | rfl | rfl <;> try simp [firstNew, secondNew] at hp
  rw [split.old_mark (List.all_eq_true.mp ordered r hr)] at hp
  obtain ⟨⟨mx, label⟩, hm, rfl⟩ := List.mem_map.mp hp
  have off : mx ≠ split.b.start := split.mark_away checked hr hm
  rcases split.mem_expanded hl with ⟨s, hs, rfl⟩ | tiny
  · rw [split.cover_at_mark off atStation]
    by_cases low : s.height < r.height ∧ s.covers mx = true
    · have present := match_of_matchingRays previous hr hs hm low.1 low.2
      have pMem : (pad mx, label) ∈ (split.lift s).marks := by
        rw [split.old_mark (List.all_eq_true.mp ordered s hs)]
        exact List.mem_map_of_mem present
      have lowerHeight : (split.lift s).height < (split.lift r).height := by
        simpa [lift, Run.reindex, level] using low.1
      simp [lowerHeight, low.2, pMem]
    · by_cases h : s.height < r.height
      · have no : s.covers mx = false := Bool.eq_false_iff.mpr fun eq => low ⟨h, eq⟩
        simp [lift, Run.reindex, level, no]
      · simp [lift, Run.reindex, level, h]
  · have notCover := split.tiny_avoids tiny (atStation ▸ off)
    simp [notCover]

private theorem constrained_old (atStation : split.b.start = split.a.finish)
    (r : Run) (lo hi : Nat)
    (covered : constrained split.expanded (split.lift r) (split.move r lo) (split.move r hi) = true) :
    constrained split.old r lo hi = true := by
  apply (constrained_iff _ _ _ _).mpr
  intro x lx hx
  have before := (split.sample_compare (r := r) atStation x lo).1.mpr lx
  have after := (split.sample_compare (r := r) atStation x hi).2.mpr hx
  obtain ⟨s, hs, low, atL, atR⟩ := (constrained_iff _ _ _ _).mp covered (pad x + 3) before after
  rcases split.mem_expanded hs with ⟨p, hp, rfl⟩ | tiny
  · exact ⟨p, hp, by simpa [lift, Run.reindex, level] using low,
      split.sample_in_old atStation x ⟨atL, atR⟩⟩
  · exact False.elim (split.tiny_avoids_sample tiny x ⟨atL, atR⟩)

private theorem sum_expanded (f g : Run → Int) (zero₁ : f split.firstNew = 0) (zero₂ : f split.secondNew = 0)
    (agree : ∀ r ∈ split.old, f (split.lift r) = g r) :
    (split.expanded.map f).sum = (split.old.map g).sum := by
  have agrees {rs : List Run} (sub : ∀ r ∈ rs, r ∈ split.old) :
      (rs.map split.lift).map f = rs.map g := by
    rw [List.map_map]
    exact List.map_congr_left fun r hr => agree r (sub r hr)
  simp only [expanded, old, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rw [agrees (fun r hr => List.mem_append_left _ hr), agrees (fun r hr => by simp [old, hr]),
    agree split.a split.old_memA, agree split.b split.old_memB, zero₁, zero₂]
  simp

private theorem balance_lift (checked : check split.old = true)
    (r : Run) (lo hi : Nat) : visibleBalance split.expanded (split.lift r) (split.move r lo) (split.move r hi) =
      visibleBalance split.old r lo hi := by
  have atStation := split.old_start checked
  have ordered := ordered_of_check checked
  unfold visibleBalance
  apply split.sum_expanded
  · simp [firstNew, balanceWhere, balance]
  · simp [secondNew, balanceWhere, balance]
  · intro s hs
    rw [split.old_mark (List.all_eq_true.mp ordered s hs)]
    unfold balanceWhere
    rw [List.filter_map, List.map_map]
    apply congrArg balance
    change ((s.marks.filter fun p => split.move r lo < pad p.1 && pad p.1 < split.move r hi &&
      visible split.expanded (split.lift s) (split.lift r) (pad p.1)).map Prod.snd) =
        (s.marks.filter _).map Prod.snd
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro p hp
    have off := split.mark_away checked hs hp
    have before := not_congr (split.displaced_le (r := r) (y := lo) off atStation).2
    have after := not_congr (split.displaced_le (r := r) (y := hi) off atStation).1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, split.visible_lift off atStation]
    rw [show split.move r lo < pad p.1 ↔ lo < p.1 from by simpa only [not_le] using before,
      show pad p.1 < split.move r hi ↔ p.1 < hi from by simpa only [not_le] using after]

private theorem balance_tiny (checked : check split.old = true)
    {r : Run} (tiny : r = split.firstNew ∨ r = split.secondNew) (lo hi : Nat) :
    visibleBalance split.expanded r lo hi = 0 := by
  have atStation := split.old_start checked
  have ordered := ordered_of_check checked
  unfold visibleBalance
  trans (split.old.map (fun _ => (0 : Int))).sum
  · apply split.sum_expanded
    · simp [firstNew, balanceWhere, balance]
    · simp [secondNew, balanceWhere, balance]
    · intro s hs
      rw [split.old_mark (List.all_eq_true.mp ordered s hs)]
      unfold balanceWhere
      rw [List.filter_map]
      have empty : (s.marks.filter fun p => lo < pad p.1 && pad p.1 < hi &&
          visible split.expanded (split.lift s) r (pad p.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        have off := split.mark_away checked hs hp
        simp [visible, split.tiny_avoids tiny (atStation ▸ off)]
      simp [Function.comp_def, empty, balance]
  · simp

private theorem balanced (checked : check split.old = true) :
    balancedSegments split.expanded = true := by
  have atStation := split.old_start checked
  simp only [balancedSegments, List.all_eq_true]
  rintro r mem ⟨lo, hi⟩ segment
  rcases split.mem_expanded mem with ⟨s, hs, rfl⟩ | tiny
  · change (lo, hi) ∈ (s.reindex (split.move s) level).segments at segment
    rw [(split.local_order s atStation).segments List.mem_cons_self] at segment
    obtain ⟨⟨l, u⟩, oldSegment, eq⟩ := List.mem_map.mp segment
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp eq
    by_cases covered : constrained split.expanded (split.lift s) (split.move s l) (split.move s u) = true
    · have oldCovered := split.constrained_old atStation s l u covered
      have earlier := balance_of_check checked hs oldSegment oldCovered
      simp [covered, split.balance_lift checked s l u, earlier]
    · simp [covered]
  · simp [split.balance_tiny checked tiny]

private theorem noRepeated (checked : check split.old = true) : split.old.Nodup :=
  (heights_nodup_of_check checked).of_map Run.height

private theorem a_ne_b (checked : check split.old = true) : split.a ≠ split.b := by
  have nd := (List.nodup_append.mp (split.noRepeated checked)).2.1
  exact fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self)

private theorem heights_ne (checked : check split.old = true) : split.a.height ≠ split.b.height := by
  have nd := heights_nodup_of_check checked
  exact fun eq => split.a_ne_b checked (List.inj_on_of_nodup_map nd split.old_memA split.old_memB eq)

private theorem heights_chain (checked : check split.old = true) :
    (level split.a.height < split.height₁ ∧ split.height₁ < split.height₂ ∧ split.height₂ < level split.b.height) ∨
    (level split.b.height < split.height₂ ∧ split.height₂ < split.height₁ ∧ split.height₁ < level split.a.height) := by
  have ne := split.heights_ne checked
  unfold height₁ height₂ level
  split_ifs <;> omega

private theorem heights_residue (checked : check split.old = true) :
    split.height₁ % 3 ≠ 0 ∧ split.height₂ % 3 ≠ 0 := by
  have ne := split.heights_ne checked
  unfold height₁ height₂ level
  split_ifs <;> omega

private theorem finish_lift (checked : check split.old = true) {r : Run} (hr : r ∈ split.old) :
    (split.lift r).finish = pad r.finish := by
  have dif := r.start_ne_finish (List.all_eq_true.mp (ordered_of_check checked) r hr)
  have same : ¬ (r = split.b ∧ r.finish = split.b.start) := by
    rintro ⟨rfl, eq⟩
    exact dif eq.symm
  simp [lift, Run.reindex, move, same]

private theorem start_lift {r : Run} (ne : r ≠ split.b) : (split.lift r).start = pad r.start := by
  simp [lift, Run.reindex, move, ne]

private theorem forward_lift (checked : check split.old = true) (r : Run) : (split.lift r).forward = r.forward := by
  change decide (split.move r r.start < split.move r r.finish) = decide (r.start < r.finish)
  exact decide_eq_decide.mpr (split.move_strict (split.old_start checked)).lt_iff_lt

private theorem forward_pair (checked : check split.old = true) : split.b.forward = !split.a.forward := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (split.joined checked)).1).2
  cases dir : split.a.forward <;> cases back : split.b.forward <;> simp_all

private theorem new_forward :
    split.firstNew.forward = !split.a.forward ∧ split.secondNew.forward = split.a.forward := by
  cases dir : split.a.forward <;>
    simp only [firstNew, secondNew, near, far, dir, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [Run.forward, station, pad]

private theorem cover_near {r : Run} {x : Nat} (atStation : split.b.start = split.a.finish)
    (nearLo : split.station ≤ x + 2) (nearHi : x ≤ split.station + 2)
    (covered : (split.lift r).covers x = true) : r.covers split.a.finish = true := by
  have a := split.move_bound (r := r) r.start atStation
  have b := split.move_bound (r := r) r.finish atStation
  simp only [Run.covers, Run.left, Run.right, lift, Run.reindex, Bool.and_eq_true_iff,
    decide_eq_true_eq, min_le_iff, le_max_iff] at covered ⊢
  unfold station pad at nearLo nearHi a b
  constructor <;> omega

private theorem heights_ok (checked : check split.old = true) :
    (split.expanded.map Run.height).Nodup := by
  have residue := split.heights_residue checked
  have chain := split.heights_chain checked
  have ne : split.height₁ ≠ split.height₂ := by omega
  have sorted := heights_nodup_of_check checked
  have oldNodup : ((split.old.map split.lift).map Run.height).Nodup := by
    rw [List.map_map, show Run.height ∘ split.lift = level ∘ Run.height from rfl, ← List.map_map]
    exact sorted.map (fun x y h => by unfold level at h; omega)
  have order :
      (split.expanded.map Run.height).Perm
        (((split.old.map split.lift).map Run.height) ++ [split.height₁, split.height₂]) := by
    simp only [expanded, old, List.map_append, List.map_cons]
    change List.Perm
      (_ ++ level split.a.height :: split.height₁ :: split.height₂ :: level split.b.height :: _)
      ((_ ++ level split.a.height :: level split.b.height :: _) ++ [split.height₁, split.height₂])
    simp only [List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.cons
    exact List.perm_append_comm (l₁ := [split.height₁, split.height₂])
  apply order.nodup_iff.mpr
  refine List.nodup_append.mpr ⟨oldNodup, by simp [ne], ?_⟩
  intro y hy z hz eq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  change level p.height = z at eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> unfold level at eq <;> omega

private theorem ordered_new (checked : check split.old = true) :
    split.expanded.all Run.wellOrdered = true := by
  apply List.all_eq_true.mpr
  intro r hr
  rcases split.mem_expanded hr with ⟨p, hp, rfl⟩ | rfl | rfl
  · exact split.lifted_ordered p (List.all_eq_true.mp (ordered_of_check checked) p hp) (split.old_start checked)
  · cases dir : split.a.forward <;>
      simp only [firstNew, far, dir, Bool.false_eq_true, ite_false, ite_true] <;>
      simp [Run.wellOrdered, Run.points, Run.forward, station, pad]
  · cases dir : split.a.forward <;>
      simp only [secondNew, near, far, dir, Bool.false_eq_true, ite_false, ite_true] <;>
      simp [Run.wellOrdered, Run.points, Run.forward, station, pad]

private theorem before_ne_a (checked : check split.old = true) {r : Run} (hr : r ∈ split.before) :
    r ≠ split.a := fun h => (List.nodup_append.mp (split.noRepeated checked)).2.2 r hr split.a (by simp) h

private theorem before_ne_b (checked : check split.old = true) {r : Run} (hr : r ∈ split.before) :
    r ≠ split.b := fun h => (List.nodup_append.mp (split.noRepeated checked)).2.2 r hr split.b (by simp) h

private theorem after_ne_a (checked : check split.old = true) {r : Run} (hr : r ∈ split.after) :
    r ≠ split.a := by
  have nd := (List.nodup_append.mp (split.noRepeated checked)).2.1
  exact fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (h ▸ hr))

private theorem first_start (checked : check split.old = true) :
    (split.expanded.head?.map Run.start).toList = ((split.old.head?.map Run.start).toList).map pad := by
  cases h : split.before with
  | nil => simp [expanded, old, h, split.start_lift (split.a_ne_b checked)]
  | cons r rs =>
    have mem : r ∈ split.before := by rw [h]; exact List.mem_cons_self
    simp [expanded, old, h, split.start_lift (split.before_ne_b checked mem)]

private theorem stations_expanded (checked : check split.old = true) :
    (stationAbscissas split.expanded).Perm
      ((stationAbscissas split.old).map pad ++ [split.far, split.near]) := by
  have finishes {rs : List Run} (sub : ∀ r ∈ rs, r ∈ split.old) :
      (rs.map split.lift).map Run.finish = (rs.map Run.finish).map pad := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro r hr
    exact split.finish_lift checked (sub r hr)
  unfold stationAbscissas
  rw [split.first_start checked]
  simp only [expanded, old, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  rw [finishes (by intro r hr; simp [old, hr]), finishes (by intro r hr; simp [old, hr]),
    split.finish_lift checked split.old_memA, split.finish_lift checked split.old_memB]
  apply List.Perm.append_left
  apply List.Perm.append_left
  apply List.Perm.cons
  exact List.perm_append_comm (l₁ := [split.far, split.near])

private theorem stations_nodup (checked : check split.old = true) : (stationAbscissas split.expanded).Nodup := by
  apply (split.stations_expanded checked).nodup_iff.mpr
  have distinct : split.far ≠ split.near := by unfold far near station pad; split_ifs <;> omega
  have injective : Function.Injective pad := by intro a b eq; unfold pad at eq; omega
  refine List.nodup_append.mpr ⟨(RunConnections.of_check checked).stations.map injective, by simp [distinct], ?_⟩
  intro x hx y hy eq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> simp only [near, far, station, pad] at eq <;> split_ifs at eq <;> omega

private theorem marks_avoid (checked : check split.old = true) :
    ∀ r ∈ split.expanded, ∀ p ∈ r.marks, p.1 ∉ stationAbscissas split.expanded := by
  intro r hr p hp mem
  rcases split.mem_expanded hr with ⟨s, hs, rfl⟩ | rfl | rfl <;> try simp [firstNew, secondNew] at hp
  rw [split.old_mark (List.all_eq_true.mp (ordered_of_check checked) s hs)] at hp
  obtain ⟨⟨x, label⟩, old, rfl⟩ := List.mem_map.mp hp
  have bad := (split.stations_expanded checked).mem_iff.mp mem
  rcases List.mem_append.mp bad with previous | nearby
  · obtain ⟨y, hy, eq⟩ := List.mem_map.mp previous
    have same : x = y := by simp only [pad] at eq; omega
    exact (RunConnections.of_check checked).marks s hs (x, label) old (same.symm ▸ hy)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at nearby
    rcases nearby with eq | eq <;>
      simp only [near, far, station, pad] at eq <;> split_ifs at eq <;> omega

private def neighbors {α : Type*} (xs : List α) : List (α × α) := xs.zip xs.tail

private theorem neighbors_split {α : Type*} (before after : List α) (a b : α) :
    neighbors (before ++ a :: b :: after) = neighbors (before ++ [a]) ++ (a,b) :: neighbors (b :: after) := by
  induction before with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q tail =>
      simp only [List.cons_append, neighbors, List.tail_cons, List.zip_cons_cons] at ih ⊢
      rw [ih]

private theorem neighbors_map {α β : Type*} (f : α → β) (xs : List α) :
    neighbors (xs.map f) = (neighbors xs).map (Prod.map f f) := by
  simp [neighbors, ← List.map_tail, List.zip_map]

private theorem neighbor_before {α : Type*} {before : List α} {a r s : α}
    (pair : (r,s) ∈ neighbors (before ++ [a])) : r ∈ before := by
  induction before with
  | nil => simp [neighbors] at pair
  | cons p rest ih =>
    cases rest with
    | nil => simp_all [neighbors]
    | cons q tail =>
      change (r,s) ∈ (p,q) :: neighbors (q :: (tail ++ [a])) at pair
      rcases List.mem_cons.mp pair with h | h
      · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst h))
      · exact List.mem_cons_of_mem _ (ih h)

private theorem finish_inj (checked : check split.old = true) {r s : Run}
    (hr : r ∈ split.old) (hs : s ∈ split.old) (eq : r.finish = s.finish) : r = s := by
  have d := (RunConnections.of_check checked).stations
  have nodup : (split.old.map Run.finish).Nodup := by
    cases h : split.old with
    | nil => simp
    | cons a rest =>
      rw [h] at d
      exact (List.nodup_cons.mp d).2
  exact List.inj_on_of_nodup_map nodup hr hs eq

private theorem joined_lift (checked : check split.old = true) {r s : Run}
    (hr : r ∈ split.old) (notA : r ≠ split.a) (_hs : s ∈ split.old)
    (join : joins split.old r s = true) :
    joins split.expanded (split.lift r) (split.lift s) = true := by
  have reach := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp join).1
  have stationEq := beq_iff_eq.mp reach.1
  have awayA : r.finish ≠ split.a.finish := fun eq => notA (split.finish_inj checked hr split.old_memA eq)
  have awayB : r.finish ≠ split.b.start := by rwa [split.old_start checked]
  have notB : s ≠ split.b := fun eq => awayB (eq ▸ stationEq)
  rw [joins, split.finish_lift checked hr, split.start_lift notB, split.forward_lift checked, split.forward_lift checked]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp [stationEq], reach.2⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro t ht
  rcases split.mem_expanded ht with ⟨p, hp, rfl⟩ | tiny
  · have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp join).2 p hp
    rw [split.cover_at_mark awayB (split.old_start checked)]
    have cmp : (min (level r.height) (level s.height) < level p.height ∧
        level p.height < max (level r.height) (level s.height)) ↔
        (min r.height s.height < p.height ∧ p.height < max r.height s.height) := by
      unfold level
      omega
    change (!(decide (min (level r.height) (level s.height) < level p.height ∧
      level p.height < max (level r.height) (level s.height)) && p.covers r.finish)) = true
    simp only [cmp]
    exact valid
  · simp [split.tiny_avoids tiny awayA]

private theorem joined_near (checked : check split.old = true) (u v : Run)
    (meet : u.finish = v.start) (heading : (u.forward != v.forward) = true)
    (lo : split.station ≤ u.finish + 2) (hi : u.finish ≤ split.station + 2)
    (lower : min (level split.a.height) (level split.b.height) ≤ min u.height v.height)
    (upper : max u.height v.height ≤ max (level split.a.height) (level split.b.height))
    (onlyOld : ∀ r, r = split.firstNew ∨ r = split.secondNew →
      ¬ (min u.height v.height < r.height ∧ r.height < max u.height v.height)) :
    joins split.expanded u v = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp [meet], heading⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro r hr
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro both
  obtain ⟨range, cov⟩ := Bool.and_eq_true_iff.mp both
  have between := of_decide_eq_true range
  rcases split.mem_expanded hr with ⟨s, hs, rfl⟩ | tiny
  · have bounds : min split.a.height split.b.height < s.height ∧ s.height < max split.a.height split.b.height := by
      simp only [lift, Run.reindex, level] at between
      unfold level at lower upper
      omega
    have noCover := avoids_connector_of_between (split.joined checked) hs bounds
    have bad := split.cover_near (split.old_start checked) lo hi cov
    exact noCover ((by simpa only [Run.covers, Bool.and_eq_true_iff, decide_eq_true_eq] using bad))
  · exact onlyOld r tiny between

private theorem joined_three (checked : check split.old = true) :
    joins split.expanded (split.lift split.a) split.firstNew = true ∧
      joins split.expanded split.firstNew split.secondNew = true ∧
      joins split.expanded split.secondNew (split.lift split.b) = true := by
  have chain := split.heights_chain checked
  have forward := split.new_forward
  have directions := split.forward_pair checked
  have astop : (split.lift split.a).finish = split.station := split.finish_lift checked split.old_memA
  have bstart : (split.lift split.b).start = split.near := by simp [lift, Run.reindex, move]
  have farLo : split.station ≤ split.far + 2 := by unfold far; split_ifs <;> omega
  have farHi : split.far ≤ split.station + 2 := by unfold far; split_ifs <;> omega
  have nearLo : split.station ≤ split.near + 2 := by unfold near; split_ifs <;> omega
  have nearHi : split.near ≤ split.station + 2 := by unfold near; split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · apply split.joined_near checked _ _
    · exact astop
    · rw [split.forward_lift checked, forward.1]
      cases split.a.forward <;> rfl
    · rw [astop]; omega
    · rw [astop]; omega
    · simp only [lift, Run.reindex, firstNew]; omega
    · simp only [lift, Run.reindex, firstNew]; omega
    · intro r tiny
      rcases tiny with rfl | rfl <;> simp only [lift, Run.reindex, firstNew, secondNew] <;> omega
  · apply split.joined_near checked _ _
    · rfl
    · rw [forward.1, forward.2]
      cases split.a.forward <;> rfl
    · exact farLo
    · exact farHi
    · simp only [firstNew, secondNew]; omega
    · simp only [firstNew, secondNew]; omega
    · intro r tiny
      rcases tiny with rfl | rfl <;> simp only [firstNew, secondNew] <;> omega
  · apply split.joined_near checked _ _
    · exact bstart.symm
    · rw [forward.2, split.forward_lift checked, directions]
      cases split.a.forward <;> rfl
    · exact nearLo
    · exact nearHi
    · simp only [lift, Run.reindex, secondNew]; omega
    · simp only [lift, Run.reindex, secondNew]; omega
    · intro r tiny
      rcases tiny with rfl | rfl <;> simp only [lift, Run.reindex, firstNew, secondNew] <;> omega

private theorem neighbors_expanded :
    neighbors split.expanded =
      (neighbors (split.before ++ [split.a])).map (Prod.map split.lift split.lift) ++
        (split.lift split.a, split.firstNew) :: (split.firstNew, split.secondNew) ::
        (split.secondNew, split.lift split.b) ::
        (neighbors (split.b :: split.after)).map (Prod.map split.lift split.lift) := by
  rw [expanded, neighbors_split]
  rw [show split.before.map split.lift ++ [split.lift split.a] =
    (split.before ++ [split.a]).map split.lift by simp, neighbors_map]
  change _ ++ (split.lift split.a, split.firstNew) :: (split.firstNew, split.secondNew) ::
    (split.secondNew, split.lift split.b) :: neighbors ((split.b :: split.after).map split.lift) = _
  rw [neighbors_map]

private theorem connectors (checked : check split.old = true) :
    ∀ r s, (r, s) ∈ neighbors split.expanded → joins split.expanded r s = true := by
  intro r s h
  rw [split.neighbors_expanded] at h
  rcases List.mem_append.mp h with hm | h
  · obtain ⟨⟨r, s⟩, pair, eq⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp eq
    have rBefore := neighbor_before pair
    have fromOld : (r, s) ∈ neighbors split.old := by
      rw [old, neighbors_split]
      exact List.mem_append_left _ pair
    apply split.joined_lift checked (by simp [old, rBefore]) (split.before_ne_a checked rBefore)
      (List.mem_of_mem_tail (List.of_mem_zip fromOld).2)
    exact joins_of_check checked fromOld
  · have three := split.joined_three checked
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
    · exact three.1
    · exact three.2.1
    · exact three.2.2
    · obtain ⟨⟨r, s⟩, pair, eq⟩ := List.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp eq
      have fromOld : (r, s) ∈ neighbors split.old := by
        rw [old, neighbors_split]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ pair)
      have notA : r ≠ split.a := by
        have member : r ∈ split.b :: split.after := (List.of_mem_zip pair).1
        rcases List.mem_cons.mp member with rfl | later
        · exact (split.a_ne_b checked).symm
        · exact split.after_ne_a checked later
      exact split.joined_lift checked (List.of_mem_zip fromOld).1 notA
        (List.mem_of_mem_tail (List.of_mem_zip fromOld).2) (joins_of_check checked fromOld)

private theorem check_expanded (checked : check split.old = true) : check split.expanded = true := by
  have path : RunConnections split.expanded :=
    ⟨split.stations_nodup checked, split.connectors checked, split.marks_avoid checked⟩
  have conditions : RunConditions split.expanded :=
    ⟨split.ordered_new checked, split.heights_ok checked, split.matching checked, split.balanced checked⟩
  apply path.check conditions
  have oldHeading : (split.old.head?.map Run.forward).getD false = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true_iff] at simple
    exact simple.1.1.1.1.1.2
  cases head : split.before with
  | nil => simpa [expanded, head, split.forward_lift checked, old] using oldHeading
  | cons r rs => simpa [expanded, head, split.forward_lift checked, old] using oldHeading

end TurnSplit


private def markLetters (r : Run) : List Junction :=
  r.marks.map (fun (_, mark) => if mark = .north then .north else .south)

private def turnLetter (r s : Run) : Junction := if s.height < r.height then .east else .west

private theorem word_cons_two (a b : Run) (after : List Run) :
    word (a :: b :: after) = markLetters a ++ turnLetter a b :: word (b :: after) := by simp [word, markLetters, turnLetter]

private theorem word_split (before after : List Run) (a b : Run) :
    word (before ++ a :: b :: after) =
      word (before ++ [a]) ++ turnLetter a b :: word (b :: after) := by
  induction before with
  | nil => simp [word_cons_two, word, markLetters]
  | cons p rest ih =>
    cases rest with
    | nil => simpa only [List.cons_append, List.nil_append, word_cons_two, List.append_assoc, List.cons_append] using
        congrArg (fun w => markLetters p ++ turnLetter p a :: w) ih
    | cons q tail =>
      simpa only [List.cons_append, word_cons_two, List.append_assoc] using
        congrArg (fun w => markLetters p ++ turnLetter p q :: w) ih

namespace TurnSplit

variable (split : TurnSplit)

private theorem lift_markLetters (r : Run) : markLetters (split.lift r) = markLetters r := by
  simp [markLetters, lift, Run.reindex, List.map_map, Function.comp_def]
  intros
  rfl

private theorem lift_turnLetter (r s : Run) : turnLetter (split.lift r) (split.lift s) = turnLetter r s := by
  have order : level s.height < level r.height ↔ s.height < r.height := by unfold level; omega
  simp [turnLetter, lift, Run.reindex, order]

private theorem word_lift (rs : List Run) : word (rs.map split.lift) = word rs := by
  induction rs with
  | nil => rfl
  | cons r tail ih =>
    cases tail with
    | nil => simpa [word, markLetters] using split.lift_markLetters r
    | cons s rest =>
      simp only [List.map_cons, word_cons_two, split.lift_markLetters, split.lift_turnLetter]
      rw [← List.map_cons, ih]

private theorem word_expanded (checked : check split.old = true) :
    word split.expanded = word (split.before ++ [split.a]) ++
      turnLetter split.a split.b :: turnLetter split.a split.b :: turnLetter split.a split.b ::
        word (split.b :: split.after) := by
  have order : level split.b.height < level split.a.height ↔ split.b.height < split.a.height := by
    unfold level
    omega
  rw [expanded, word_split]
  rw [show split.before.map split.lift ++ [split.lift split.a] =
    (split.before ++ [split.a]).map split.lift by simp, split.word_lift, word_cons_two, word_cons_two]
  rw [show split.lift split.b :: split.after.map split.lift =
    (split.b :: split.after).map split.lift from rfl, split.word_lift]
  have chain := split.heights_chain checked
  rcases chain with ⟨h₁, h₂, h₃⟩ | ⟨h₃, h₂, h₁⟩
  · have original : ¬ split.b.height < split.a.height := by omega
    simp [markLetters, turnLetter, firstNew, secondNew, lift, Run.reindex, original,
      Nat.not_lt.mpr h₁.le, Nat.not_lt.mpr h₂.le, Nat.not_lt.mpr h₃.le]
  · have original : split.b.height < split.a.height := by omega
    simp [markLetters, turnLetter, firstNew, secondNew, lift, Run.reindex, original, h₁, h₂, h₃]

end TurnSplit

private theorem markLetters_switchWalls {r : Run} {t : Junction} (mem : t ∈ markLetters r) :
    t.switchWalls = true := by
  unfold markLetters at mem
  obtain ⟨⟨x, label⟩, _, rfl⟩ := List.mem_map.mp mem
  cases label <;> rfl

private theorem find_turn (runs : List Run) (i : Nat) (bound : i < (word runs).length)
    (isTurn : (word runs)[i].switchWalls = false) :
    ∃ split : TurnSplit, split.old = runs ∧ (word (split.before ++ [split.a])).length = i := by
  induction runs generalizing i with
  | nil => simp [word] at bound
  | cons a rest ih =>
    cases rest with
    | nil =>
      have singleton : word [a] = markLetters a := by simp [word, markLetters]
      have mark := markLetters_switchWalls (r := a)
        (show (word [a])[i] ∈ markLetters a from by
          rw [← singleton]
          exact List.getElem_mem bound)
      exact Bool.noConfusion (mark.symm.trans isTurn)
    | cons b rest =>
      by_cases before : i < (markLetters a).length
      · have mem : (word (a :: b :: rest))[i] ∈ markLetters a := by
          simp only [word_cons_two, List.getElem_append_left before]
          exact List.getElem_mem before
        exact Bool.noConfusion ((markLetters_switchWalls mem).symm.trans isTurn)
      · by_cases atTurn : i = (markLetters a).length
        · exact ⟨⟨[], a, b, rest⟩, rfl, by simp [word, markLetters, atTurn]⟩
        · let j := i - (markLetters a).length - 1
          have jbound : j < (word (b :: rest)).length := by
            rw [word_cons_two, List.length_append, List.length_cons] at bound
            dsimp [j]
            omega
          have jTurn : (word (b :: rest))[j].switchWalls = false := by
            have shifted : i - (markLetters a).length = j + 1 := by dsimp [j]; omega
            simpa only [word_cons_two, List.getElem_append_right (Nat.le_of_not_lt before),
              shifted, List.getElem_cons_succ] using isTurn
          obtain ⟨split, old, len⟩ := ih j jbound jTurn
          refine ⟨⟨a :: split.before, split.a, split.b, split.after⟩, congrArg (a :: ·) old, ?_⟩
          change (word (a :: split.before ++ [split.a])).length = i
          cases preceding : split.before with
          | nil =>
            change (word (a :: split.a :: [])).length = i
            rw [word_cons_two, List.length_append, List.length_cons]
            rw [preceding, List.nil_append] at len
            dsimp [j] at len
            omega
          | cons p ps =>
            change (word (a :: p :: (ps ++ [split.a]))).length = i
            rw [word_cons_two, List.length_append, List.length_cons]
            rw [preceding, List.cons_append] at len
            dsimp [j] at len
            omega


private theorem starts_sublist {runs : List Run}
    (joinsAdjacent : ∀ a b, (a, b) ∈ runs.zip runs.tail → a.finish = b.start) :
    (runs.map Run.start).Sublist (stationAbscissas runs) := by
  induction runs with
  | nil => simp [stationAbscissas]
  | cons a rest ih =>
    cases rest with
    | nil =>
      change [a.start].Sublist [a.start, a.finish]
      exact .cons_cons _ (.cons _ .slnil)
    | cons b rest =>
      have common := joinsAdjacent a b List.mem_cons_self
      have stations : stationAbscissas (a :: b :: rest) = a.start :: stationAbscissas (b :: rest) := by
        simp [stationAbscissas, common]
      rw [stations]
      apply List.Sublist.cons_cons
      apply ih
      intro u v mem
      exact joinsAdjacent u v (List.mem_cons_of_mem _ mem)

namespace TurnSplit

variable (split : TurnSplit)

private def chain : TurnChain :=
  ⟨split.before.map split.lift, split.lift split.a, split.firstNew, split.secondNew,
    split.lift split.b, split.after.map split.lift⟩

private theorem same_turn (checked : check split.old = true) : split.chain.SameTurn := by
  unfold TurnChain.SameTurn chain
  exact (split.heights_chain checked).symm

private theorem start_inj (checked : check split.old = true) {a b : Run}
    (aMem : a ∈ split.old) (bMem : b ∈ split.old) (eq : a.start = b.start) : a = b := by
  have starts : (split.old.map Run.start).Nodup := by
    apply List.Sublist.nodup (starts_sublist ?_) (RunConnections.of_check checked).stations
    intro a b mem
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (joins_of_check checked mem)).1).1
  exact List.inj_on_of_nodup_map starts aMem bMem eq

private theorem after_ne_b (checked : check split.old = true) {r : Run} (hr : r ∈ split.after) :
    r ≠ split.b := by
  have nd := (List.nodup_append.mp (split.noRepeated checked)).2.1
  exact fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ hr)

private theorem chain_band_near (checked : check split.old = true) {x : Nat} (hx : split.chain.inBand x) :
    split.station ≤ x + 2 ∧ x ≤ split.station + 2 := by
  have aFinish : (split.lift split.a).finish = split.station := split.finish_lift checked split.old_memA
  simp only [TurnChain.inBand, TurnChain.lo, TurnChain.hi, chain, firstNew, secondNew, aFinish, far, near] at hx
  split_ifs at hx <;> omega

private theorem pad_outside_band (checked : check split.old = true) {x : Nat} (ne : x ≠ split.a.finish) :
    ¬ split.chain.inBand (pad x) := by
  intro h
  have close := split.chain_band_near checked h
  unfold station pad at close
  omega

private theorem lifted_start_outside_band (checked : check split.old = true) {r : Run}
    (mem : r ∈ split.old) (ne : r ≠ split.b) : ¬ split.chain.inBand (split.lift r).start := by
  rw [split.start_lift ne]
  exact split.pad_outside_band checked (fun eq =>
    ne (split.start_inj checked mem split.old_memB (eq.trans (split.old_start checked).symm)))

private theorem lifted_finish_outside_band (checked : check split.old = true) {r : Run}
    (mem : r ∈ split.old) (ne : r ≠ split.a) : ¬ split.chain.inBand (split.lift r).finish := by
  rw [split.finish_lift checked mem]
  exact split.pad_outside_band checked (fun eq => ne (split.finish_inj checked mem split.old_memA eq))

private theorem isolated_chain (checked : check split.old = true) : split.chain.Isolated := by
  refine ⟨split.lifted_start_outside_band checked split.old_memA (split.a_ne_b checked),
    split.lifted_finish_outside_band checked split.old_memB (split.a_ne_b checked).symm, ?_, ?_⟩
  · intro r hr
    simp only [chain, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have mem : s ∈ split.old := by simp [old, hs]
      exact ⟨split.lifted_start_outside_band checked mem (split.before_ne_b checked hs),
        split.lifted_finish_outside_band checked mem (split.before_ne_a checked hs)⟩
    · have mem : s ∈ split.old := by simp [old, hs]
      exact ⟨split.lifted_start_outside_band checked mem (split.after_ne_b checked hs),
        split.lifted_finish_outside_band checked mem (split.after_ne_a checked hs)⟩
  · intro r hr m hm
    change r ∈ split.expanded at hr
    rcases split.mem_expanded hr with ⟨p, hp, rfl⟩ | rfl | rfl
    · rw [split.old_mark (List.all_eq_true.mp (ordered_of_check checked) p hp)] at hm
      obtain ⟨⟨x, label⟩, previous, rfl⟩ := List.mem_map.mp hm
      apply split.pad_outside_band checked
      intro eq
      exact (RunConnections.of_check checked).marks p hp (x, label) previous
        (eq ▸ List.mem_append_right _ (List.mem_map_of_mem split.old_memA))
    · simp [firstNew] at hm
    · simp [secondNew] at hm

end TurnSplit

/-- Subdivision can be performed with no other stations or marks in the
span of the three new connectors. -/
theorem has_isolated_triple_turn {runs : List Run} {leading trailing : List Junction} {turn : Junction}
    (reads : word runs = leading ++ turn :: trailing) (checked : check runs = true)
    (isTurn : turn.switchWalls = false) :
    HasIsolatedTurnChain (leading ++ turn :: turn :: turn :: trailing) := by
  have bound : leading.length < (word runs).length := by simp [reads]
  have atIndex : (word runs)[leading.length].switchWalls = false := by
    simpa only [reads, List.getElem_append_right (Nat.le_refl leading.length),
      Nat.sub_self, List.getElem_cons_zero] using isTurn
  obtain ⟨split, old, len⟩ := find_turn runs leading.length bound atIndex
  have factor : word (split.before ++ [split.a]) ++
      turnLetter split.a split.b :: word (split.b :: split.after) = leading ++ turn :: trailing := by
    calc
      _ = word split.old := (word_split _ _ _ _).symm
      _ = _ := old ▸ reads
  obtain ⟨left, right⟩ := List.append_inj factor len
  obtain ⟨letter, tail⟩ := List.cons.inj right
  have valid : check split.old = true := old ▸ checked
  refine ⟨split.chain, ?_, split.check_expanded valid, split.same_turn valid, split.isolated_chain valid⟩
  change word split.expanded = _
  rw [split.word_expanded valid, left, letter, tail]

/-- A checked ray diagram remains realizable after replacing any east or west
turn in its word by three consecutive turns of the same kind. -/
theorem exists_check_triple_turn {runs : List Run} {leading trailing : List Junction} {turn : Junction}
    (reads : word runs = leading ++ turn :: trailing) (checked : check runs = true)
    (isTurn : turn.switchWalls = false) :
    ∃ expanded : List Run, word expanded = leading ++ turn :: turn :: turn :: trailing ∧
      check expanded = true := by
  obtain ⟨chain, reads', check', _, _⟩ := has_isolated_triple_turn reads checked isTurn
  exact ⟨chain.runs, reads', check'⟩

private theorem read_turn_head {r : Run} {after : List Run} {turn : Junction} {tail : List Junction}
    (reads : word (r :: after) = turn :: tail) (isTurn : turn.switchWalls = false) :
    ∃ s rest, after = s :: rest ∧ r.marks = [] ∧ turnLetter r s = turn ∧ word (s :: rest) = tail := by
  have unmarked : markLetters r = [] := by
    cases h : markLetters r with
    | nil => rfl
    | cons mark marks =>
      have mem : mark ∈ markLetters r := by rw [h]; exact List.mem_cons_self
      have first : mark = turn := by
        cases after with
        | nil =>
          have read : markLetters r = turn :: tail := by simpa [word, markLetters] using reads
          exact (List.cons.inj (h.symm.trans read)).1
        | cons s rest =>
          rw [word_cons_two, h, List.cons_append] at reads
          exact (List.cons.inj reads).1
      exact False.elim (Bool.noConfusion ((first ▸ markLetters_switchWalls mem).symm.trans isTurn))
  have empty : r.marks = [] := List.map_eq_nil_iff.mp unmarked
  cases after with
  | nil => simp [word, empty] at reads
  | cons s rest =>
    rw [word_cons_two, unmarked, List.nil_append] at reads
    exact ⟨s, rest, rfl, empty, (List.cons.inj reads).1, (List.cons.inj reads).2⟩

private theorem find_turn_chain {runs : List Run} {leading trailing : List Junction} {turn : Junction}
    (reads : word runs = leading ++ turn :: turn :: turn :: trailing) (isTurn : turn.switchWalls = false) :
    ∃ chain : TurnChain, chain.runs = runs ∧ chain.b.marks = [] ∧ chain.c.marks = [] ∧
      word (chain.before ++ [chain.a]) = leading ∧ word (chain.d :: chain.after) = trailing ∧
      turnLetter chain.a chain.b = turn ∧ turnLetter chain.b chain.c = turn ∧
      turnLetter chain.c chain.d = turn := by
  have bound : leading.length < (word runs).length := by simp [reads]
  have atIndex : (word runs)[leading.length].switchWalls = false := by
    simpa only [reads, List.getElem_append_right (Nat.le_refl leading.length),
      Nat.sub_self, List.getElem_cons_zero] using isTurn
  obtain ⟨split, old, len⟩ := find_turn runs leading.length bound atIndex
  have factor : word (split.before ++ [split.a]) ++
      turnLetter split.a split.b :: word (split.b :: split.after) =
      leading ++ turn :: turn :: turn :: trailing :=
    (word_split _ _ _ _).symm.trans ((congrArg word old).trans reads)
  obtain ⟨left, right⟩ := List.append_inj factor len
  obtain ⟨ab, following⟩ := List.cons.inj right
  obtain ⟨c, rest, afterB, bEmpty, bc, last⟩ := read_turn_head following isTurn
  obtain ⟨d, after, afterC, cEmpty, cd, tail⟩ := read_turn_head last isTurn
  refine ⟨⟨split.before, split.a, split.b, c, d, after⟩, ?_, bEmpty, cEmpty, left, tail, ab, bc, cd⟩
  simpa only [TurnChain.runs, ← afterC, ← afterB, TurnSplit.old] using old

/-- Contract any specified triple of equal turns in a checked ray diagram. -/
theorem exists_check_contract_triple_turn {runs : List Run} {leading trailing : List Junction} {turn : Junction}
    (reads : word runs = leading ++ turn :: turn :: turn :: trailing) (checked : check runs = true)
    (isTurn : turn.switchWalls = false) :
    ∃ shorter : List Run, word shorter = leading ++ turn :: trailing ∧ check shorter = true := by
  obtain ⟨chain, old, bEmpty, cEmpty, left, tail, ab, bc, cd⟩ := find_turn_chain reads isTurn
  have valid : check chain.runs = true := old ▸ checked
  have heights : (chain.a.height :: chain.b.height :: chain.c.height :: chain.d.height ::
      chain.after.map Run.height).Nodup :=
    List.Nodup.of_append_right (by
      simpa only [TurnChain.runs, List.map_append, List.map_cons] using heights_nodup_of_check valid)
  have adjacent_ne (a b : Nat) (rest : List Nat) (h : (a :: b :: rest).Nodup) : a ≠ b :=
    fun eq => (List.nodup_cons.mp h).1 (eq ▸ List.mem_cons_self)
  have east_order (r s : Run) (read : turnLetter r s = .east) : s.height < r.height := by
    unfold turnLetter at read
    split at read <;> simp_all
  have west_order (r s : Run) (read : turnLetter r s = .west) (ne : r.height ≠ s.height) :
      r.height < s.height := by
    unfold turnLetter at read
    split at read
    · contradiction
    · omega
  have same : chain.SameTurn := by
    cases turn with
    | north => cases isTurn
    | south => cases isTurn
    | east => exact Or.inl ⟨east_order _ _ cd, east_order _ _ bc, east_order _ _ ab⟩
    | west =>
      exact Or.inr ⟨west_order _ _ ab (adjacent_ne _ _ _ heights),
        west_order _ _ bc (adjacent_ne _ _ _ heights.of_cons),
        west_order _ _ cd (adjacent_ne _ _ _ heights.of_cons.of_cons)⟩
  obtain ⟨column, shortened⟩ := chain.exists_balanced_redraw valid same bEmpty cEmpty
  obtain ⟨letter, _, long, short⟩ := chain.words_redraw column same bEmpty cEmpty
  rw [old, reads, left, tail] at long
  have eq : turn = letter := (List.cons.inj (List.append_cancel_left long)).1
  exact ⟨chain.redraw column, by simpa only [left, tail, eq] using short, shortened⟩

/-- The diagram for a contracted word has a simple centerline and matching rays. -/
theorem exists_geometry_contract_triple_turn {runs : List Run} {leading trailing : List Junction} {turn : Junction}
    (reads : word runs = leading ++ turn :: turn :: turn :: trailing) (checked : check runs = true)
    (isTurn : turn.switchWalls = false) :
    ∃ shorter : List Run, word shorter = leading ++ turn :: trailing ∧ GeometryValid shorter := by
  obtain ⟨shorter, read, valid⟩ := exists_check_contract_triple_turn reads checked isTurn
  exact ⟨shorter, read, geometryValid_of_check valid⟩

/-- Contracting and reinserting a triple with surviving ceilings produces
a checked drawing with an isolated triple. -/
theorem TurnChain.has_isolated_of_ceiling_retained (t : TurnChain) (checked : check t.runs = true)
    (same : t.SameTurn) (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = [])
    (ceiling : ∀ s ∈ t.retained, ∀ m ∈ s.marks, ∀ r ∈ t.runs,
      visible t.runs s r m.1 = true → r ∈ t.retained) :
    HasIsolatedTurnChain (word t.runs) := by
  obtain ⟨column, contracted⟩ := t.exists_balanced_redraw_of_ceiling_retained checked same bEmpty cEmpty ceiling
  obtain ⟨turn, isTurn, long, short⟩ := t.words_redraw column same bEmpty cEmpty
  rw [long]
  exact has_isolated_triple_turn short contracted isTurn

/-- If the isolated-triple reduction does not apply, every equal triple in a
checked drawing has a surviving marker whose first ceiling is deleted. -/
theorem TurnChain.exists_erased_ceiling_of_no_isolated (t : TurnChain) (checked : check t.runs = true)
    (same : t.SameTurn) (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = [])
    (noIsolated : ¬ HasIsolatedTurnChain (word t.runs)) :
    ∃ s ∈ t.retained, ∃ m ∈ s.marks,
      visible t.runs s t.b m.1 = true ∨ visible t.runs s t.c m.1 = true := by
  classical
  have failure : ¬ (∀ s ∈ t.retained, ∀ m ∈ s.marks, ∀ r ∈ t.runs,
      visible t.runs s r m.1 = true → r ∈ t.retained) :=
    fun ceiling => noIsolated (t.has_isolated_of_ceiling_retained checked same bEmpty cEmpty ceiling)
  push Not at failure
  obtain ⟨s, hs, m, hm, r, hr, seen, missing⟩ := failure
  have erased : r = t.b ∨ r = t.c := by
    simp only [TurnChain.runs, List.mem_append, List.mem_cons] at hr
    simp only [TurnChain.retained, List.mem_append, List.mem_cons] at missing
    tauto
  refine ⟨s, hs, m, hm, ?_⟩
  rcases erased with rfl | rfl
  · exact Or.inl seen
  · exact Or.inr seen

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

/-- Acceptance is preserved by subdividing any east or west turn in the word. -/
theorem solveWordCached_triple_turn (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false)
    (accepted : solveWordCached (leading ++ turn :: trailing) = true) :
    solveWordCached (leading ++ turn :: turn :: turn :: trailing) = true := by
  obtain ⟨runs, reads, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    (RayDiagram.exists_check_triple_turn reads checked isTurn)

/-- Cached-solver acceptance is invariant under replacing a single east or
west turn by three consecutive copies. -/
theorem solveWordCached_triple_turn_iff (leading trailing : List Junction) (turn : Junction)
    (isTurn : turn.switchWalls = false) :
    solveWordCached (leading ++ turn :: turn :: turn :: trailing) = true ↔
      solveWordCached (leading ++ turn :: trailing) = true := by
  refine ⟨?_, solveWordCached_triple_turn leading trailing turn isTurn⟩
  intro accepted
  obtain ⟨runs, reads, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    (RayDiagram.exists_check_contract_triple_turn reads checked isTurn)

/-- A word has a checked drawing with an isolated triple exactly when
one of its triple-turn contractions is accepted by the cached solver. -/
theorem hasIsolatedTurnChain_iff_accepted_contraction (w : List Junction) :
    RayDiagram.HasIsolatedTurnChain w ↔
      ∃ (leading trailing : List Junction) (turn : Junction),
        turn.switchWalls = false ∧ w = leading ++ turn :: turn :: turn :: trailing ∧
          solveWordCached (leading ++ turn :: trailing) = true := by
  constructor
  · rintro ⟨chain, reads, checked, same, isolated⟩
    obtain ⟨turn, isTurn, long, short⟩ := chain.words_contract checked same isolated
    exact ⟨_, _, turn, isTurn, reads.symm.trans long, (AcceptedGap.solveWordCached_iff_diagram _).mpr
      ⟨chain.contract, short, chain.check_contract checked same isolated⟩⟩
  · rintro ⟨leading, trailing, turn, isTurn, rfl, accepted⟩
    obtain ⟨runs, reads, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
    exact RayDiagram.has_isolated_triple_turn reads checked isTurn

/-- A sequence of turn subdivisions preserves cached-solver acceptance. -/
theorem solveWordCached_of_turn_expansion {seed word : List Junction}
    (expanded : TurnSubdivision.Expands seed word) (accepted : solveWordCached seed = true) :
    solveWordCached word = true := by
  induction expanded with
  | refl => exact accepted
  | subdivide turn _ ih => exact solveWordCached_triple_turn _ _ _ turn ih

end MapFolding.GluingCandidate
