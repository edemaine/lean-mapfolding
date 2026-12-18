import MapFolding.RayDiagram
import Mathlib.Data.Finset.Card

/-! Ray-diagram validity depends on the order of the coordinates in the
diagram. In particular, the coverage test does not depend on the sizes
of the gaps between abscissas. -/

namespace MapFolding.RayDiagram

open RayMatching

def abscissas (runs : List Run) : List Nat :=
  runs.flatMap Run.points

def heights (runs : List Run) : List Nat :=
  runs.map Run.height

private def reindexMark (f : Nat → Nat) (m : Mark) : Mark :=
  (f m.1, m.2)

/-- Apply coordinate maps to the walls and markers of a diagram. -/
def Run.reindex (f g : Nat → Nat) (r : Run) : Run :=
  ⟨f r.start, f r.finish, g r.height, r.marks.map (reindexMark f)⟩

@[simp] private theorem Run.reindex_start (r : Run) (f g : Nat → Nat) :
    (r.reindex f g).start = f r.start := rfl

@[simp] private theorem Run.reindex_finish (r : Run) (f g : Nat → Nat) :
    (r.reindex f g).finish = f r.finish := rfl

@[simp] private theorem Run.reindex_height (r : Run) (f g : Nat → Nat) :
    (r.reindex f g).height = g r.height := rfl

private theorem decide_congr {p q : Prop} [Decidable p] [Decidable q] (iff : p ↔ q) :
    decide p = decide q :=
  Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using iff)

/-- The coordinate maps preserve strict order on the finite sets of
coordinates used by the drawing. -/
structure CoordinateOrder (runs : List Run) (f g : Nat → Nat) : Prop where
  x : ∀ {a b}, a ∈ abscissas runs → b ∈ abscissas runs → (f a < f b ↔ a < b)
  y : ∀ {a b}, a ∈ heights runs → b ∈ heights runs → (g a < g b ↔ a < b)

namespace CoordinateOrder

variable {runs : List Run} {f g : Nat → Nat} (order : CoordinateOrder runs f g)

include order

private theorem x_le {a b : Nat} (ha : a ∈ abscissas runs) (hb : b ∈ abscissas runs) :
    f a ≤ f b ↔ a ≤ b := by rw [← not_lt, ← not_lt, order.x hb ha]

private theorem x_eq {a b : Nat} (ha : a ∈ abscissas runs) (hb : b ∈ abscissas runs) :
    f a = f b ↔ a = b := by
  simp only [le_antisymm_iff, order.x_le ha hb, order.x_le hb ha]

private theorem y_le {a b : Nat} (ha : a ∈ heights runs) (hb : b ∈ heights runs) :
    g a ≤ g b ↔ a ≤ b := by rw [← not_lt, ← not_lt, order.y hb ha]

private theorem y_eq {a b : Nat} (ha : a ∈ heights runs) (hb : b ∈ heights runs) :
    g a = g b ↔ a = b := by
  simp only [le_antisymm_iff, order.y_le ha hb, order.y_le hb ha]

private theorem tail : CoordinateOrder runs.tail f g where
  x := by
    intro a b ha hb
    obtain ⟨ra, ha, atA⟩ := List.mem_flatMap.mp ha
    obtain ⟨rb, hb, atB⟩ := List.mem_flatMap.mp hb
    exact order.x (List.mem_flatMap.mpr ⟨ra, List.mem_of_mem_tail ha, atA⟩)
      (List.mem_flatMap.mpr ⟨rb, List.mem_of_mem_tail hb, atB⟩)
  y := by
    intro a b ha hb
    change a ∈ runs.tail.map Run.height at ha
    change b ∈ runs.tail.map Run.height at hb
    obtain ⟨ra, raMem, atA⟩ := List.mem_map.mp ha
    obtain ⟨rb, rbMem, atB⟩ := List.mem_map.mp hb
    rw [← atA, ← atB]
    exact order.y (List.mem_map_of_mem (List.mem_of_mem_tail raMem)) (List.mem_map_of_mem (List.mem_of_mem_tail rbMem))

end CoordinateOrder

private theorem start_mem {runs : List Run} {r : Run} (mem : r ∈ runs) : r.start ∈ abscissas runs :=
  List.mem_flatMap.mpr ⟨r, mem, List.mem_cons_self⟩

private theorem finish_mem {runs : List Run} {r : Run} (mem : r ∈ runs) : r.finish ∈ abscissas runs :=
  List.mem_flatMap.mpr ⟨r, mem, by simp [Run.points]⟩

private theorem mark_x_mem {runs : List Run} {r : Run} (mem : r ∈ runs) {m : Mark} (mark : m ∈ r.marks) :
    m.1 ∈ abscissas runs :=
  List.mem_flatMap.mpr ⟨r, mem, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mark))⟩

private theorem left_mem {runs : List Run} {r : Run} (mem : r ∈ runs) : r.left ∈ abscissas runs := by
  unfold Run.left
  rcases min_choice r.start r.finish with h | h <;> rw [h]
  · exact start_mem mem
  · exact finish_mem mem

private theorem right_mem {runs : List Run} {r : Run} (mem : r ∈ runs) : r.right ∈ abscissas runs := by
  unfold Run.right
  rcases max_choice r.start r.finish with h | h <;> rw [h]
  · exact start_mem mem
  · exact finish_mem mem

private theorem height_mem {runs : List Run} {r : Run} (mem : r ∈ runs) : r.height ∈ heights runs :=
  List.mem_map_of_mem mem

private theorem all_congr_on {α : Type*} {l : List α} {p q : α → Bool}
    (same : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h a mem => same a mem ▸ h a mem, fun h a mem => (same a mem).symm ▸ h a mem⟩

private theorem any_congr_on {α : Type*} {l : List α} {p q : α → Bool}
    (same : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨a, mem, h⟩ => ⟨a, mem, same a mem ▸ h⟩,
    fun ⟨a, mem, h⟩ => ⟨a, mem, (same a mem).symm ▸ h⟩⟩

private theorem Run.reindex_points (r : Run) (f g : Nat → Nat) :
    (r.reindex f g).points = r.points.map f := by
  simp [Run.reindex, Run.points, reindexMark, List.map_map, Function.comp_def]

namespace CoordinateOrder

variable {runs : List Run} {f g : Nat → Nat} (order : CoordinateOrder runs f g)

include order

private theorem left {r : Run} (mem : r ∈ runs) : (r.reindex f g).left = f r.left := by
  change min (f r.start) (f r.finish) = f (min r.start r.finish)
  rcases le_total r.start r.finish with h | h
  · rw [min_eq_left h, min_eq_left ((order.x_le (start_mem mem) (finish_mem mem)).mpr h)]
  · rw [min_eq_right h, min_eq_right ((order.x_le (finish_mem mem) (start_mem mem)).mpr h)]

private theorem right {r : Run} (mem : r ∈ runs) : (r.reindex f g).right = f r.right := by
  change max (f r.start) (f r.finish) = f (max r.start r.finish)
  rcases le_total r.start r.finish with h | h
  · rw [max_eq_right h, max_eq_right ((order.x_le (start_mem mem) (finish_mem mem)).mpr h)]
  · rw [max_eq_left h, max_eq_left ((order.x_le (finish_mem mem) (start_mem mem)).mpr h)]

private theorem forward {r : Run} (mem : r ∈ runs) : (r.reindex f g).forward = r.forward := by
  apply Bool.eq_iff_iff.mpr
  change (decide (f r.start < f r.finish) = true ↔ decide (r.start < r.finish) = true)
  simp only [decide_eq_true_eq, order.x (start_mem mem) (finish_mem mem)]

private theorem covers {r : Run} (mem : r ∈ runs) {a : Nat} (ha : a ∈ abscissas runs) :
    (r.reindex f g).covers (f a) = r.covers a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Run.covers, order.left mem, order.right mem, Bool.and_eq_true, decide_eq_true_eq]
  rw [order.x_le (left_mem mem) ha, order.x_le ha (right_mem mem)]

theorem wellOrdered {r : Run} (mem : r ∈ runs) :
    (r.reindex f g).wellOrdered = r.wellOrdered := by
  unfold Run.wellOrdered
  simp only [Run.reindex_points, order.forward mem, ← List.map_tail, List.zip_map, List.all_map]
  apply all_congr_on
  rintro ⟨a, b⟩ pair
  have ha : a ∈ abscissas runs := List.mem_flatMap.mpr ⟨r, mem, (List.of_mem_zip pair).1⟩
  have hb : b ∈ abscissas runs := List.mem_flatMap.mpr ⟨r, mem, List.mem_of_mem_tail (List.of_mem_zip pair).2⟩
  cases r.forward <;> simp [order.x ha hb, order.x hb ha]

theorem segments {r : Run} (mem : r ∈ runs) :
    (r.reindex f g).segments = r.segments.map (fun (a, b) => (f a, f b)) := by
  unfold Run.segments
  have positions : (if (r.reindex f g).forward then (r.reindex f g).points else (r.reindex f g).points.reverse) =
      (if r.forward then r.points else r.points.reverse).map f := by
    cases dir : r.forward <;> simp [order.forward mem, dir, Run.reindex_points, List.map_reverse]
  rw [positions]
  dsimp only
  rw [← List.map_tail, List.zip_map]
  rfl

private theorem joins {a b : Run} (ha : a ∈ runs) (hb : b ∈ runs) :
    RayDiagram.joins (runs.map (Run.reindex f g)) (a.reindex f g) (b.reindex f g) =
      RayDiagram.joins runs a b := by
  have meet : (f a.finish == f b.start) = (a.finish == b.start) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, order.x_eq (finish_mem ha) (start_mem hb)]
  have between (c : Run) (hc : c ∈ runs) :
      min (g a.height) (g b.height) < g c.height ∧ g c.height < max (g a.height) (g b.height) ↔
        min a.height b.height < c.height ∧ c.height < max a.height b.height := by
    have ac := order.y (height_mem ha) (height_mem hc)
    have ca := order.y (height_mem hc) (height_mem ha)
    have bc := order.y (height_mem hb) (height_mem hc)
    have cb := order.y (height_mem hc) (height_mem hb)
    rcases le_total a.height b.height with h | h
    · have h' := (order.y_le (height_mem ha) (height_mem hb)).mpr h
      rw [min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h', ac, cb]
    · have h' := (order.y_le (height_mem hb) (height_mem ha)).mpr h
      rw [min_eq_right h, max_eq_left h, min_eq_right h', max_eq_left h', bc, ca]
  have tests :
      (runs.map (Run.reindex f g)).all (fun c =>
        !(decide (min (g a.height) (g b.height) < c.height ∧ c.height < max (g a.height) (g b.height))
          && c.covers (f a.finish))) =
      runs.all (fun c =>
        !(decide (min a.height b.height < c.height ∧ c.height < max a.height b.height)
          && c.covers a.finish)) := by
    rw [List.all_map]
    apply all_congr_on
    intro c hc
    change (!(decide (min (g a.height) (g b.height) < g c.height ∧ g c.height < max (g a.height) (g b.height)) &&
      (c.reindex f g).covers (f a.finish))) =
        !(decide (min a.height b.height < c.height ∧ c.height < max a.height b.height) && c.covers a.finish)
    rw [decide_congr (between c hc), order.covers hc (finish_mem ha)]
  change ((f a.finish == f b.start) && (a.reindex f g).forward != (b.reindex f g).forward &&
      (runs.map (Run.reindex f g)).all (fun c =>
        !(decide (min (g a.height) (g b.height) < c.height ∧ c.height < max (g a.height) (g b.height)) &&
          c.covers (f a.finish)))) =
    ((a.finish == b.start) && a.forward != b.forward &&
      runs.all (fun c => !(decide (min a.height b.height < c.height ∧ c.height < max a.height b.height) &&
        c.covers a.finish)))
  rw [order.forward ha, order.forward hb, meet, tests]

private theorem mark_mem_reindex {r : Run} (mem : r ∈ runs) {m : Mark} (hm : m.1 ∈ abscissas runs) :
    reindexMark f m ∈ (r.reindex f g).marks ↔ m ∈ r.marks := by
  change reindexMark f m ∈ r.marks.map (reindexMark f) ↔ _
  constructor
  · intro atMark
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp atMark
    have sameX := (order.x_eq (mark_x_mem mem hu) hm).mp (congrArg Prod.fst eq)
    have sameColor := congrArg Prod.snd eq
    change u.2 = m.2 at sameColor
    exact (Prod.ext sameX sameColor) ▸ hu
  · exact List.mem_map_of_mem

theorem matchingRays_reindex :
    matchingRays (runs.map (Run.reindex f g)) = matchingRays runs := by
  unfold matchingRays
  rw [List.all_map]
  apply all_congr_on
  intro r hr
  change (r.marks.map (reindexMark f)).all _ = r.marks.all _
  rw [List.all_map]
  apply all_congr_on
  intro mark hm
  simp only [Function.comp_apply]
  rw [List.all_map]
  apply all_congr_on
  intro low hl
  have xMem := mark_x_mem hr hm
  have reaches : (decide (g low.height < g r.height) && (low.reindex f g).covers (f mark.1)) =
      (decide (low.height < r.height) && low.covers mark.1) := by
    rw [order.covers hl xMem, decide_congr (order.y (height_mem hl) (height_mem hr))]
  have label : (low.reindex f g).marks.contains (reindexMark f mark) = low.marks.contains mark := by
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using order.mark_mem_reindex hl xMem
  change (if (decide (g low.height < g r.height) && (low.reindex f g).covers (f mark.1)) then _ else _) = _
  rw [reaches, label]

theorem constrained_reindex {r : Run} (mem : r ∈ runs) {a b : Nat} (ha : a ∈ abscissas runs)
    (hb : b ∈ abscissas runs) :
    constrained (runs.map (Run.reindex f g)) (r.reindex f g) (f a) (f b) = constrained runs r a b := by
  have endpoints : (runs.map (Run.reindex f g)).map Run.right = (runs.map Run.right).map f := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c hc
    exact order.right hc
  have xMem {x : Nat} (hx : x ∈ a :: runs.map Run.right) : x ∈ abscissas runs := by
    rcases List.mem_cons.mp hx with rfl | endpoint
    · exact ha
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp endpoint
      exact right_mem hc
  apply Bool.eq_iff_iff.mpr
  rw [constrained_iff_endpoints, constrained_iff_endpoints, endpoints, ← List.map_cons]
  simp only [List.forall_mem_map]
  constructor
  · intro h x hx lo hi
    obtain ⟨s, hs, low, hLeft, hRight⟩ := h _ hx ((order.x_le ha (xMem hx)).mpr lo)
      ((order.x (xMem hx) hb).mpr hi)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    rw [order.left hc] at hLeft
    rw [order.right hc] at hRight
    exact ⟨c, hc, (order.y (height_mem hc) (height_mem mem)).mp low,
      (order.x_le (left_mem hc) (xMem hx)).mp hLeft, (order.x (xMem hx) (right_mem hc)).mp hRight⟩
  · intro h x hx lo hi
    obtain ⟨c, hc, low, hLeft, hRight⟩ := h _ hx ((order.x_le ha (xMem hx)).mp lo)
      ((order.x (xMem hx) hb).mp hi)
    refine ⟨c.reindex f g, List.mem_map_of_mem hc, (order.y (height_mem hc) (height_mem mem)).mpr low,
      ?_, ?_⟩
    · rw [order.left hc]
      exact (order.x_le (left_mem hc) (xMem hx)).mpr hLeft
    · rw [order.right hc]
      exact (order.x (xMem hx) (right_mem hc)).mpr hRight

theorem visible_reindex {low high : Run} (hl : low ∈ runs) (hh : high ∈ runs)
    {x : Nat} (hx : x ∈ abscissas runs) :
    visible (runs.map (Run.reindex f g)) (low.reindex f g) (high.reindex f g) (f x) =
      visible runs low high x := by
  have blockers :
      (runs.map (Run.reindex f g)).any
          (fun c => g low.height < c.height && c.height < g high.height && c.covers (f x)) =
        runs.any (fun c => low.height < c.height && c.height < high.height && c.covers x) := by
    rw [List.any_map]
    apply any_congr_on
    intro c hc
    change (decide (g low.height < g c.height) && decide (g c.height < g high.height) &&
        (c.reindex f g).covers (f x)) = _
    rw [decide_congr (order.y (height_mem hl) (height_mem hc)),
      decide_congr (order.y (height_mem hc) (height_mem hh)), order.covers hc hx]
  change (decide (g low.height < g high.height) && (Run.reindex f g high).covers (f x) &&
    !(runs.map (Run.reindex f g)).any (fun c =>
      g low.height < c.height && c.height < g high.height && c.covers (f x))) =
    (decide (low.height < high.height) && high.covers x &&
      !runs.any (fun c => low.height < c.height && c.height < high.height && c.covers x))
  rw [decide_congr (order.y (height_mem hl) (height_mem hh)), order.covers hh hx, blockers]

theorem visibleBalance_reindex {r : Run} (hr : r ∈ runs) {a b : Nat}
    (ha : a ∈ abscissas runs) (hb : b ∈ abscissas runs) :
    visibleBalance (runs.map (Run.reindex f g)) (r.reindex f g) (f a) (f b) =
      visibleBalance runs r a b := by
  unfold visibleBalance
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro low hl
  simp only [Function.comp_apply, Run.reindex, balanceWhere, List.filter_map, List.map_map]
  apply congrArg balance
  change ((low.marks.filter fun m => f a < f m.1 && f m.1 < f b &&
      visible (runs.map (Run.reindex f g)) (low.reindex f g) (r.reindex f g) (f m.1)).map Prod.snd) = _
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro m hm
  have hx := mark_x_mem hl hm
  rw [decide_congr (order.x ha hx), decide_congr (order.x hx hb), order.visible_reindex hl hr hx]

theorem balancedSegments_reindex :
    balancedSegments (runs.map (Run.reindex f g)) = balancedSegments runs := by
  unfold balancedSegments
  rw [List.all_map]
  apply all_congr_on
  intro r hr
  simp only [Function.comp_apply, order.segments hr, List.all_map]
  apply all_congr_on
  rintro ⟨a, b⟩ hab
  obtain ⟨atA, atB⟩ := Run.segment_endpoints_mem hab
  have ha := List.mem_flatMap.mpr ⟨r, hr, atA⟩
  have hb := List.mem_flatMap.mpr ⟨r, hr, atB⟩
  simp only [Function.comp_apply, order.constrained_reindex hr ha hb, order.visibleBalance_reindex hr ha hb]

omit order in
private theorem stationAbscissas_reindex :
    stationAbscissas (runs.map (Run.reindex f g)) = (stationAbscissas runs).map f := by
  cases runs <;> simp [stationAbscissas, Run.reindex, List.map_map, Function.comp_def]

omit order in
private theorem station_x_mem {a : Nat} (mem : a ∈ stationAbscissas runs) : a ∈ abscissas runs := by
  cases runs with
  | nil => simp [stationAbscissas] at mem
  | cons r rs =>
    change a ∈ r.start :: ((r :: rs).map Run.finish) at mem
    rcases List.mem_cons.mp mem with rfl | finish
    · exact start_mem List.mem_cons_self
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp finish
      exact finish_mem hs

omit order in
private theorem nodup_map_iff {α β : Type*} (k : α → β) (xs : List α)
    (injective : ∀ {a b}, a ∈ xs → b ∈ xs → (k a = k b ↔ a = b)) :
    (xs.map k).Nodup ↔ xs.Nodup := by
  change List.Pairwise _ (xs.map k) ↔ List.Pairwise _ xs
  rw [List.pairwise_map]
  exact ⟨fun h => h.imp_of_mem (fun ha hb ne eq => ne ((injective ha hb).mpr eq)),
    fun h => h.imp_of_mem (fun ha hb ne eq => ne ((injective ha hb).mp eq))⟩

theorem simpleCenterline_reindex :
    simpleCenterline (runs.map (Run.reindex f g)) = simpleCenterline runs := by
  have heading :
      ((runs.map (Run.reindex f g)).head?.map Run.forward).getD false =
        (runs.head?.map Run.forward).getD false := by
    cases runs with
    | nil => rfl
    | cons r rs => exact order.forward List.mem_cons_self
  have sorted : (runs.map (Run.reindex f g)).all Run.wellOrdered = runs.all Run.wellOrdered := by
    rw [List.all_map]
    exact all_congr_on fun _ h => order.wellOrdered h
  have levels : ((runs.map (Run.reindex f g)).map Run.height).Nodup ↔ (runs.map Run.height).Nodup := by
    rw [show (runs.map (Run.reindex f g)).map Run.height = (runs.map Run.height).map g by
      simp [List.map_map, Function.comp_def, Run.reindex]]
    exact nodup_map_iff g _ order.y_eq
  have stations : (stationAbscissas (runs.map (Run.reindex f g))).Nodup ↔ (stationAbscissas runs).Nodup := by
    rw [stationAbscissas_reindex]
    exact nodup_map_iff f _ (fun ha hb => order.x_eq (station_x_mem ha) (station_x_mem hb))
  have linked :
      ((runs.map (Run.reindex f g)).zip (runs.map (Run.reindex f g)).tail).all
          (fun (a,b) => RayDiagram.joins (runs.map (Run.reindex f g)) a b) =
        (runs.zip runs.tail).all (fun (a,b) => RayDiagram.joins runs a b) := by
    rw [← List.map_tail, List.zip_map, List.all_map]
    apply all_congr_on
    rintro ⟨a,b⟩ hab
    exact order.joins (List.of_mem_zip hab).1 (List.mem_of_mem_tail (List.of_mem_zip hab).2)
  have clear :
      (runs.map (Run.reindex f g)).all (fun r => r.marks.all fun mark =>
          !(stationAbscissas (runs.map (Run.reindex f g))).contains mark.1) =
        runs.all (fun r => r.marks.all fun mark => !(stationAbscissas runs).contains mark.1) := by
    rw [List.all_map]
    apply all_congr_on
    intro r hr
    change (r.marks.map (reindexMark f)).all _ = r.marks.all _
    rw [List.all_map]
    apply all_congr_on
    intro m hm
    simp only [Function.comp_apply, reindexMark, stationAbscissas_reindex]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_map]
    exact ⟨fun ⟨x, mem, eq⟩ => (order.x_eq (station_x_mem mem) (mark_x_mem hr hm)).mp eq ▸ mem,
      fun mem => ⟨m.1, mem, rfl⟩⟩
  unfold simpleCenterline
  simp only [List.isEmpty_map, heading, sorted, decide_congr levels, decide_congr stations, linked, clear]

/-- Order-preserving relabeling of the coordinates preserves every
ray-diagram check, including coverage and visible balance. -/
theorem check_reindex : check (runs.map (Run.reindex f g)) = check runs := by
  simp only [check, order.simpleCenterline_reindex, order.matchingRays_reindex, order.balancedSegments_reindex]

/-- Relabeling also preserves the word read along the centerline. -/
theorem word_reindex : word (runs.map (Run.reindex f g)) = word runs := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    have tailWord := ih order.tail
    have marks : (a.reindex f g).marks.map (fun (_,m) => if m = Ray.north then Junction.north else .south) =
        a.marks.map (fun (_,m) => if m = Ray.north then Junction.north else .south) := by
      rw [show (a.reindex f g).marks = a.marks.map (reindexMark f) from rfl, List.map_map]
      rfl
    cases rest with
    | nil => simpa only [List.map_cons, List.map_nil, word, List.append_nil] using marks
    | cons b bs =>
      have turn := order.y (height_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (height_mem List.mem_cons_self)
      change (g b.height < g a.height ↔ b.height < a.height) at turn
      simp only [List.map_cons] at tailWord
      simp only [List.map_cons]
      conv_lhs => unfold word
      conv_rhs => unfold word
      rw [marks, tailWord]
      change _ ++ [if g a.height > g b.height then Junction.east else .west] ++ _ = _
      rw [if_congr turn rfl rfl]

end CoordinateOrder

private def coordinateRank (xs : List Nat) (x : Nat) : Nat :=
  (xs.toFinset.filter (· < x)).card

private theorem coordinateRank_mono (xs : List Nat) : Monotone (coordinateRank xs) := by
  intro a b h
  apply Finset.card_le_card
  intro x hx
  have hm := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hm.1, hm.2.trans_le h⟩

private theorem coordinateRank_lt_iff {xs : List Nat} {a b : Nat} (ha : a ∈ xs) :
    coordinateRank xs a < coordinateRank xs b ↔ a < b := by
  refine ⟨fun lt => lt_of_not_ge (fun h => lt.not_ge (coordinateRank_mono xs h)), ?_⟩
  intro lt
  have inclusion : xs.toFinset.filter (· < a) ⊆ xs.toFinset.filter (· < b) := by
    intro x hx
    have hm := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.trans lt⟩
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset inclusion).mpr
    ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, lt⟩, by simp⟩

private theorem coordinateRank_bound {xs : List Nat} {x : Nat} (mem : x ∈ xs) :
    coordinateRank xs x < xs.toFinset.card := by
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨x, List.mem_toFinset.mpr mem, by simp⟩

/-- Replace the distinct abscissas and heights by their consecutive
ranks, preserving ties between markers. -/
def normalize (runs : List Run) : List Run :=
  runs.map (Run.reindex (coordinateRank (abscissas runs)) (coordinateRank (heights runs)))

private theorem coordinateRank_order (runs : List Run) :
    CoordinateOrder runs (coordinateRank (abscissas runs)) (coordinateRank (heights runs)) :=
  ⟨fun ha _ => coordinateRank_lt_iff ha, fun ha _ => coordinateRank_lt_iff ha⟩

@[simp] theorem check_normalize (runs : List Run) : check (normalize runs) = check runs :=
  (coordinateRank_order runs).check_reindex

@[simp] theorem word_normalize (runs : List Run) : word (normalize runs) = word runs :=
  (coordinateRank_order runs).word_reindex

private theorem abscissas_reindex (runs : List Run) (f g : Nat → Nat) :
    abscissas (runs.map (Run.reindex f g)) = (abscissas runs).map f := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    change (r.reindex f g).points ++ abscissas (rs.map (Run.reindex f g)) =
      (r.points ++ abscissas rs).map f
    rw [Run.reindex_points, ih, List.map_append]

private theorem start_in_stations {runs : List Run}
    (joined : ∀ pair ∈ runs.zip runs.tail, pair.1.finish = pair.2.start)
    {r : Run} (mem : r ∈ runs) : r.start ∈ stationAbscissas runs := by
  induction runs with
  | nil => simp at mem
  | cons a tail ih =>
    rcases List.mem_cons.mp mem with rfl | tailMem
    · exact List.mem_cons_self
    · cases tail with
      | nil => simp at tailMem
      | cons b rest =>
        have links : ∀ pair ∈ (b :: rest).zip rest, pair.1.finish = pair.2.start := by
          intro pair hp
          exact joined pair (List.mem_cons_of_mem _ hp)
        have merged := joined (a,b) (by exact List.mem_cons_self)
        have appears := ih links tailMem
        change r.start ∈ b.start :: (b :: rest).map Run.finish at appears
        rw [← merged] at appears
        exact List.mem_cons_of_mem _ appears

private def marksAbscissas (runs : List Run) : List Nat :=
  runs.flatMap fun r => r.marks.map Prod.fst

private theorem diagram_points_in_stations_or_marks {runs : List Run}
    (joined : ∀ pair ∈ runs.zip runs.tail, pair.1.finish = pair.2.start)
    {x : Nat} (mem : x ∈ abscissas runs) :
    x ∈ stationAbscissas runs ++ marksAbscissas runs := by
  obtain ⟨r, hr, atR⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp atR with start | other
  · exact List.mem_append_left _ (start ▸ start_in_stations joined hr)
  · rcases List.mem_append.mp other with mark | finish
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, mark⟩)
    · have atEnd := List.mem_map_of_mem (f := Run.finish) hr
      exact List.mem_append_left _ (List.mem_append_right _ ((List.mem_singleton.mp finish).symm ▸ atEnd))

private theorem word_length_stations_marks {runs : List Run} (nonempty : runs ≠ []) :
    (stationAbscissas runs ++ marksAbscissas runs).length = (word runs).length + 2 := by
  induction runs with
  | nil => contradiction
  | cons r rs ih =>
    cases rs with
    | nil => simp [stationAbscissas, marksAbscissas, word]
    | cons s tail =>
      have next := ih (by simp)
      have step : (word (r :: s :: tail)).length =
          r.marks.length + 1 + (word (s :: tail)).length := by
        change (r.marks.map (fun m : Mark => if m.2 = Ray.north then Junction.north else .south) ++
          [if r.height > s.height then Junction.east else .west] ++ word (s :: tail)).length = _
        simp
        omega
      rw [step]
      simp only [stationAbscissas, marksAbscissas, List.length_append, List.flatMap_cons,
        List.length_map, List.head?_cons, Option.map_some, Option.toList_some, List.length_cons] at next ⊢
      omega

/-- The abscissas of a valid normalized diagram are all less than the
number of letters plus two, and the heights are all less than the
number of runs. -/
theorem normalize_bounded {runs : List Run} (valid : check runs = true) :
    (∀ x ∈ abscissas (normalize runs), x < (word runs).length + 2) ∧
      ∀ y ∈ heights (normalize runs), y < runs.length := by
  have simple : simpleCenterline runs = true := ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1)
  have nonempty : runs ≠ [] := by intro eq; simp [eq, simpleCenterline] at simple
  have joined : ∀ pair ∈ runs.zip runs.tail, pair.1.finish = pair.2.start := by
    intro pair mem
    have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp simple).1).2
    have ok := List.all_eq_true.mp all pair mem
    have equal := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact beq_iff_eq.mp equal
  have support : (abscissas runs).toFinset ⊆ (stationAbscissas runs ++ marksAbscissas runs).toFinset := by
    intro x mem
    exact List.mem_toFinset.mpr (diagram_points_in_stations_or_marks joined (List.mem_toFinset.mp mem))
  have bound := (Finset.card_le_card support).trans
    (List.toFinset_card_le (stationAbscissas runs ++ marksAbscissas runs))
  rw [word_length_stations_marks nonempty] at bound
  constructor
  · intro x atX
    rw [normalize, abscissas_reindex] at atX
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp atX
    exact (coordinateRank_bound mem).trans_le bound
  · intro y atY
    change y ∈ (runs.map
      (Run.reindex (coordinateRank (abscissas runs)) (coordinateRank (heights runs)))).map Run.height at atY
    rw [List.map_map] at atY
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp atY
    exact (coordinateRank_bound (height_mem hr)).trans_le
      ((List.toFinset_card_le (heights runs)).trans_eq (List.length_map Run.height))

theorem exists_bounded_diagram_iff (w : List Junction) :
    (∃ runs, word runs = w ∧ check runs = true) ↔
      ∃ runs, word runs = w ∧ check runs = true ∧
        (∀ x ∈ abscissas runs, x < w.length + 2) ∧ (∀ y ∈ heights runs, y < runs.length) := by
  refine ⟨?_, fun ⟨runs, hw, valid, _, _⟩ => ⟨runs, hw, valid⟩⟩
  rintro ⟨runs, hw, valid⟩
  have bounds := normalize_bounded valid
  refine ⟨normalize runs, (word_normalize runs).trans hw, by simpa only [check_normalize], ?_, ?_⟩
  · simpa only [hw] using bounds.1
  · simpa only [normalize, List.length_map] using bounds.2

end MapFolding.RayDiagram
