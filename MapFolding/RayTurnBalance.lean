import MapFolding.RayWireBundle

/-! Transport signed visibility through the contraction of three equal turns. -/

namespace MapFolding.RayDiagram.TurnChain

open RayMatching WireInventory

variable {t : TurnChain} {inventory : WireInventory t.runs}
variable (map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height)
variable (wires : t.CeilingWires inventory t.runs)
variable (checked : check t.runs = true)

private theorem old_of_erased {q : Run} (hq : q ∈ [t.b, t.c]) : q ∈ t.runs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> simp [runs]

private theorem retained_or_erased {q : Run} (hq : q ∈ t.runs) :
    q ∈ t.retained ∨ q ∈ [t.b, t.c] := by
  simp only [runs, List.mem_append, List.mem_cons] at hq
  simp only [retained, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

include checked in
private theorem unique_ceiling {s r q : Run} {x : Nat} (hr : r ∈ t.runs) (hq : q ∈ t.runs)
    (seesR : visible t.runs s r x = true) (seesQ : visible t.runs s q x = true) : r = q := by
  obtain ⟨aboveR, coverR, clearR⟩ := visible_iff_openAbove.mp seesR
  obtain ⟨aboveQ, coverQ, clearQ⟩ := visible_iff_openAbove.mp seesQ
  rcases lt_trichotomy r.height q.height with lt | eq | gt
  · exact Bool.noConfusion (coverR.symm.trans (clearQ r hr aboveR lt))
  · exact List.inj_on_of_nodup_map (heights_nodup_of_check checked) hr hq eq
  · exact Bool.noConfusion (coverQ.symm.trans (clearR q hq aboveQ gt))

include checked in
private theorem visible_erased_inside {s q : Run} (hs : s ∈ t.retained) {m : Mark} (hm : m ∈ s.marks)
    (hq : q ∈ [t.b, t.c]) (sees : visible t.runs s q m.1 = true) :
    q.left < m.1 ∧ m.1 < q.right := by
  have covered := (visible_iff_openAbove.mp sees).2.1
  simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq] at covered
  have avoid := (RunConnections.of_check checked).marks s (t.retained_old hs) m hm
  have ⟨ab, bc, _, _⟩ := t.links checked
  have avoidFinish (r : Run) (hr : r ∈ t.runs) : m.1 ≠ r.finish :=
    fun eq => avoid (List.mem_append_right _ (eq.symm ▸ List.mem_map_of_mem hr))
  have endpoints : m.1 ≠ q.start ∧ m.1 ≠ q.finish := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨ab ▸ avoidFinish t.a (by simp [runs]), avoidFinish t.b (by simp [runs])⟩
    · exact ⟨bc ▸ avoidFinish t.b (by simp [runs]), avoidFinish t.c (by simp [runs])⟩
  simp only [Run.left, Run.right] at covered ⊢
  omega

include wires checked in
private theorem marker_interiorWire {s q : Run} (hs : s ∈ t.retained) {m : Mark} (hm : m ∈ s.marks)
    (hq : q ∈ [t.b, t.c]) (sees : visible t.runs s q m.1 = true) :
    ∃ i ∈ inventory.interiorWires q, inventory.column i = m.1 := by
  have ⟨above, _, clear⟩ := visible_iff_openAbove.mp sees
  obtain ⟨i, col, live⟩ := wires.upward s hs m hm q (old_of_erased hq) above clear
  have inside := visible_erased_inside checked hs hm hq sees
  exact ⟨i, mem_interiorWires.mpr ⟨live, col ▸ inside⟩, col⟩

include wires checked in
private theorem cover_at_sightline {s r : Run} (hs : s ∈ t.retained) (hr : r ∈ t.retained)
    {m : Mark} (hm : m ∈ s.marks) (higher : s.height < r.height)
    (clear : OpenAbove t.runs s m.1 r.height) :
    (r.reindex map.column id).covers (map.column m.1) = r.covers m.1 :=
  t.redraw_covers checked map hr (wires.upward s hs m hm r (t.retained_old hr) higher clear)

include wires checked in
private theorem old_visible_preserved {s r : Run} (hs : s ∈ t.retained) (hr : r ∈ t.retained)
    {m : Mark} (hm : m ∈ s.marks) (sees : visible t.runs s r m.1 = true) :
    visible (t.redraw map.column) (s.reindex map.column id) (r.reindex map.column id) (map.column m.1) = true := by
  obtain ⟨above, cover, clear⟩ := visible_iff_openAbove.mp sees
  apply visible_iff_openAbove.mpr
  refine ⟨above, (cover_at_sightline map wires checked hs hr hm above clear).trans cover, ?_⟩
  intro q hq higher lower
  obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hq
  have beforeOld : OpenAbove t.runs s m.1 old.height :=
    fun z hz lo hi => clear z hz lo (hi.trans lower)
  exact (cover_at_sightline map wires checked hs mem hm higher beforeOld).trans
    (clear old (t.retained_old mem) higher lower)

include wires checked in
private theorem old_source_of_visibility {s r : Run} (hs : s ∈ t.retained) (hr : r ∈ t.retained)
    {m : Mark} (hm : m ∈ s.marks)
    (sees : visible (t.redraw map.column) (s.reindex map.column id) (r.reindex map.column id) (map.column m.1) = true) :
    visible t.runs s r m.1 = true ∨ ∃ q ∈ [t.b, t.c], visible t.runs s q m.1 = true := by
  obtain ⟨above, cover, clear⟩ := visible_iff_openAbove.mp sees
  by_cases old : OpenAbove t.runs s m.1 r.height
  · exact Or.inl (visible_iff_openAbove.mpr ⟨above,
      (cover_at_sightline map wires checked hs hr hm above old).symm.trans cover, old⟩)
  · simp only [OpenAbove, not_forall, Bool.not_eq_false] at old
    let hitting (y : Nat) := ∃ q ∈ t.runs, s.height < q.height ∧ q.height < r.height ∧
      q.covers m.1 = true ∧ q.height = y
    have nonempty : ∃ y, hitting y := by
      obtain ⟨q, hq, lo, hi, atQ⟩ := old
      exact ⟨q.height, q, hq, lo, hi, atQ, rfl⟩
    obtain ⟨q, hq, lo, hi, atQ, least⟩ := Nat.find_spec nonempty
    have clearOld : OpenAbove t.runs s m.1 q.height := by
      intro k hk higher lower
      apply Bool.eq_false_iff.mpr
      intro blocked
      have minHeight := Nat.find_min' nonempty ⟨k, hk, higher, lower.trans hi, blocked, rfl⟩
      omega
    apply Or.inr
    rcases retained_or_erased hq with retained | erased
    · have impossible := clear (q.reindex map.column id) (List.mem_map_of_mem retained) lo hi
      rw [cover_at_sightline map wires checked hs retained hm lo clearOld, atQ] at impossible
      contradiction
    · exact ⟨q, erased, visible_iff_openAbove.mpr ⟨lo, atQ, clearOld⟩⟩

include checked in
private theorem height_ne_erased {r q : Run} (hr : r ∈ t.retained) (hq : q ∈ [t.b, t.c]) :
    r.height ≠ q.height := by
  obtain ⟨noB, noC⟩ := t.retained_height_ne checked hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact noB
  · exact noC

include wires checked in
private theorem erased_before_new {s q r : Run} (hs : s ∈ t.retained) (hq : q ∈ [t.b, t.c])
    (hr : r ∈ t.retained) {m : Mark} (hm : m ∈ s.marks) (saw : visible t.runs s q m.1 = true)
    (sees : visible (t.redraw map.column) (s.reindex map.column id) (r.reindex map.column id) (map.column m.1) = true) :
    q.height < r.height := by
  obtain ⟨above, cover, _⟩ := visible_iff_openAbove.mp sees
  have beforeQ := (visible_iff_openAbove.mp saw).2.2
  apply lt_of_le_of_ne _ (Ne.symm (height_ne_erased checked hr hq))
  by_contra! before
  have clear : OpenAbove t.runs s m.1 r.height :=
    fun z hz lo hi => beforeQ z hz lo (hi.trans before)
  have oldCover := cover_at_sightline map wires checked hs hr hm above clear
  exact Bool.noConfusion (cover.symm.trans (oldCover.trans (beforeQ r (t.retained_old hr) above before)))

private theorem same_bundle_cover (groups : t.CeilingOrder inventory map.column) {q r : Run}
    (hq : q ∈ [t.b, t.c]) {i j : Fin inventory.count} (hi : i ∈ inventory.interiorWires q)
    (hj : j ∈ inventory.interiorWires q) (hr : r ∈ t.retained) (higher : q.height < r.height) :
    (r.reindex map.column id).covers (map.column (inventory.column i)) =
      (r.reindex map.column id).covers (map.column (inventory.column j)) := by
  have start := groups q hq i hi j hj r hr higher r.start (by simp [Run.points])
  have finish := groups q hq i hi j hj r hr higher r.finish (by simp [Run.points])
  apply Bool.eq_iff_iff.mpr
  simp only [Run.reindex, Run.covers, Run.left, Run.right, Bool.and_eq_true, decide_eq_true_eq, min_le_iff, le_max_iff]
  simp only [← Nat.not_lt, start.1, finish.1, start.2, finish.2]

private theorem same_bundle_gap (groups : t.CeilingOrder inventory map.column) {q r : Run}
    (hq : q ∈ [t.b, t.c]) {i j : Fin inventory.count} (hi : i ∈ inventory.interiorWires q)
    (hj : j ∈ inventory.interiorWires q) (hr : r ∈ t.retained) (higher : q.height < r.height)
    {l u : Nat} (seg : (l, u) ∈ r.segments) :
    (map.column l < map.column (inventory.column i) ∧ map.column (inventory.column i) < map.column u) ↔
      map.column l < map.column (inventory.column j) ∧ map.column (inventory.column j) < map.column u := by
  have ends := Run.segment_endpoints_mem seg
  exact and_congr (groups q hq i hi j hj r hr higher l ends.1).2
    (groups q hq i hi j hj r hr higher u ends.2).1

include wires checked in
private theorem same_bundle_visible (groups : t.CeilingOrder inventory map.column)
    {s z q r : Run} (hs : s ∈ t.retained) (hz : z ∈ t.retained)
    (hq : q ∈ [t.b, t.c]) (hr : r ∈ t.retained)
    {m n : Mark} (hm : m ∈ s.marks) (hn : n ∈ z.marks)
    (sawM : visible t.runs s q m.1 = true) (sawN : visible t.runs z q n.1 = true)
    (seesM : visible (t.redraw map.column) (s.reindex map.column id) (r.reindex map.column id) (map.column m.1) = true) :
    visible (t.redraw map.column) (z.reindex map.column id) (r.reindex map.column id) (map.column n.1) = true := by
  obtain ⟨i, hi, atI⟩ := marker_interiorWire wires checked hs hm hq sawM
  obtain ⟨j, hj, atJ⟩ := marker_interiorWire wires checked hz hn hq sawN
  have qBefore := erased_before_new map wires checked hs hq hr hm sawM seesM
  obtain ⟨zBelow, _, oldClear⟩ := visible_iff_openAbove.mp sawN
  obtain ⟨_, newCover, newClear⟩ := visible_iff_openAbove.mp seesM
  have carry (u : Run) (hu : u ∈ t.retained) (higher : q.height < u.height) :
      (u.reindex map.column id).covers (map.column m.1) =
        (u.reindex map.column id).covers (map.column n.1) := by
    rw [← atI, ← atJ]
    exact same_bundle_cover map groups hq hi hj hu higher
  refine visible_iff_openAbove.mpr ⟨zBelow.trans qBefore, (carry r hr qBefore).symm.trans newCover, ?_⟩
  intro u hu above below
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  change z.height < v.height at above
  change v.height < r.height at below
  rcases lt_or_gt_of_ne (height_ne_erased checked hv hq) with low | high
  · have prior : OpenAbove t.runs z n.1 v.height :=
      fun w hw h₁ h₂ => oldClear w hw h₁ (h₂.trans low)
    exact (cover_at_sightline map wires checked hz hv hn above prior).trans
      (oldClear v (t.retained_old hv) above low)
  · have clear := newClear (v.reindex map.column id) (List.mem_map_of_mem hv)
      ((visible_iff_openAbove.mp sawM).1.trans high) below
    exact (carry v hv high).symm.trans clear

private def contributes (runs : List Run) (s r : Run) (l u x : Nat) : Prop :=
  l < x ∧ x < u ∧ visible runs s r x = true

private def carried (t : TurnChain) (column : Nat → Nat) (q r : Run) (l u : Nat) : Prop :=
  ∃ s ∈ t.retained, ∃ m ∈ s.marks, visible t.runs s q m.1 = true ∧
    contributes (t.redraw column) (s.reindex column id) (r.reindex column id)
      (column l) (column u) (column m.1)

private theorem unmarked_segment (q : Run) (empty : q.marks = []) : q.segments = [(q.left, q.right)] := by
  change q.pointsLeftToRight.zip q.pointsLeftToRight.tail = _
  rw [q.pointsLeftToRight_eq]
  simp [Run.marksLeftToRight, empty]

include wires checked in
private theorem covered_carry (groups : t.CeilingOrder inventory map.column)
    {q r : Run} (hq : q ∈ [t.b, t.c]) (empty : q.marks = [])
    (hr : r ∈ t.retained) {l u : Nat} (seg : (l, u) ∈ r.segments)
    (carriedQ : carried t map.column q r l u)
    (covered : constrained (t.redraw map.column) (r.reindex map.column id) (map.column l) (map.column u) = true) :
    constrained t.runs q q.left q.right = true := by
  by_contra openGap
  obtain ⟨s, hs, m, hm, saw, left, right, sees⟩ := carriedQ
  have above := erased_before_new map wires checked hs hq hr hm saw sees
  have segment : (q.left, q.right) ∈ q.segments := by simp [unmarked_segment q empty]
  obtain ⟨x, xLeft, xRight, reaches, misses⟩ :=
    wires.probe q (old_of_erased hq) _ segment (Bool.eq_false_iff.mpr openGap)
  obtain ⟨j, colJ, atQ⟩ := reaches _ le_rfl
  have hj := mem_interiorWires.mpr ⟨atQ, colJ ▸ xLeft, colJ ▸ xRight⟩
  obtain ⟨i, hi, colI⟩ := marker_interiorWire wires checked hs hm hq saw
  have newInside := (same_bundle_gap map groups hq hi hj hr above seg).mp (colI ▸ ⟨left, right⟩)
  rw [colJ] at newInside
  obtain ⟨low, hl, lower, hLeft, hRight⟩ :=
    (constrained_iff _ _ _ _).mp covered (map.column x) newInside.1.le newInside.2
  obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp hl
  change old.height < r.height at lower
  have contact : (old.reindex map.column id).covers (map.column x) = true := by
    simp [Run.covers, hLeft, hRight.le]
  rcases lt_or_gt_of_ne (height_ne_erased checked oldMem hq) with lt | gt
  · rw [t.redraw_covers checked map oldMem (reaches _ lt.le), misses old (t.retained_old oldMem) lt] at contact
    contradiction
  · have before := (visible_iff_openAbove.mp saw).1.trans gt
    have avoids := (visible_iff_openAbove.mp sees).2.2 (old.reindex map.column id)
      (List.mem_map_of_mem oldMem) before lower
    have same := same_bundle_cover map groups hq hi hj oldMem gt
    rw [colI, colJ, avoids] at same
    exact Bool.noConfusion (contact.symm.trans same.symm)

include wires checked in
private theorem new_contributes_iff (groups : t.CeilingOrder inventory map.column)
    {s r : Run} (hs : s ∈ t.retained) (hr : r ∈ t.retained) {m : Mark} (hm : m ∈ s.marks)
    {l u : Nat} (seg : (l, u) ∈ r.segments) :
    contributes (t.redraw map.column) (s.reindex map.column id) (r.reindex map.column id)
        (map.column l) (map.column u) (map.column m.1) ↔
      contributes t.runs s r l u m.1 ∨
        (carried t map.column t.b r l u ∧ visible t.runs s t.b m.1 = true) ∨
        (carried t map.column t.c r l u ∧ visible t.runs s t.c m.1 = true) := by
  have orderAt (seen : visible t.runs s r m.1 = true) :
      (map.column l < map.column m.1 ∧ map.column m.1 < map.column u) ↔ l < m.1 ∧ m.1 < u := by
    have ⟨above, _, passed⟩ := visible_iff_openAbove.mp seen
    have active := wires.upward s hs m hm r (t.retained_old hr) above passed
    have ends := Run.segment_endpoints_mem seg
    have ⟨notB, notC⟩ := t.retained_height_ne checked hr
    exact and_congr (map.order notB notC (t.inventory_point (t.retained_old hr) ends.1) active)
      (map.order notB notC active (t.inventory_point (t.retained_old hr) ends.2))
  have fromCarry {q : Run} (hq : q ∈ [t.b, t.c]) (fromQ : carried t map.column q r l u)
      (saw : visible t.runs s q m.1 = true) :
      contributes (t.redraw map.column) (s.reindex map.column id) (r.reindex map.column id)
        (map.column l) (map.column u) (map.column m.1) := by
    obtain ⟨z, hz, n, hn, sawN, first, last, seen⟩ := fromQ
    have above := erased_before_new map wires checked hz hq hr hn sawN seen
    obtain ⟨i, hi, colI⟩ := marker_interiorWire wires checked hz hn hq sawN
    obtain ⟨j, hj, colJ⟩ := marker_interiorWire wires checked hs hm hq saw
    have inside := (same_bundle_gap map groups hq hi hj hr above seg).mp (colI ▸ ⟨first, last⟩)
    rw [colJ] at inside
    exact ⟨inside.1, inside.2, same_bundle_visible map wires checked groups hz hs hq hr hn hm sawN saw seen⟩
  constructor
  · rintro ⟨left, right, seen⟩
    rcases old_source_of_visibility map wires checked hs hr hm seen with old | ⟨q, hq, saw⟩
    · have inOld := (orderAt old).mp ⟨left, right⟩
      exact Or.inl ⟨inOld.1, inOld.2, old⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have fromQ : carried t map.column q r l u := ⟨s, hs, m, hm, saw, left, right, seen⟩
      rcases hq with rfl | rfl
      · exact Or.inr (Or.inl ⟨fromQ, saw⟩)
      · exact Or.inr (Or.inr ⟨fromQ, saw⟩)
  · rintro (⟨left, right, seen⟩ | ⟨fromQ, saw⟩ | ⟨fromQ, saw⟩)
    · have inside := (orderAt seen).mpr ⟨left, right⟩
      exact ⟨inside.1, inside.2, old_visible_preserved map wires checked hs hr hm seen⟩
    · exact fromCarry (by simp) fromQ saw
    · exact fromCarry (by simp) fromQ saw

private noncomputable def weight (p : Prop) (m : Mark) : Int := by
  classical
  exact if p then m.2.turn else 0

private noncomputable def weightSum (rs : List Run) (f : Run → Mark → Int) : Int :=
  (rs.map fun s => (s.marks.map (f s)).sum).sum

private theorem weight_split {p p₁ p₂ p₃ : Prop} (m : Mark) (decomp : p ↔ p₁ ∨ p₂ ∨ p₃)
    (d₁₂ : ¬ (p₁ ∧ p₂)) (d₁₃ : ¬ (p₁ ∧ p₃)) (d₂₃ : ¬ (p₂ ∧ p₃)) :
    weight p m = weight p₁ m + weight p₂ m + weight p₃ m := by
  classical
  by_cases p₁ <;> by_cases p₂ <;> by_cases p₃ <;> simp_all [weight]

private theorem sum_three {α : Type*} (xs : List α) (f g h : α → Int) :
    (xs.map fun x => f x + g x + h x).sum = (xs.map f).sum + (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem weightSum_three (rs : List Run) (f g h : Run → Mark → Int) :
    weightSum rs (fun s m => f s m + g s m + h s m) = weightSum rs f + weightSum rs g + weightSum rs h := by
  unfold weightSum
  simp only [sum_three]

private theorem balanceWhere_weight (marks : List Mark) (p : Mark → Bool) :
    balanceWhere p marks = (marks.map fun m => weight (p m = true) m).sum := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    cases test : p m <;> simp [balanceWhere, weight, balance, test] at ih ⊢ <;> rw [ih]

private theorem visibleBalance_weight (runs : List Run) (r : Run) (l u : Nat) :
    visibleBalance runs r l u = weightSum runs (fun s m => weight (contributes runs s r l u m.1) m) := by
  unfold visibleBalance weightSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [balanceWhere_weight]
  simp [contributes, Bool.and_eq_true, and_assoc]

private theorem weightSum_retained (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = [])
    (f : Run → Mark → Int) : weightSum t.retained f = weightSum t.runs f := by
  simp [weightSum, retained, runs, bEmpty, cEmpty]

private theorem weightSum_congr {f g : Run → Mark → Int}
    (agree : ∀ s ∈ t.retained, ∀ m ∈ s.marks, f s m = g s m) :
    weightSum t.retained f = weightSum t.retained g := by
  unfold weightSum
  exact congrArg List.sum (List.map_congr_left fun s hs =>
    congrArg List.sum (List.map_congr_left (agree s hs)))

private theorem weightSum_redraw (r : Run) (l u : Nat) :
    visibleBalance (t.redraw map.column) (r.reindex map.column id) (map.column l) (map.column u) =
      weightSum t.retained (fun s m => weight (contributes (t.redraw map.column) (s.reindex map.column id)
        (r.reindex map.column id) (map.column l) (map.column u) (map.column m.1)) m) := by
  rw [visibleBalance_weight]
  unfold weightSum
  conv_lhs => rw [redraw, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  change ((s.marks.map fun m => (map.column m.1, m.2)).map fun m =>
    weight (contributes (t.redraw map.column) (s.reindex map.column id) (r.reindex map.column id)
      (map.column l) (map.column u) m.1) m).sum = _
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  unfold weight
  rfl

include wires checked in
private theorem balanced_redraw (groups : t.CeilingOrder inventory map.column) (same : t.SameTurn)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = []) : balancedSegments (t.redraw map.column) = true := by
  classical
  simp only [balancedSegments, List.all_eq_true]
  intro r hr p hp
  obtain ⟨roof, hRoof, rfl⟩ := List.mem_map.mp hr
  rw [(t.redraw_local_order checked map hRoof).segments (by simp)] at hp
  obtain ⟨⟨l, u⟩, seg, rfl⟩ := List.mem_map.mp hp
  cases covered : constrained (t.redraw map.column) (roof.reindex map.column id) (map.column l) (map.column u)
  · simp
  have sourceCovered : constrained t.runs roof l u = true := by
    by_contra oldOpen
    obtain ⟨x, lo, hi, reaches, clear⟩ :=
      wires.probe roof (t.retained_old hRoof) _ seg (Bool.eq_false_iff.mpr oldOpen)
    have ends := Run.segment_endpoints_mem seg
    have ⟨notB, notC⟩ := t.retained_height_ne checked hRoof
    have active := reaches roof.height le_rfl
    have left := (map.order notB notC (t.inventory_point (t.retained_old hRoof) ends.1) active).mpr lo
    have right := (map.order notB notC active (t.inventory_point (t.retained_old hRoof) ends.2)).mpr hi
    obtain ⟨low, hLow, below, hLeft, hRight⟩ := (constrained_iff _ _ _ _).mp covered _ left.le right
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hLow
    have contact : (old.reindex map.column id).covers (map.column x) = true := by
      simp [Run.covers, hLeft, hRight.le]
    rw [t.redraw_covers checked map hOld (reaches _ (Nat.le_of_lt below)),
      clear old (t.retained_old hOld) below] at contact
    contradiction
  let retainedWeight (s : Run) (m : Mark) := weight (contributes t.runs s roof l u m.1) m
  let carriedWeight (q s : Run) (m : Mark) :=
    weight (carried t map.column q roof l u ∧ visible t.runs s q m.1 = true) m
  have carriedZero {q : Run} (erased : q ∈ [t.b, t.c]) (empty : q.marks = []) :
      weightSum t.retained (carriedWeight q) = 0 := by
    by_cases moves : carried t map.column q roof l u
    · calc
        weightSum t.retained (carriedWeight q) =
            weightSum t.retained (fun s m => weight (contributes t.runs s q q.left q.right m.1) m) := by
          apply weightSum_congr
          intro s hs m hm
          by_cases saw : visible t.runs s q m.1 = true
          · obtain ⟨left, right⟩ := visible_erased_inside checked hs hm erased saw
            simp [carriedWeight, contributes, weight, moves, saw, left, right]
          · simp [carriedWeight, contributes, weight, saw]
        _ = visibleBalance t.runs q q.left q.right := by
          rw [weightSum_retained bEmpty cEmpty, ← visibleBalance_weight]
        _ = 0 := balance_of_check checked (old_of_erased erased) (by simp [unmarked_segment q empty])
          (covered_carry map wires checked groups erased empty hRoof seg moves covered)
    · simp [weightSum, carriedWeight, weight, moves]
  have distinctBC : t.b ≠ t.c := by
    intro eq
    rcases same with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [eq] at h <;> exact (Nat.lt_irrefl _ h)
  have balanceEq :
      visibleBalance (t.redraw map.column) (roof.reindex map.column id) (map.column l) (map.column u) =
        weightSum t.retained retainedWeight + weightSum t.retained (carriedWeight t.b) +
          weightSum t.retained (carriedWeight t.c) := by
    rw [weightSum_redraw, ← weightSum_three]
    apply weightSum_congr
    intro s hs m hm
    apply weight_split m (new_contributes_iff map wires checked groups hs hRoof hm seg)
    · rintro ⟨⟨_, _, sees⟩, _, saw⟩
      have eq := unique_ceiling checked (t.retained_old hRoof) (by simp [runs]) sees saw
      exact (t.retained_height_ne checked hRoof).1 (congrArg Run.height eq)
    · rintro ⟨⟨_, _, sees⟩, _, saw⟩
      have eq := unique_ceiling checked (t.retained_old hRoof) (by simp [runs]) sees saw
      exact (t.retained_height_ne checked hRoof).2 (congrArg Run.height eq)
    · rintro ⟨⟨_, first⟩, _, second⟩
      exact distinctBC (unique_ceiling checked (by simp [runs]) (by simp [runs]) first second)
  have oldZero : weightSum t.retained retainedWeight = 0 := by
    unfold retainedWeight
    rw [weightSum_retained bEmpty cEmpty, ← visibleBalance_weight]
    exact balance_of_check checked (t.retained_old hRoof) seg sourceCovered
  have zero := balanceEq.trans (by rw [oldZero, carriedZero (by simp) bEmpty, carriedZero (by simp) cEmpty])
  simp [zero]

/-- Every checked triple of equal turns has a checked shortened drawing. -/
theorem exists_balanced_redraw (t : TurnChain) (checked : check t.runs = true) (same : t.SameTurn)
    (bEmpty : t.b.marks = []) (cEmpty : t.c.marks = []) :
    ∃ column, check (t.redraw column) = true := by
  let f (x : Nat) := 2 * x
  let spread := t.reindexColumns f
  have order : CoordinateOrder t.runs f id := ⟨by intro a b _ _; dsimp [f]; omega, by simp⟩
  have valid : check spread.runs = true := by
    change check (t.reindexColumns f).runs = true
    rw [t.runs_reindexColumns, order.check_reindex]
    exact checked
  have b' : spread.b.marks = [] := by simp [spread, reindexColumns, Run.reindex, bEmpty]
  have c' : spread.c.marks = [] := by simp [spread, reindexColumns, Run.reindex, cEmpty]
  have same' : spread.SameTurn := same
  obtain ⟨inventory, wires⟩ :=
    spread.exists_ceiling_wires valid b' c' t.even_reindexColumns spread.runs (fun _ mem => mem)
  obtain ⟨map, groups⟩ := wires.exists_redraw valid same'
  have validNew := (spread.check_spliceMap_iff_balance valid same' map).mpr
    (balanced_redraw map wires valid groups same' b' c')
  exact ⟨map.column ∘ f, t.redraw_reindexColumns f map.column ▸ validNew⟩

end MapFolding.RayDiagram.TurnChain
