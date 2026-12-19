import MapFolding.RayWireGeometry
import MapFolding.RaySplice

/-! Enumerate the station columns and ray columns of a checked drawing.
At a shared ray column the highest marker determines the lifetime of
the whole downward ray stack. -/

namespace MapFolding.RayDiagram

open RayMatching WireColumns

private structure WireSpan where
  column : Nat
  low : Nat
  high : Nat
  deriving DecidableEq

private def stationTail (a : Run) : List Run → List WireSpan
  | [] => [⟨a.finish, a.height, a.height⟩]
  | b :: rest => ⟨a.finish, min a.height b.height, max a.height b.height⟩ :: stationTail b rest

private def stationSpans : List Run → List WireSpan
  | [] => []
  | a :: rest => ⟨a.start, a.height, a.height⟩ :: stationTail a rest

private def raySpans (runs : List Run) : List WireSpan :=
  runs.flatMap fun r => r.marks.map fun m => ⟨m.1, 0, r.height⟩

private theorem stationTail_columns (a : Run) (rest : List Run) :
    (stationTail a rest).map WireSpan.column = (a :: rest).map Run.finish := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih => simp [stationTail, ih]

private theorem stationSpans_columns (runs : List Run) :
    (stationSpans runs).map WireSpan.column = stationAbscissas runs := by
  cases runs with
  | nil => rfl
  | cons a rest => simp [stationSpans, stationAbscissas, stationTail_columns]

private theorem supported_cons {a b : Run} {rest : List Run} {x low high : Nat}
    (wire : SupportedWire (b :: rest) x low high) : SupportedWire (a :: b :: rest) x low high := by
  cases wire with
  | ray hm hr => exact .ray (List.mem_cons_of_mem _ hm) hr
  | connector hm => exact .connector (List.mem_cons_of_mem _ hm)
  | start hm => exact .start (List.mem_cons_of_mem _ hm)
  | finish hm => exact .finish (List.mem_cons_of_mem _ hm)

private theorem stationTail_supported {a : Run} {rest : List Run} {w : WireSpan}
    (mem : w ∈ stationTail a rest) :
    SupportedWire (a :: rest) w.column w.low w.high := by
  induction rest generalizing a with
  | nil =>
    simp only [stationTail, List.mem_singleton] at mem
    subst w
    exact .finish List.mem_cons_self
  | cons b rest ih =>
    rcases List.mem_cons.mp mem with he | he
    · subst w
      exact .connector (List.mem_cons_self)
    · exact supported_cons (ih he)

private theorem stationSpan_supported {runs : List Run} {w : WireSpan} (mem : w ∈ stationSpans runs) :
    SupportedWire runs w.column w.low w.high := by
  cases runs with
  | nil => simp [stationSpans] at mem
  | cons a rest =>
    rcases List.mem_cons.mp mem with he | he
    · subst w
      exact .start List.mem_cons_self
    · exact stationTail_supported he

private theorem connector_span_mem_tail {a u v : Run} {rest : List Run}
    (adjacent : (u, v) ∈ (a :: rest).zip rest) :
    (⟨u.finish, min u.height v.height, max u.height v.height⟩ : WireSpan) ∈ stationTail a rest := by
  induction rest generalizing a with
  | nil => simp at adjacent
  | cons b rest ih =>
    simp only [List.zip_cons_cons, List.mem_cons] at adjacent
    rcases adjacent with eq | after
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih after)

private theorem connector_span_mem {runs : List Run} {a b : Run}
    (adjacent : (a, b) ∈ runs.zip runs.tail) :
    (⟨a.finish, min a.height b.height, max a.height b.height⟩ : WireSpan) ∈ stationSpans runs := by
  cases runs with
  | nil => simp at adjacent
  | cons r rest => exact List.mem_cons_of_mem _ (connector_span_mem_tail adjacent)

private theorem finish_span_mem_tail {a r : Run} {rest : List Run} (mem : r ∈ a :: rest) :
    ∃ w ∈ stationTail a rest, w.column = r.finish ∧ w.low ≤ r.height ∧ r.height ≤ w.high := by
  induction rest generalizing a with
  | nil =>
    simp only [List.mem_singleton] at mem
    subst r
    exact ⟨_, List.mem_cons_self, rfl, le_rfl, le_rfl⟩
  | cons b rest ih =>
    rcases List.mem_cons.mp mem with rfl | after
    · exact ⟨_, List.mem_cons_self, rfl, min_le_left _ _, le_max_left _ _⟩
    · obtain ⟨w, hw, col, lo, hi⟩ := ih after
      exact ⟨w, List.mem_cons_of_mem _ hw, col, lo, hi⟩

private theorem finish_span_mem {runs : List Run} {r : Run} (mem : r ∈ runs) :
    ∃ w ∈ stationSpans runs, w.column = r.finish ∧ w.low ≤ r.height ∧ r.height ≤ w.high := by
  cases runs with
  | nil => simp at mem
  | cons a rest =>
    obtain ⟨w, hw, col, lo, hi⟩ := finish_span_mem_tail mem
    exact ⟨w, List.mem_cons_of_mem _ hw, col, lo, hi⟩

private theorem start_span_mem {runs : List Run} {r : Run} (mem : r ∈ runs)
    (seams : ∀ a b, (a, b) ∈ runs.zip runs.tail → a.finish = b.start) :
    ∃ w ∈ stationSpans runs, w.column = r.start ∧ w.low ≤ r.height ∧ r.height ≤ w.high := by
  induction runs with
  | nil => simp at mem
  | cons a rest ih =>
    rcases List.mem_cons.mp mem with rfl | after
    · exact ⟨_, List.mem_cons_self, rfl, le_rfl, le_rfl⟩
    cases rest with
    | nil => simp at after
    | cons b rest =>
      have tailSeams (u v : Run) (adj : (u, v) ∈ (b :: rest).zip (b :: rest).tail) :=
        seams u v (List.mem_cons_of_mem (a, b) adj)
      obtain ⟨w, hw, col, lo, hi⟩ := ih after tailSeams
      rcases List.mem_cons.mp hw with he | he
      · subst w
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          (seams a b List.mem_cons_self).trans col, (min_le_right _ _).trans lo, hi.trans (le_max_right _ _)⟩
      · exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), col, lo, hi⟩

private theorem raySpan_iff {runs : List Run} {w : WireSpan} :
    w ∈ raySpans runs ↔ ∃ r ∈ runs, ∃ m ∈ r.marks, (⟨m.1, 0, r.height⟩ : WireSpan) = w := by
  simp [raySpans, List.mem_flatMap, List.mem_map]

private theorem equal_column_station_spans {runs : List Run}
    (checked : check runs = true) {a b : WireSpan}
    (ha : a ∈ stationSpans runs) (hb : b ∈ stationSpans runs) (col : a.column = b.column) : a = b := by
  have nd : ((stationSpans runs).map WireSpan.column).Nodup := by
    rw [stationSpans_columns]
    exact (RunConnections.of_check checked).stations
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
  have eq : ((stationSpans runs).map WireSpan.column)[i.val]'(by simp [i.isLt]) =
      ((stationSpans runs).map WireSpan.column)[j.val]'(by simp [j.isLt]) := by simpa using col
  exact congrArg (stationSpans runs).get (Fin.ext (nd.getElem_inj_iff.mp eq))

private theorem station_ray_columns_differ {runs : List Run}
    (checked : check runs = true) {a b : WireSpan}
    (ha : a ∈ stationSpans runs) (hb : b ∈ raySpans runs) : a.column ≠ b.column := by
  obtain ⟨r, hr, m, hm, rfl⟩ := raySpan_iff.mp hb
  intro eq
  have atStation := List.mem_map_of_mem (f := WireSpan.column) ha
  rw [eq, stationSpans_columns] at atStation
  exact (RunConnections.of_check checked).marks r hr m hm atStation

/-- A wire inventory assigns one wire per used column. It includes both
ends of every run, each turn connector, and every downward ray stack. -/
structure WireInventory (runs : List Run) where
  count : Nat
  layout : Layout (Fin count)
  column : Fin count → Nat
  straight : ∀ i y, layout.x i y = column i
  distinct : Function.Injective column
  nonempty : ∀ i, layout.low i ≤ layout.high i
  start : ∀ r ∈ runs, ∃ i, column i = r.start ∧ layout.Active i r.height
  finish : ∀ r ∈ runs, ∃ i, column i = r.finish ∧ layout.Active i r.height
  connector : ∀ a b, (a, b) ∈ runs.zip runs.tail →
    ∃ i, column i = a.finish ∧ layout.low i = min a.height b.height ∧ layout.high i = max a.height b.height
  ray : ∀ r ∈ runs, ∀ m ∈ r.marks, ∃ i, column i = m.1 ∧ layout.low i = 0 ∧ r.height ≤ layout.high i

/-- Every checked drawing has an inventory of its actual wires. -/
theorem exists_wireInventory {runs : List Run} (checked : check runs = true) :
    ∃ inventory : WireInventory runs,
      ∀ i, SupportedWire runs (inventory.column i) (inventory.layout.low i) (inventory.layout.high i) := by
  let spans := stationSpans runs ++ raySpans runs
  let columns := (spans.map WireSpan.column).toFinset.toList
  let column (i : Fin columns.length) := columns.get i
  have indexed {w : WireSpan} (mem : w ∈ spans) : ∃ i, column i = w.column := by
    exact List.mem_iff_get.mp (Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem (f := WireSpan.column) mem)))
  have stationOrRay (i : Fin columns.length) :
      ∃ w ∈ spans, w.column = column i ∧
        (∀ v ∈ stationSpans runs, v.column = column i → w = v) ∧
        (∀ v ∈ raySpans runs, v.column = column i → w.low = 0 ∧ v.high ≤ w.high) := by
    by_cases station : ∃ w ∈ stationSpans runs, w.column = column i
    · obtain ⟨w, hw, col⟩ := station
      refine ⟨w, List.mem_append.mpr (Or.inl hw), col, ?_, ?_⟩
      · exact fun v hv eq => equal_column_station_spans checked hw hv (col.trans eq.symm)
      · exact fun v hv eq => (station_ray_columns_differ checked hw hv (col.trans eq.symm)).elim
    · have used : column i ∈ spans.map WireSpan.column :=
        List.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem columns i))
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp used
      have ar : a ∈ raySpans runs :=
        (List.mem_append.mp ha).resolve_left (fun as => station ⟨a, as, eq⟩)
      let candidates := (raySpans runs).toFinset.filter fun w => w.column = column i
      have nonempty : candidates.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ar, eq⟩⟩
      obtain ⟨w, h, maxHeight⟩ := Finset.exists_max_image candidates WireSpan.high nonempty
      obtain ⟨hw, col⟩ := Finset.mem_filter.mp h
      have wr := List.mem_toFinset.mp hw
      obtain ⟨r, hr, m, hm, built⟩ := raySpan_iff.mp wr
      refine ⟨w, List.mem_append.mpr (Or.inr wr), col, fun v hv e => (station ⟨v, hv, e⟩).elim, ?_⟩
      exact fun v hv e => ⟨built ▸ rfl, maxHeight v (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, e⟩)⟩
  classical
  choose span member atColumn useStation useRay using stationOrRay
  have distinct : Function.Injective column := by
    intro i j eq
    exact Fin.ext ((Finset.nodup_toList _).getElem_inj_iff.mp eq)
  let layout : Layout (Fin columns.length) := {
    x := fun i _ => column i
    low := fun i => (span i).low
    high := fun i => (span i).high
    distinct := fun ne _ _ _ _ eq => ne (distinct eq)
    consistent := fun _ _ _ _ _ _ _ _ lt => lt
  }
  have stationWire {w : WireSpan} (hw : w ∈ stationSpans runs) :
      ∃ i, column i = w.column ∧ layout.low i = w.low ∧ layout.high i = w.high := by
    obtain ⟨i, eq⟩ := indexed (List.mem_append.mpr (Or.inl hw))
    have same := useStation i w hw eq.symm
    exact ⟨i, eq, congrArg WireSpan.low same, congrArg WireSpan.high same⟩
  have supported (i : Fin columns.length) :
      SupportedWire runs (column i) (layout.low i) (layout.high i) := by
    change SupportedWire runs (column i) (span i).low (span i).high
    rw [← atColumn i]
    rcases List.mem_append.mp (member i) with atStation | atRay
    · exact stationSpan_supported atStation
    · obtain ⟨r, hr, m, hm, eq⟩ := raySpan_iff.mp atRay
      exact eq ▸ SupportedWire.ray hr hm
  refine ⟨⟨columns.length, layout, column, fun _ _ => rfl, distinct,
    fun i => (supported i).low_le_high, ?_, ?_, ?_, ?_⟩, supported⟩
  · intro r hr
    have seams (a b : Run) (adj : (a, b) ∈ runs.zip runs.tail) : a.finish = b.start := by
      have joined := joins_of_check checked adj
      simp only [joins, Bool.and_eq_true, beq_iff_eq] at joined
      exact joined.1.1
    obtain ⟨w, hw, col, lo, hi⟩ := start_span_mem hr seams
    obtain ⟨i, atI, start, finish⟩ := stationWire hw
    exact ⟨i, atI.trans col, start ▸ lo, finish ▸ hi⟩
  · intro r hr
    obtain ⟨w, hw, col, lo, hi⟩ := finish_span_mem hr
    obtain ⟨i, atI, start, finish⟩ := stationWire hw
    exact ⟨i, atI.trans col, start ▸ lo, finish ▸ hi⟩
  · exact fun a b adj => stationWire (connector_span_mem adj)
  · intro r hr m hm
    let w : WireSpan := ⟨m.1, 0, r.height⟩
    have hw : w ∈ raySpans runs := raySpan_iff.mpr ⟨r, hr, m, hm, rfl⟩
    obtain ⟨i, eq⟩ := indexed (List.mem_append.mpr (Or.inr hw))
    exact ⟨i, eq, useRay i w hw eq.symm⟩

end MapFolding.RayDiagram
