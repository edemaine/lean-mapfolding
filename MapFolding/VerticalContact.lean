import MapFolding.SegmentGlue

/-! At a turn or endpoint the vertical gluing line reaches the nearest run
above and below the station. If there is no such run the contact is at
infinity. -/

namespace MapFolding.RayDiagram

/-- A site in traversal order at which to place a gluing line. -/
inductive Site where
  | start (r : Run)
  | turn (before after : Run)
  | finish (r : Run)

namespace Site

def x : Site → Nat
  | .start r => r.start
  | .turn r _ => r.finish
  | .finish r => r.finish

def low : Site → Nat
  | .start r | .finish r => r.height
  | .turn a b => min a.height b.height

def high : Site → Nat
  | .start r | .finish r => r.height
  | .turn a b => max a.height b.height

def after (r : Run) : List Run → List Site
  | [] => [.finish r]
  | s :: tail => .turn r s :: after s tail

def ofRuns : List Run → List Site
  | [] => []
  | r :: tail => .start r :: after r tail

private theorem abscissas_after (r : Run) (tail : List Run) :
    (after r tail).map x = (r :: tail).map Run.finish := by
  induction tail generalizing r with
  | nil => rfl
  | cons s tail ih => simp [after, x, ih]

theorem abscissas (runs : List Run) : (ofRuns runs).map x = stationAbscissas runs := by
  cases runs with
  | nil => rfl
  | cons r tail => simp [ofRuns, stationAbscissas, x, abscissas_after]

/-- Vertical gluing lines are placed at station coordinates, where there are
no ray markers. -/
theorem clearCut {runs : List Run} {s : Site} (h : check runs = true)
    (mem : s ∈ ofRuns runs) : ClearCut runs s.x := by
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  unfold simpleCenterline at center
  have all := (Bool.and_eq_true_iff.mp center).2
  intro r hr mark hm eq
  have test := List.all_eq_true.mp (List.all_eq_true.mp all r hr) mark hm
  have belongs : s.x ∈ stationAbscissas runs := by
    rw [← abscissas]
    exact List.mem_map_of_mem mem
  simp [eq, belongs] at test



end Site

private def nearest (eligible : Run → Bool) (distance : Run → Nat) : List Run → Option Run
  | [] => none
  | r :: rs =>
    let next := nearest eligible distance rs
    if eligible r then
      match next with
      | none => some r
      | some s => if distance r ≤ distance s then some r else some s
    else next

private theorem nearest_spec (eligible : Run → Bool) (distance : Run → Nat) (rs : List Run) :
    match nearest eligible distance rs with
    | none => ∀ r ∈ rs, eligible r = false
    | some hit => hit ∈ rs ∧ eligible hit = true ∧
        ∀ r ∈ rs, eligible r = true → distance hit ≤ distance r := by
  induction rs with
  | nil => simp [nearest]
  | cons r rs ih =>
    cases tail : nearest eligible distance rs with
    | none =>
      rw [tail] at ih
      cases er : eligible r with
      | false =>
        simp only [nearest, tail, er, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          forall_eq_or_imp, true_and]
        exact ih
      | true =>
        simp only [nearest, tail, er, ↓reduceIte]
        refine ⟨List.mem_cons_self, True.intro, ?_⟩
        intro s hm hs
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.le_refl _
        · rw [ih s hm] at hs
          contradiction
    | some best =>
      rw [tail] at ih
      obtain ⟨present, yes, optimal⟩ := ih
      cases er : eligible r with
      | false =>
        simp only [nearest, tail, er, Bool.false_eq_true, ↓reduceIte]
        refine ⟨List.mem_cons_of_mem r present, yes, ?_⟩
        intro s hm hs
        rcases List.mem_cons.mp hm with rfl | hm
        · rw [er] at hs
          contradiction
        · exact optimal s hm hs
      | true =>
        by_cases le : distance r ≤ distance best
        · simp only [nearest, tail, er, ↓reduceIte, le]
          refine ⟨List.mem_cons_self, True.intro, ?_⟩
          intro s hm hs
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Nat.le_refl _
          · exact Nat.le_trans le (optimal s hm hs)
        · simp only [nearest, tail, er, ↓reduceIte, le]
          refine ⟨List.mem_cons_of_mem r present, yes, ?_⟩
          intro s hm hs
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Nat.le_of_lt (Nat.lt_of_not_ge le)
          · exact optimal s hm hs

namespace Site

def above (s : Site) (runs : List Run) : Option Run :=
  nearest (fun r => s.high < r.height && r.covers s.x) Run.height runs

def below (s : Site) (runs : List Run) : Option Run :=
  nearest (fun r => r.height < s.low && r.covers s.x) (fun r => s.low - r.height) runs

theorem above_spec (s : Site) (runs : List Run) :
    match s.above runs with
    | none => ∀ r ∈ runs, s.high < r.height → r.covers s.x = false
    | some hit => hit ∈ runs ∧ s.high < hit.height ∧ hit.covers s.x = true ∧
        ∀ r ∈ runs, s.high < r.height → r.covers s.x = true → hit.height ≤ r.height := by
  have spec := nearest_spec (fun r => s.high < r.height && r.covers s.x) Run.height runs
  cases eq : s.above runs <;> unfold above at eq <;> rw [eq] at spec
  · intro r mem height
    simpa [height] using spec r mem
  · obtain ⟨mem, ⟨high, covers⟩, best⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using spec
    exact ⟨mem, high, covers, fun r hr hi hx => best r hr ⟨hi, hx⟩⟩

theorem below_spec (s : Site) (runs : List Run) :
    match s.below runs with
    | none => ∀ r ∈ runs, r.height < s.low → r.covers s.x = false
    | some hit => hit ∈ runs ∧ hit.height < s.low ∧ hit.covers s.x = true ∧
        ∀ r ∈ runs, r.height < s.low → r.covers s.x = true → r.height ≤ hit.height := by
  have spec := nearest_spec (fun r => r.height < s.low && r.covers s.x)
    (fun r => s.low - r.height) runs
  cases eq : s.below runs <;> unfold below at eq <;> rw [eq] at spec
  · intro r mem height
    simpa [height] using spec r mem
  · obtain ⟨mem, ⟨high, covers⟩, best⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using spec
    refine ⟨mem, high, covers, fun r hr hi hx => ?_⟩
    have le := best r hr ⟨hi, hx⟩
    omega

/-- If every run covering the station is incident in height, both contacts
go to infinity. -/
theorem unbounded_of_incident (s : Site) (runs : List Run)
    (incident : ∀ r ∈ runs, r.covers s.x = true → s.low ≤ r.height ∧ r.height ≤ s.high) :
    s.above runs = none ∧ s.below runs = none := by
  constructor
  · have spec := s.above_spec runs
    cases ht : s.above runs with
    | none => rfl
    | some hit =>
      rw [ht] at spec
      exact False.elim (Nat.not_lt_of_ge (incident hit spec.1 spec.2.2.1).2 spec.2.1)
  · have spec := s.below_spec runs
    cases ht : s.below runs with
    | none => rfl
    | some hit =>
      rw [ht] at spec
      exact False.elim (Nat.not_lt_of_ge (incident hit spec.1 spec.2.2.1).1 spec.2.1)

private theorem same_height {rs : List Run} (nd : (rs.map Run.height).Nodup)
    {r t : Run} (hr : r ∈ rs) (ht : t ∈ rs) (eq : r.height = t.height) : r = t := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    obtain ⟨notTail, ndTail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hr with hra | hr <;> rcases List.mem_cons.mp ht with hta | ht
    · exact hra.trans hta.symm
    · exact False.elim (notTail (by rw [← hra, eq]; exact List.mem_map_of_mem ht))
    · exact False.elim (notTail (by rw [← hta, ← eq]; exact List.mem_map_of_mem hr))
    · exact ih ndTail hr ht

private theorem turn_pair {a b r : Run} {tail : List Run}
    (hm : Site.turn a b ∈ after r tail) : (a, b) ∈ (r :: tail).zip tail := by
  induction tail generalizing r with
  | nil => simp [after] at hm
  | cons s ss ih =>
    simp only [after, List.mem_cons] at hm
    rcases hm with eq | mem
    · cases eq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih mem)

private theorem turn_runs {a b : Run} {runs : List Run}
    (hm : Site.turn a b ∈ ofRuns runs) : (a, b) ∈ runs.zip runs.tail := by
  cases runs with
  | nil => simp [ofRuns] at hm
  | cons r rest => exact turn_pair (by simpa [ofRuns] using hm)

private theorem no_spanning {s : Site} {runs : List Run} (hm : s ∈ ofRuns runs)
    (valid : check runs = true) (above : s.above runs = none) (below : s.below runs = none)
    {r : Run} (hr : r ∈ runs) : ¬ (r.left < s.x ∧ s.x < r.right) := by
  intro ⟨lo, hi⟩
  have covers : r.covers s.x = true := by simp [Run.covers, Nat.le_of_lt lo, Nat.le_of_lt hi]
  have upper := s.above_spec runs
  have lower := s.below_spec runs
  rw [above] at upper
  rw [below] at lower
  have bot : s.low ≤ r.height :=
    Nat.le_of_not_gt (fun lt => by rw [lower r hr lt] at covers; contradiction)
  have top : r.height ≤ s.high :=
    Nat.le_of_not_gt (fun lt => by rw [upper r hr lt] at covers; contradiction)
  have nd := heights_nodup_of_check valid
  have notStart {a : Run} (eq : r = a) (sx : s.x = a.start) : False := by
    rw [← eq] at sx
    have h₁ : min r.start r.finish < s.x := lo
    have h₂ : s.x < max r.start r.finish := hi
    rw [sx, Nat.min_def] at h₁
    rw [sx, Nat.max_def] at h₂
    by_cases h : r.start ≤ r.finish <;> simp [h] at h₁ h₂
  have notFinish {a : Run} (eq : r = a) (sx : s.x = a.finish) : False := by
    rw [← eq] at sx
    have h₁ : min r.start r.finish < s.x := lo
    have h₂ : s.x < max r.start r.finish := hi
    rw [sx, Nat.min_def] at h₁
    rw [sx, Nat.max_def] at h₂
    by_cases h : r.start ≤ r.finish <;> simp [h] at h₁ h₂
  cases s with
  | start a =>
    cases runs with
    | nil => simp [ofRuns] at hm
    | cons t tail =>
      have headIs (r : Run) (rest : List Run) : Site.start a ∉ after r rest := by
        induction rest generalizing r with
        | nil => simp [after]
        | cons u rest ih => simp [after, ih]
      have eq : a = t := by simpa [ofRuns, headIs] using hm
      subst t
      exact notStart (same_height nd hr List.mem_cons_self (Nat.le_antisymm top bot)) rfl
  | finish a =>
    have finish_mem (r : Run) (rs : List Run) (h : Site.finish a ∈ after r rs) :
        a ∈ r :: rs := by
      induction rs generalizing r with
      | nil => simpa [after] using h
      | cons b rs ih =>
        have hm' : Site.finish a ∈ after b rs := by simpa [after] using h
        exact List.mem_cons_of_mem _ (ih b hm')
    have ma : a ∈ runs := by
      cases runs with
      | nil => simp [ofRuns] at hm
      | cons r tail => exact finish_mem r tail (by simpa [ofRuns] using hm)
    exact notFinish (same_height nd hr ma (Nat.le_antisymm top bot)) rfl
  | turn a b =>
    have pair := turn_runs hm
    obtain ⟨ma, mb⟩ := List.of_mem_zip pair
    have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at center
    have adjacent := List.all_eq_true.mp center.1.2 (a, b) pair
    have bStart : a.finish = b.start :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp adjacent).1).1
    have aboveLow : min a.height b.height ≤ r.height := bot
    have belowHigh : r.height ≤ max a.height b.height := top
    by_cases eqA : r.height = a.height
    · exact notFinish (same_height nd hr ma eqA) rfl
    by_cases eqB : r.height = b.height
    · exact notStart (same_height nd hr (List.mem_of_mem_tail mb) eqB) bStart
    have blocked := (Bool.and_eq_true_iff.mp adjacent).2
    have crossed := List.all_eq_true.mp blocked r hr
    have strictLow : min a.height b.height < r.height := by
      rw [Nat.min_def] at aboveLow ⊢
      by_cases h : a.height ≤ b.height <;> simp [h] at aboveLow ⊢ <;> omega
    have strictHigh : r.height < max a.height b.height := by
      rw [Nat.max_def] at belowHigh ⊢
      by_cases h : a.height ≤ b.height <;> simp [h] at belowHigh ⊢ <;> omega
    have coveredA : r.covers a.finish = true := covers
    simp [coveredA, strictLow, strictHigh] at crossed

private def onLeft (x : Nat) (r : Run) : Prop := r.start ≤ x ∧ r.finish ≤ x

private def onRight (x : Nat) (r : Run) : Prop := x ≤ r.start ∧ x ≤ r.finish

private theorem one_side {x : Nat} {r : Run} (noSpan : ¬ (r.left < x ∧ x < r.right)) :
    onLeft x r ∨ onRight x r := by
  unfold Run.left Run.right at noSpan
  unfold onLeft onRight
  by_cases le : r.start ≤ r.finish
  · rw [Nat.min_eq_left le, Nat.max_eq_right le] at noSpan
    omega
  · have lt := Nat.lt_of_not_ge le
    rw [Nat.min_eq_right (Nat.le_of_lt lt), Nat.max_eq_left (Nat.le_of_lt lt)] at noSpan
    omega

private theorem same_side {x : Nat} {a b : Run} (joined : a.finish = b.start)
    (reverses : a.forward ≠ b.forward) (ad : a.start ≠ a.finish) (bd : b.start ≠ b.finish)
    (ha : onLeft x a ∨ onRight x a) (hb : onLeft x b ∨ onRight x b) :
    (onLeft x a ↔ onLeft x b) ∧ (onRight x a ↔ onRight x b) := by
  unfold onLeft onRight at *
  rcases ha with al | ar <;> rcases hb with bl | br
  · refine ⟨⟨fun _ => bl, fun _ => al⟩, ⟨fun contra => ?_, fun contra => ?_⟩⟩ <;>
      exfalso <;> omega
  · have af : a.start < a.finish := by omega
    have bf : b.start < b.finish := by omega
    exact False.elim (reverses (by simp [Run.forward, af, bf]))
  · have af : ¬ a.start < a.finish := by omega
    have bf : ¬ b.start < b.finish := by omega
    exact False.elim (reverses (by simp [Run.forward, af, bf]))
  · refine ⟨⟨fun contra => ?_, fun contra => ?_⟩, ⟨fun _ => br, fun _ => ar⟩⟩ <;>
      exfalso <;> omega

private theorem all_same_side {runs : List Run} {x : Nat}
    (sides : ∀ r ∈ runs, onLeft x r ∨ onRight x r)
    (adjacent : ∀ p ∈ runs.zip runs.tail,
      (onLeft x p.1 ↔ onLeft x p.2) ∧ (onRight x p.1 ↔ onRight x p.2)) :
    (∀ r ∈ runs, onLeft x r) ∨ (∀ r ∈ runs, onRight x r) := by
  induction runs with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simpa using sides a List.mem_cons_self
    | cons b rest =>
      have conn := adjacent (a, b) List.mem_cons_self
      have tail := ih (fun r hm => sides r (List.mem_cons_of_mem _ hm))
        (fun p hm => adjacent p (List.mem_cons_of_mem _ hm))
      rcases tail with left | right
      · exact Or.inl (fun r hr => (List.mem_cons.mp hr).elim
          (fun eq => eq ▸ conn.1.mpr (left b List.mem_cons_self)) (left r))
      · exact Or.inr (fun r hr => (List.mem_cons.mp hr).elim
          (fun eq => eq ▸ conn.2.mpr (right b List.mem_cons_self)) (right r))

private theorem station_endpoint {runs : List Run} {t : Site} (ht : t ∈ ofRuns runs) :
    ∃ r ∈ runs, t.x = r.start ∨ t.x = r.finish := by
  have inXs : t.x ∈ stationAbscissas runs := by
    rw [← abscissas]
    exact List.mem_map_of_mem ht
  cases runs with
  | nil => simp [stationAbscissas] at inXs
  | cons a tail =>
    change t.x ∈ a.start :: (a :: tail).map Run.finish at inXs
    rcases List.mem_cons.mp inXs with eq | later
    · exact ⟨a, List.mem_cons_self, Or.inl eq⟩
    · obtain ⟨r, hr, eq⟩ := List.mem_map.mp later
      exact ⟨r, hr, Or.inr eq.symm⟩

/-- A station with both contacts at infinity must be at an extreme
abscissa. Otherwise a run spans the station and supplies a contact. -/
theorem extreme_of_unbounded {runs : List Run} {s : Site} (hm : s ∈ ofRuns runs)
    (valid : check runs = true) (up : s.above runs = none) (down : s.below runs = none) :
    (∀ t ∈ ofRuns runs, s.x ≤ t.x) ∨ (∀ t ∈ ofRuns runs, t.x ≤ s.x) := by
  have side r (hr : r ∈ runs) := one_side (no_spanning hm valid up down hr)
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at center
  have next := List.all_eq_true.mp center.1.2
  have ordered r (hr : r ∈ runs) := List.all_eq_true.mp (ordered_of_check valid) r hr
  have adjacent (p : Run × Run) (hp : p ∈ runs.zip runs.tail) :
      (onLeft s.x p.1 ↔ onLeft s.x p.2) ∧ (onRight s.x p.1 ↔ onRight s.x p.2) := by
    have conn := next p hp
    simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at conn
    obtain ⟨h₁, h₂⟩ := List.of_mem_zip hp
    have h₂' := List.mem_of_mem_tail h₂
    exact same_side conn.1.1 conn.1.2
      (p.1.start_ne_finish (ordered _ h₁)) (p.2.start_ne_finish (ordered _ h₂'))
      (side _ h₁) (side _ h₂')
  rcases all_same_side side adjacent with left | right
  · right
    intro t ht
    obtain ⟨r, hr, start | finish⟩ := station_endpoint ht
    · exact start ▸ (left r hr).1
    · exact finish ▸ (left r hr).2
  · left
    intro t ht
    obtain ⟨r, hr, start | finish⟩ := station_endpoint ht
    · exact start ▸ (right r hr).1
    · exact finish ▸ (right r hr).2

/-- The runs incident to a station. -/
def Incident (s : Site) (r : Run) : Prop :=
  match s with
  | .start a | .finish a => r = a
  | .turn a b => r = a ∨ r = b

theorem Incident.height_bounds {s : Site} {r : Run} (inc : s.Incident r) :
    s.low ≤ r.height ∧ r.height ≤ s.high := by
  cases s with
  | start a => rcases inc with rfl; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | finish a => rcases inc with rfl; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | turn a b =>
    rcases inc with rfl | rfl
    · exact ⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩
    · exact ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩

private theorem finish_in_after {a r : Run} {tail : List Run} (hm : r ∈ a :: tail) :
    ∃ s ∈ after a tail, s.x = r.finish ∧ s.Incident r := by
  induction tail generalizing a with
  | nil =>
    have eq : r = a := by simpa using hm
    subst r
    exact ⟨.finish a, by simp [after], rfl, rfl⟩
  | cons b rest ih =>
    rcases List.mem_cons.mp hm with rfl | mem
    · exact ⟨.turn r b, by simp [after], rfl, Or.inl rfl⟩
    · obtain ⟨s, sm, sx, inc⟩ := ih mem
      exact ⟨s, List.mem_cons_of_mem _ sm, sx, inc⟩

private theorem start_in_after {a r : Run} {tail : List Run} (hm : r ∈ tail)
    (joinsAt : ∀ p ∈ (a :: tail).zip tail, p.1.finish = p.2.start) :
    ∃ s ∈ after a tail, s.x = r.start ∧ s.Incident r := by
  induction tail generalizing a with
  | nil => simp at hm
  | cons b rest ih =>
    rcases List.mem_cons.mp hm with rfl | mem
    · exact ⟨.turn a r, by simp [after], joinsAt _ List.mem_cons_self, Or.inr rfl⟩
    · obtain ⟨s, sm, sx, inc⟩ := ih mem (fun p hp => joinsAt p (List.mem_cons_of_mem _ hp))
      exact ⟨s, List.mem_cons_of_mem _ sm, sx, inc⟩

theorem endpoint_sites {runs : List Run} {r : Run} (hm : r ∈ runs)
    (valid : check runs = true) :
    (∃ s ∈ ofRuns runs, s.x = r.start ∧ s.Incident r) ∧
    (∃ s ∈ ofRuns runs, s.x = r.finish ∧ s.Incident r) := by
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at center
  have next := List.all_eq_true.mp center.1.2
  cases runs with
  | nil => simp at hm
  | cons a tail =>
    constructor
    · rcases List.mem_cons.mp hm with rfl | mem
      · exact ⟨.start r, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨s, sm, sx, inc⟩ :=
          start_in_after (a := a) mem (fun p hp => by
            have joined := next p hp
            simp only [joins, Bool.and_eq_true, beq_iff_eq] at joined
            exact joined.1.1)
        exact ⟨s, List.mem_cons_of_mem _ sm, sx, inc⟩
    · obtain ⟨s, sm, sx, inc⟩ := finish_in_after hm
      exact ⟨s, List.mem_cons_of_mem _ sm, sx, inc⟩

private theorem same_abscissa {ss : List Site} (nd : (ss.map x).Nodup)
    {s t : Site} (hs : s ∈ ss) (ht : t ∈ ss) (eq : s.x = t.x) : s = t := by
  induction ss with
  | nil => simp at hs
  | cons a ss ih =>
    obtain ⟨notTail, ndTail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hs with hsa | hs <;> rcases List.mem_cons.mp ht with hta | ht
    · exact hsa.trans hta.symm
    · exact False.elim (notTail (by rw [← hsa, eq]; exact List.mem_map_of_mem ht))
    · exact False.elim (notTail (by rw [← hta, ← eq]; exact List.mem_map_of_mem hs))
    · exact ih ndTail hs ht

theorem eq_of_x_eq {runs : List Run} (valid : check runs = true) {s t : Site}
    (hs : s ∈ ofRuns runs) (ht : t ∈ ofRuns runs) (eq : s.x = t.x) : s = t := by
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [simpleCenterline, Bool.and_eq_true, decide_eq_true_eq, ← abscissas] at center
  exact same_abscissa center.1.1.2 hs ht eq

private theorem extreme_incident {runs : List Run} {s : Site} (hm : s ∈ ofRuns runs)
    (valid : check runs = true)
    (extreme : (∀ t ∈ ofRuns runs, s.x ≤ t.x) ∨ (∀ t ∈ ofRuns runs, t.x ≤ s.x))
    {r : Run} (hr : r ∈ runs) (covers : r.covers s.x = true) :
    s.Incident r := by
  obtain ⟨⟨a, ma, ea, ia⟩, ⟨b, mb, eb, ib⟩⟩ := endpoint_sites hr valid
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [simpleCenterline, Bool.and_eq_true, decide_eq_true_eq, ← abscissas] at center
  have nd := center.1.1.2
  have ⟨coversL, coversR⟩ := Bool.and_eq_true_iff.mp covers
  have lo : min r.start r.finish ≤ s.x := of_decide_eq_true coversL
  have hi : s.x ≤ max r.start r.finish := of_decide_eq_true coversR
  rw [Nat.min_def] at lo
  rw [Nat.max_def] at hi
  have xEq : s.x = a.x ∨ s.x = b.x := by
    rcases extreme with lower | upper
    · have lo₁ := lower a ma
      have lo₂ := lower b mb
      rw [ea] at lo₁
      rw [eb] at lo₂
      rw [ea, eb]
      by_cases h : r.start ≤ r.finish <;> simp [h] at lo hi <;> omega
    · have hi₁ := upper a ma
      have hi₂ := upper b mb
      rw [ea] at hi₁
      rw [eb] at hi₂
      rw [ea, eb]
      by_cases h : r.start ≤ r.finish <;> simp [h] at lo hi <;> omega
  exact xEq.elim (fun eq => (same_abscissa nd hm ma eq).symm ▸ ia)
    (fun eq => (same_abscissa nd hm mb eq).symm ▸ ib)

/-- Under the centerline invariants, both contacts go to infinity exactly at
the two extremal stations. -/
theorem unbounded_iff_extreme {runs : List Run} {s : Site} (hm : s ∈ ofRuns runs)
    (valid : check runs = true) :
    (s.above runs = none ∧ s.below runs = none) ↔
      (∀ t ∈ ofRuns runs, s.x ≤ t.x) ∨ (∀ t ∈ ofRuns runs, t.x ≤ s.x) := by
  refine ⟨fun h => extreme_of_unbounded hm valid h.1 h.2, fun extreme => ?_⟩
  exact s.unbounded_of_incident runs (fun _ hr covers =>
    (extreme_incident hm valid extreme hr covers).height_bounds)

end Site
end MapFolding.RayDiagram
