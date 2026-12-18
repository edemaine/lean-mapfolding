import MapFolding.GluingSearch
import MapFolding.VerticalContact

/-! Read a finite gluing candidate from a station of a ray diagram.
Candidate indices count letters of the centerline word, rather than
geometric coordinates. An unbounded contact gives the infinity code. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Word indices of the turn and endpoint stations after the start. -/
private def indexedAfter (r : Run) (offset : Nat) : List Run → List (Site × Nat)
  | [] => [(.finish r, offset + r.marks.length + 1)]
  | s :: rest =>
    let next := offset + r.marks.length + 1
    (.turn r s, next) :: indexedAfter s next rest

def indexedSites : List Run → List (Site × Nat)
  | [] => []
  | r :: rest => (.start r, 0) :: indexedAfter r 0 rest

/-- Keep only the turn stations, with their original word indices. -/
def indexedTurns (runs : List Run) : List (Site × Nat) :=
  (indexedSites runs).filter fun p => match p.1 with
    | .turn .. => true
    | _ => false

theorem indexedTurns_length (runs : List Run) : (indexedTurns runs).length = runs.length - 1 := by
  have count (r : Run) (rest : List Run) (i : Nat) :
      ((indexedAfter r i rest).filter (fun p => match p.1 with
        | .turn .. => true
        | _ => false)).length = rest.length := by
    induction rest generalizing r i with
    | nil => simp [indexedAfter]
    | cons next rest ih => simp [indexedAfter, ih]
  cases runs with
  | nil => simp [indexedTurns, indexedSites]
  | cons r rest => simp [indexedTurns, indexedSites, count]

theorem mem_indexedTurns {runs : List Run} {p : Site × Nat} :
    p ∈ indexedTurns runs ↔ p ∈ indexedSites runs ∧ ∃ a b, p.1 = .turn a b := by
  obtain ⟨s, i⟩ := p
  cases s <;> simp [indexedTurns]

theorem indexedSites_length {runs : List Run} (nonempty : runs ≠ []) :
    (indexedSites runs).length = runs.length + 1 := by
  have count (r : Run) (rest : List Run) (i : Nat) : (indexedAfter r i rest).length = rest.length + 1 := by
    induction rest generalizing r i with
    | nil => simp [indexedAfter]
    | cons next rest ih => simp [indexedAfter, ih]
  cases runs with
  | nil => contradiction
  | cons r rest => simp [indexedSites, count]

/-- The number of word letters before a run when the given runs precede it. -/
def runOffset : List Run → Nat
  | [] => 0
  | r :: rs => r.marks.length + 1 + runOffset rs

private theorem indexedAfter_shape {r : Run} {rs : List Run} {offset i : Nat} {s : Site}
    (mem : (s, i) ∈ indexedAfter r offset rs) :
    match s with
    | .start _ => False
    | .turn a b => ∃ pre post, r :: rs = pre ++ a :: b :: post ∧
        i = offset + runOffset pre + a.marks.length + 1
    | .finish a => ∃ pre, r :: rs = pre ++ [a] ∧ i = offset + runOffset pre + a.marks.length + 1 := by
  induction rs generalizing r offset with
  | nil =>
    have eq : (s, i) = (.finish r, offset + r.marks.length + 1) := by
      simpa [indexedAfter] using mem
    cases eq
    exact ⟨[], rfl, by simp [runOffset]⟩
  | cons next rest ih =>
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact ⟨[], rest, rfl, by simp [runOffset]⟩
    · have shape := ih later
      cases s with
      | start a => exact shape
      | turn a b =>
        obtain ⟨pre, post, eq, index⟩ := shape
        exact ⟨r :: pre, post, congrArg (List.cons r) eq, by simp [runOffset, index, Nat.add_assoc]⟩
      | finish a =>
        obtain ⟨pre, eq, index⟩ := shape
        exact ⟨r :: pre, congrArg (List.cons r) eq, by simp [runOffset, index, Nat.add_assoc]⟩

/-- Recover the adjacent run or runs of a station, and the station's exact
position in the compass word. -/
theorem indexedSites_shape {runs : List Run} {s : Site} {i : Nat}
    (mem : (s, i) ∈ indexedSites runs) :
    match s with
    | .start a => (∃ rest, runs = a :: rest) ∧ i = 0
    | .turn a b => ∃ pre post, runs = pre ++ a :: b :: post ∧
        i = runOffset pre + a.marks.length + 1
    | .finish a => ∃ pre, runs = pre ++ [a] ∧ i = runOffset pre + a.marks.length + 1 := by
  cases runs with
  | nil => simp [indexedSites] at mem
  | cons r rest =>
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact ⟨⟨rest, rfl⟩, rfl⟩
    · have shape := indexedAfter_shape later
      cases s <;> simp at shape ⊢ <;> exact shape

theorem indexedSites_sites (runs : List Run) :
    (indexedSites runs).map Prod.fst = Site.ofRuns runs := by
  have afterEq (r : Run) (tail : List Run) (i : Nat) :
      (indexedAfter r i tail).map Prod.fst = Site.after r tail := by
    induction tail generalizing r i with
    | nil => rfl
    | cons s tail ih => simp [indexedAfter, Site.after, ih]
  cases runs with
  | nil => rfl
  | cons r rest => simp [indexedSites, Site.ofRuns, afterEq]

private theorem after_bound {r : Run} {tail : List Run} {offset : Nat} {s : Site} {i : Nat}
    (hm : (s, i) ∈ indexedAfter r offset tail) :
    i ≤ offset + (word (r :: tail)).length + 1 := by
  induction tail generalizing offset r with
  | nil => simp [indexedAfter, word] at hm ⊢; omega
  | cons b tail ih =>
    simp only [indexedAfter, List.mem_cons] at hm
    rcases hm with eq | later
    · have idx := congrArg Prod.snd eq
      simp only [word, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · have bound := ih later
      simp only [word, List.length_append, List.length_map, List.length_cons, List.length_nil] at bound ⊢
      omega

theorem indexedSites_bound {runs : List Run} {s : Site} {i : Nat}
    (hm : (s, i) ∈ indexedSites runs) : i ≤ (word runs).length + 1 := by
  cases runs with
  | nil => simp [indexedSites] at hm
  | cons r rest =>
    rcases List.mem_cons.mp hm with eq | later
    · have idx := congrArg Prod.snd eq
      simp at idx
      omega
    · simpa using after_bound later

theorem indexedSites_length_bound (runs : List Run) :
    (indexedSites runs).length ≤ (word runs).length + 2 := by
  have after (r : Run) (rest : List Run) (offset : Nat) :
      (indexedAfter r offset rest).length ≤ (word (r :: rest)).length + 1 := by
    induction rest generalizing r offset with
    | nil => simp [indexedAfter, word]
    | cons next rest ih =>
      have h := ih next (offset + r.marks.length + 1)
      simp only [indexedAfter, word, List.length_cons, List.length_append, List.length_map,
        List.length_nil] at h ⊢
      omega
  cases runs with
  | nil => simp [indexedSites]
  | cons r rest =>
    have h := after r rest 0
    simp only [indexedSites, List.length_cons]
    omega

private theorem indexedAfter_position {r : Run} {rest : List Run} {offset : Nat}
    {s : Site} {i : Nat} (mem : (s, i) ∈ indexedAfter r offset rest) :
    offset < i ∧ (i = offset + (word (r :: rest)).length + 1 ∨
      (word (r :: rest))[i - offset - 1]? = some .east ∨
      (word (r :: rest))[i - offset - 1]? = some .west) := by
  induction rest generalizing r offset with
  | nil =>
    simp [indexedAfter, word] at mem ⊢
    omega
  | cons next rest ih =>
    rcases List.mem_cons.mp mem with eq | later
    · have hi := congrArg Prod.snd eq
      change i = offset + r.marks.length + 1 at hi
      subst i
      refine ⟨by omega, Or.inr ?_⟩
      have idx : offset + r.marks.length + 1 - offset - 1 = r.marks.length := by omega
      rw [idx]
      simp only [word, List.getElem?_append, List.length_map]
      simp
      omega
    · obtain ⟨greater, last | east | west⟩ := ih later
      · refine ⟨by omega, Or.inl ?_⟩
        simp only [word, List.length_append, List.length_map, List.length_cons, List.length_nil] at last ⊢
        omega
      · refine ⟨by omega, Or.inr (Or.inl ?_)⟩
        change (r.marks.map _ ++ [if r.height > next.height then Junction.east else .west] ++
          word (next :: rest))[i - offset - 1]? = some .east
        rw [List.getElem?_append_right (by simp; omega)]
        simpa [List.length_append, List.length_map,
          show i - offset - 1 - (r.marks.length + 1) = i - (offset + r.marks.length + 1) - 1 by omega]
          using east
      · refine ⟨by omega, Or.inr (Or.inr ?_)⟩
        change (r.marks.map _ ++ [if r.height > next.height then Junction.east else .west] ++
          word (next :: rest))[i - offset - 1]? = some .west
        rw [List.getElem?_append_right (by simp; omega)]
        simpa [List.length_append, List.length_map,
          show i - offset - 1 - (r.marks.length + 1) = i - (offset + r.marks.length + 1) - 1 by omega]
          using west

theorem indexedSites_isStation (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    GluingCandidate.IsStation (word runs) ⟨p.val.2, Nat.lt_succ_of_le (indexedSites_bound p.property)⟩ := by
  rcases p with ⟨⟨s, i⟩, mem⟩
  cases runs with
  | nil => simp [indexedSites] at mem
  | cons r rest =>
    rcases List.mem_cons.mp mem with eq | later
    · exact Or.inl (Fin.ext (congrArg Prod.snd eq))
    · exact Or.inr (by simpa using (indexedAfter_position later).2)

private theorem indexedSites_indices_nodup (runs : List Run) : ((indexedSites runs).map Prod.snd).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  suffices inc : (indexedSites runs).Pairwise fun a b => a.2 < b.2 from
    inc.imp (fun lt => Nat.ne_of_lt lt)
  have after (r : Run) (rest : List Run) (offset : Nat) :
      (indexedAfter r offset rest).Pairwise fun a b => a.2 < b.2 := by
    induction rest generalizing r offset with
    | nil => simp [indexedAfter]
    | cons next rest ih =>
      refine List.pairwise_cons.mpr ⟨?_, ih next _⟩
      rintro ⟨s, i⟩ mem
      exact (indexedAfter_position mem).1
  cases runs with
  | nil => exact .nil
  | cons r rest =>
    refine List.pairwise_cons.mpr ⟨?_, after r rest 0⟩
    rintro ⟨s, i⟩ mem
    exact (indexedAfter_position mem).1

theorem indexedSites_nodup (runs : List Run) : (indexedSites runs).Nodup :=
  (indexedSites_indices_nodup runs).of_map

theorem indexedTurns_nodup (runs : List Run) : (indexedTurns runs).Nodup :=
  (indexedSites_nodup runs).filter _

private theorem indexedSites_abscissas_nodup {runs : List Run} (valid : check runs = true) :
    ((indexedSites runs).map (fun p => p.1.x)).Nodup := by
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [simpleCenterline, Bool.and_eq_true, decide_eq_true_eq] at center
  rw [← Site.abscissas, ← indexedSites_sites, List.map_map] at center
  exact center.1.1.2

private theorem eq_of_nodup_map {α β : Type} {items : List α} {f : α → β}
    (nodup : (items.map f).Nodup) {a b : α} (ha : a ∈ items) (hb : b ∈ items)
    (same : f a = f b) : a = b := by
  induction items with
  | nil => simp at ha
  | cons c items ih =>
    obtain ⟨outside, rest⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp ha with hac | haTail
    · rcases List.mem_cons.mp hb with hbc | hbTail
      · exact hac.trans hbc.symm
      · exact (outside (by rw [← hac, same]; exact List.mem_map_of_mem hbTail)).elim
    · rcases List.mem_cons.mp hb with hbc | hbTail
      · exact (outside (by rw [← hbc, ← same]; exact List.mem_map_of_mem haTail)).elim
      · exact ih rest haTail hbTail

/-- The abscissa identifies an indexed station of a valid diagram. -/
theorem indexedSite_x_injective {runs : List Run} (valid : check runs = true) :
    Function.Injective (fun p : {p // p ∈ indexedSites runs} => p.val.1.x) := by
  intro p q eq
  exact Subtype.ext (eq_of_nodup_map (indexedSites_abscissas_nodup valid) p.property q.property eq)

/-- Rank the distinct station abscissas from left to right. Counting ranks
uses only the order of the coordinates of the stations. -/
def stationRank (runs : List Run) (x : Nat) : Nat :=
  (indexedSites runs).countP (fun p => p.1.x < x)

theorem stationRank_bound {runs : List Run} {p : Site × Nat} (mem : p ∈ indexedSites runs) :
    stationRank runs p.1.x < (word runs).length + 2 := by
  rw [stationRank, List.countP_eq_length_filter]
  have smaller : ((indexedSites runs).filter (fun q => decide (q.1.x < p.1.x))).length <
      (indexedSites runs).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p, mem, by simp⟩
  exact Nat.lt_of_lt_of_le smaller (indexedSites_length_bound runs)

theorem stationRank_lt_of_lt {runs : List Run} {p q : Site × Nat}
    (mem : p ∈ indexedSites runs) (lt : p.1.x < q.1.x) :
    stationRank runs p.1.x < stationRank runs q.1.x := by
  let earlier := fun r : Site × Nat => decide (r.1.x < p.1.x)
  let later := fun r : Site × Nat => decide (r.1.x < q.1.x)
  have sub : ((indexedSites runs).filter later).filter earlier = (indexedSites runs).filter earlier := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    by_cases h : r.1.x < p.1.x
    · simp [earlier, later, h, Nat.lt_trans h lt]
    · simp [earlier, later, h]
  have smaller : (((indexedSites runs).filter later).filter earlier).length <
      ((indexedSites runs).filter later).length :=
    List.length_filter_lt_length_iff_exists.mpr
      ⟨p, List.mem_filter.mpr ⟨mem, decide_eq_true lt⟩, by simp [earlier]⟩
  rw [sub] at smaller
  simpa [stationRank, List.countP_eq_length_filter, earlier, later] using smaller

theorem stationRank_lt_iff {runs : List Run} {p q : Site × Nat}
    (hp : p ∈ indexedSites runs) (hq : q ∈ indexedSites runs) :
    stationRank runs p.1.x < stationRank runs q.1.x ↔ p.1.x < q.1.x := by
  refine ⟨fun rank => ?_, stationRank_lt_of_lt hp⟩
  rcases Nat.lt_trichotomy p.1.x q.1.x with lt | eq | gt
  · exact lt
  · rw [eq] at rank
    omega
  · have reversed := stationRank_lt_of_lt hq gt
    omega

theorem stationRank_zero_iff (runs : List Run) (x : Nat) :
    stationRank runs x = 0 ↔ ∀ s ∈ Site.ofRuns runs, x ≤ s.x := by
  rw [stationRank, List.countP_eq_length_filter, List.length_eq_zero_iff,
    ← indexedSites_sites]
  constructor
  · intro empty s mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    by_contra! h
    have hit : p ∈ (indexedSites runs).filter (fun q => decide (q.1.x < x)) :=
      List.mem_filter.mpr ⟨hp, decide_eq_true h⟩
    rw [empty] at hit
    exact List.not_mem_nil hit
  · intro left
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨mem, hit⟩ := List.mem_filter.mp hp
    have le := left p.1 (List.mem_map_of_mem mem)
    exact Nat.not_lt_of_ge le (of_decide_eq_true hit)

theorem exists_leftmost_site {runs : List Run} (valid : check runs = true) :
    ∃ p : {p // p ∈ indexedSites runs}, stationRank runs p.val.1.x = 0 := by
  have existsLeast (stations : List Site) (ha : stations ≠ []) :
      ∃ a ∈ stations, ∀ b ∈ stations, a.x ≤ b.x := by
    induction stations with
    | nil => contradiction
    | cons a stations ih =>
      by_cases empty : stations = []
      · subst stations
        exact ⟨a, by simp, by simp⟩
      · obtain ⟨m, mem, least⟩ := ih empty
        by_cases first : a.x ≤ m.x
        · refine ⟨a, by simp, ?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Nat.le_refl _
          · exact Nat.le_trans first (least b hb)
        · refine ⟨m, List.mem_cons_of_mem _ mem, ?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact least b hb
  have nonempty : Site.ofRuns runs ≠ [] := by
    cases runs with
    | nil => simp [check, simpleCenterline] at valid
    | cons r rest => simp [Site.ofRuns]
  obtain ⟨a, mem, least⟩ := existsLeast (Site.ofRuns runs) nonempty
  rw [← indexedSites_sites] at mem
  obtain ⟨p, hp, same⟩ := List.mem_map.mp mem
  exact ⟨⟨p, hp⟩, (stationRank_zero_iff runs p.1.x).mpr (same.symm ▸ least)⟩

/-- Whether a marker comes before a contact in traversal order on the run. -/
def Run.beforeContact (r : Run) (x : Nat) (m : Mark) : Bool :=
  if r.forward then m.1 < x else x < m.1

/-- Count rays before the contact in traversal order on its run. -/
def Run.gapOnRun (r : Run) (x : Nat) : Nat := r.marks.countP (r.beforeContact x)

theorem Run.gapOnRun_start (r : Run) (ordered : r.wellOrdered = true) : r.gapOnRun r.start = 0 := by
  rw [Run.gapOnRun, List.countP_eq_length_filter]
  have empty : r.marks.filter (r.beforeContact r.start) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m mem hit
    have inside := r.mark_inside ordered mem
    cases f : r.forward
    · have le : r.finish ≤ r.start := by simpa [Run.forward] using f
      simp [Run.beforeContact, f, Run.right, Nat.max_eq_left le] at hit inside
      omega
    · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using f)
      simp [Run.beforeContact, f, Run.left, Nat.min_eq_left le] at hit inside
      omega
  simp [empty]

theorem Run.gapOnRun_finish (r : Run) (ordered : r.wellOrdered = true) :
    r.gapOnRun r.finish = r.marks.length := by
  rw [Run.gapOnRun, List.countP_eq_length_filter]
  have full : r.marks.filter (r.beforeContact r.finish) = r.marks := by
    apply List.filter_eq_self.mpr
    intro m mem
    have inside := r.mark_inside ordered mem
    cases f : r.forward
    · have le : r.finish ≤ r.start := by simpa [Run.forward] using f
      simpa [Run.beforeContact, f, Run.left, Nat.min_eq_right le] using inside.1
    · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using f)
      simpa [Run.beforeContact, f, Run.right, Nat.max_eq_right le] using inside.2
  rw [full]

/-- The gap in the centerline word containing a contact on the specified run. -/
def gapIndex (target : Run) (x : Nat) : List Run → Option Nat
  | [] => none
  | r :: rest =>
    if r = target then some (r.gapOnRun x)
    else (gapIndex target x rest).map (fun i => r.marks.length + 1 + i)

theorem gapIndex_exists {runs : List Run} {r : Run} (hm : r ∈ runs) (x : Nat) :
    ∃ i, gapIndex r x runs = some i := by
  induction runs with
  | nil => simp at hm
  | cons a rs ih =>
    by_cases eq : a = r
    · exact ⟨a.gapOnRun x, by simp [gapIndex, eq]⟩
    · obtain ⟨i, hi⟩ := ih ((List.mem_cons.mp hm).resolve_left (Ne.symm eq))
      exact ⟨a.marks.length + 1 + i, by simp [gapIndex, eq, hi]⟩

theorem gapIndex_bound {runs : List Run} {r : Run} {x i : Nat}
    (h : gapIndex r x runs = some i) : i ≤ (word runs).length := by
  induction runs generalizing i with
  | nil => simp [gapIndex] at h
  | cons a rs ih =>
    by_cases eq : a = r
    · have idx : a.gapOnRun x = i := by simpa [gapIndex, eq] using h
      have count : a.gapOnRun x ≤ a.marks.length := List.countP_le_length
      simp only [word, List.length_append, List.length_map]
      omega
    · cases rs with
      | nil => simp [gapIndex, eq] at h
      | cons b rs =>
        cases found : gapIndex r x (b :: rs) with
        | none => rw [gapIndex, ite_eq_right eq, found] at h; contradiction
        | some j =>
          have bound := ih found
          have idx : a.marks.length + 1 + j = i := by
            rw [gapIndex, ite_eq_right eq, found] at h
            exact Option.some.inj h
          simp only [word, List.length_append, List.length_map, List.length_cons, List.length_nil] at bound ⊢
          omega

/-- An encoded gap belongs to at most one run, even when the contacts
being encoded were taken at different horizontal coordinates. -/
theorem gapIndex_run_eq {runs : List Run} {a b : Run} {x y i : Nat}
    (ha : gapIndex a x runs = some i) (hb : gapIndex b y runs = some i) : a = b := by
  induction runs generalizing i with
  | nil => simp [gapIndex] at ha
  | cons r rest ih =>
    by_cases h₁ : r = a <;> by_cases h₂ : r = b
    · exact h₁.symm.trans h₂
    · rw [gapIndex, ite_eq_left h₁] at ha
      rw [gapIndex, ite_eq_right h₂] at hb
      cases eq : gapIndex b y rest with
      | none => simp [eq] at hb
      | some j =>
        have bound : r.gapOnRun x ≤ r.marks.length := List.countP_le_length
        simp [eq] at hb
        injection ha with ha
        omega
    · rw [gapIndex, ite_eq_right h₁] at ha
      rw [gapIndex, ite_eq_left h₂] at hb
      cases eq : gapIndex a x rest with
      | none => simp [eq] at ha
      | some j =>
        have bound : r.gapOnRun y ≤ r.marks.length := List.countP_le_length
        simp [eq] at ha
        injection hb with hb
        omega
    · rw [gapIndex, ite_eq_right h₁] at ha
      rw [gapIndex, ite_eq_right h₂] at hb
      cases ea : gapIndex a x rest <;> simp [ea] at ha
      cases eb : gapIndex b y rest <;> simp [eb] at hb
      rename_i j k
      have same : j = k := by omega
      exact ih ea (same ▸ eb)

private theorem balanceWhere_bounds (p : Mark → Bool) (marks : List Mark) :
    -(marks.length : Int) ≤ balanceWhere p marks ∧
      balanceWhere p marks ≤ marks.length := by
  induction marks with
  | nil => simp [balanceWhere, balance]
  | cons mark ms ih =>
    cases h : p mark with
    | false => simp [balanceWhere, h] at ih ⊢; omega
    | true =>
      have turn : -(1 : Int) ≤ mark.2.turn ∧ mark.2.turn ≤ 1 := by cases mark.2 <;> decide
      simp only [balanceWhere, List.filter_cons, h, ↓reduceIte, List.map_cons, balance,
        List.length_cons, Int.natCast_add] at ih ⊢
      omega

private def markCount (runs : List Run) : Nat := (runs.map fun r => r.marks.length).sum

private theorem markCount_le_word (runs : List Run) : markCount runs ≤ (word runs).length := by
  induction runs with
  | nil => simp [markCount, word]
  | cons r rs ih =>
    simp only [markCount, word, List.map_cons, List.sum_cons, List.length_append,
      List.length_map] at ih ⊢
    omega

theorem visibleBalance_bounds (runs : List Run) (r : Run) (a b : Nat) :
    -((word runs).length : Int) ≤ visibleBalance runs r a b ∧
      visibleBalance runs r a b ≤ (word runs).length := by
  let weight (low : Run) :=
    balanceWhere (fun (x, _) => a < x && x < b && visible runs low r x) low.marks
  have bound (rs : List Run) :
      -(markCount rs : Int) ≤ (rs.map weight).sum ∧ (rs.map weight).sum ≤ markCount rs := by
    induction rs with
    | nil => simp [markCount]
    | cons low rs ih =>
      have here := balanceWhere_bounds
        (fun (x, _) => a < x && x < b && visible runs low r x) low.marks
      change -(low.marks.length : Int) ≤ weight low ∧ weight low ≤ low.marks.length at here
      simp only [markCount, List.map_cons, List.sum_cons, Int.natCast_add] at ih ⊢
      omega
  have total := bound runs
  have w := markCount_le_word runs
  change -((word runs).length : Int) ≤ (runs.map weight).sum ∧
    (runs.map weight).sum ≤ (word runs).length
  omega


private def contactCode (runs : List Run) (x : Nat) (contact : Option Run) :
    Fin ((word runs).length + 2) :=
  match contact with
  | none => Fin.last ((word runs).length + 1)
  | some r =>
    match h : gapIndex r x runs with
    | none => Fin.last ((word runs).length + 1)
    | some i => ⟨i, Nat.lt_of_le_of_lt (gapIndex_bound h) (by omega)⟩

private theorem contactCode_val {runs : List Run} {x : Nat} {r : Run} {i : Nat}
    (h : gapIndex r x runs = some i) : (contactCode runs x (some r)).val = i := by
  simp only [contactCode]
  split
  · rename_i eq
    rw [h] at eq
    contradiction
  · rename_i j eq
    exact Option.some.inj (eq.symm.trans h)

/-- The left boundary of the marker gap containing the contact. -/
def Run.gapStart (r : Run) (x : Nat) : Nat :=
  r.marks.foldl (fun left m => if m.1 < x then max left m.1 else left) r.left

/-- The signed turn count visible to the upper gap to the left of the cut.
With no upper contact there is no upper gap to balance. -/
def Site.cutBalance (s : Site) (runs : List Run) : Int :=
  match s.above runs with
  | none => 0
  | some top => visibleBalance runs top (top.gapStart s.x) s.x

theorem Site.cutBalance_bounds (s : Site) (runs : List Run) :
    -((word runs).length : Int) ≤ s.cutBalance runs ∧
      s.cutBalance runs ≤ (word runs).length := by
  unfold Site.cutBalance
  cases s.above runs with
  | none => simp
  | some r => exact visibleBalance_bounds _ _ _ _

private def encodeOffset {n : Nat} (z : Int) (h : -(n : Int) ≤ z ∧ z ≤ n) :
    Fin (2 * n + 1) :=
  ⟨(z + n).toNat, by omega⟩

private theorem offset_roundtrip {n : Nat} (z : Int) (h : -(n : Int) ≤ z ∧ z ≤ n) :
    ((encodeOffset z h).val : Int) - n = z := by
  change ((z + (n : Int)).toNat : Int) - n = z
  omega

/-- Extract a bounded candidate code from an indexed station of a ray
diagram. The same shape of code is used at finite and infinite contacts. -/
def encodeSite (runs : List Run) (atSite : {p // p ∈ indexedSites runs}) :
    GluingCandidate (word runs).length :=
  let s := atSite.val.1
  let i := atSite.val.2
  have hmem : (s, i) ∈ indexedSites runs := atSite.property
  ⟨⟨i, Nat.lt_succ_of_le (indexedSites_bound hmem)⟩,
    contactCode runs s.x (s.above runs), contactCode runs s.x (s.below runs),
    encodeOffset (s.cutBalance runs) (s.cutBalance_bounds runs)⟩

@[simp] theorem encodeSite_station (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    (encodeSite runs p).station.val = p.val.2 := rfl

theorem encodeSite_station_injective (runs : List Run) :
    Function.Injective (fun p : {p // p ∈ indexedSites runs} => (encodeSite runs p).station) := by
  intro p q same
  exact Subtype.ext (eq_of_nodup_map (indexedSites_indices_nodup runs)
    p.property q.property (congrArg Fin.val same))

@[simp] theorem encodeSite_difference (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    (encodeSite runs p).difference = p.val.1.cutBalance runs :=
  offset_roundtrip _ (p.val.1.cutBalance_bounds runs)

private theorem contactCode_gap (runs : List Run) (x : Nat) (contact : Option Run)
    (mem : ∀ r, contact = some r → r ∈ runs) :
    (if (contactCode runs x contact).val < (word runs).length + 1 then
      some (contactCode runs x contact).val else none) =
        contact.bind (fun r => gapIndex r x runs) := by
  cases contact with
  | none => simp [contactCode]
  | some r =>
    obtain ⟨i, h⟩ := gapIndex_exists (mem r rfl) x
    simp [contactCode_val h, Nat.lt_succ_of_le (gapIndex_bound h), h]

/-- Decoding the upper contact of the candidate gives the gap of the
nearest upper run, or infinity if there is no upper run. -/
theorem encodeSite_topGap (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    (encodeSite runs p).topGap.map Fin.val =
      (p.val.1.above runs).bind (fun r => gapIndex r p.val.1.x runs) := by
  have spec := p.val.1.above_spec runs
  have mem r (h : p.val.1.above runs = some r) : r ∈ runs := by rw [h] at spec; exact spec.1
  have h := contactCode_gap runs p.val.1.x (p.val.1.above runs) mem
  rw [GluingCandidate.topGap_val]
  exact h

/-- Decoding the lower contact gives the corresponding nearest lower gap. -/
theorem encodeSite_bottomGap (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    (encodeSite runs p).bottomGap.map Fin.val =
      (p.val.1.below runs).bind (fun r => gapIndex r p.val.1.x runs) := by
  have spec := p.val.1.below_spec runs
  have mem r (h : p.val.1.below runs = some r) : r ∈ runs := by rw [h] at spec; exact spec.1
  have h := contactCode_gap runs p.val.1.x (p.val.1.below runs) mem
  rw [GluingCandidate.bottomGap_val]
  exact h

theorem encodeSite_gaps_distinct (runs : List Run) (p : {p // p ∈ indexedSites runs})
    {t b : Fin ((word runs).length + 1)}
    (top : (encodeSite runs p).topGap = some t) (bottom : (encodeSite runs p).bottomGap = some b) :
    t ≠ b := by
  intro eq
  subst b
  let s := p.val.1
  have ht := encodeSite_topGap runs p
  have hb := encodeSite_bottomGap runs p
  change _ = (s.above runs).bind _ at ht
  change _ = (s.below runs).bind _ at hb
  rw [top] at ht
  rw [bottom] at hb
  cases above : s.above runs with
  | none => simp [above] at ht
  | some a =>
    cases below : s.below runs with
    | none => simp [below] at hb
    | some b =>
      simp only [above, below, Option.map_some, Option.bind_some] at ht hb
      have same := gapIndex_run_eq ht.symm hb.symm
      have up := s.above_spec runs
      have down := s.below_spec runs
      rw [above] at up
      rw [below] at down
      have lowHigh : s.low ≤ s.high := by cases s <;> simp [Site.low, Site.high]
      have hi := up.2.1
      have lo := down.2.1
      rw [same] at hi
      omega

/-- Whether the part of the upper gap preceding the contact is fully covered.
The value at infinity has no upper run and is ignored by the strip oracle. -/
def Site.cutCovered (s : Site) (runs : List Run) : Bool :=
  match s.above runs with
  | none => true
  | some r => constrained runs r (r.gapStart s.x) s.x

/-- Extract the candidate with the coverage datum needed at its upper contact. -/
def encodeSiteState (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    GluingCandidate.CandidateState (word runs).length :=
  ⟨encodeSite runs p, p.val.1.cutCovered runs⟩

/-- Use horizontal ranks for contacts on the exterior boundary. -/
def encodeExteriorSite (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    GluingCandidate.ExteriorCandidate (word runs).length :=
  .ofGluing (encodeSite runs p) ⟨stationRank runs p.val.1.x, stationRank_bound p.property⟩

@[simp] theorem encodeExteriorSite_gluing (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    (encodeExteriorSite runs p).gluing = encodeSite runs p := by
  simp [encodeExteriorSite]

theorem encodeExteriorSite_rank (runs : List Run) (p : {p // p ∈ indexedSites runs}) :
    (encodeExteriorSite runs p).rank? =
      if (p.val.1.above runs).isNone || (p.val.1.below runs).isNone then
        some (stationRank runs p.val.1.x) else none := by
  rw [encodeExteriorSite, GluingCandidate.ExteriorCandidate.ofGluing_rank]
  have top := encodeSite_topGap runs p
  have bottom := encodeSite_bottomGap runs p
  have none_eq (contact : Option Run) (gap : Option (Fin ((word runs).length + 1)))
      (h : gap.map Fin.val = contact.bind (fun r => gapIndex r p.val.1.x runs))
      (mem : ∀ r, contact = some r → r ∈ runs) : gap.isNone = contact.isNone := by
    cases e : contact with
    | none => cases gap <;> simp [e] at h ⊢
    | some r =>
      obtain ⟨i, hi⟩ := gapIndex_exists (mem r e) p.val.1.x
      cases gap <;> simp [e, hi] at h ⊢
  have up r (h : p.val.1.above runs = some r) : r ∈ runs := by
    have spec := p.val.1.above_spec runs
    rw [h] at spec
    exact spec.1
  have down r (h : p.val.1.below runs = some r) : r ∈ runs := by
    have spec := p.val.1.below_spec runs
    rw [h] at spec
    exact spec.1
  rw [none_eq _ _ top up, none_eq _ _ bottom down]

/-- For any valid diagram, every station gives a candidate at the opening
chosen by the leftmost station. In particular the boundary-coordinate
checks do not discard any of the diagram's station data. -/
theorem prepareExteriorSite_exists {runs : List Run} (valid : check runs = true)
    (root p : {p // p ∈ indexedSites runs}) (left : stationRank runs root.val.1.x = 0)
    (mask : Fin 8) :
    let ext := (encodeSite runs root).station
    ∃ v, GluingCandidate.Prepared.withMask (word runs) ext (encodeExteriorSite runs p)
      (p.val.1.cutCovered runs) mask = some v := by
  let ext := (encodeSite runs root).station
  let g := encodeSite runs p
  let rank : Fin ((word runs).length + 2) := ⟨stationRank runs p.val.1.x, stationRank_bound p.property⟩
  have pSite : p.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem p.property
  have originRank : g.station = ext ↔ rank.val = 0 := by
    constructor
    · intro station
      have indices := congrArg Fin.val station
      have same := eq_of_nodup_map (indexedSites_indices_nodup runs)
        p.property root.property indices
      change stationRank runs p.val.1.x = 0
      rw [same, left]
    · intro zero
      have pLeft := (stationRank_zero_iff runs _).mp zero
      have rootLeft := (stationRank_zero_iff runs _).mp left
      have rootSite : root.val.1 ∈ Site.ofRuns runs := by
        rw [← indexedSites_sites]
        exact List.mem_map_of_mem root.property
      have sameX := Nat.le_antisymm (pLeft _ rootSite) (rootLeft _ pSite)
      have same := eq_of_nodup_map (indexedSites_abscissas_nodup valid)
        p.property root.property sameX
      exact Fin.ext (congrArg Prod.snd same)
  have unbounded (atRoot : g.station = ext) :
      ¬ g.top.val < (word runs).length + 1 ∧ ¬ g.bottom.val < (word runs).length + 1 := by
    have leftmost := (stationRank_zero_iff runs _).mp (originRank.mp atRoot)
    have contacts := (Site.unbounded_iff_extreme pSite valid).mpr (Or.inl leftmost)
    have above := encodeSite_topGap runs p
    have below := encodeSite_bottomGap runs p
    rw [contacts.1] at above
    rw [contacts.2] at below
    change (g.topGap.map Fin.val) = none at above
    change (g.bottomGap.map Fin.val) = none at below
    rw [GluingCandidate.topGap_val] at above
    rw [GluingCandidate.bottomGap_val] at below
    exact ⟨fun h => by simp [h] at above, fun h => by simp [h] at below⟩
  obtain ⟨cut, coords⟩ := GluingCandidate.ExteriorCandidate.openContacts_ofGluing_exists
    (indexedSites_isStation runs root) originRank (indexedSites_isStation runs p) unbounded
  have distinct := GluingCandidate.ExteriorCandidate.openContacts_distinct coords (by
    intro t b ht hb
    rw [GluingCandidate.ExteriorCandidate.gluing_ofGluing] at ht hb
    exact encodeSite_gaps_distinct runs p ht hb)
  obtain ⟨_, ordered⟩ := cut.boundaryCut_exists distinct.1 distinct.2.1 distinct.2.2
  exact GluingCandidate.Prepared.withMask_exists coords ordered _ mask

/-- The candidates induced by a drawing, with all possible port masks.
Their contacts, coverage flags, and exterior ranks are taken from the drawing. -/
def diagramCandidates (runs : List Run) (exterior : Fin ((word runs).length + 2)) :
    Array (GluingCandidate.Prepared (word runs) exterior) :=
  ((indexedSites runs).attach.flatMap fun p =>
    (List.finRange 8).filterMap fun mask =>
      GluingCandidate.Prepared.withMask (word runs) exterior (encodeExteriorSite runs p)
        (p.val.1.cutCovered runs) mask).toArray

theorem diagramCandidates_complete {runs : List Run} (valid : check runs = true) :
    ∃ root : {p // p ∈ indexedSites runs}, stationRank runs root.val.1.x = 0 ∧
      ∀ (p : {p // p ∈ indexedSites runs}) (mask : Fin 8),
        let ext := (encodeSite runs root).station
        ∃ v ∈ (diagramCandidates runs ext).toList,
          GluingCandidate.Prepared.withMask (word runs) ext (encodeExteriorSite runs p)
            (p.val.1.cutCovered runs) mask = some v := by
  obtain ⟨root, left⟩ := exists_leftmost_site valid
  refine ⟨root, left, fun p mask => ?_⟩
  obtain ⟨v, found⟩ := prepareExteriorSite_exists valid root p left mask
  refine ⟨v, ?_, found⟩
  simp only [diagramCandidates, List.toList_toArray, List.mem_flatMap, List.mem_filterMap]
  exact ⟨p, List.mem_attach _ _, mask, List.mem_finRange _, found⟩

/-- A checked decomposition of the drawing is a certificate for the full
candidate search at its designated exterior station. -/
theorem solveAt_of_diagramCandidates (runs : List Run) (exterior : Fin ((word runs).length + 2))
    (h : GluingCandidate.solveSelected (diagramCandidates runs exterior) = true) :
    GluingCandidate.solveAt (word runs) exterior = true :=
  GluingCandidate.solveAt_of_solveSelected _ h

end MapFolding.RayDiagram
