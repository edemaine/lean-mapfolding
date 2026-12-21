import MapFolding.StackAssembly

/-! A wall order on retained columns, and the two slots in that order
where the walls of a new enclosing tunnel can be inserted. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}

abbrev Column (n : Nat) := Fin (n + 1)

/-- Both endpoints of the junction are retained. -/
def RetainedCut (columns : Finset (Column n)) (j : Fin n) : Prop :=
  j.castSucc ∈ columns ∧ j.succ ∈ columns

/-- The constraints inherited by any set of retained columns. Coordinates
of absent columns do not participate in these tests. -/
structure PartialWallOrder (first : Bool) (word : Fin n → Junction)
    (columns : Finset (Column n)) where
  coord : Wall n → Nat
  distinct : Set.InjOn coord {p | p.2 ∈ columns}
  ordered : ∀ i ∈ columns, coord (false, i) < coord (true, i)
  laminar : ∀ {i j}, i ∈ columns → j ∈ columns → i ≠ j →
    LaminarTunnels (coordinateInterval coord i) (coordinateInterval coord j)
  step : ∀ j, RetainedCut columns j → TunnelStep (word j) (tunnelPhase first word j.castSucc)
    (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ)
  links : ∀ j k : Fin n, RetainedCut columns j → RetainedCut columns k →
    j ≠ k → j.val % 2 = k.val % 2 → ∀ a b,
      ¬ linkCrosses coord (link word j a) (link word k b)

/-- Both terminal walls are exposed on the page of the next crease. -/
def _root_.MapFolding.TunnelWallOrder.TerminalPageExposed {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) : Prop :=
  ∀ k : Fin n, k.val % 2 = n % 2 → ∀ a b,
    let e := link word k b
    ¬ BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
      (layout.wallRank (a, Fin.last n)).val

/-- No retained link on the specified folded side covers the wall. -/
def PartialWallOrder.Exposed {columns : Finset (Column n)}
    (order : PartialWallOrder first word columns) (parity : Nat) (p : Wall n) : Prop :=
  ∀ k : Fin n, RetainedCut columns k → k.val % 2 = parity →
    ∀ b, let e := link word k b
      ¬ BetweenWalls (order.coord e.1) (order.coord e.2) (order.coord p)

/-- The cut connects the new column to a retained column. -/
def IncidentCut (columns : Finset (Column n)) (g : Column n) (j : Fin n) : Prop :=
  (j.castSucc = g ∧ j.succ ∈ columns) ∨ (j.succ = g ∧ j.castSucc ∈ columns)

/-- The old column incident to a new cut. -/
def portColumn (g : Column n) (j : Fin n) : Column n :=
  if j.castSucc = g then j.succ else j.castSucc

/-- At a new cut the new tunnel contains its neighbor. -/
def EnclosingTurns (columns : Finset (Column n)) (g : Column n) (word : Fin n → Junction) : Prop :=
  ∀ j, IncidentCut columns g j → word j = if j.castSucc = g then .east else .west

/-- A slot is immediately below the old ranks greater than or equal to
its index. The two new walls may occupy the same slot. -/
def insertCoord (coord : Wall n → Nat) (g : Column n) (lo hi : Nat) (p : Wall n) : Nat :=
  if p.2 = g then (if p.1 then 3 * hi + 2 else 3 * lo + 1) else 3 * coord p + 3

/-- The slot lies strictly between the two old wall positions. -/
def BetweenSlot (a b s : Nat) : Prop :=
  (a < s ∧ s ≤ b) ∨ (b < s ∧ s ≤ a)

/-- Compatibility of two slots with seams and crease links. An old
link must enclose the chosen slot exactly when it encloses the
corresponding old port. -/
structure InsertionSlots {columns : Finset (Column n)} (old : PartialWallOrder first word columns)
    (g : Column n) (required : Finset (Column n)) (lo hi : Nat) : Prop where
  ordered : lo ≤ hi
  seams : ∀ i ∈ columns,
    (BetweenSlot (old.coord (false, i)) (old.coord (true, i)) lo ↔
      BetweenSlot (old.coord (false, i)) (old.coord (true, i)) hi)
  contains : ∀ i ∈ required, lo ≤ old.coord (false, i) ∧ old.coord (true, i) < hi
  turns : ∀ j, IncidentCut columns g j →
    lo ≤ old.coord (false, portColumn g j) ∧ old.coord (true, portColumn g j) < hi
  links : ∀ j k : Fin n, IncidentCut columns g j → RetainedCut columns k → j.val % 2 = k.val % 2 →
    ∀ a b, let e := link word k b
      BetweenSlot (old.coord e.1) (old.coord e.2) (if a then hi else lo) ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j))

/-- A new wall's slot must avoid retained links. A retained wall must
already be exposed and stay outside the links to the new tunnel. -/
def ExposureSlots {columns : Finset (Column n)} (old : PartialWallOrder first word columns)
    (g : Column n) (lo hi parity : Nat) (p : Wall n) : Prop :=
  if p.2 = g then
    ∀ k : Fin n, RetainedCut columns k → k.val % 2 = parity →
      ∀ b, let e := link word k b
        ¬ BetweenSlot (old.coord e.1) (old.coord e.2) (if p.1 then hi else lo)
  else
    old.Exposed parity p ∧
      ∀ j : Fin n, IncidentCut columns g j → j.val % 2 = parity → ∀ a : Bool,
        let port := old.coord (a, portColumn g j)
        let slot := if a then hi else lo
        ¬ ((port < old.coord p ∧ old.coord p < slot) ∨
          (slot ≤ old.coord p ∧ old.coord p < port))

variable {columns : Finset (Column n)} {g : Column n} {lo hi : Nat}

private theorem incident_left_ne_right (j : Fin n) : j.castSucc ≠ j.succ := by
  intro eq
  have indices := congrArg (fun i : Column n => i.val) eq
  change j.val = j.val + 1 at indices
  omega

theorem port_mem {j : Fin n} (incident : IncidentCut columns g j) : portColumn g j ∈ columns := by
  rcases incident with ⟨left, right⟩ | ⟨right, left⟩
  · simpa [portColumn, left] using right
  · have ne : j.castSucc ≠ g := right ▸ incident_left_ne_right j
    simpa [portColumn, ne] using left

private theorem retained_or_incident {j : Fin n}
    (kept : RetainedCut (insert g columns) j) : RetainedCut columns j ∨ IncidentCut columns g j := by
  obtain ⟨left, right⟩ := kept
  rcases Finset.mem_insert.mp left with eq | mem
  · have ne : j.succ ≠ g := eq ▸ (incident_left_ne_right j).symm
    exact Or.inr (Or.inl ⟨eq, (Finset.mem_insert.mp right).resolve_left ne⟩)
  · exact (Finset.mem_insert.mp right).elim (fun eq => Or.inr (Or.inr ⟨eq, mem⟩))
      (fun kept => Or.inl ⟨mem, kept⟩)

private theorem retained_of_incident {j : Fin n} (h : IncidentCut columns g j) :
    RetainedCut (insert g columns) j := by
  rcases h with ⟨left, right⟩ | ⟨right, left⟩
  · exact ⟨Finset.mem_insert.mpr (Or.inl left), Finset.mem_insert_of_mem right⟩
  · exact ⟨Finset.mem_insert_of_mem left, Finset.mem_insert.mpr (Or.inl right)⟩

private theorem incident_eq_or_other_side {j k : Fin n}
    (left : IncidentCut columns g j) (right : IncidentCut columns g k)
    (parity : j.val % 2 = k.val % 2) : j = k := by
  by_contra diff
  obtain ⟨noLL, noLR, noRL, noRR⟩ := separated_cuts diff parity
  rcases left with ⟨atJ, _⟩ | ⟨atJ, _⟩ <;> rcases right with ⟨atK, _⟩ | ⟨atK, _⟩
  · exact noLL (atJ.trans atK.symm)
  · exact noLR (atJ.trans atK.symm)
  · exact noRL (atJ.trans atK.symm)
  · exact noRR (atJ.trans atK.symm)

private theorem coord_old {coord : Wall n → Nat} {p : Wall n} (ne : p.2 ≠ g) :
    insertCoord coord g lo hi p = 3 * coord p + 3 := by simp [insertCoord, ne]

private theorem coord_new {coord : Wall n → Nat} (a : Bool) :
    insertCoord coord g lo hi (a, g) = if a then 3 * hi + 2 else 3 * lo + 1 := by
  simp [insertCoord]

private theorem old_lt_new {coord : Wall n → Nat} {p : Wall n} (ne : p.2 ≠ g) (a : Bool) :
    insertCoord coord g lo hi p < insertCoord coord g lo hi (a, g) ↔
      coord p < if a then hi else lo := by
  rw [coord_old ne, coord_new]
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem new_lt_old {coord : Wall n → Nat} {p : Wall n} (ne : p.2 ≠ g) (a : Bool) :
    insertCoord coord g lo hi (a, g) < insertCoord coord g lo hi p ↔
      (if a then hi else lo) ≤ coord p := by
  rw [coord_old ne, coord_new]
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem new_ne_old {coord : Wall n → Nat} {p : Wall n} (ne : p.2 ≠ g) (a : Bool) :
    insertCoord coord g lo hi (a, g) ≠ insertCoord coord g lo hi p := by
  rw [coord_old ne, coord_new]
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem inserted_distinct {coord : Wall n → Nat} (distinct : Set.InjOn coord {p | p.2 ∈ columns})
    (_slotsOrdered : lo ≤ hi) :
    Set.InjOn (insertCoord coord g lo hi) {p | p.2 ∈ insert g columns} := by
  rintro ⟨a, i⟩ atI ⟨b, j⟩ atJ eq
  change i ∈ insert g columns at atI
  change j ∈ insert g columns at atJ
  by_cases iNew : i = g
  · subst i
    by_cases jNew : j = g
    · subst j
      rw [coord_new a, coord_new b] at eq
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at eq <;> first | rfl | omega
    · exact (new_ne_old jNew a eq).elim
  by_cases jNew : j = g
  · subst j
    exact (new_ne_old iNew b eq.symm).elim
  rw [coord_old iNew, coord_old jNew] at eq
  exact distinct ((Finset.mem_insert.mp atI).resolve_left iNew) ((Finset.mem_insert.mp atJ).resolve_left jNew)
    (by omega)

private theorem between_new_iff {coord : Wall n → Nat} {p q : Wall n} (hp : p.2 ≠ g) (hq : q.2 ≠ g)
    (a : Bool) :
    BetweenWalls (insertCoord coord g lo hi p) (insertCoord coord g lo hi q)
      (insertCoord coord g lo hi (a, g)) ↔ BetweenSlot (coord p) (coord q) (if a then hi else lo) := by
  simp only [BetweenWalls, BetweenSlot, old_lt_new hp, old_lt_new hq, new_lt_old hp, new_lt_old hq]

private theorem contains_iff {coord : Wall n → Nat} {i : Column n} (old : i ≠ g) :
    InsideTunnel (coordinateInterval (insertCoord coord g lo hi) i)
      (coordinateInterval (insertCoord coord g lo hi) g) ↔
      (lo ≤ coord (false, i) ∧ coord (true, i) < hi) := by
  exact and_congr (new_lt_old (p := (false, i)) old false) (old_lt_new (p := (true, i)) old true)

private theorem laminar_iff_slots {coord : Wall n → Nat} {i : Column n}
    (old : i ≠ g) (oldOrdered : coord (false, i) < coord (true, i)) (slotsOrdered : lo ≤ hi) :
    LaminarTunnels (coordinateInterval (insertCoord coord g lo hi) g)
      (coordinateInterval (insertCoord coord g lo hi) i) ↔
      (BetweenSlot (coord (false, i)) (coord (true, i)) lo ↔
        BetweenSlot (coord (false, i)) (coord (true, i)) hi) := by
  simp only [LaminarTunnels, BelowTunnel, InsideTunnel, coordinateInterval,
    coord_old (p := (false, i)) old, coord_old (p := (true, i)) old, coord_new,
    Bool.false_eq_true, ↓reduceIte, BetweenSlot]
  omega

private theorem turn_iff_slots {coord : Wall n → Nat} (absent : g ∉ columns)
    (turns : EnclosingTurns columns g word) {j : Fin n} (incident : IncidentCut columns g j) :
    TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (coordinateInterval (insertCoord coord g lo hi) j.castSucc)
      (coordinateInterval (insertCoord coord g lo hi) j.succ) ↔
      (lo ≤ coord (false, portColumn g j) ∧ coord (true, portColumn g j) < hi) := by
  have kind := turns j incident
  rcases incident with ⟨left, right⟩ | ⟨right, left⟩
  · have old : j.succ ≠ g := fun eq => absent (eq ▸ right)
    have east : word j = .east := by simpa only [left, ↓reduceIte] using kind
    simp only [east, TunnelStep, portColumn, left, ↓reduceIte]
    exact contains_iff old
  · have old : j.castSucc ≠ g := fun eq => absent (eq ▸ left)
    have west : word j = .west := by simpa only [old, ↓reduceIte] using kind
    simp only [west, TunnelStep, portColumn, right, old, ↓reduceIte]
    exact contains_iff old

private theorem incident_link_shapes (turns : EnclosingTurns columns g word)
    {j : Fin n} (incident : IncidentCut columns g j) (a : Bool) :
    link word j a = ((a, g), (a, portColumn g j)) ∨
      link word j a = ((a, portColumn g j), (a, g)) := by
  have kind := turns j incident
  rcases incident with ⟨left, _⟩ | ⟨right, _⟩
  · left
    have east : word j = .east := by simpa only [left, ↓reduceIte] using kind
    simp [link, east, Junction.switchWalls, portColumn, left]
  · right
    have old : j.castSucc ≠ g := right ▸ incident_left_ne_right j
    have west : word j = .west := by simpa only [old, ↓reduceIte] using kind
    simp [link, west, Junction.switchWalls, portColumn, right, old]

private theorem incident_link_iff_slots (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (slotsOrdered : lo ≤ hi) (turns : EnclosingTurns columns g word)
    {j k : Fin n} (incident : IncidentCut columns g j) (retained : RetainedCut columns k)
    (parity : j.val % 2 = k.val % 2) (a b : Bool) :
    ¬ linkCrosses (insertCoord old.coord g lo hi) (link word j a) (link word k b) ↔
      let e := link word k b
      BetweenSlot (old.coord e.1) (old.coord e.2) (if a then hi else lo) ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j)) := by
  let c := insertCoord old.coord g lo hi
  let e := link word k b
  let port := (a, portColumn g j)
  have portOld := port_mem incident
  have cutNe : j ≠ k := by
    intro eq
    subst k
    exact absent (incident.elim (fun h => h.1 ▸ retained.1) (fun h => h.1 ▸ retained.2))
  obtain ⟨ll, lr, rl, rr⟩ := separated_cuts cutNe parity
  have awayL : port.2 ≠ e.1.2 := by
    change portColumn g j ≠ k.castSucc
    unfold portColumn
    split <;> assumption
  have awayR : port.2 ≠ e.2.2 := by
    change portColumn g j ≠ k.succ
    unfold portColumn
    split <;> assumption
  have distinct := inserted_distinct (g := g) old.distinct slotsOrdered
  have atL : e.1.2 ≠ g := fun eq => absent (eq ▸ retained.1)
  have atR : e.2.2 ≠ g := fun eq => absent (eq ▸ retained.2)
  have newL : c e.1 ≠ c (a, g) := (new_ne_old atL a).symm
  have newR : c e.2 ≠ c (a, g) := (new_ne_old atR a).symm
  have portL : c e.1 ≠ c port := fun eq => awayL.symm
    (congrArg Prod.snd (distinct (Finset.mem_insert_of_mem retained.1) (Finset.mem_insert_of_mem portOld) eq))
  have portR : c e.2 ≠ c port := fun eq => awayR.symm
    (congrArg Prod.snd (distinct (Finset.mem_insert_of_mem retained.2) (Finset.mem_insert_of_mem portOld) eq))
  have casesLink := incident_link_shapes turns incident a
  have reorder : linkCrosses c (link word j a) e ↔ Alternates (c e.1) (c e.2) (c (a, g)) (c port) := by
    rcases casesLink with eq | eq <;> rw [eq]
    · exact or_comm
    · simp only [linkCrosses, Alternates, port, min_comm, max_comm]
      exact or_comm
  have portBetween : BetweenWalls (c e.1) (c e.2) (c port) ↔
      BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord port) := by
    have atPort : port.2 ≠ g := fun eq => absent (eq ▸ portOld)
    change BetweenWalls (insertCoord old.coord g lo hi e.1) (insertCoord old.coord g lo hi e.2)
      (insertCoord old.coord g lo hi port) ↔ _
    rw [coord_old atL, coord_old atR, coord_old atPort]
    unfold BetweenWalls
    omega
  change ¬ linkCrosses c (link word j a) e ↔ _
  rw [reorder, not_alternates_iff_between_walls newL portL newR portR, portBetween]
  rw [between_new_iff atL atR]

/-- Two compatible slots extend the partial wall order by the new tunnel. -/
def insertTunnel (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {required : Finset (Column n)} (slots : InsertionSlots old g required lo hi) :
    PartialWallOrder first word (insert g columns) := by
  let coord := insertCoord old.coord g lo hi
  refine ⟨coord, inserted_distinct old.distinct slots.ordered, ?_, ?_, ?_, ?_⟩
  · intro i mem
    rcases Finset.mem_insert.mp mem with rfl | kept
    · change insertCoord old.coord i lo hi (false, i) < insertCoord old.coord i lo hi (true, i)
      rw [coord_new false, coord_new true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := slots.ordered
      omega
    · have ne : i ≠ g := fun eq => absent (eq ▸ kept)
      have h := old.ordered i kept
      simp only [coord, coord_old (p := (false, i)) ne, coord_old (p := (true, i)) ne]
      omega
  · intro i j im jm diff
    rcases Finset.mem_insert.mp im with rfl | keepI
    · have oldJ := (Finset.mem_insert.mp jm).resolve_left diff.symm
      exact (laminar_iff_slots diff.symm (old.ordered _ oldJ) slots.ordered).mpr (slots.seams _ oldJ)
    rcases Finset.mem_insert.mp jm with rfl | keepJ
    · exact ((laminar_iff_slots diff (old.ordered _ keepI) slots.ordered).mpr (slots.seams _ keepI)).symm
    have il : i ≠ g := fun eq => absent (eq ▸ keepI)
    have jr : j ≠ g := fun eq => absent (eq ▸ keepJ)
    have former := old.laminar keepI keepJ diff
    unfold LaminarTunnels BelowTunnel InsideTunnel coordinateInterval at former ⊢
    simp only [coord, coord_old (p := (false, i)) il, coord_old (p := (true, i)) il,
      coord_old (p := (false, j)) jr, coord_old (p := (true, j)) jr]
    omega
  · intro j kept
    rcases retained_or_incident kept with internal | incident
    · have former := old.step j internal
      have left : j.castSucc ≠ g := fun eq => absent (eq ▸ internal.1)
      have right : j.succ ≠ g := fun eq => absent (eq ▸ internal.2)
      cases read : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
        simp only [read, phase, TunnelStep, BelowTunnel, InsideTunnel, coordinateInterval, coord,
          coord_old (p := (false, j.castSucc)) left, coord_old (p := (true, j.castSucc)) left,
          coord_old (p := (false, j.succ)) right, coord_old (p := (true, j.succ)) right,
          Bool.false_eq_true, ↓reduceIte] at former ⊢ <;> omega
    · exact (turn_iff_slots absent turns incident).mpr (slots.turns j incident)
  · intro j k jKept kKept different parity a b
    rcases retained_or_incident jKept with oldJ | newJ <;> rcases retained_or_incident kKept with oldK | newK
    · have h := old.links j k oldJ oldK different parity a b
      have jl : (link word j a).1.2 ≠ g := fun eq => absent (eq ▸ oldJ.1)
      have jr : (link word j a).2.2 ≠ g := fun eq => absent (eq ▸ oldJ.2)
      have kl : (link word k b).1.2 ≠ g := fun eq => absent (eq ▸ oldK.1)
      have kr : (link word k b).2.2 ≠ g := fun eq => absent (eq ▸ oldK.2)
      simp only [linkCrosses, coord, coord_old jl, coord_old jr, coord_old kl, coord_old kr]
      exact (not_congr (alternates_of_comparisons
        (fun x y : Nat => show 3 * x + 3 < 3 * y + 3 ↔ x < y by omega) _ _ _ _)).mpr h
    · intro crosses
      exact (incident_link_iff_slots old absent slots.ordered turns newK oldJ parity.symm b a).mpr
        (slots.links k j newK oldJ parity.symm b a) (Or.symm crosses)
    · exact (incident_link_iff_slots old absent slots.ordered turns newJ oldK parity a b).mpr
        (slots.links j k newJ oldK parity a b)
    · exact (different (incident_eq_or_other_side newJ newK parity)).elim

/-- The new interval contains the required old tunnels, while all old
wall comparisons are preserved. -/
theorem insertTunnel_preserves (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {required : Finset (Column n)} (slots : InsertionSlots old g required lo hi)
    (kept : required ⊆ columns) :
    (∀ {p q : Wall n}, p.2 ∈ columns → q.2 ∈ columns →
      ((insertTunnel old absent turns slots).coord p < (insertTunnel old absent turns slots).coord q ↔
        old.coord p < old.coord q)) ∧
    ∀ i ∈ required, InsideTunnel (coordinateInterval (insertTunnel old absent turns slots).coord i)
      (coordinateInterval (insertTunnel old absent turns slots).coord g) := by
  constructor
  · intro p q hp hq
    change insertCoord old.coord g lo hi p < insertCoord old.coord g lo hi q ↔ old.coord p < old.coord q
    have pOld : p.2 ≠ g := fun eq => absent (eq ▸ hp)
    have qOld : q.2 ≠ g := fun eq => absent (eq ▸ hq)
    rw [coord_old pOld, coord_old qOld]
    omega
  · intro i hi
    have iOld : i ≠ g := fun eq => absent (eq ▸ kept hi)
    exact (contains_iff iOld).mpr (slots.contains i hi)

private theorem new_wall_not_covered_by_incident_link
    (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {required : Finset (Column n)} (slots : InsertionSlots old g required lo hi)
    {j : Fin n} (incident : IncidentCut columns g j) (a b : Bool) :
    let c := insertCoord old.coord g lo hi
    let e := link word j b
    ¬ BetweenWalls (c e.1) (c e.2) (c (a, g)) := by
  intro c e
  have port := port_mem incident
  have ne : portColumn g j ≠ g := fun eq => absent (eq ▸ port)
  have ordered := old.ordered _ port
  obtain ⟨lower, upper⟩ := slots.turns j incident
  change ¬ BetweenWalls (c (link word j b).1) (c (link word j b).2) (c (a, g))
  rcases incident_link_shapes turns incident b with shape | shape <;>
    rw [shape] <;> cases a <;> cases b <;>
    simp only [c, BetweenWalls, coord_old (p := (false, portColumn g j)) ne,
      coord_old (p := (true, portColumn g j)) ne, coord_new, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem old_wall_covered_by_incident_link_iff
    (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {p : Wall n} (kept : p.2 ∈ columns)
    {j : Fin n} (incident : IncidentCut columns g j) (a : Bool) :
    let c := insertCoord old.coord g lo hi
    let e := link word j a
    let port := old.coord (a, portColumn g j)
    let slot := if a then hi else lo
    BetweenWalls (c e.1) (c e.2) (c p) ↔
      (port < old.coord p ∧ old.coord p < slot) ∨ (slot ≤ old.coord p ∧ old.coord p < port) := by
  have pOld : p.2 ≠ g := fun eq => absent (eq ▸ kept)
  have portOld : (a, portColumn g j).2 ≠ g := fun eq => absent (eq ▸ port_mem incident)
  dsimp only
  rcases incident_link_shapes turns incident a with shape | shape <;>
    rw [shape] <;> cases a <;>
    simp only [BetweenWalls, coord_old pOld, coord_old portOld, coord_new,
      Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The slot conditions account for exposure on both folded sides,
including coverage of retained walls by the newly added links. -/
theorem insertTunnel_exposed_iff (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {required : Finset (Column n)} (slots : InsertionSlots old g required lo hi)
    {p : Wall n} (mem : p.2 ∈ insert g columns) (parity : Nat) :
    (insertTunnel old absent turns slots).Exposed parity p ↔ ExposureSlots old g lo hi parity p := by
  let c := insertCoord old.coord g lo hi
  have oldEnds {k : Fin n} (hk : RetainedCut columns k) (b : Bool) :
      (link word k b).1.2 ≠ g ∧ (link word k b).2.2 ≠ g :=
    ⟨fun eq => absent (eq ▸ hk.1), fun eq => absent (eq ▸ hk.2)⟩
  have keepCut {k : Fin n} (hk : RetainedCut columns k) : RetainedCut (insert g columns) k :=
    ⟨Finset.mem_insert_of_mem hk.1, Finset.mem_insert_of_mem hk.2⟩
  obtain ⟨a, i⟩ := p
  change i ∈ insert g columns at mem
  rcases Finset.mem_insert.mp mem with rfl | kept
  · rw [ExposureSlots, ite_eq_left rfl]
    constructor
    · intro exposed k hk same b
      obtain ⟨left, right⟩ := oldEnds hk b
      exact (not_congr (between_new_iff left right a)).mp (exposed k (keepCut hk) same b)
    · intro required k hk same b
      rcases retained_or_incident hk with retained | incident
      · obtain ⟨left, right⟩ := oldEnds retained b
        exact (not_congr (between_new_iff left right a)).mpr (required k retained same b)
      · exact new_wall_not_covered_by_incident_link old absent turns slots incident a b
  · have ne : i ≠ g := fun eq => absent (eq ▸ kept)
    rw [ExposureSlots, ite_eq_right (show (a, i).2 ≠ g from ne)]
    have retainedBetween {k : Fin n} (hk : RetainedCut columns k) (b : Bool) :
        let e := link word k b
        BetweenWalls (c e.1) (c e.2) (c (a, i)) ↔
          BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, i)) := by
      obtain ⟨left, right⟩ := oldEnds hk b
      dsimp only [c]
      rw [coord_old left, coord_old right, coord_old (p := (a, i)) ne]
      unfold BetweenWalls
      omega
    constructor
    · intro exposed
      exact ⟨fun k hk same b =>
          (not_congr (retainedBetween hk b)).mp (exposed k (keepCut hk) same b),
        fun j hj same b =>
          (not_congr (old_wall_covered_by_incident_link_iff old absent turns kept hj b)).mp
            (exposed j (retained_of_incident hj) same b)⟩
    · rintro ⟨oldExposed, newLinks⟩ k hk same b
      rcases retained_or_incident hk with retained | incident
      · exact (not_congr (retainedBetween retained b)).mpr (oldExposed k retained same b)
      · exact (not_congr (old_wall_covered_by_incident_link_iff old absent turns kept incident b)).mpr
          (newLinks k incident same b)

/-- On the folded side of an incident turn, exposure of the new wall
is equivalent to exposure of the corresponding old wall before insertion. -/
theorem insertTunnel_exposed_iff_port_exposed (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {required : Finset (Column n)} (slots : InsertionSlots old g required lo hi)
    {j : Fin n} (incident : IncidentCut columns g j) (a : Bool) :
    (insertTunnel old absent turns slots).Exposed (j.val % 2) (a, g) ↔
      old.Exposed (j.val % 2) (a, portColumn g j) := by
  rw [insertTunnel_exposed_iff old absent turns slots (Finset.mem_insert_self g columns),
    ExposureSlots, ite_eq_left rfl]
  exact ⟨fun exposed k hk same b =>
      (not_congr (slots.links j k incident hk same.symm a b)).mp (exposed k hk same b),
    fun exposed k hk same b =>
      (not_congr (slots.links j k incident hk same.symm a b)).mpr (exposed k hk same b)⟩

private theorem outermost_slot_bounds {old : PartialWallOrder first word columns}
    (slots : InsertionSlots old g columns lo hi) {p : Wall n} (mem : p.2 ∈ columns) :
    lo ≤ old.coord p ∧ old.coord p < hi := by
  obtain ⟨side, i⟩ := p
  obtain ⟨low, high⟩ := slots.contains i mem
  have ord := old.ordered i mem
  cases side <;> exact ⟨by omega, by omega⟩

/-- With both slots at the extremes, each retained exposed wall must
also lie within every incident port on its folded side. The new walls
are exposed on both sides. -/
theorem outermost_exposureSlots_iff {old : PartialWallOrder first word columns}
    (absent : g ∉ columns) (slots : InsertionSlots old g columns lo hi)
    {p : Wall n} (mem : p.2 ∈ insert g columns) (parity : Nat) :
    ExposureSlots old g lo hi parity p ↔
      (p.2 ∈ columns → old.Exposed parity p ∧
        ∀ j : Fin n, IncidentCut columns g j → j.val % 2 = parity →
          old.coord (false, portColumn g j) ≤ old.coord p ∧
            old.coord p ≤ old.coord (true, portColumn g j)) := by
  rcases Finset.mem_insert.mp mem with same | kept
  · rw [ExposureSlots, ite_eq_left same]
    constructor
    · intro _ h
      exact (absent (same ▸ h)).elim
    · intro _ k retained _ b
      have left := outermost_slot_bounds slots (p := (link word k b).1) retained.1
      have right := outermost_slot_bounds slots (p := (link word k b).2) retained.2
      cases p.1 <;> simp only [BetweenSlot, Bool.false_eq_true, ↓reduceIte] <;> omega
  · have ne : p.2 ≠ g := fun eq => absent (eq ▸ kept)
    rw [ExposureSlots, ite_eq_right ne]
    have bounds := outermost_slot_bounds slots kept
    constructor
    · rintro ⟨exposed, avoids⟩ _
      refine ⟨exposed, fun j hj side => ?_⟩
      have lower := avoids j hj side false
      have upper := avoids j hj side true
      simp only [Bool.false_eq_true, ↓reduceIte] at lower upper
      omega
    · intro exposed
      obtain ⟨oldExposed, inside⟩ := exposed kept
      refine ⟨oldExposed, fun j hj side a => ?_⟩
      obtain ⟨lower, upper⟩ := inside j hj side
      cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The relative order of all retained walls. -/
def SameComparisons (columns : Finset (Column n)) (f h : Wall n → Nat) : Prop :=
  ∀ {p q : Wall n}, p.2 ∈ columns → q.2 ∈ columns → (f p < f q ↔ h p < h q)

/-- Exposure depends only on the order of retained walls. -/
theorem SameComparisons.exposed_iff {f h : PartialWallOrder first word columns}
    (compare : SameComparisons columns f.coord h.coord) {p : Wall n} (mem : p.2 ∈ columns)
    (parity : Nat) : f.Exposed parity p ↔ h.Exposed parity p := by
  have avoids {k : Fin n} (retained : RetainedCut columns k) (b : Bool) :
      let e := link word k b
      (¬ BetweenWalls (f.coord e.1) (f.coord e.2) (f.coord p)) ↔
        ¬ BetweenWalls (h.coord e.1) (h.coord e.2) (h.coord p) := by
    intro e
    have left : e.1.2 ∈ columns := retained.1
    have right : e.2.2 ∈ columns := retained.2
    exact not_congr (or_congr (and_congr (compare left mem) (compare mem right))
      (and_congr (compare right mem) (compare mem left)))
  exact ⟨fun exposed k hk same b => (avoids hk b).mp (exposed k hk same b),
    fun exposed k hk same b => (avoids hk b).mpr (exposed k hk same b)⟩

/-- The partial stack conditions depend only on comparisons of retained walls. -/
def PartialWallOrder.reindex (old : PartialWallOrder first word columns) (coord : Wall n → Nat)
    (compare : SameComparisons columns coord old.coord) : PartialWallOrder first word columns := by
  have same (i j : Column n) (a b : Bool) (hi : i ∈ columns) (hj : j ∈ columns) :
      coord (a, i) < coord (b, j) ↔ old.coord (a, i) < old.coord (b, j) := compare hi hj
  refine ⟨coord, ?_, fun i mem => (same i i false true mem mem).mpr (old.ordered i mem), ?_, ?_, ?_⟩
  · intro p hp q hq eq
    apply old.distinct hp hq
    have pq := compare hp hq
    have qp := compare hq hp
    omega
  · intro i j hi hj ne
    simpa only [LaminarTunnels, InsideTunnel, BelowTunnel, coordinateInterval, same i j _ _ hi hj,
      same j i _ _ hj hi] using old.laminar hi hj ne
  · intro j mem
    have step := old.step j mem
    cases read : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
      simpa only [read, phase, TunnelStep, InsideTunnel, BelowTunnel, coordinateInterval,
        same j.castSucc j.succ _ _ mem.1 mem.2, same j.succ j.castSucc _ _ mem.2 mem.1] using step
  · intro j k atJ atK ne parity a b
    let Walls := {p : Wall n // p.2 ∈ columns}
    let p : Walls := ⟨(link word j a).1, atJ.1⟩
    let q : Walls := ⟨(link word j a).2, atJ.2⟩
    let r : Walls := ⟨(link word k b).1, atK.1⟩
    let s : Walls := ⟨(link word k b).2, atK.2⟩
    have h := alternates_of_comparisons (fun (u v : Walls) => compare u.property v.property) p q r s
    exact (not_congr h).mpr (old.links j k atJ atK ne parity a b)

private theorem extract_slots (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (extension : PartialWallOrder first word (insert g columns))
    (preserved : SameComparisons columns extension.coord old.coord) :
    ∃ lo hi, lo ≤ hi ∧
      SameComparisons (insert g columns) (insertCoord old.coord g lo hi) extension.coord := by
  classical
  let candidates (a : Bool) := (Finset.univ : Finset (Wall n)).filter
    (fun p => p.2 ∈ columns ∧ extension.coord p < extension.coord (a, g))
  let slot (a : Bool) := (candidates a).sup (fun p => old.coord p + 1)
  have both : extension.coord (false, g) < extension.coord (true, g) :=
    extension.ordered _ (Finset.mem_insert_self _ _)
  have ordered : slot false ≤ slot true := by
    apply Finset.sup_mono
    intro p hp
    obtain ⟨mem, lower, lt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨mem, lower, lt.trans both⟩
  have crosses (a : Bool) {p : Wall n} (active : p.2 ∈ columns) :
      old.coord p < slot a ↔ extension.coord p < extension.coord (a, g) := by
    constructor
    · intro lt
      by_contra no
      have bound : slot a ≤ old.coord p := by
        apply Finset.sup_le
        intro q hq
        obtain ⟨_, mem, before⟩ := Finset.mem_filter.mp hq
        exact (preserved mem active).mp (before.trans_le (le_of_not_gt no))
      exact lt.not_ge bound
    · intro lt
      exact Finset.le_sup (f := fun p => old.coord p + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, lt⟩ : p ∈ candidates a)
  have newOld (a : Bool) {p : Wall n} (active : p.2 ∈ columns) :
      insertCoord old.coord g (slot false) (slot true) (a, g) <
        insertCoord old.coord g (slot false) (slot true) p ↔
      extension.coord (a, g) < extension.coord p := by
    have ne : p.2 ≠ g := fun eq => absent (eq ▸ active)
    have distinct : extension.coord (a, g) ≠ extension.coord p := fun eq =>
      ne ((congrArg Prod.snd (extension.distinct (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem active) eq)).symm)
    rw [new_lt_old ne, ← not_lt]
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [crosses _ active] <;> omega
  have oldNew (a : Bool) {p : Wall n} (active : p.2 ∈ columns) :
      insertCoord old.coord g (slot false) (slot true) p <
        insertCoord old.coord g (slot false) (slot true) (a, g) ↔
      extension.coord p < extension.coord (a, g) := by
    have ne : p.2 ≠ g := fun eq => absent (eq ▸ active)
    rw [old_lt_new ne]
    cases a <;> simpa only [Bool.false_eq_true, ↓reduceIte] using crosses _ active
  refine ⟨slot false, slot true, ordered, ?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ atI atJ
  rcases Finset.mem_insert.mp atI with rfl | keptI <;> rcases Finset.mem_insert.mp atJ with rfl | keptJ
  · rw [coord_new a, coord_new b]
    change (if a then 3 * slot true + 2 else 3 * slot false + 1) <
      (if b then 3 * slot true + 2 else 3 * slot false + 1) ↔ extension.coord (a, j) < extension.coord (b, j)
    cases a <;> cases b
    · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩
    · exact ⟨fun _ => both, fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
    · exact ⟨fun h => by simp only [Bool.false_eq_true, ↓reduceIte] at h; omega,
        fun h => (both.not_gt h).elim⟩
    · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩
  · exact newOld _ keptJ
  · exact oldNew _ keptI
  · have il : i ≠ g := fun eq => absent (eq ▸ keptI)
    have jr : j ≠ g := fun eq => absent (eq ▸ keptJ)
    rw [coord_old (p := (a,i)) il, coord_old (p := (b,j)) jr, preserved keptI keptJ]
    omega

private theorem slots_of_extension (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {required : Finset (Column n)} (kept : required ⊆ columns)
    (extension : PartialWallOrder first word (insert g columns))
    (preserved : SameComparisons columns extension.coord old.coord)
    (inside :
      ∀ i ∈ required, InsideTunnel (coordinateInterval extension.coord i) (coordinateInterval extension.coord g)) :
    ∃ lo hi, InsertionSlots old g required lo hi ∧
      SameComparisons (insert g columns) (insertCoord old.coord g lo hi) extension.coord := by
  obtain ⟨lo, hi, ordered, compare⟩ := extract_slots old absent extension preserved
  let reindexed := extension.reindex (insertCoord old.coord g lo hi) compare
  refine ⟨lo, hi, ⟨ordered, ?_, ?_, ?_, ?_⟩, compare⟩
  · intro i mem
    have ne : i ≠ g := fun eq => absent (eq ▸ mem)
    exact (laminar_iff_slots ne (old.ordered i mem) ordered).mp
      (reindexed.laminar (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem mem) ne.symm)
  · intro i req
    have mem : i ∈ insert g columns := Finset.mem_insert_of_mem (kept req)
    have newMem := Finset.mem_insert_self g columns
    have ne : i ≠ g := fun eq => absent (eq ▸ kept req)
    obtain ⟨left, right⟩ := inside i req
    apply (contains_iff ne).mp
    exact ⟨(compare newMem mem).mpr left, (compare mem newMem).mpr right⟩
  · intro j incident
    exact (turn_iff_slots absent turns incident).mp (reindexed.step j (retained_of_incident incident))
  · intro j k incident retained parity a b
    have different : j ≠ k := by
      intro eq
      subst k
      exact absent (incident.elim (fun h => h.1 ▸ retained.1) (fun h => h.1 ▸ retained.2))
    exact (incident_link_iff_slots old absent ordered turns incident retained parity a b).mp
      (reindexed.links j k (retained_of_incident incident)
        ⟨Finset.mem_insert_of_mem retained.1, Finset.mem_insert_of_mem retained.2⟩ different parity a b)

/-- An enclosing turn can insert its new tunnel immediately outside
a single attaching tunnel. The port can be inside links on the same
page because the inserted walls stay within those same links. -/
theorem InsertionSlots.tightAround (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) {q : Column n} (qm : q ∈ columns)
    (onePort : ∀ j, IncidentCut columns g j → portColumn g j = q)
    {required : Finset (Column n)}
    (inside : ∀ i ∈ required, i = q ∨
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord q)) :
    InsertionSlots old g required (old.coord (false, q)) (old.coord (true, q) + 1) := by
  have width := old.ordered q qm
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i im
    have iWidth := old.ordered i im
    by_cases same : i = q
    · subst i
      unfold BetweenSlot
      omega
    · rcases old.laminar im qm same with apart | apart | nest | nest <;>
        unfold BelowTunnel InsideTunnel coordinateInterval BetweenSlot at * <;> omega
  · intro i im
    rcases inside i im with rfl | nest
    · exact ⟨le_rfl, Nat.lt_succ_self _⟩
    · unfold InsideTunnel coordinateInterval at nest
      omega
  · intro j inc
    rw [onePort j inc]
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  · intro j k inc kept side a b
    have different : j ≠ k := by
      rintro rfl
      exact absent (inc.elim (fun h => h.1 ▸ kept.1) (fun h => h.1 ▸ kept.2))
    obtain ⟨ll, lr, rl, rr⟩ := separated_cuts different side
    have awayL : q ≠ k.castSucc := by
      rw [← onePort j inc]
      unfold portColumn
      split <;> assumption
    have awayR : q ≠ k.succ := by
      rw [← onePort j inc]
      unfold portColumn
      split <;> assumption
    have leftNe (a : Bool) : old.coord (b, k.castSucc) ≠ old.coord (a, q) := fun eq =>
      awayL.symm (congrArg Prod.snd (old.distinct kept.1 qm eq))
    have rightNe (a : Bool) : old.coord (b ^^ (word k).switchWalls, k.succ) ≠ old.coord (a, q) := fun eq =>
      awayR.symm (congrArg Prod.snd (old.distinct kept.2 qm eq))
    rw [onePort j inc]
    cases a <;> simp only [link, Bool.false_eq_true, ↓reduceIte, BetweenSlot, BetweenWalls]
    · have l := leftNe false
      have r := rightNe false
      omega
    · have l := leftNe true
      have r := rightNe true
      omega

/-- Inserting an enclosing tunnel in a fixed partial wall order is
equivalent to finding two slots satisfying the seam, turn, and
same-side link comparisons. -/
theorem exists_extension_iff_slots (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {required : Finset (Column n)} (kept : required ⊆ columns) :
    (∃ extension : PartialWallOrder first word (insert g columns),
      SameComparisons columns extension.coord old.coord ∧
      ∀ i ∈ required, InsideTunnel (coordinateInterval extension.coord i) (coordinateInterval extension.coord g)) ↔
    ∃ lo hi, InsertionSlots old g required lo hi := by
  constructor
  · rintro ⟨extension, preserved, inside⟩
    obtain ⟨lo, hi, slots, _⟩ := slots_of_extension old absent turns kept extension preserved inside
    exact ⟨lo, hi, slots⟩
  · rintro ⟨lo, hi, slots⟩
    exact ⟨insertTunnel old absent turns slots, insertTunnel_preserves old absent turns slots kept⟩

/-- An extension exposing specified walls exists exactly when the seam
and link slots also satisfy the exposure requirements on those walls. -/
theorem exists_extension_iff_slots_with_exposure (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    {required : Finset (Column n)} (kept : required ⊆ columns)
    (ports : Set (Nat × Wall n))
    (active : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ insert g columns) :
    (∃ extension : PartialWallOrder first word (insert g columns),
      SameComparisons columns extension.coord old.coord ∧
      (∀ i ∈ required, InsideTunnel (coordinateInterval extension.coord i) (coordinateInterval extension.coord g)) ∧
      (∀ parity p, (parity, p) ∈ ports → extension.Exposed parity p)) ↔
    ∃ lo hi, InsertionSlots old g required lo hi ∧
      ∀ parity p, (parity, p) ∈ ports → ExposureSlots old g lo hi parity p := by
  constructor
  · rintro ⟨extension, preserved, inside, exposed⟩
    obtain ⟨lo, hi, slots, compare⟩ := slots_of_extension old absent turns kept extension preserved inside
    refine ⟨lo, hi, slots, fun parity p hp => ?_⟩
    exact (insertTunnel_exposed_iff old absent turns slots (active hp) parity).mp
      ((SameComparisons.exposed_iff compare (active hp) parity).mpr (exposed parity p hp))
  · rintro ⟨lo, hi, slots, exposed⟩
    obtain ⟨preserved, inside⟩ := insertTunnel_preserves old absent turns slots kept
    exact ⟨insertTunnel old absent turns slots, preserved, inside, fun parity p hp =>
      (insertTunnel_exposed_iff old absent turns slots (active hp) parity).mpr (exposed parity p hp)⟩

/-- A partial order on all columns compresses to a full tunnel wall order. -/
theorem PartialWallOrder.complete (p : PartialWallOrder first word columns) (all : ∀ i, i ∈ columns) :
    ∃ layout : TunnelWallOrder first word,
      SameComparisons columns (fun a => (layout.wallRank a).val) p.coord := by
  obtain ⟨layout, compare⟩ := exists_wall_order_of_coordinates p.coord
    (fun a b => p.distinct (all a.2) (all b.2))
    (fun i => p.ordered i (all i))
    (fun {i j} ne => p.laminar (all i) (all j) ne)
    (fun j => p.step j ⟨all _, all _⟩)
    (fun j k => p.links j k ⟨all _, all _⟩ ⟨all _, all _⟩)
  exact ⟨layout, fun {_ _} _ _ => compare _ _⟩

/-- Restriction to a set of columns retains the constraints between
their walls and their internal links. -/
def PartialWallOrder.restrict (layout : TunnelWallOrder first word) (columns : Finset (Column n)) :
    PartialWallOrder first word columns :=
  ⟨fun p => (layout.wallRank p).val,
    fun _ _ _ _ eq => layout.distinct (Fin.ext eq),
    fun g _ => layout.ordered g,
    fun _ _ ne => layout.laminar ne,
    fun j _ => layout.step j,
    fun j k _ _ => layout.links j k⟩

/-- For noncrossing links on the same folded side, the endpoints
of one link agree on lying between the endpoints of the other. -/
theorem _root_.MapFolding.TunnelWallOrder.link_endpoints_between_iff
    (layout : TunnelWallOrder first word) {k j : Fin n}
    (different : k ≠ j) (side : k.val % 2 = j.val % 2) (a b : Bool) :
    BetweenWalls (layout.wallRank (a,k.castSucc)).val (layout.wallRank (a ^^ (word k).switchWalls,k.succ)).val
        (layout.wallRank (b,j.castSucc)).val ↔
      BetweenWalls (layout.wallRank (a,k.castSucc)).val (layout.wallRank (a ^^ (word k).switchWalls,k.succ)).val
        (layout.wallRank (b ^^ (word j).switchWalls,j.succ)).val := by
  obtain ⟨ll, lr, rl, rr⟩ := separated_cuts different side
  have walls {p q : Wall n} (different : p.2 ≠ q.2) : (layout.wallRank p).val ≠ (layout.wallRank q).val :=
    fun eq => different (congrArg Prod.snd (layout.distinct (Fin.ext eq)))
  exact (not_alternates_iff_between_walls (walls ll) (walls lr) (walls rl) (walls rr)).mp
    (layout.links k j different side a b)

/-- The endpoints of a crease crossing the boundary of a partial
order have equivalent exposure to the retained links on that side.
At a ray the two corresponding walls have opposite Boolean tags. -/
theorem PartialWallOrder.exposed_iff_across_incident_cut
    (layout : TunnelWallOrder first word) (absent : g ∉ columns)
    {j : Fin n} (incident : IncidentCut columns g j) (a : Bool) :
    (PartialWallOrder.restrict layout columns).Exposed (j.val % 2) (a, portColumn g j) ↔
      (PartialWallOrder.restrict layout columns).Exposed (j.val % 2) (a ^^ (word j).switchWalls, g) := by
  let old := PartialWallOrder.restrict layout columns
  have flip (k : Fin n) (kept : RetainedCut columns k) (side : k.val % 2 = j.val % 2) (b : Bool) :
      BetweenWalls (old.coord (link word k b).1) (old.coord (link word k b).2)
        (old.coord (a, portColumn g j)) ↔
      BetweenWalls (old.coord (link word k b).1) (old.coord (link word k b).2)
        (old.coord (a ^^ (word j).switchWalls, g)) := by
    have different : k ≠ j := by
      intro eq
      subst k
      exact absent (incident.elim (fun e => e.1 ▸ kept.1) (fun e => e.1 ▸ kept.2))
    rcases incident with ⟨h, _⟩ | ⟨h, _⟩
    · have swap : ((a ^^ (word j).switchWalls) ^^ (word j).switchWalls) = a := by
        cases a <;> cases (word j).switchWalls <;> rfl
      simpa only [← h, portColumn, ↓reduceIte, swap, old, PartialWallOrder.restrict, link] using
        (layout.link_endpoints_between_iff different side b (a ^^ (word j).switchWalls)).symm
    · simpa only [← h, portColumn, incident_left_ne_right j, ↓reduceIte, old, PartialWallOrder.restrict, link] using layout.link_endpoints_between_iff different side b a
  constructor
  · intro free k kept side w
    exact fun inside => free k kept side w ((flip k kept side w).mpr inside)
  · intro free k kept side w
    exact fun inside => free k kept side w ((flip k kept side w).mp inside)

/-- The new tunnel can enclose all retained tunnels exactly when each
incident wall is exposed on its own folded side. -/
theorem outermost_extension_iff_exposed (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word) :
    (∃ extension : PartialWallOrder first word (insert g columns),
      SameComparisons columns extension.coord old.coord ∧
      ∀ i ∈ columns, InsideTunnel (coordinateInterval extension.coord i) (coordinateInterval extension.coord g)) ↔
    (∀ j k : Fin n, IncidentCut columns g j → RetainedCut columns k → j.val % 2 = k.val % 2 →
      ∀ a b, let e := link word k b
        ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j))) := by
  rw [exists_extension_iff_slots old absent turns (required := columns) (fun _ h => h)]
  constructor
  · rintro ⟨lo, hi, slots⟩ j k incident retained parity a b
    have left := outermost_slot_bounds slots (p := (link word k b).1) retained.1
    have right := outermost_slot_bounds slots (p := (link word k b).2) retained.2
    have notBetween : ¬ BetweenSlot (old.coord (link word k b).1) (old.coord (link word k b).2)
        (if a then hi else lo) := by
      cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, BetweenSlot] <;> omega
    exact fun inside => notBetween ((slots.links j k incident retained parity a b).mpr inside)
  · intro exposed
    let hi := (Finset.univ : Finset (Wall n)).sup (fun p => old.coord p + 1)
    have bound (p : Wall n) : old.coord p < hi :=
      Finset.le_sup (f := fun q => old.coord q + 1) (Finset.mem_univ p)
    refine ⟨0, hi, ⟨Nat.zero_le _, ?_, fun i _ => ⟨Nat.zero_le _, bound _⟩,
      fun j _ => ⟨Nat.zero_le _, bound _⟩, ?_⟩⟩
    · intro i _
      have lowWall := bound (false, i)
      have highWall := bound (true, i)
      unfold BetweenSlot
      omega
    · intro j k incident retained parity a b
      have notInside := exposed j k incident retained parity a b
      have left := bound (link word k b).1
      have right := bound (link word k b).2
      constructor
      · intro atSlot
        exfalso
        cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, BetweenSlot] at atSlot <;> omega
      · intro inside
        exact (notInside inside).elim

/-- For outermost insertion, incident walls must be exposed in the old
order. A retained wall required to stay exposed must also lie between
the walls of any newly joined port on that side. -/
def OutermostExposure (old : PartialWallOrder first word columns) (g : Column n)
    (ports : Set (Nat × Wall n)) : Prop :=
  (∀ j : Fin n, IncidentCut columns g j → ∀ a, old.Exposed (j.val % 2) (a, portColumn g j)) ∧
  (∀ parity p, (parity, p) ∈ ports → p.2 ∈ columns → old.Exposed parity p ∧
    ∀ j : Fin n, IncidentCut columns g j → j.val % 2 = parity →
      old.coord (false, portColumn g j) ≤ old.coord p ∧
        old.coord p ≤ old.coord (true, portColumn g j))

/-- Outermost insertion admits the specified exposed walls exactly
when the incident ports and retained walls satisfy the exposure criterion. -/
theorem outermost_extension_with_exposure_iff
    (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word)
    (ports : Set (Nat × Wall n))
    (active : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ insert g columns) :
    (∃ extension : PartialWallOrder first word (insert g columns),
      SameComparisons columns extension.coord old.coord ∧
      (∀ i ∈ columns, InsideTunnel
        (coordinateInterval extension.coord i) (coordinateInterval extension.coord g)) ∧
      (∀ parity p, (parity, p) ∈ ports → extension.Exposed parity p)) ↔
    OutermostExposure old g ports := by
  have outerIff := outermost_extension_iff_exposed old absent turns
  have slotsIff := exists_extension_iff_slots old absent turns (required := columns) (fun _ h => h)
  have portIff := exists_extension_iff_slots_with_exposure old absent turns
    (required := columns) (fun _ h => h) ports active
  constructor
  · rintro ⟨extension, preserved, inside, require⟩
    have exposed := outerIff.mp ⟨extension, preserved, inside⟩
    obtain ⟨lo, hi, slots, bySlot⟩ := portIff.mp ⟨extension, preserved, inside, require⟩
    exact ⟨fun j hj a k hk same b => exposed j k hj hk same.symm a b,
      fun parity p hp => (outermost_exposureSlots_iff absent slots (active hp) parity).mp (bySlot parity p hp)⟩
  · rintro ⟨incidentExposed, retainedExposed⟩
    have outer := outerIff.mpr
      (fun j k hj hk same a b => incidentExposed j hj a k hk same.symm b)
    obtain ⟨lo, hi, slots⟩ := slotsIff.mp outer
    exact portIff.mpr ⟨lo, hi, slots, fun parity p hp =>
      (outermost_exposureSlots_iff absent slots (active hp) parity).mpr (retainedExposed parity p hp)⟩

private def eewWord : List Junction := [.east, .east, .west]

private def eewRetained : Finset (Column eewWord.length) := {1, 2, 3}

private def eewOld : PartialWallOrder false eewWord.get eewRetained where
  coord p := if p.1 then ([0, 4, 3, 5] : List Nat).get p.2 else ([0, 1, 2, 0] : List Nat).get p.2
  distinct := by unfold Set.InjOn; decide
  ordered := by decide
  laminar := by unfold LaminarTunnels coordinateInterval BelowTunnel InsideTunnel; decide
  step := by
    intro j
    have bound : j.val < 3 := j.isLt
    have casesJ : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ := by
      simp only [Fin.ext_iff]
      omega
    rcases casesJ with rfl | rfl | rfl
    · intro retained
      exact ((by decide : (0 : Column eewWord.length) ∉ eewRetained) retained.1).elim
    · intro _
      change 1 < 2 ∧ 3 < 4
      decide
    · intro _
      change 0 < 2 ∧ 3 < 5
      decide
  links := by unfold RetainedCut linkCrosses Alternates; decide

/-- For the EEW diagram's top gap, a legitimate order on the lower
three tunnels admits insertion around the overlapping gaps, but needs
a container outside the top gap. This distinguishes slot insertion
from always putting the highest gap at the two layer extremes. -/
theorem eew_outermost_can_fail :
    (∃ lo hi, InsertionSlots eewOld 0 {1, 2} lo hi) ∧
      ¬ (∃ extension : PartialWallOrder false eewWord.get (insert 0 eewRetained),
        SameComparisons eewRetained extension.coord eewOld.coord ∧
        ∀ i ∈ eewRetained, InsideTunnel (coordinateInterval extension.coord i)
          (coordinateInterval extension.coord 0)) := by
  constructor
  · refine ⟨1, 5, ⟨by decide, ?_, ?_, ?_, ?_⟩⟩
    · unfold BetweenSlot; decide
    · decide
    · unfold IncidentCut portColumn; decide
    · unfold IncidentCut RetainedCut BetweenSlot BetweenWalls portColumn; decide
  · intro extended
    have absent : (0 : Column eewWord.length) ∉ eewRetained := by decide
    have turns : EnclosingTurns eewRetained 0 eewWord.get := by unfold EnclosingTurns IncidentCut; decide
    have exposed := (outermost_extension_iff_exposed eewOld absent turns).mp extended
    have bad := exposed ⟨0, by decide⟩ ⟨2, by decide⟩ (by unfold IncidentCut; decide)
      (by unfold RetainedCut; decide) (by decide) false false
    apply bad
    unfold BetweenWalls
    decide

end MapFolding.TunnelInsertion
