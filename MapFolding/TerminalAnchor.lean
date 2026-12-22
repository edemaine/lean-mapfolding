import MapFolding.TerminalTurn

/-! Place a new enclosing tunnel beside the walls of an old anchor
tunnel. An attaching port can lie inside the anchor when its walls
have the same relation to every retained link on the page. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}
variable {columns : Finset (Column n)} {g : Column n}

/-- A link contains the slot immediately outside a tunnel wall. -/
def BetweenOuterSlot (a b wall : Nat) (upper : Bool) : Prop :=
  if upper then (a ≤ wall ∧ wall < b) ∨ (b ≤ wall ∧ wall < a)
  else (a < wall ∧ wall ≤ b) ∨ (b < wall ∧ wall ≤ a)

theorem betweenOuterSlot_iff_of_ne {a b wall : Nat} (upper : Bool)
    (neA : a ≠ wall) (neB : b ≠ wall) :
    BetweenOuterSlot a b wall upper ↔ BetweenWalls a b wall := by
  cases upper <;> simp only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem betweenSlot_iff_betweenOuterSlot (lo hi wall : Nat) (upper : Bool) :
    BetweenSlot lo hi (if upper then wall + 1 else wall) ↔ BetweenOuterSlot lo hi wall upper := by
  cases upper
  · rfl
  · simp only [BetweenSlot, BetweenOuterSlot, ite_true]
    omega

/-- The slot just outside an anchor is inside exactly its strict
containing tunnels. -/
theorem PartialWallOrder.between_outer_anchor_slot (old : PartialWallOrder first word columns)
    {a i : Column n} (am : a ∈ columns) (im : i ∈ columns) (upper : Bool) :
    BetweenSlot (old.coord (false, i)) (old.coord (true, i))
        (if upper then old.coord (true, a) + 1 else old.coord (false, a)) ↔
      InsideTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord i) := by
  have widthA := old.ordered a am
  have widthI := old.ordered i im
  by_cases eq : a = i
  · subst i
    cases upper <;> simp only [BetweenSlot, InsideTunnel, coordinateInterval, Bool.false_eq_true,
      ite_false, ite_true] <;> omega
  · rcases old.laminar am im eq with ab | ba | inside | encloses <;> cases upper <;>
      simp only [BelowTunnel, InsideTunnel, coordinateInterval, BetweenSlot, Bool.false_eq_true,
        ite_false, ite_true] at * <;> omega

/-- A ceiling can span two anchors with the same strict containers
when both attaching ports and the required tunnels fit between their
outer walls. Each new wall must match the retained link intervals of
its attaching wall. -/
theorem InsertionSlots.across_anchors (old : PartialWallOrder first word columns)
    {lo hi : Column n} (lm : lo ∈ columns) (hm : hi ∈ columns)
    (before : old.coord (false, lo) ≤ old.coord (true, hi))
    (containers : ∀ i ∈ columns,
      InsideTunnel (coordinateInterval old.coord lo) (coordinateInterval old.coord i) ↔
        InsideTunnel (coordinateInterval old.coord hi) (coordinateInterval old.coord i))
    (ports : ∀ j, IncidentCut columns g j → old.coord (false, lo) ≤ old.coord (false, portColumn g j) ∧
      old.coord (true, portColumn g j) ≤ old.coord (true, hi))
    (agree : ∀ j k, IncidentCut columns g j → RetainedCut columns k → j.val % 2 = k.val % 2 →
      ∀ a b, let e := link word k b
        BetweenOuterSlot (old.coord e.1) (old.coord e.2)
            (old.coord (a, if a then hi else lo)) a ↔
          BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j)))
    {required : Finset (Column n)}
    (fits : ∀ i ∈ required, old.coord (false, lo) ≤ old.coord (false, i) ∧
      old.coord (true, i) ≤ old.coord (true, hi)) :
    InsertionSlots old g required (old.coord (false, lo)) (old.coord (true, hi) + 1) := by
  refine ⟨before.trans (Nat.le_succ _), ?_, ?_, ?_, ?_⟩
  · intro i im
    exact (old.between_outer_anchor_slot lm im false).trans
      ((containers i im).trans (old.between_outer_anchor_slot hm im true).symm)
  · exact fun i im => (fits i im).imp_right Nat.lt_succ_of_le
  · exact fun j inc => (ports j inc).imp_right Nat.lt_succ_of_le
  · intro j k inc kept side a b
    let e := link word k b
    refine Iff.trans ?_ (agree j k inc kept side a b)
    change BetweenSlot (old.coord e.1) (old.coord e.2)
        (if a then old.coord (true, hi) + 1 else old.coord (false, lo)) ↔
      BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, if a then hi else lo)) a
    cases a
    · rfl
    · exact betweenSlot_iff_betweenOuterSlot _ _ _ true


/-- Two anchors specify the span of a ceiling in the retained order. -/
structure SpanAnchorPlacement (old : PartialWallOrder first word columns)
    (g : Column n) (required : Finset (Column n)) (left right : Column n) : Prop where
  left_mem : left ∈ columns
  right_mem : right ∈ columns
  ordered : old.coord (false, left) ≤ old.coord (true, right)
  containers : ∀ i ∈ columns,
    InsideTunnel (coordinateInterval old.coord left) (coordinateInterval old.coord i) ↔
      InsideTunnel (coordinateInterval old.coord right) (coordinateInterval old.coord i)
  contains : ∀ i ∈ required, old.coord (false, left) ≤ old.coord (false, i) ∧
    old.coord (true, i) ≤ old.coord (true, right)
  ports : ∀ j, IncidentCut columns g j → old.coord (false, left) ≤ old.coord (false, portColumn g j) ∧
    old.coord (true, portColumn g j) ≤ old.coord (true, right)
  agrees : ∀ j k, IncidentCut columns g j → RetainedCut columns k → j.val % 2 = k.val % 2 →
    ∀ a b, let e := link word k b
      BetweenOuterSlot (old.coord e.1) (old.coord e.2)
          (old.coord (a, if a then right else left)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j))

theorem SpanAnchorPlacement.slots {old : PartialWallOrder first word columns}
    {required : Finset (Column n)} {left right : Column n}
    (placement : SpanAnchorPlacement old g required left right) :
    InsertionSlots old g required (old.coord (false, left)) (old.coord (true, right) + 1) :=
  InsertionSlots.across_anchors old placement.left_mem placement.right_mem placement.ordered
    placement.containers placement.ports placement.agrees placement.contains

/-- If a placement encloses an old tunnel, each slot can be taken
next to an extreme wall of the enclosed tunnels. -/
theorem InsertionSlots.exists_span_anchors {old : PartialWallOrder first word columns}
    {required : Finset (Column n)} {lo hi : Nat} (slots : InsertionSlots old g required lo hi)
    (kept : required ⊆ columns) (someRequired : required.Nonempty) :
    ∃ left right, SpanAnchorPlacement old g required left right := by
  classical
  let enclosed := columns.filter (fun i => lo ≤ old.coord (false, i) ∧ old.coord (true, i) < hi)
  have requiredMem (i : Column n) (im : i ∈ required) : i ∈ enclosed :=
    Finset.mem_filter.mpr ⟨kept im, slots.contains i im⟩
  obtain ⟨p, pm⟩ := someRequired
  have nonempty : enclosed.Nonempty := ⟨p, requiredMem p pm⟩
  obtain ⟨left, lm, earliest⟩ := Finset.exists_min_image enclosed (fun i => old.coord (false, i)) nonempty
  obtain ⟨right, rm, latest⟩ := Finset.exists_max_image enclosed (fun i => old.coord (true, i)) nonempty
  have leftOld := (Finset.mem_filter.mp lm).1
  have rightOld := (Finset.mem_filter.mp rm).1
  have leftBounds := (Finset.mem_filter.mp lm).2
  have rightBounds := (Finset.mem_filter.mp rm).2
  have inSpan {i : Column n} (im : i ∈ columns) (a : Bool)
      (below : lo ≤ old.coord (a, i)) (above : old.coord (a, i) < hi) :
      i ∈ enclosed := by
    have same := slots.seams i im
    have width := old.ordered _ im
    refine Finset.mem_filter.mpr ⟨im, ?_⟩
    cases a <;> unfold BetweenSlot at same <;> omega
  have before (wall : Wall n) (wm : wall.2 ∈ columns) :
      lo ≤ old.coord wall ↔ old.coord (false, left) ≤ old.coord wall := by
    constructor
    · intro lower
      by_cases atTop : hi ≤ old.coord wall
      · exact (old.ordered _ leftOld).le.trans (leftBounds.2.le.trans atTop)
      · have m := inSpan wm wall.1 lower (Nat.lt_of_not_ge atTop)
        obtain ⟨a, i⟩ := wall
        have min := earliest i m
        have width := old.ordered i wm
        cases a
        · exact min
        · exact min.trans width.le
    · exact leftBounds.1.trans
  have after (wall : Wall n) (wm : wall.2 ∈ columns) :
      old.coord wall < hi ↔ old.coord wall ≤ old.coord (true, right) := by
    constructor
    · intro upper
      by_cases atBottom : old.coord wall < lo
      · exact atBottom.le.trans (rightBounds.1.trans (old.ordered _ rightOld).le)
      · have m := inSpan wm wall.1 (Nat.le_of_not_gt atBottom) upper
        obtain ⟨a, i⟩ := wall
        have max := latest i m
        have width := old.ordered i wm
        cases a
        · exact width.le.trans max
        · exact max
    · exact (·.trans_lt rightBounds.2)
  have lowSlot (a b : Wall n) (am : a.2 ∈ columns) (bm : b.2 ∈ columns) :
      BetweenSlot (old.coord a) (old.coord b) lo ↔
        BetweenSlot (old.coord a) (old.coord b) (old.coord (false, left)) := by
    simp only [BetweenSlot, ← not_le, before a am, before b bm]
  have highSlot (a b : Wall n) (am : a.2 ∈ columns) (bm : b.2 ∈ columns) :
      BetweenSlot (old.coord a) (old.coord b) hi ↔
        BetweenSlot (old.coord a) (old.coord b) (old.coord (true, right) + 1) := by
    simp only [BetweenSlot, ← not_lt, after a am, after b bm, Nat.lt_succ_iff]
  refine ⟨left, right, leftOld, rightOld, (earliest _ rm).trans (old.ordered _ rightOld).le, ?_, ?_, ?_, ?_⟩
  · intro i im
    exact (old.between_outer_anchor_slot leftOld im false).symm.trans
      ((lowSlot (false, i) (true, i) im im).symm.trans
        ((slots.seams i im).trans ((highSlot (false, i) (true, i) im im).trans
          (old.between_outer_anchor_slot rightOld im true))))
  · intro i im
    exact ⟨(before _ (kept im)).mp (slots.contains i im).1, (after _ (kept im)).mp (slots.contains i im).2⟩
  · intro j inc
    exact ⟨(before _ (port_mem inc)).mp (slots.turns j inc).1, (after _ (port_mem inc)).mp (slots.turns j inc).2⟩
  · intro j k inc retained side a b
    let e := link word k b
    have left := lowSlot e.1 e.2 retained.1 retained.2
    have right := highSlot e.1 e.2 retained.1 retained.2
    have region := slots.links j k inc retained side a b
    cases a
    · exact left.symm.trans region
    · exact (betweenSlot_iff_betweenOuterSlot _ _ _ true).symm.trans (right.symm.trans region)

/-- A ceiling that encloses a required old tunnel can be inserted
exactly when its two extreme enclosed walls furnish anchor slots. -/
theorem exists_extension_iff_span_anchors (old : PartialWallOrder first word columns)
    (absent : g ∉ columns) (turns : EnclosingTurns columns g word) {required : Finset (Column n)}
    (kept : required ⊆ columns) (someRequired : required.Nonempty) :
    (∃ extension : PartialWallOrder first word (insert g columns),
      SameComparisons columns extension.coord old.coord ∧
      ∀ i ∈ required, InsideTunnel (coordinateInterval extension.coord i) (coordinateInterval extension.coord g)) ↔
    ∃ left right, SpanAnchorPlacement old g required left right := by
  rw [exists_extension_iff_slots old absent turns kept]
  constructor
  · rintro ⟨_, _, slots⟩
    exact slots.exists_span_anchors kept someRequired
  · rintro ⟨_, _, placement⟩
    exact ⟨_, _, placement.slots⟩

/-- An anchor supplies the slots for an enclosing tunnel whenever it
contains the ports and its walls agree with theirs on incident pages. -/
theorem InsertionSlots.around_anchor (old : PartialWallOrder first word columns)
    {q : Column n} (qm : q ∈ columns)
    (ports : ∀ j, IncidentCut columns g j → portColumn g j = q ∨
      InsideTunnel (coordinateInterval old.coord (portColumn g j)) (coordinateInterval old.coord q))
    (agree : ∀ j k, IncidentCut columns g j → RetainedCut columns k → j.val % 2 = k.val % 2 →
      ∀ a b, let e := link word k b
        BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
          BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j)))
    {required : Finset (Column n)}
    (inside : ∀ i ∈ required, i = q ∨
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord q)) :
    InsertionSlots old g required (old.coord (false, q)) (old.coord (true, q) + 1) := by
  have width := old.ordered q qm
  have bounds {i : Column n} (box : i = q ∨
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord q)) :
      old.coord (false, q) ≤ old.coord (false, i) ∧ old.coord (true, i) ≤ old.coord (true, q) := by
    rcases box with rfl | contained
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨contained.1.le, contained.2.le⟩
  apply InsertionSlots.across_anchors old qm qm width.le (fun _ _ => Iff.rfl)
    (fun j inc => bounds (ports j inc))
  · simpa only [ite_self] using agree
  · exact fun i im => bounds (inside i im)

variable {cols : Finset (Column n)}

def BetweenInnerSlot (a b wall : Nat) (upper : Bool) : Prop :=
  BetweenSlot a b (if upper then wall else wall + 1)

theorem PartialWallOrder.between_inner_anchor_slot (old : PartialWallOrder first word cols)
    {a i : Column n} (am : a ∈ cols) (im : i ∈ cols) (upper : Bool) :
    BetweenInnerSlot (old.coord (false,i)) (old.coord (true,i)) (old.coord (upper,a)) upper ↔
      a = i ∨ InsideTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord i) := by
  have wideA := old.ordered a am
  have wideI := old.ordered i im
  by_cases eq : a = i
  · subst i
    cases upper <;> simp [BetweenInnerSlot, BetweenSlot, wideA]
  · rcases old.laminar am im eq with ab | ba | inside | encloses <;> cases upper <;>
      simp only [BetweenInnerSlot, BetweenSlot, BelowTunnel, InsideTunnel, coordinateInterval,
        Bool.false_eq_true, ite_false, ite_true, eq, false_or] at * <;> omega

/-- An enclosing turn can be inserted immediately inside the walls of its
anchor when its ports and required gaps lie inside the anchor. -/
theorem InsertionSlots.inside_anchor (old : PartialWallOrder first word cols)
    {g anchor : Column n} (am : anchor ∈ cols) {required : Finset (Column n)}
    (contains : ∀ i ∈ required, InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord anchor))
    (ports : ∀ j, IncidentCut cols g j →
      InsideTunnel (coordinateInterval old.coord (portColumn g j)) (coordinateInterval old.coord anchor))
    (agree : ∀ j k : Fin n, IncidentCut cols g j → RetainedCut cols k → j.val % 2 = k.val % 2 →
      ∀ a b, let e := link word k b
        BetweenInnerSlot (old.coord e.1) (old.coord e.2) (old.coord (a,anchor)) a ↔
          BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a,portColumn g j))) :
    InsertionSlots old g required (old.coord (false,anchor) + 1) (old.coord (true,anchor)) := by
  refine ⟨old.ordered anchor am, ?_, ?_, ?_, ?_⟩
  · intro i im
    exact (old.between_inner_anchor_slot am im false).trans (old.between_inner_anchor_slot am im true).symm
  · intro i im
    exact ⟨Nat.succ_le_of_lt (contains i im).1, (contains i im).2⟩
  · intro j inc
    exact ⟨Nat.succ_le_of_lt (ports j inc).1, (ports j inc).2⟩
  · intro j k inc kept side a b
    cases a
    · exact agree j k inc kept side false b
    · exact agree j k inc kept side true b

/-- When the anchor encloses all retained tunnels, its inner slots share
each link region of the attaching port if the anchor's turns enclose that
port's link partner and the other retained links leave the port exposed. -/
theorem InsertionSlots.inside_enclosing_anchor (old : PartialWallOrder first word cols)
    {g anchor : Column n} (am : anchor ∈ cols) {required : Finset (Column n)}
    (requiredMem : required ⊆ cols) (away : ∀ i ∈ required, i ≠ anchor)
    (all : ∀ i ∈ cols, i ≠ anchor →
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord anchor))
    (portsAway : ∀ j, IncidentCut cols g j → portColumn g j ≠ anchor)
    (bands : ∀ j k : Fin n, IncidentCut cols g j → RetainedCut cols k → j.val % 2 = k.val % 2 →
      (k.castSucc = anchor ∧ word k = .east ∧
        InsideTunnel (coordinateInterval old.coord k.succ) (coordinateInterval old.coord (portColumn g j))) ∨
      (k.succ = anchor ∧ word k = .west ∧
        InsideTunnel (coordinateInterval old.coord k.castSucc) (coordinateInterval old.coord (portColumn g j))) ∨
      (k.castSucc ≠ anchor ∧ k.succ ≠ anchor ∧
        ∀ a b, let e := link word k b
          ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a,portColumn g j)))) :
    InsertionSlots old g required (old.coord (false,anchor) + 1) (old.coord (true,anchor)) := by
  apply InsertionSlots.inside_anchor old am (fun i ri => all i (requiredMem ri) (away i ri))
    (fun j inc => all _ (port_mem inc) (portsAway j inc))
  intro j k inc kept side a b
  have within := all (portColumn g j) (port_mem inc) (portsAway j inc)
  have width := old.ordered (portColumn g j) (port_mem inc)
  have leftWidth := old.ordered k.castSucc kept.1
  have rightWidth := old.ordered k.succ kept.2
  rcases bands j k inc kept side with ⟨atL, east, inner⟩ | ⟨atR, west, inner⟩ | ⟨neL, neR, outside⟩
  · cases a <;> cases b <;>
      simp only [link, east, Junction.switchWalls, Bool.xor_false, atL, BetweenInnerSlot, BetweenSlot,
        BetweenWalls, coordinateInterval, InsideTunnel, Bool.false_eq_true, ite_false, ite_true] at inner within ⊢ <;> omega
  · cases a <;> cases b <;>
      simp only [link, west, Junction.switchWalls, Bool.xor_false, atR, BetweenInnerSlot, BetweenSlot,
        BetweenWalls, coordinateInterval, InsideTunnel, Bool.false_eq_true, ite_false, ite_true] at inner within ⊢ <;> omega
  · have l := all _ kept.1 neL
    have r := all _ kept.2 neR
    refine iff_of_false ?_ (outside a b)
    cases a <;> cases b <;> cases ray : (word k).switchWalls <;>
      simp only [link, ray, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        BetweenInnerSlot, BetweenSlot, coordinateInterval, InsideTunnel, Bool.false_eq_true, ite_false, ite_true]
        at l r ⊢ <;> omega

/-- Insert a tunnel just inside its anchor and around every other
retained tunnel, preserving all old wall comparisons. -/
theorem exists_layout_inside_only_anchor (old : PartialWallOrder first word cols)
    {g anchor : Column n} (am : anchor ∈ cols) (absent : g ∉ cols)
    (full : ∀ i, i ∈ insert g cols) (turns : EnclosingTurns cols g word)
    (all : ∀ i ∈ cols, i ≠ anchor →
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord anchor))
    (portsAway : ∀ j, IncidentCut cols g j → portColumn g j ≠ anchor)
    (bands : ∀ j k : Fin n, IncidentCut cols g j → RetainedCut cols k → j.val % 2 = k.val % 2 →
      (k.castSucc = anchor ∧ word k = .east ∧
        InsideTunnel (coordinateInterval old.coord k.succ) (coordinateInterval old.coord (portColumn g j))) ∨
      (k.succ = anchor ∧ word k = .west ∧
        InsideTunnel (coordinateInterval old.coord k.castSucc) (coordinateInterval old.coord (portColumn g j))) ∨
      (k.castSucc ≠ anchor ∧ k.succ ≠ anchor ∧
        ∀ a b, let e := link word k b
          ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a,portColumn g j)))) :
    ∃ layout : TunnelWallOrder first word,
      (∀ a b : Wall n, a.2 ∈ cols → b.2 ∈ cols →
        (layout.wallRank a < layout.wallRank b ↔ old.coord a < old.coord b)) ∧
      InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank anchor) ∧
      ∀ i ∈ cols, i ≠ anchor →
        InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank g) := by
  classical
  let required := cols.erase anchor
  have kept : required ⊆ cols := fun _ mem => (Finset.mem_erase.mp mem).2
  have away (i : Column n) (mem : i ∈ required) : i ≠ anchor := (Finset.mem_erase.mp mem).1
  let slots := InsertionSlots.inside_enclosing_anchor old am kept away all portsAway bands
  let inserted := insertTunnel old absent turns slots
  have compares := insertTunnel_preserves old absent turns slots kept
  obtain ⟨layout, cmp⟩ := inserted.complete full
  have ranks (a b : Wall n) : layout.wallRank a < layout.wallRank b ↔ inserted.coord a < inserted.coord b :=
    cmp (full a.2) (full b.2)
  refine ⟨layout, fun a b ma mb => (ranks a b).trans (compares.1 ma mb), ?_, ?_⟩
  · refine ⟨(ranks (false,anchor) (false,g)).mpr ?_, (ranks (true,g) (true,anchor)).mpr ?_⟩
    · have ne : anchor ≠ g := fun eq => absent (eq ▸ am)
      change insertCoord old.coord g (old.coord (false,anchor) + 1) (old.coord (true,anchor)) (false,anchor) <
        insertCoord old.coord g (old.coord (false,anchor) + 1) (old.coord (true,anchor)) (false,g)
      simp [insertCoord, ne]
      omega
    · have ne : anchor ≠ g := fun eq => absent (eq ▸ am)
      change insertCoord old.coord g (old.coord (false,anchor) + 1) (old.coord (true,anchor)) (true,g) <
        insertCoord old.coord g (old.coord (false,anchor) + 1) (old.coord (true,anchor)) (true,anchor)
      simp [insertCoord, ne]
  · intro i mem diff
    have h := compares.2 i (Finset.mem_erase.mpr ⟨diff,mem⟩)
    exact ⟨(ranks (false,g) (false,i)).mpr h.1, (ranks (true,i) (true,g)).mpr h.2⟩

end MapFolding.TunnelInsertion

namespace MapFolding.TunnelWallOrder

open StackAssembly TunnelInsertion

variable {n : Nat} {first : Bool} {word : Fin (n + 1) → Junction}

/-- A final west turn can span two anchors with the same strict
containers, preserving the order of all prefix walls. -/
theorem exists_layout_after_terminal_west_across_anchors
    (old : TunnelWallOrder first (word ∘ Fin.castSucc)) (west : word (Fin.last n) = .west)
    (lo hi : Fin (n + 1))
    (containers : ∀ i : Fin (n + 1),
      InsideTunnel (wallInterval old.wallRank lo) (wallInterval old.wallRank i) ↔
        InsideTunnel (wallInterval old.wallRank hi) (wallInterval old.wallRank i))
    (port : old.wallRank (false, lo) ≤ old.wallRank (false, Fin.last n) ∧
      old.wallRank (true, Fin.last n) ≤ old.wallRank (true, hi))
    (agree : ∀ k : Fin n, k.val % 2 = n % 2 → ∀ a b,
      let e := link (word ∘ Fin.castSucc) k b
      BetweenOuterSlot (old.wallRank e.1).val (old.wallRank e.2).val (old.wallRank (a, if a then hi else lo)).val a ↔
        BetweenWalls (old.wallRank e.1).val (old.wallRank e.2).val (old.wallRank (a, Fin.last n)).val) :
    ∃ full : TunnelWallOrder first word,
      (∀ a b : Wall n, full.wallRank (a.1, a.2.castSucc) < full.wallRank (b.1, b.2.castSucc) ↔
        old.wallRank a < old.wallRank b) ∧
      ∀ i : Fin (n + 1), (old.wallRank (false, lo) ≤ old.wallRank (false, i) ∧ old.wallRank (true, i) ≤ old.wallRank (true, hi)) →
        InsideTunnel (wallInterval full.wallRank i.castSucc) (wallInterval full.wallRank (Fin.last (n + 1))) := by
  classical
  obtain ⟨prior, prefixCmp, _⟩ := old.exists_layout_after_terminal_turn false west
  let g := Fin.last (n + 1)
  let cols := (Finset.univ : Finset (Column (n + 1))).erase g
  let base := PartialWallOrder.restrict prior cols
  let lift (a : Wall n) : Wall (n + 1) := (a.1, a.2.castSucc)
  let copies := Finset.univ.filter (fun i : Fin (n + 1) =>
    old.wallRank (false, lo) ≤ old.wallRank (false, i) ∧ old.wallRank (true, i) ≤ old.wallRank (true, hi))
  let required := copies.image Fin.castSucc
  have keep (p : Fin (n + 1)) : p.castSucc ∈ cols := by simp [cols, g, Fin.castSucc_ne_last]
  have kept : required ⊆ cols := by
    intro i m
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp m
    exact keep p
  have absent : g ∉ cols := by simp [cols]
  have endCut {j : Fin (n + 1)} (inc : IncidentCut cols g j) : j = Fin.last n := by
    rcases inc with ⟨bad, _⟩ | ⟨atLast, _⟩
    · exact (Fin.castSucc_ne_last j bad).elim
    · exact Fin.succ_injective _ atLast
  have castCut {k : Fin (n + 1)} (retained : RetainedCut cols k) :
      ∃ j : Fin n, k = j.castSucc := by
    induction k using Fin.lastCases with
    | last => exact (absent retained.2).elim
    | cast j => exact ⟨j, rfl⟩
  have endPort {j : Fin (n + 1)} (inc : IncidentCut cols g j) :
      portColumn g j = (Fin.last n).castSucc := by
    rw [endCut inc, portColumn, ite_eq_right (Fin.castSucc_ne_last _)]
  have turns : EnclosingTurns cols g word := by
    intro j inc
    rw [endCut inc, ite_eq_right (Fin.castSucc_ne_last _)]
    exact west
  have cmp (a b : Wall n) : base.coord (lift a) < base.coord (lift b) ↔ old.wallRank a < old.wallRank b :=
    prefixCmp a b
  have box (p q : Fin (n + 1)) :
      InsideTunnel (coordinateInterval base.coord p.castSucc) (coordinateInterval base.coord q.castSucc) ↔
        InsideTunnel (wallInterval old.wallRank p) (wallInterval old.wallRank q) :=
    and_congr (cmp (false, q) (false, p)) (cmp (true, p) (true, q))
  have width (p q : Wall n) : base.coord (lift p) ≤ base.coord (lift q) ↔
      old.wallRank p ≤ old.wallRank q := by
    simpa only [not_lt] using not_congr (cmp q p)
  have fits (i : Fin (n + 1))
      (bounds : old.wallRank (false, lo) ≤ old.wallRank (false, i) ∧
        old.wallRank (true, i) ≤ old.wallRank (true, hi)) :
      base.coord (false, lo.castSucc) ≤ base.coord (false, i.castSucc) ∧
        base.coord (true, i.castSucc) ≤ base.coord (true, hi.castSucc) :=
    ⟨(width _ _).mpr bounds.1, (width _ _).mpr bounds.2⟩
  have between : base.coord (false, lo.castSucc) ≤ base.coord (true, hi.castSucc) :=
    (fits (Fin.last n) port).1.trans
      ((base.ordered _ (keep (Fin.last n))).le.trans (fits (Fin.last n) port).2)
  have slots : InsertionSlots base g required (base.coord (false, lo.castSucc))
      (base.coord (true, hi.castSucc) + 1) := by
    apply InsertionSlots.across_anchors base (keep lo) (keep hi) between
    · intro i m
      have ne : i ≠ Fin.last (n + 1) := fun eq => absent (show Fin.last (n + 1) ∈ cols from eq ▸ m)
      obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last ne
      exact (box lo r).trans ((containers r).trans (box hi r).symm)
    · intro j inc
      rw [endPort inc]
      exact fits _ port
    · intro j k inc keptCut same a b
      obtain ⟨t, rfl⟩ := castCut keptCut
      have region := agree t (by simpa only [endCut inc, Fin.val_last, Fin.val_castSucc] using same.symm) a b
      rw [endPort inc]
      let e := link (word ∘ Fin.castSucc) t b
      cases a
      · change BetweenOuterSlot (base.coord (lift e.1)) (base.coord (lift e.2)) (base.coord (lift (false, lo))) false ↔
          BetweenWalls (base.coord (lift e.1)) (base.coord (lift e.2)) (base.coord (lift (false, Fin.last n)))
        simpa only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ← not_lt,
          cmp, ← Fin.lt_def, e] using region
      · change BetweenOuterSlot (base.coord (lift e.1)) (base.coord (lift e.2)) (base.coord (lift (true, hi))) true ↔
          BetweenWalls (base.coord (lift e.1)) (base.coord (lift e.2)) (base.coord (lift (true, Fin.last n)))
        simpa only [BetweenOuterSlot, BetweenWalls, ite_true, ← not_lt, cmp, ← Fin.lt_def, e] using region
    · intro i hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      exact fits p (Finset.mem_filter.mp hp).2
  obtain ⟨next, preserves, encloses⟩ := (exists_extension_iff_slots base absent turns kept).mpr ⟨_, _, slots⟩
  have all (i : Column (n + 1)) : i ∈ insert g cols := by simp [cols]
  obtain ⟨full, fullCmp⟩ := next.complete all
  refine ⟨full, ?_, fun i fits => ?_⟩
  · intro a b
    exact (fullCmp (all _) (all _)).trans
      ((preserves (keep a.2) (keep b.2)).trans (cmp a b))
  · have req : i.castSucc ∈ required :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fits⟩, rfl⟩
    have wrapped := encloses _ req
    exact ⟨(fullCmp (all _) (all _)).mpr wrapped.1, (fullCmp (all _) (all _)).mpr wrapped.2⟩

/-- A final west turn can enclose an anchor and the tunnels inside
it while preserving the order of all prefix walls. -/
theorem exists_layout_after_terminal_west_around_anchor
    (old : TunnelWallOrder first (word ∘ Fin.castSucc)) (west : word (Fin.last n) = .west)
    (q : Fin (n + 1))
    (port : Fin.last n = q ∨
      InsideTunnel (wallInterval old.wallRank (Fin.last n)) (wallInterval old.wallRank q))
    (agree : ∀ k : Fin n, k.val % 2 = n % 2 → ∀ a b,
      let e := link (word ∘ Fin.castSucc) k b
      BetweenOuterSlot (old.wallRank e.1).val (old.wallRank e.2).val (old.wallRank (a, q)).val a ↔
        BetweenWalls (old.wallRank e.1).val (old.wallRank e.2).val (old.wallRank (a, Fin.last n)).val) :
    ∃ full : TunnelWallOrder first word,
      (∀ a b : Wall n, full.wallRank (a.1, a.2.castSucc) < full.wallRank (b.1, b.2.castSucc) ↔
        old.wallRank a < old.wallRank b) ∧
      ∀ i : Fin (n + 1), (i = q ∨ InsideTunnel (wallInterval old.wallRank i) (wallInterval old.wallRank q)) →
        InsideTunnel (wallInterval full.wallRank i.castSucc) (wallInterval full.wallRank (Fin.last (n + 1))) := by

  have bounds (i : Fin (n + 1)) (fits : i = q ∨ InsideTunnel (wallInterval old.wallRank i) (wallInterval old.wallRank q)) :
      old.wallRank (false, q) ≤ old.wallRank (false, i) ∧ old.wallRank (true, i) ≤ old.wallRank (true, q) := by
    rcases fits with rfl | inside
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨inside.1.le, inside.2.le⟩
  obtain ⟨full, compares, encloses⟩ := old.exists_layout_after_terminal_west_across_anchors west q q
    (fun _ => Iff.rfl) (bounds _ port) (by simpa only [ite_self] using agree)
  exact ⟨full, compares, fun i hi => encloses i (bounds i hi)⟩

/-- Walls inside the same tunnel at a ray meet the same link intervals.
The slots just outside either contained tunnel meet those intervals too. -/
theorem betweenOuterSlot_iff_at_ray_of_inside {short : List Junction}
    (layout : TunnelWallOrder first short.get) {k : Fin short.length} (ray : (short.get k).switchWalls = true)
    {p q host : Fin (short.length + 1)} (incident : host = k.castSucc ∨ host = k.succ)
    (pInside : InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank host))
    (qInside : InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank host))
    (a b : Bool) :
    let e := link short.get k b
    BetweenOuterSlot (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (a, q)).val a ↔
      BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (a, p)).val := by
  have separated := layout.disjoint_ray_columns k ray
  have left := layout.ordered k.castSucc
  have right := layout.ordered k.succ
  have port := layout.ordered p
  have anchor := layout.ordered q
  cases direction : GluingCandidate.goingRight short k.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, direction, Bool.false_eq_true, ite_false, ite_true] at separated <;>
    rcases separated with below | below <;> rcases incident with rfl | rfl <;>
    cases a <;> cases b <;>
    simp only [link, ray, Bool.true_xor, Bool.false_xor, Bool.not_true, BetweenOuterSlot,
      BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;>
    simp only [BelowTunnel, InsideTunnel, wallInterval] at below pInside qInside <;> omega

end MapFolding.TunnelWallOrder
