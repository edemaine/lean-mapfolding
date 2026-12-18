import MapFolding.AcceptedGapPairing

/-! Each paired gap in an accepted tree comes with its checked wall slices.
For a gap between two runs, those slices supply indexed ray pairs. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree RayMatching

variable {word : List Junction} {exterior : WordPoint word}
variable {t : Tree (Prepared.all word exterior).length 3}

/-- Slots use the prepared mouths at cuts and the incident mouth at a
turn. Both ends of an exterior gap have no finite walls. -/
def Slot.mouth : Slot t → Mouth word.length
  | .port a => a.openedMouth
  | .inner j => j.innerMouth
  | .leftExterior => ⟨true, none, none, 0⟩
  | .rightExterior => ⟨false, none, none, 0⟩

/-- The state carried between successive checked gaps on a run. -/
def Slot.state : Slot t → Option GapState
  | .port a => endpointState a.cut.state (a.cut.port a.2)
  | _ => none

private theorem TreePort.Strip.checkFacing {a b : TreePort t} (strip : a.Strip b)
    (rightward : a.openedMouth.rightward = true) :
    checkFacingWithCoverage word a.openedMouth b.openedMouth (Slot.port a).state (Slot.port b).state = true := by
  obtain ⟨s⟩ := connection_portStrip caps strip.2
  obtain ⟨dLeft, dRight, _, _⟩ := readStrip_fields s.read
  rcases s.mouths with ⟨atA, atB, before, after⟩ | ⟨atA, _, _, _⟩
  · have m := Option.some.inj (a.openedMouth_read.symm.trans atA)
    have n := Option.some.inj (b.openedMouth_read.symm.trans atB)
    have checked := s.checked
    rw [before, after] at checked
    rw [m, n]
    exact checked
  · have m := Option.some.inj (a.openedMouth_read.symm.trans atA)
    rw [m, dRight] at rightward
    contradiction

private theorem TreePort.Finite.checkFacing {a : TreePort t} {j : Turn word} (h : a.Finite j) :
    (if a.openedMouth.rightward then
      checkFacingWithCoverage word a.openedMouth j.innerMouth (Slot.port a).state none
    else
      checkFacingWithCoverage word j.innerMouth a.openedMouth none (Slot.port a).state) = true := by
  simpa only [checkFiniteCap, a.openedMouth_read, h.closes_at_inner, Slot.state] using h.2.1

private theorem TreePort.Finite.cap_direction {a : TreePort t} {j : Turn word} (h : a.Finite j) :
    j.innerMouth.rightward = !a.openedMouth.rightward := by
  obtain ⟨_, _, _, _, _, eq, _⟩ := finiteCap_target h.closes_at_inner
  exact congrArg Mouth.rightward eq

private theorem opening_checkFacing {a b : TreePort t} (lower : a.OpeningLower) (tip : b.OpeningTip) :
    checkFacingWithCoverage word a.openedMouth b.openedMouth (Slot.port a).state (Slot.port b).state = true := by
  obtain ⟨up, down, _, read, _⟩ := opening_strip_read b.openedMouth_read tip.2
  have checked := tip.2
  simp only [checkOpeningStrip, read, b.openedMouth_read, tip.fields.2.1, Option.isNone_none, Bool.true_and] at checked
  simpa only [lower.mouth_eq read, Slot.state, lower.2, endpointState] using checked

/-- Both facing mouths of any accepted gap pass the same strip check,
including capped gaps and the strip on the lower side of the opening. -/
theorem Linked.checkFacing (valid : ValidTree (searchOracles word exterior caps) t)
    {a b : Slot t} (link : Linked a b) (rightward : a.mouth.rightward = true) :
    checkFacingWithCoverage word a.mouth b.mouth a.state b.state = true := by
  cases link with
  | strip h => exact h.checkFacing rightward
  | cap h =>
    simp only [Slot.mouth] at rightward
    simpa only [Slot.mouth, Slot.state, rightward, ite_true] using h.checkFacing
  | @capBack a j h =>
    have opposite := h.cap_direction
    simp only [Slot.mouth] at rightward
    rw [rightward] at opposite
    have left : a.openedMouth.rightward = false := by
      cases dir : a.openedMouth.rightward <;> simp [dir] at opposite ⊢
    simpa only [Slot.mouth, Slot.state, left, Bool.false_eq_true, ite_false] using h.checkFacing
  | opening lower tip => exact opening_checkFacing lower tip
  | openingBack _ tip =>
    simp only [Slot.mouth] at rightward
    rw [tip.fields.1] at rightward
    contradiction
  | start h =>
    simp [Slot.mouth, checkFacingWithCoverage, readStrip, boundarySlice, h.direction valid,
      h.no_walls.1, h.no_walls.2]
  | startBack h =>
    simp only [Slot.mouth] at rightward
    rw [h.direction valid] at rightward
    contradiction
  | finish h =>
    simp [Slot.mouth, checkFacingWithCoverage, readStrip, boundarySlice, h.direction valid,
      h.no_walls.1, h.no_walls.2]
  | finishBack _ => contradiction

/-- A checked link directed from its right-facing end to its left-facing end. -/
abbrev FacingLink (t : Tree (Prepared.all word exterior).length 3) :=
  {ab : Slot t × Slot t // Linked ab.1 ab.2 ∧ ab.1.mouth.rightward = true}

namespace FacingLink

abbrev left (link : FacingLink t) : Slot t := link.val.1
abbrev right (link : FacingLink t) : Slot t := link.val.2

theorem checked (valid : ValidTree (searchOracles word exterior caps) t) (link : FacingLink t) :
    checkFacingWithCoverage word link.left.mouth link.right.mouth link.left.state link.right.state = true :=
  link.property.1.checkFacing valid link.property.2

theorem read (valid : ValidTree (searchOracles word exterior caps) t) (link : FacingLink t) :
    ∃ top bottom, readStrip word link.left.mouth link.right.mouth = some (top, bottom) := by
  have checked := link.checked valid
  cases h : readStrip word link.left.mouth link.right.mouth with
  | none => simp [checkFacingWithCoverage, h] at checked
  | some rays => exact ⟨rays.1, rays.2, rfl⟩

private theorem faces_left (valid : ValidTree (searchOracles word exterior caps) t) (link : FacingLink t) :
    link.right.mouth.rightward = false := by
  obtain ⟨top, bottom, read⟩ := link.read valid
  exact (readStrip_fields read).2.1

theorem eq_of_common_slot (valid : ValidTree (searchOracles word exterior caps) t)
    (first second : FacingLink t) (s : Slot t)
    (a : first.left = s ∨ first.right = s) (b : second.left = s ∨ second.right = s) :
    first = second := by
  rcases a with left₁ | right₁ <;> rcases b with left₂ | right₂
  · have eq := left₁.trans left₂.symm
    have other := second.property.1
    change Linked second.left second.right at other
    rw [← eq] at other
    have same := (Slot.existsUnique_partner valid first.left).unique first.property.1 other
    exact Subtype.ext (Prod.ext eq same)
  · have dir := first.property.2
    change first.left.mouth.rightward = true at dir
    rw [left₁, ← right₂, second.faces_left valid] at dir
    contradiction
  · have dir := second.property.2
    change second.left.mouth.rightward = true at dir
    rw [left₂, ← right₁, first.faces_left valid] at dir
    contradiction
  · have eq := right₁.trans right₂.symm
    have other := second.property.1.symm
    change Linked second.right second.left at other
    rw [← eq] at other
    have same := (Slot.existsUnique_partner valid first.right).unique first.property.1.symm other
    exact Subtype.ext (Prod.ext same eq)

end FacingLink

/-- A facing gap whose upper and lower walls are both on finite runs. -/
abbrev FiniteLink (t : Tree (Prepared.all word exterior).length 3) :=
  {link : FacingLink t // link.left.mouth.upper.isSome = true ∧ link.left.mouth.lower.isSome = true}

/-- The indexed strip check for one gap, retaining the particular word
indices and the coverage states of the gap. -/
structure IndexedMatch (link : FacingLink t) where
  tl : Fin (word.length + 1)
  tr : Fin (word.length + 1)
  bl : Fin (word.length + 1)
  br : Fin (word.length + 1)
  topLeft : link.left.mouth.upper = some tl
  topRight : link.right.mouth.upper = some tr
  bottomLeft : link.left.mouth.lower = some bl
  bottomRight : link.right.mouth.lower = some br
  top : List Ray
  bottom : List Ray
  readTop : runSlice word tl tr = some top
  readBottom : runSlice word bl br = some bottom
  matching : IndexedStripMatch word tl tr bl br link.left.state link.right.state

private theorem finite_boundary {l r : Option (Fin (word.length + 1))} {slice : Option (List Ray)}
    (finite : l.isSome = true) (read : boundarySlice word l r = some slice) :
    ∃ a b rays, l = some a ∧ r = some b ∧ slice = some rays ∧ runSlice word a b = some rays := by
  cases l with
  | none => simp at finite
  | some a =>
    cases r with
    | none => simp [boundarySlice] at read
    | some b =>
      cases wall : runSlice word a b with
      | none => simp [boundarySlice, wall] at read
      | some rays =>
        simp [boundarySlice, wall] at read
        exact ⟨a, b, rays, rfl, rfl, read.symm, wall⟩

/-- The finite-wall matcher applies uniformly to active strips and finite caps. -/
theorem FiniteLink.exists_indexedMatch (valid : ValidTree (searchOracles word exterior caps) t)
    (link : FiniteLink t) : Nonempty (IndexedMatch link.val) := by
  obtain ⟨u, l, read⟩ := link.val.read valid
  obtain ⟨_, _, top, bottom⟩ := readStrip_fields read
  obtain ⟨tl, tr, topRays, topLeft, topRight, someTop, readTop⟩ := finite_boundary link.property.1 top
  obtain ⟨bl, br, bottomRays, bottomLeft, bottomRight, someBottom, readBottom⟩ := finite_boundary link.property.2 bottom
  rw [someTop, someBottom] at read
  obtain ⟨matching⟩ := checkFacingWithCoverage_indexed read (link.val.checked valid) topLeft topRight bottomLeft bottomRight
  exact ⟨⟨tl, tr, bl, br, topLeft, topRight, bottomLeft, bottomRight,
    topRays, bottomRays, readTop, readBottom, matching⟩⟩

/-- Choose a successful local match once for each finite gap. -/
noncomputable def FiniteLink.indexedMatch (valid : ValidTree (searchOracles word exterior caps) t)
    (link : FiniteLink t) : IndexedMatch link.val :=
  Classical.choice (link.exists_indexedMatch valid)

open AcceptedBoundary Boundary

private theorem TreePort.Strip.step {a b : TreePort t} (h : a.Strip b) :
    Step (searchOracles word exterior caps) t (a.1.val, a.2) (b.1.val, nextPort b.2) :=
  h.1.elim (fun edge => .descend edge h.2) (fun edge => .ascend edge h.2.symm)

private theorem TreePort.Strip.wall_segment
    {root : Fin (Prepared.all word exterior).length} {child}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) {a b : TreePort (.node root child)} (h : a.Strip b)
    (rightward : a.openedMouth.rightward = true)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (aOther : a.cut.candidate.station ≠ exterior) (bOther : b.cut.candidate.station ≠ exterior)
    (above : Bool) {l r : Fin (word.length + 1)}
    (leftWall : a.openedMouth.wallGap above = some l) (rightWall : b.openedMouth.wallGap above = some r)
    {j : Fin word.length} (mem : j ∈ sliceIndices word l r) :
    let p := if above then a else b
    let q := if above then b else a
    let face := if above then goingRight word j.val else !goingRight word j.val
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j face)
    ∃ i : Fin trace.beforeLast.length,
      trace.segment i = ((p.1.val, p.2), (q.1.val, nextPort q.2)) ∧ trace.Covers i x := by
  obtain ⟨s⟩ := connection_portStrip caps h.2
  obtain ⟨dLeft, dRight, _, _⟩ := readStrip_fields s.read
  rcases s.mouths with ⟨atA, atB, _, _⟩ | ⟨atA, _, _, _⟩
  · change mouth word a.cut.state.gluing (a.cut.port a.2) = some s.left at atA
    change mouth word b.cut.state.gluing (b.cut.port b.2) = some s.right at atB
    rw [Option.some.inj (a.openedMouth_read.symm.trans atA)] at leftWall
    rw [Option.some.inj (b.openedMouth_read.symm.trans atB)] at rightWall
    have span : WallSpan word (some l) (some r) := by
      rw [← leftWall, ← rightWall]
      cases above
      · exact s.wall_spans.1
      · exact s.wall_spans.2
    have dirEq := congrArg (fun n : Nat => n % 2 == 0) (runNumber_sliceIndex span mem)
    change goingRight word j.val = goingRight word l.val at dirEq
    obtain ⟨lo, hi⟩ := (mem_sliceIndices l r j).mp mem
    have inside := (letterCode_inside_checked_wall a.cut b.cut a.2 b.2 s atA atB aOther bOther
      opened above leftWall rightWall j _).mpr ⟨lo, hi, by rfl⟩
    let startA := a.cut.oriented_mouth_bounds a.2 (accepted_cut_orientation caps valid a.1.val a.1.property) atA
    let startB := b.cut.oriented_mouth_bounds b.2 (accepted_cut_orientation caps valid b.1.val b.1.property) atB
    have wallOrder := (s.finite_foot_interval a.cut b.cut a.2 b.2 atA atB aOther bOther above leftWall rightWall).1
    dsimp only [startA, startB] at *
    cases above
    · simp only [Bool.false_eq_true, ↓reduceIte] at inside wallOrder ⊢
      rw [Set.uIoo_comm, Set.uIoo_of_le wallOrder] at inside
      rw [← dirEq] at inside
      have loFoot := startB.1
      have hiFoot := startA.2
      rw [dRight] at loFoot
      rw [dLeft] at hiFoot
      change b.cut.cut.start b.2 = b.cut.contacts.wallFoot (b.cut.port b.2) false at loFoot
      change a.cut.cut.stop a.2 = a.cut.contacts.wallFoot (a.cut.port a.2) false at hiFoot
      rw [← loFoot, ← hiFoot] at inside
      exact trace.covers_step valid b.1.property h.symm.step inside.1.le inside.2
    · simp only [↓reduceIte] at inside wallOrder ⊢
      rw [Set.uIoo_of_le wallOrder, ← dirEq] at inside
      have loFoot := startA.1
      have hiFoot := startB.2
      rw [dLeft] at loFoot
      rw [dRight] at hiFoot
      change a.cut.cut.start a.2 = a.cut.contacts.wallFoot (a.cut.port a.2) true at loFoot
      change b.cut.cut.stop b.2 = b.cut.contacts.wallFoot (b.cut.port b.2) true at hiFoot
      rw [← loFoot, ← hiFoot] at inside
      exact trace.covers_step valid a.1.property h.step inside.1.le inside.2
  · change mouth word a.cut.state.gluing (a.cut.port a.2) = some s.right at atA
    rw [Option.some.inj (a.openedMouth_read.symm.trans atA), dRight] at rightward
    contradiction

private theorem TreePort.Finite.wall_segment
    {root : Fin (Prepared.all word exterior).length} {child}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) {p : TreePort (.node root child)} {k : Turn word} (h : p.Finite k)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) {g r : Fin (word.length + 1)}
    (wall : p.openedMouth.wallGap above = some g) (tip : k.innerMouth.wallGap above = some r)
    (same : runNumber word g.val = runNumber word r.val)
    {j : Fin word.length} (mem : j ∈ sliceIndices word g r) :
    let face := if above then goingRight word j.val else !goingRight word j.val
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j face)
    ∃ i : Fin trace.beforeLast.length,
      trace.segment i = ((p.1.val, p.2), (p.1.val, nextPort p.2)) ∧ trace.Covers i x := by
  have run := runNumber_sliceIndex_of_same_run same mem
  have dirEq := congrArg (fun n : Nat => n % 2 == 0) run
  change goingRight word j.val = goingRight word g.val at dirEq
  obtain ⟨lo, hi⟩ := (mem_sliceIndices g r j).mp mem
  have inside := finite_cap_wall_letters p.cut p.2
    (accepted_cut_orientation caps valid p.1.val p.1.property) p.openedMouth_read
    h.closes_at_inner h.2.1 opened above wall tip j _ lo hi
    (congrArg (fun d : Bool => if above then d else !d) dirEq)
  have off : (searchOracles word exterior caps).active p.1.val p.2 = false := by
    rw [searchOracles_active_eq]
    exact h.1
  exact trace.covers_step valid p.1.property (.cap p.1.property off) inside.1.le inside.2

/-- The two ends of a finite wall in the trace. In a cap the same
station port supplies both visits. -/
structure WallSegment {root : Fin (Prepared.all word exterior).length} {child}
    (trace : Trace caps root child) (a b : Slot (.node root child)) (above : Bool) (x : Nat) where
  index : Fin trace.beforeLast.length
  port : TreePort (.node root child)
  atSlot : a = .port port ∨ b = .port port
  departure : (trace.segment index).1 = (port.1.val, port.2)
  covers : trace.Covers index x
  left : ∀ p, a = .port p →
    if above then (trace.segment index).1 = (p.1.val, p.2)
    else (trace.segment index).2 = (p.1.val, nextPort p.2)
  right : ∀ p, b = .port p →
    if above then (trace.segment index).2 = (p.1.val, nextPort p.2)
    else (trace.segment index).1 = (p.1.val, p.2)

private theorem Linked.wall_segment
    {root : Fin (Prepared.all word exterior).length} {child}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) {a b : Slot (.node root child)} (link : Linked a b)
    (rightward : a.mouth.rightward = true)
    (upperA : a.mouth.upper.isSome = true) (lowerA : a.mouth.lower.isSome = true)
    (upperB : b.mouth.upper.isSome = true) (lowerB : b.mouth.lower.isSome = true)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) {l r : Fin (word.length + 1)}
    (leftWall : a.mouth.wallGap above = some l) (rightWall : b.mouth.wallGap above = some r)
    (span : WallSpan word (some l) (some r)) {j : Fin word.length}
    (mem : j ∈ sliceIndices word l r) :
    let face := if above then goingRight word j.val else !goingRight word j.val
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j face)
    Nonempty (WallSegment trace a b above x) := by
  cases link with
  | @strip a b checked =>
    obtain ⟨i, atPorts, cover⟩ := checked.wall_segment valid trace rightward opened
      (a.finite_mouth_not_opening upperA lowerA) (b.finite_mouth_not_opening upperB lowerB)
      above leftWall rightWall mem
    cases above
    · exact ⟨⟨i, b, Or.inr rfl, congrArg Prod.fst atPorts, cover,
        fun _ eq => Slot.port.inj eq ▸ congrArg Prod.snd atPorts,
        fun _ eq => Slot.port.inj eq ▸ congrArg Prod.fst atPorts⟩⟩
    · exact ⟨⟨i, a, Or.inl rfl, congrArg Prod.fst atPorts, cover,
        fun _ eq => Slot.port.inj eq ▸ congrArg Prod.fst atPorts,
        fun _ eq => Slot.port.inj eq ▸ congrArg Prod.snd atPorts⟩⟩
  | cap checked =>
    obtain ⟨i, atPorts, cover⟩ := checked.wall_segment valid trace opened above leftWall rightWall
      span.1 mem
    exact ⟨⟨i, _, Or.inl rfl, congrArg Prod.fst atPorts, cover,
      fun _ eq => Slot.port.inj eq ▸ (by cases above; exacts [congrArg Prod.snd atPorts, congrArg Prod.fst atPorts]),
      fun _ eq => by cases eq⟩⟩
  | capBack checked =>
    have reverseMem : j ∈ sliceIndices word r l := sliceIndices_comm word l r ▸ mem
    obtain ⟨i, atPorts, cover⟩ := checked.wall_segment valid trace opened above rightWall leftWall
      span.1.symm reverseMem
    exact ⟨⟨i, _, Or.inr rfl, congrArg Prod.fst atPorts, cover, (fun _ eq => by cases eq),
      fun _ eq => Slot.port.inj eq ▸ (by cases above; exacts [congrArg Prod.fst atPorts, congrArg Prod.snd atPorts])⟩⟩
  | opening lower _ => simp [Slot.mouth, lower.no_lower] at lowerA
  | openingBack _ tip => simp [Slot.mouth, tip.fields.1] at rightward
  | start _ => simp [Slot.mouth] at upperA
  | startBack _ => simp [Slot.mouth] at upperB
  | finish _ => simp [Slot.mouth] at upperB
  | finishBack _ => simp [Slot.mouth] at upperA

/-- Wall indices in physical left-to-right order. The lower wall is
viewed from above and the upper wall from below. -/
def IndexedMatch.wallIndices {link : FacingLink t} (data : IndexedMatch link) (above : Bool) :
    List (Fin word.length) :=
  if above then sliceIndices word data.bl data.br else sliceIndices word data.tl data.tr

/-- A marker on a finite wall belongs to a trace segment departing from
one of the gap's own ports. -/
theorem IndexedMatch.wall_segment
    {root : Fin (Prepared.all word exterior).length} {child}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) {link : FacingLink (.node root child)} (data : IndexedMatch link)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) {j : Fin word.length} (mem : j ∈ data.wallIndices above) :
    let face := if above then goingRight word j.val else !goingRight word j.val
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j face)
    Nonempty (WallSegment trace link.left link.right above x) := by
  have wall := fun {l r : Fin (word.length + 1)} => link.property.1.wall_segment valid trace link.property.2
    (by simp [data.topLeft]) (by simp [data.bottomLeft])
    (by simp [data.topRight]) (by simp [data.bottomRight]) opened above (l := l) (r := r)
  cases above
  · exact wall data.topLeft data.topRight (runSlice_span data.readTop) mem
  · exact wall data.bottomLeft data.bottomRight (runSlice_span data.readBottom) mem

/-- A ray occurrence on one physical face belongs to at most one checked
finite gap, including finite caps. -/
theorem IndexedMatch.unique_wall
    (valid : ValidTree (searchOracles word exterior caps) t)
    {a b : FacingLink t} (first : IndexedMatch a) (second : IndexedMatch b)
    (above : Bool) {j : Fin word.length} (ha : j ∈ first.wallIndices above) (hb : j ∈ second.wallIndices above) :
    a = b := by
  cases t with
  | node root child =>
    obtain ⟨trace⟩ := exists_trace caps valid
    have rootStation := (openStation_isStation (ExteriorCandidate.openContacts_station_eq
      ((Prepared.all word exterior).get root).contacts_eq)).1
    obtain ⟨origin, opened⟩ := stationOnBoundary_exists.mp rootStation
    obtain ⟨left⟩ := first.wall_segment valid trace opened above ha
    obtain ⟨right⟩ := second.wall_segment valid trace opened above hb
    have bound := letterCoordinate_before_end opened j
      (if above then goingRight word j.val else !goingRight word j.val)
    obtain ⟨w, _, unique⟩ := trace.unique_covering_segment valid bound
    have sameIndex := (unique left.index left.covers).trans (unique right.index right.covers).symm
    have visit := left.departure.symm.trans (sameIndex ▸ right.departure)
    have samePort : left.port = right.port := Prod.ext (Subtype.ext (congrArg Prod.fst visit))
      (congrArg (fun v : Visit word exterior => v.2) visit)
    exact FacingLink.eq_of_common_slot valid a b (.port left.port) left.atSlot (samePort.symm ▸ right.atSlot)

theorem IndexedMatch.rays {link : FacingLink t} (data : IndexedMatch link) {a b : Fin word.length}
    (matched : data.matching.Matches a b) :
    ∃ color, toRay word[a.val] = some color ∧ toRay word[b.val] = some color := by
  have ray := sliceIndex_isRay data.readTop (List.of_mem_zip matched).1
  cases color : toRay word[a.val] with
  | none => simp [color] at ray
  | some label => exact ⟨label, rfl, (data.matching.matched_color matched).symm.trans color⟩

/-- In the opened boundary order two selected pairs appear in opposite
orders on the upper and lower walls of their gap. -/
theorem IndexedMatch.paired_boundary_order {link : FacingLink t} (data : IndexedMatch link)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {a b c d : Fin word.length} (ac : data.matching.Matches a c) (bd : data.matching.Matches b d)
    (order : sliceOrdinal word data.tl data.tr a < sliceOrdinal word data.tl data.tr b) :
    let upper (j : Fin word.length) := rotated (4 * (word.length + 1)) origin
      (letterCode word j (!goingRight word j.val))
    let lower (j : Fin word.length) := rotated (4 * (word.length + 1)) origin
      (letterCode word j (goingRight word j.val))
    upper b < upper a ∧ lower c < lower d := by
  obtain ⟨aboveA, belowC⟩ := List.of_mem_zip ac
  obtain ⟨aboveB, belowD⟩ := List.of_mem_zip bd
  exact ⟨slice_boundary_order opened (runSlice_span data.readTop) false aboveA aboveB order,
    slice_boundary_order opened (runSlice_span data.readBottom) true
      (data.matching.fromBottom.subset belowC) (data.matching.fromBottom.subset belowD)
      (data.matching.order_preserving ac bd order)⟩

private theorem Linked.has_port {a b : Slot t} (link : Linked a b) :
    ∃ p : TreePort t, a = .port p ∨ b = .port p := by
  cases link with
  | capBack _ | start _ | finishBack _ => exact ⟨_, Or.inr rfl⟩
  | strip _ | cap _ | opening _ _ | openingBack _ _ | startBack _ | finish _ => exact ⟨_, Or.inl rfl⟩

/-- The two walls of a finite gap have a strict vertical comparison
from an incident cut, even if the other end is an inner turn. -/
theorem IndexedMatch.below_walls {link : FacingLink t} (data : IndexedMatch link) :
    Vertical.Below t (gapRun word data.bl) (gapRun word data.tl) := by
  obtain ⟨p, left | right⟩ := link.property.1.has_port
  · have top := data.topLeft
    have bottom := data.bottomLeft
    change link.left = Slot.port p at left
    rw [left] at top bottom
    exact .walls p.1.property p.2 p.openedMouth_read top bottom
  · have top := data.topRight
    have bottom := data.bottomRight
    change link.right = Slot.port p at right
    rw [right] at top bottom
    have upperSpan := runSlice_span data.readTop
    have lowerSpan := runSlice_span data.readBottom
    rw [show gapRun word data.tl = gapRun word data.tr from Fin.ext upperSpan.1,
      show gapRun word data.bl = gapRun word data.br from Fin.ext lowerSpan.1]
    exact .walls p.1.property p.2 p.openedMouth_read top bottom

theorem IndexedMatch.below {link : FacingLink t} (data : IndexedMatch link) {a b : Fin word.length}
    (matched : data.matching.Matches a b) :
    Vertical.Below t (gapRun word b.castSucc) (gapRun word a.castSucc) := by
  obtain ⟨upper, lower⟩ := List.of_mem_zip matched
  have atTop := runNumber_sliceIndex (runSlice_span data.readTop) upper
  have atBottom := runNumber_sliceIndex (runSlice_span data.readBottom) (data.matching.fromBottom.subset lower)
  rw [show gapRun word a.castSucc = gapRun word data.tl from Fin.ext atTop,
    show gapRun word b.castSucc = gapRun word data.bl from Fin.ext atBottom]
  exact data.below_walls

/-- The chosen pairs carry their local coverage and balance checks into
any compatible horizontal layout. -/
theorem IndexedMatch.positioned {link : FacingLink t} (data : IndexedMatch link)
    {x : WordPoint word → Nat} (order : ∀ s u, Horizontal.Before t s u → x s < x u)
    (aligned : ∀ a b, data.matching.Matches a b → x (markerPoint a) = x (markerPoint b)) :
    PositionedTransition (link.left.state.getD GapState.initial) data.matching.exitState
      (indexedMarks word (sliceIndices word data.tl data.tr) (fun j => x (markerPoint j)))
      (indexedMarks word (sliceIndices word data.bl data.br) (fun j => x (markerPoint j))) :=
  data.matching.positioned_on_layout order data.readBottom aligned

end MapFolding.GluingCandidate.AcceptedGap
