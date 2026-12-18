import MapFolding.ComponentPorts
import MapFolding.EndpointReduction

/-! A diagram with at most two gaps per overlap component has a
static stack. The two-gap components each have a forced nesting order.
A component between two interfaces in this case has a spanning gap. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate StackAssembly

/-- Every fiber of the component index has at most two elements. -/
def AtMostTwo {α β : Type*} (index : α → β) : Prop :=
  ∀ {a b c : α}, a ≠ b → index a = index b → index a = index c → c = a ∨ c = b

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

/-- Gaps in the same maximal component are joined by a sequence of
horizontal overlaps. -/
theorem overlap_walk_of_same_top
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) {p q : Gap word}
    (same : RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective p) =
      RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective q)) :
    Relation.ReflTransGen (GapOverlap x) p q := by
  open RayDiagram.Segment in
  let seg := Equiv.ofBijective (RayFaceAccounting.gapSegment order injective)
    (RayFaceAccounting.gapSegment_bijective order injective)
  obtain ⟨s, fromP, fromQ⟩ := (topComponent_eq_iff_common_container checked).mp same
  let both : ConnectedBelow s.height (seg p) (seg q) := ConnectedBelow.trans fromP (ConnectedBelow.symm fromQ)
  have edges (a b : _) (h : OverlapsBelow s.height a b) :
      GapOverlap x (seg.symm a) (seg.symm b) := by
    obtain ⟨u, rfl⟩ := seg.surjective a
    obtain ⟨v, rfl⟩ := seg.surjective b
    simp only [Equiv.symm_apply_apply]
    exact h.2.2
  simpa only [Function.onFun, Equiv.symm_apply_apply] using
    Relation.ReflTransGen.lift seg.symm edges (seg p) (seg q) both.2.2

/-- An overlap-preserving coloring with at most two gaps of each color
certifies that every maximal overlap component has at most two gaps. -/
theorem atMostTwo_of_overlap_coloring {α : Type*} (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (color : Gap word → α) (small : AtMostTwo color)
    (preserves : ∀ {g k}, GapOverlap x g k → color g = color k) :
    AtMostTwo (fun g => RayDiagram.Segment.topComponent checked
      (RayFaceAccounting.gapSegment order injective g)) := by
  have colorOfWalk {g k : Gap word} (walk : Relation.ReflTransGen (GapOverlap x) g k) :
      color g = color k := by
    induction walk with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (preserves edge)
  intro g k m distinct sameGk sameGm
  exact small distinct (colorOfWalk (overlap_walk_of_same_top order injective checked sameGk))
    (colorOfWalk (overlap_walk_of_same_top order injective checked sameGm))

/-- Two gaps in a maximal component of size two overlap directly. -/
theorem overlap_in_two_gap_component
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (top : ∀ g k, blocks.index g = blocks.index k ↔
      RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective g) =
        RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective k))
    {p q : Gap word} (ne : p ≠ q) (same : blocks.index p = blocks.index q)
    (exhaust : ∀ {r}, blocks.index p = blocks.index r → r = p ∨ r = q) :
    GapOverlap x p q := by
  have walk := overlap_walk_of_same_top order injective checked ((top p q).mp same)
  have reaches {g : Gap word} (walk : Relation.ReflTransGen (GapOverlap x) p g) :
      blocks.index p = blocks.index g ∧ (g = p ∨ GapOverlap x p g) := by
    induction walk with
    | refl => exact ⟨rfl, Or.inl rfl⟩
    | @tail b c _ edge ih =>
      have step := ih.1.trans (blocks.overlaps edge)
      refine ⟨step, ?_⟩
      rcases exhaust step with rfl | rfl
      · exact Or.inl rfl
      · rcases exhaust ih.1 with rfl | rfl
        · exact Or.inr edge
        · exact ih.2
  exact (reaches walk).2.resolve_left ne.symm

private def AtGapEnd (x : WordPoint word → Nat) (s : Nat) (g : Gap word) : Prop :=
  s = x (gapLeft word g) ∨ s = x (gapRight word g)

private theorem adjacent_gap_ends (j : Fin word.length) :
    AtGapEnd x (x (markerPoint j)) j.castSucc ∧ AtGapEnd x (x (markerPoint j)) j.succ := by
  have prev : j.castSucc.succ = markerPoint j := rfl
  have next : j.succ.castSucc = markerPoint j := rfl
  constructor
  · cases travel : goingRight word j.val <;> simp [AtGapEnd, gapLeft, gapRight, travel, prev]
  · cases travel : goingRight word (j.val + 1) <;> simp [AtGapEnd, gapLeft, gapRight, travel, next]

/-- Two adjacent interfaces with at most two overlapping gaps in their
common component have a gap spanning the interval between them. -/
theorem exists_spanning_gap_of_two_gap_component
    (order : RayDiagram.WordDrawingOrder x height)
    (small : AtMostTwo blocks.index)
    (overlap : ∀ {p q : Gap word}, p ≠ q → blocks.index p = blocks.index q → GapOverlap x p q)
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (shared : blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k)) :
    ∃ g : Gap word, x (gapLeft word g) ≤ x (markerPoint j) ∧ x (markerPoint k) ≤ x (gapRight word g) := by
  obtain ⟨rayJ, _, _, _, _, _⟩ := blocks.atBoundary j jCross
  obtain ⟨rayK, _, _, _, _, _⟩ := blocks.atBoundary k kCross
  let p := rightTunnelColumn word j
  let q := leftTunnelColumn word k
  let l := x (markerPoint j)
  let r := x (markerPoint k)
  have leftP : x (gapLeft word p) = l := congrArg x (adjacent_ray_gaps j rayJ).2
  have rightQ : x (gapRight word q) = r := congrArg x (adjacent_ray_gaps k rayK).1
  by_contra noSpan
  have pShort : x (gapRight word p) < r := Nat.lt_of_not_ge (fun reaches => noSpan ⟨p, leftP.le, reaches⟩)
  have qShort : l < x (gapLeft word q) := Nat.lt_of_not_ge (fun reaches => noSpan ⟨q, reaches, rightQ.ge⟩)
  have different : p ≠ q := fun eq => qShort.ne (eq ▸ leftP).symm
  have pq := overlap different shared
  have common : x (gapLeft word q) < x (gapRight word p) := pq.2
  let onLeft (g : Gap word) : Prop := blocks.index g < blocks.index p ∨ g = p
  have noTouch {a b : Gap word} {t : Nat} (left : onLeft a) (right : ¬ onLeft b)
      (aEnd : AtGapEnd x t a) (bEnd : AtGapEnd x t b) : False := by
    have aWidth := order.gaps a
    have bWidth := order.gaps b
    have nearLeft : x (gapLeft word a) ≤ t ∧ t ≤ x (gapRight word a) := by
      rcases aEnd with eq | eq <;> omega
    have nearRight : x (gapLeft word b) ≤ t ∧ t ≤ x (gapRight word b) := by
      rcases bEnd with eq | eq <;> omega
    have atRight := le_of_not_gt (fun lt : blocks.index b < blocks.index p => right (Or.inl lt))
    rcases lt_or_eq_of_le atRight with apart | same
    · have after : r ≤ x (gapLeft word b) :=
        rightQ ▸ blocks.geometricOrder (shared ▸ apart)
      rcases left with earlier | rfl
      · have before : x (gapRight word a) ≤ l := leftP ▸ blocks.geometricOrder earlier
        omega
      · omega
    · have eq : b = q := (small different shared same).resolve_left (fun eq => right (Or.inr eq))
      subst b
      rcases left with earlier | rfl
      · have before : x (gapRight word a) ≤ l := leftP ▸ blocks.geometricOrder earlier
        omega
      · rcases aEnd with eqA | eqA <;> rcases bEnd with eqB | eqB <;> omega
  have step (i : Fin word.length) : onLeft i.castSucc ↔ onLeft i.succ := by
    obtain ⟨prev, next⟩ := adjacent_gap_ends (x := x) i
    exact ⟨fun before => by_contradiction fun after => noTouch before after prev next,
      fun after => by_contradiction fun before => noTouch after before next prev⟩
  have fromZero (g : Gap word) : onLeft 0 ↔ onLeft g := by
    induction g using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (step i)
  have notQ : ¬ onLeft q := fun h => h.elim (fun lt => lt.ne shared.symm) different.symm
  exact notQ ((fromZero q).mp ((fromZero p).mpr (Or.inr rfl)))


/-- A wall order that nests every pair of tunnels according to its
height, with ties broken by word position. -/
theorem exists_height_nested_ranks (level : Gap word → Nat) :
    ∃ rank : WallRanks word.length, Function.Injective rank ∧
      (∀ g, rank (false, g) < rank (true, g)) ∧
      (∀ {g k}, g ≠ k → LaminarTunnels (wallInterval rank g) (wallInterval rank k)) ∧
      (∀ {g k}, level g < level k → InsideTunnel (wallInterval rank g) (wallInterval rank k)) := by
  let key (g : Gap word) := toLex (level g, g)
  have keyInjective : Function.Injective key := fun _ _ h => congrArg Prod.snd (toLex.injective h)
  obtain ⟨position, distinct, compare⟩ :=
    exists_rank_of_coordinates (n := word.length + 1) (by simp) keyInjective
  let rank : WallRanks word.length := fun (high, g) =>
    if high then ⟨word.length + 1 + (position g).val, by have := (position g).isLt; omega⟩
    else ⟨word.length - (position g).val, by omega⟩
  have facing (g : Gap word) : (position g).val ≤ word.length := Nat.le_of_lt_succ (position g).isLt
  have lower (g : Gap word) : (rank (false, g)).val = word.length - (position g).val := rfl
  have upper (g : Gap word) : (rank (true, g)).val = word.length + 1 + (position g).val := rfl
  have inj : Function.Injective rank := by
    rintro ⟨a, g⟩ ⟨b, k⟩ same
    have val := congrArg Fin.val same
    have gBound := facing g
    have kBound := facing k
    cases a <;> cases b
    · rw [lower, lower] at val
      exact congrArg (false, ·) (distinct (Fin.ext (by omega)))
    · rw [lower, upper] at val
      omega
    · rw [upper, lower] at val
      omega
    · rw [upper, upper] at val
      exact congrArg (true, ·) (distinct (Fin.ext (by omega)))
  have encloses {g k : Gap word} (lt : position g < position k) :
      InsideTunnel (wallInterval rank g) (wallInterval rank k) := by
    have gBound := facing g
    have kBound := facing k
    simp only [InsideTunnel, wallInterval, lower, upper]
    omega
  refine ⟨rank, inj, fun g => ?_, ?_, fun {_ _} below => encloses ((compare _ _).mpr ?_)⟩
  · change (rank (false, g)).val < (rank (true, g)).val
    rw [lower, upper]
    omega
  · intro g k ne
    rcases lt_or_gt_of_ne (fun eq => ne (distinct eq)) with lt | gt
    · exact Or.inr (Or.inr (Or.inl (encloses lt)))
    · exact Or.inr (Or.inr (Or.inr (encloses gt)))
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl below)

/-- A checked diagram with at most two gaps in each overlap component
admits a static wall order respecting all horizontal overlaps. -/
theorem exists_layout_of_small_components (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (small : AtMostTwo (fun g => RayDiagram.Segment.topComponent checked
      (RayFaceAccounting.gapSegment order injective g))) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  obtain ⟨blocks, top⟩ := exists_blocks first order injective stations checked
  have two : AtMostTwo blocks.index :=
    fun {_ _ _} ne ab ac => small ne ((top _ _).mp ab) ((top _ _).mp ac)
  have overlap {g k : Gap word} (ne : g ≠ k) (same : blocks.index g = blocks.index k) : GapOverlap x g k :=
    overlap_in_two_gap_component blocks order injective checked top ne same (two ne same)
  let level (g : Gap word) := height (gapRun word g)
  obtain ⟨rank, distinct, ordered, laminar, contains⟩ := exists_height_nested_ranks level
  have endpoints (j : Fin word.length) : j.castSucc ≠ j.succ := by
    intro eq
    have val := congrArg Fin.val eq
    change j.val = j.val + 1 at val
    omega
  have step (j : Fin word.length) (same : blocks.index j.castSucc = blocks.index j.succ) :
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ) := by
    have distinctRun := DiagramCut.gap_run_ne_of_overlap order.gaps (endpoints j) (overlap (endpoints j) same)
    have ray : (word.get j).switchWalls = false :=
      Bool.eq_false_iff.mpr (fun switch => distinctRun (ray_same_run j switch))
    cases kind : word.get j with
    | north => rw [kind] at ray; cases ray
    | south => rw [kind] at ray; cases ray
    | east => exact contains (order.east j kind)
    | west => exact contains (order.west j kind)
  have ports : blocks.PortConditions rank := by
    constructor
    · intro j k ne side jSame _ same _ _
      obtain ⟨ll, _, rl, _⟩ := TunnelWallOrder.separated_cuts ne side
      exact False.elim ((two (endpoints j) jSame same).elim (fun h => ll h.symm) (fun h => rl h.symm))
    · intro j k side jCross kSame a b e f port mem here
      have ne : j ≠ k := fun eq => jCross (eq ▸ kSame)
      obtain ⟨ll, lr, rl, rr⟩ := TunnelWallOrder.separated_cuts ne side
      have eq := two (endpoints k) kSame here.symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> rcases eq with eq | eq
      · exact (ll eq).elim
      · exact (lr eq).elim
      · exact (rl eq).elim
      · exact (rr eq).elim
    · intro j k side jCross kCross shared
      obtain ⟨rayJ, sepJ, _⟩ := blocks.atBoundary j jCross
      obtain ⟨rayK, sepK, _⟩ := blocks.atBoundary k kCross
      obtain ⟨g, reachesJ, reachesK⟩ :=
        exists_spanning_gap_of_two_gap_component blocks order two overlap jCross kCross shared
      have before : x (markerPoint j) < x (markerPoint k) := by
        rw [← congrArg x (adjacent_ray_gaps j rayJ).2, ← congrArg x (adjacent_ray_gaps k rayK).1]
        by_cases equal : rightTunnelColumn word j = leftTunnelColumn word k
        · rw [equal]
          exact order.gaps _
        · exact (overlap equal shared).1
      exact (Blocks.opposite_sides_of_gap_meeting_separators order injective stations checked
        sepJ sepK before reachesJ reachesK side).elim
  obtain ⟨layout, respects, _⟩ := blocks.exists_layout_of_port_conditions rank injective
    (fun _ eq => distinct eq) ordered (fun ne _ => laminar ne) (fun below _ => contains below) step ports
  exact ⟨layout, respects⟩

end MapFolding.ComponentAssembly

namespace MapFolding.GluingCandidate

open ComponentAssembly

/-- Soundness can restrict the checked-diagram case to diagrams with
at least three gaps in some overlap component. -/
theorem solveAssignment_sound_iff_with_large_component :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
    ∀ (w : List Junction) (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      ∀ (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height),
        (∀ {s t}, IsStation w s → x s = x t → s = t) →
        ∀ (checked : RayDiagram.check (RayDiagram.drawWord x height) = true),
          ¬ AtMostTwo (fun g => RayDiagram.Segment.topComponent checked
            (RayFaceAccounting.gapSegment order injective g)) →
          FlatFoldable (Assignment.fromJunctions false w.get) := by
  rw [solveAssignment_sound_iff_word]
  constructor
  · intro sound w x height order injective stations checked _
    exact sound w ((AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
      ⟨x, height, order, injective, stations, checked⟩)
  · intro sound w accepted
    obtain ⟨x, height, order, injective, stations, checked⟩ :=
      (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
    classical
    by_cases size : AtMostTwo (fun g => RayDiagram.Segment.topComponent checked
        (RayFaceAccounting.gapSegment order injective g))
    · obtain ⟨layout, _⟩ := exists_layout_of_small_components false order injective stations checked size
      exact (flatFoldable_iff_tunnelWallOrder false w.get).mpr ⟨layout⟩
    · exact sound w x height order injective stations checked size

end MapFolding.GluingCandidate
