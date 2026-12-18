import MapFolding.ComponentPorts

/-! A contiguous traversal between two ray separators reduces the
folded-side comparison at the interfaces to a parity of interior rays. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate

variable {word : List Junction} {x : WordPoint word → Nat}

/-- A contiguous portion of the word crossing from one separator to
the other, with every internal point strictly between them. -/
structure SeparatorTraversal (x : WordPoint word → Nat) (left right : Nat) where
  first : Gap word
  last : Gap word
  ordered : first ≤ last
  ends : (x first.castSucc = left ∧ x last.succ = right) ∨
    (x first.castSucc = right ∧ x last.succ = left)
  interior : ∀ p : WordPoint word, first.val < p.val → p.val ≤ last.val → left < x p ∧ x p < right

namespace SeparatorTraversal

private theorem no_straddle_next {cut : Nat} (sep : DiagramSeparator x cut)
    {s t : WordPoint word} (next : t.val = s.val + 1) :
    ¬ ((x s < cut ∧ cut < x t) ∨ (x t < cut ∧ cut < x s)) := by
  have bound := t.isLt
  let g : Gap word := ⟨s.val, by omega⟩
  have sEq : g.castSucc = s := rfl
  have tEq : g.succ = t := Fin.ext next.symm
  have apart := sep.separated g
  have width := sep.ordered g
  cases travel : goingRight word g.val
  · have lo : gapLeft word g = t := by simpa only [gapLeft, travel, Bool.false_eq_true, ↓reduceIte] using tEq
    have hi : gapRight word g = s := by simpa only [gapRight, travel, Bool.false_eq_true, ↓reduceIte] using sEq
    rw [lo, hi] at apart width
    omega
  · have lo : gapLeft word g = s := by simpa only [gapLeft, travel, ↓reduceIte] using sEq
    have hi : gapRight word g = t := by simpa only [gapRight, travel, ↓reduceIte] using tEq
    rw [lo, hi] at apart width
    omega

/-- Between two visited separators the centerline contains a contiguous
traversal that never leaves their slab. -/
theorem exists_of_separators {left right : Nat}
    (before : left < right) (sepL : DiagramSeparator x left) (sepR : DiagramSeparator x right)
    {l r : WordPoint word} (atL : x l = left) (atR : x r = right) :
    Nonempty (SeparatorTraversal x left right) := by
  classical
  let across (s t : WordPoint word) : Prop :=
    (x s ≤ left ∧ right ≤ x t) ∨ (x t ≤ left ∧ right ≤ x s)
  let pairs := Finset.univ.filter fun st : WordPoint word × WordPoint word => st.1 < st.2 ∧ across st.1 st.2
  have member (s t : WordPoint word) : (s, t) ∈ pairs ↔ s < t ∧ across s t := by simp [pairs]
  have nonempty : pairs.Nonempty := by
    rcases lt_or_gt_of_ne (fun eq => before.ne (atL.symm.trans ((congrArg x eq).trans atR))) with lr | rl
    · exact ⟨(l, r), (member _ _).mpr ⟨lr, Or.inl ⟨atL.le, atR.ge⟩⟩⟩
    · exact ⟨(r, l), (member _ _).mpr ⟨rl, Or.inr ⟨atL.le, atR.ge⟩⟩⟩
  obtain ⟨⟨s, t⟩, mem, minimal⟩ := Finset.exists_min_image pairs (fun st => st.2.val - st.1.val) nonempty
  obtain ⟨st, crosses⟩ := (member _ _).mp mem
  have shorter {a b : WordPoint word} (lt : a < b) (span : across a b) :
      t.val - s.val ≤ b.val - a.val :=
    minimal (a, b) ((member _ _).mpr ⟨lt, span⟩)
  have inside {p : WordPoint word} (after : s < p) (prior : p < t) :
      left < x p ∧ x p < right := by
    have sp : s.val < p.val := after
    have pt : p.val < t.val := prior
    rcases crosses with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · refine ⟨?_, ?_⟩
      · by_contra! low
        have least := shorter prior (Or.inl ⟨low, hi⟩)
        omega
      · by_contra! high
        have least := shorter after (Or.inl ⟨lo, high⟩)
        omega
    · refine ⟨?_, ?_⟩
      · by_contra! low
        have least := shorter after (Or.inr ⟨low, hi⟩)
        omega
      · by_contra! high
        have least := shorter prior (Or.inr ⟨lo, high⟩)
        omega
  have stNat : s.val < t.val := st
  have tBound := t.isLt
  let first : Gap word := ⟨s.val, by omega⟩
  let last : Gap word := ⟨t.val - 1, by omega⟩
  have sEq : first.castSucc = s := rfl
  have tEq : last.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
  have nextAfter : s < first.succ := Nat.lt_succ_self _
  have prevBefore : last.castSucc < t := by change t.val - 1 < t.val; omega
  have firstOrInside : first.succ = t ∨ (left < x first.succ ∧ x first.succ < right) := by
    by_cases same : first.succ = t
    · exact Or.inl same
    · exact Or.inr (inside nextAfter (lt_of_le_of_ne (by change s.val + 1 ≤ t.val; omega) same))
  have lastOrInside : last.castSucc = s ∨ (left < x last.castSucc ∧ x last.castSucc < right) := by
    by_cases same : last.castSucc = s
    · exact Or.inl same
    · exact Or.inr (inside (lt_of_le_of_ne (by change s.val ≤ t.val - 1; omega) (fun eq => same eq.symm)) prevBefore)
  have firstStep : first.succ.val = s.val + 1 := rfl
  have lastStep : t.val = last.castSucc.val + 1 := by change t.val = t.val - 1 + 1; omega
  refine ⟨⟨first, last, by change s.val ≤ t.val - 1; omega, ?_, ?_⟩⟩
  · rw [sEq, tEq]
    rcases crosses with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · have next : left < x first.succ := firstOrInside.elim (fun eq => eq ▸ before.trans_le hi) And.left
      have prev : x last.castSucc < right := lastOrInside.elim (fun eq => eq ▸ lo.trans_lt before) And.right
      exact Or.inl ⟨le_antisymm lo (le_of_not_gt (fun lt => no_straddle_next sepL firstStep (Or.inl ⟨lt, next⟩))),
        le_antisymm (le_of_not_gt (fun lt => no_straddle_next sepR lastStep (Or.inl ⟨prev, lt⟩))) hi⟩
    · have next : x first.succ < right := firstOrInside.elim (fun eq => eq ▸ lo.trans_lt before) And.right
      have prev : left < x last.castSucc := lastOrInside.elim (fun eq => eq ▸ before.trans_le hi) And.left
      exact Or.inr ⟨le_antisymm (le_of_not_gt (fun lt => no_straddle_next sepR firstStep (Or.inr ⟨next, lt⟩))) hi,
        le_antisymm lo (le_of_not_gt (fun lt => no_straddle_next sepL lastStep (Or.inr ⟨lt, prev⟩)))⟩
  · intro p after prior
    exact inside after (by change p.val < t.val; change p.val ≤ t.val - 1 at prior; omega)


variable {left right : Nat} (walk : SeparatorTraversal x left right)

/-- The letters strictly inside the two interface endpoints. -/
def interiorWord : List Junction :=
  (word.drop walk.first.val).take (walk.last.val - walk.first.val)

private theorem point_bounds (before : left < right) (p : WordPoint word)
    (lo : walk.first.val ≤ p.val) (hi : p.val ≤ walk.last.val + 1) :
    left ≤ x p ∧ x p ≤ right := by
  rcases lt_or_eq_of_le lo with after | eq
  · rcases lt_or_eq_of_le hi with prior | eq
    · exact (walk.interior p after (by omega)).imp Nat.le_of_lt Nat.le_of_lt
    · have atEnd : p = walk.last.succ := Fin.ext eq
      rcases walk.ends with ⟨_, endRight⟩ | ⟨_, endLeft⟩
      · rw [atEnd, endRight]
        exact ⟨before.le, le_rfl⟩
      · rw [atEnd, endLeft]
        exact ⟨le_rfl, before.le⟩
  · have atStart : p = walk.first.castSucc := Fin.ext eq.symm
    rcases walk.ends with ⟨startLeft, _⟩ | ⟨startRight, _⟩
    · rw [atStart, startLeft]
      exact ⟨le_rfl, before.le⟩
    · rw [atStart, startRight]
      exact ⟨before.le, le_rfl⟩

/-- Every gap of the traversal lies in the closed interval between
the two separators. -/
theorem gap_bounds (before : left < right) {g : Gap word}
    (after : walk.first ≤ g) (prior : g ≤ walk.last) :
    left ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ right := by
  have a : walk.first.val ≤ g.val := after
  have b : g.val ≤ walk.last.val := prior
  have start := walk.point_bounds before g.castSucc a (by change g.val ≤ walk.last.val + 1; omega)
  have finish := walk.point_bounds before g.succ (by change walk.first.val ≤ g.val + 1; omega) (Nat.succ_le_succ b)
  cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir, start, finish]

private theorem direction_agrees (before : left < right)
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g)) :
    goingRight word walk.first.val = goingRight word walk.last.val := by
  have index : walk.first.val ≤ walk.last.val := walk.ordered
  have firstNext := walk.point_bounds before walk.first.succ (Nat.le_succ _) (Nat.succ_le_succ index)
  have lastPrev := walk.point_bounds before walk.last.castSucc index (Nat.le_succ _)
  have firstWidth := ordered walk.first
  have lastWidth := ordered walk.last
  rcases walk.ends with ⟨atStart, atEnd⟩ | ⟨atStart, atEnd⟩
  · cases dFirst : goingRight word walk.first.val <;> cases dLast : goingRight word walk.last.val <;>
      simp only [gapLeft, gapRight, dFirst, dLast, Bool.false_eq_true, ↓reduceIte, atStart, atEnd]
        at firstWidth lastWidth ⊢ <;> omega
  · cases dFirst : goingRight word walk.first.val <;> cases dLast : goingRight word walk.last.val <;>
      simp only [gapLeft, gapRight, dFirst, dLast, Bool.false_eq_true, ↓reduceIte, atStart, atEnd]
        at firstWidth lastWidth ⊢ <;> omega

private def isTurn (j : Junction) : Bool := decide (j = .east ∨ j = .west)

private theorem letter_count (letters : List Junction) :
    letters.countP isTurn + letters.countP Junction.switchWalls = letters.length := by
  induction letters with
  | nil => rfl
  | cons j rest ih =>
    cases j <;> simp [List.countP_cons, isTurn, Junction.switchWalls] <;> omega

/-- Entering and leaving on the same horizontal direction uses an even
number of turns, so the parity of the interior length is that of its rays. -/
theorem interior_ray_parity (before : left < right)
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g)) :
    walk.interiorWord.countP Junction.switchWalls % 2 = (walk.last.val - walk.first.val) % 2 := by
  have order : walk.first.val ≤ walk.last.val := walk.ordered
  have len := walk.last.isLt
  have insideLen : walk.interiorWord.length = walk.last.val - walk.first.val := by
    simp only [interiorWord, List.length_take, List.length_drop]
    omega
  have count := letter_count walk.interiorWord
  have partition : runNumber word walk.last.val =
      runNumber word walk.first.val + walk.interiorWord.countP isTurn := by
    have sum : walk.first.val + (walk.last.val - walk.first.val) = walk.last.val := by omega
    have take : word.take (walk.first.val + (walk.last.val - walk.first.val)) =
        word.take walk.first.val ++ (word.drop walk.first.val).take (walk.last.val - walk.first.val) := List.take_add
    rw [sum] at take
    simp only [runNumber, interiorWord]
    rw [take, List.countP_append]
    rfl
  have direction := walk.direction_agrees before ordered
  change (runNumber word walk.first.val % 2 == 0) =
    (runNumber word walk.last.val % 2 == 0) at direction
  have evenIff : runNumber word walk.first.val % 2 = 0 ↔ runNumber word walk.last.val % 2 = 0 := by
    simpa only [beq_iff_eq] using (iff_of_eq (congrArg (· = true) direction))
  rw [insideLen] at count
  omega

/-- The rays at the ends of a separator traversal are on opposite
folded sides exactly when its interior has an even ray count. -/
theorem opposite_sides_iff_even_interior_rays {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j k : Fin word.length} (atLeft : x (markerPoint j) = left) (atRight : x (markerPoint k) = right)
    (before : left < right) :
    j.val % 2 ≠ k.val % 2 ↔ Even (walk.interiorWord.countP Junction.switchWalls) := by
  have parity := walk.interior_ray_parity before order.gaps
  have gapOrder : walk.first.val ≤ walk.last.val := walk.ordered
  rw [Nat.even_iff, parity]
  rcases walk.ends with ⟨start, finish⟩ | ⟨start, finish⟩
  · have a := RayStationStack.coincident_point_parity order injective stations checked (start.trans atLeft.symm)
    have b := RayStationStack.coincident_point_parity order injective stations checked (finish.trans atRight.symm)
    change walk.first.val % 2 = (j.val + 1) % 2 at a
    change (walk.last.val + 1) % 2 = (k.val + 1) % 2 at b
    omega
  · have a := RayStationStack.coincident_point_parity order injective stations checked (start.trans atRight.symm)
    have b := RayStationStack.coincident_point_parity order injective stations checked (finish.trans atLeft.symm)
    change walk.first.val % 2 = (k.val + 1) % 2 at a
    change (walk.last.val + 1) % 2 = (j.val + 1) % 2 at b
    omega


/-- An interior letter comes from a cut whose incident gaps are both
part of the traversal. -/
theorem cut_of_mem_interiorWord {letter : Junction} (mem : letter ∈ walk.interiorWord) :
    ∃ j : Fin word.length, word.get j = letter ∧ walk.first ≤ j.castSucc ∧ j.succ ≤ walk.last := by
  obtain ⟨i, atI, eq⟩ := List.mem_iff_getElem.mp mem
  have inside : i < walk.last.val - walk.first.val := by
    simp only [interiorWord, List.length_take, List.length_drop] at atI
    omega
  have lastBound := walk.last.isLt
  let j : Fin word.length := ⟨walk.first.val + i, by omega⟩
  have lower : walk.first ≤ j.castSucc := by change walk.first.val ≤ walk.first.val + i; omega
  have upper : j.succ ≤ walk.last := by change walk.first.val + i + 1 ≤ walk.last.val; omega
  refine ⟨j, ?_, lower, upper⟩
  simpa only [j, List.get_eq_getElem, interiorWord, List.getElem_take, List.getElem_drop, Nat.add_comm] using eq

end SeparatorTraversal

namespace Blocks

variable {first : Bool} (blocks : Blocks first x)

/-- Every gap in the shared component lies horizontally between its
two interfaces. -/
theorem gap_bounds_of_adjacent_interfaces {j k : Fin word.length}
    (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (shared : blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k))
    {g : Gap word} (same : blocks.index g = blocks.index (rightTunnelColumn word j)) :
    x (markerPoint j) ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ x (markerPoint k) := by
  obtain ⟨rayJ, _, i, jl, jr, _⟩ := blocks.atBoundary j jCross
  obtain ⟨rayK, _, t, kl, kr, _⟩ := blocks.atBoundary k kCross
  have leftBefore : blocks.index (leftTunnelColumn word j) < blocks.index g := by
    rw [same, jl, jr]
    exact Nat.lt_succ_self _
  have rightAfter : blocks.index g < blocks.index (rightTunnelColumn word k) := by
    rw [same, shared, kl, kr]
    exact Nat.lt_succ_self _
  exact ⟨(congrArg x (adjacent_ray_gaps j rayJ).1) ▸ blocks.geometricOrder leftBefore,
    (congrArg x (adjacent_ray_gaps k rayK).2) ▸ blocks.geometricOrder rightAfter⟩

/-- Neighboring interfaces admit a traversal wholly within the component
they share. This holds irrespective of the number of gaps in the block. -/
theorem exists_traversal_of_adjacent_interfaces {j k : Fin word.length}
    (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (shared : blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k)) :
    x (markerPoint j) < x (markerPoint k) ∧
    ∃ walk : SeparatorTraversal x (x (markerPoint j)) (x (markerPoint k)),
      ∀ g : Gap word, walk.first ≤ g → g ≤ walk.last →
        blocks.index g = blocks.index (rightTunnelColumn word j) := by
  obtain ⟨rayJ, sepJ, _⟩ := blocks.atBoundary j jCross
  obtain ⟨rayK, sepK, t, kl, kr, _⟩ := blocks.atBoundary k kCross
  let p := rightTunnelColumn word j
  let q := leftTunnelColumn word k
  let r := rightTunnelColumn word k
  have leftP : x (gapLeft word p) = x (markerPoint j) := congrArg x (adjacent_ray_gaps j rayJ).2
  have rightQ : x (gapRight word q) = x (markerPoint k) := congrArg x (adjacent_ray_gaps k rayK).1
  have leftR : x (gapLeft word r) = x (markerPoint k) := congrArg x (adjacent_ray_gaps k rayK).2
  have qBeforeR : blocks.index q < blocks.index r := by
    rw [show blocks.index q = t.castSucc from kl, show blocks.index r = t.succ from kr]
    exact Nat.lt_succ_self _
  have pBeforeR := shared.trans_lt qBeforeR
  have before : x (markerPoint j) < x (markerPoint k) :=
    leftP ▸ leftR ▸ (sepJ.ordered p).trans_le (blocks.geometricOrder pBeforeR)
  obtain ⟨walk⟩ := SeparatorTraversal.exists_of_separators before sepJ sepK rfl rfl
  refine ⟨before, walk, fun g after prior => ?_⟩
  obtain ⟨lo, hi⟩ := walk.gap_bounds before after prior
  have width := sepJ.ordered g
  rcases lt_trichotomy (blocks.index g) (blocks.index p) with earlier | same | later
  · have sep := blocks.geometricOrder earlier
    rw [leftP] at sep
    exact ((lo.trans_lt width).not_ge sep).elim
  · exact same
  · have sep := blocks.geometricOrder (shared.symm.trans_lt later)
    rw [rightQ] at sep
    exact ((sep.trans_lt width).not_ge hi).elim

/-- Adjacent interfaces on the same folded side require a ray strictly
inside the word and internal to the shared component. -/
theorem nonterminal_ray_of_adjacent_interfaces_same_side {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (shared : blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k))
    (side : j.val % 2 = k.val % 2) :
    ∃ c : Fin word.length, (word.get c).switchWalls = true ∧
      blocks.index c.castSucc = blocks.index (rightTunnelColumn word j) ∧
      blocks.index c.succ = blocks.index (rightTunnelColumn word j) ∧
      0 < c.val ∧ c.val + 1 < word.length := by
  obtain ⟨before, walk, within⟩ := blocks.exists_traversal_of_adjacent_interfaces jCross kCross shared
  have rayJ := (blocks.atBoundary j jCross).1
  have rayK := (blocks.atBoundary k kCross).1
  have notStation {p : WordPoint word} (atRay : x p = x (markerPoint j) ∨ x p = x (markerPoint k)) :
      ¬ IsStation word p := by
    intro st
    rcases atRay with eq | eq
    · exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans rayJ) (stations st eq ▸ st)
    · exact markerPoint_not_station ((switchWalls_eq_isRay k).symm.trans rayK) (stations st eq ▸ st)
  have firstInside : 0 < walk.first.val := by
    by_contra! h
    have st : IsStation word walk.first.castSucc := Or.inl (Fin.ext (Nat.eq_zero_of_le_zero h))
    exact notStation (walk.ends.imp And.left And.left) st
  have lastInside : walk.last.val < word.length := by
    by_contra! h
    have bound := walk.last.isLt
    have atEnd : walk.last.succ.val = word.length + 1 := by
      change walk.last.val + 1 = word.length + 1
      omega
    have st : IsStation word walk.last.succ := Or.inr (Or.inl atEnd)
    exact notStation (walk.ends.symm.imp And.right And.right) st
  have odd : ¬ Even (walk.interiorWord.countP Junction.switchWalls) :=
    mt (walk.opposite_sides_iff_even_interior_rays order injective stations checked rfl rfl before).mpr
      (fun ne => ne side)
  by_contra none
  have zero : walk.interiorWord.countP Junction.switchWalls = 0 := by
    rw [List.countP_eq_zero]
    intro letter mem
    obtain ⟨c, read, left, right⟩ := walk.cut_of_mem_interiorWord mem
    have a : walk.first ≤ c.succ := left.trans (Nat.le_succ _)
    have b : c.castSucc ≤ walk.last := (Nat.le_succ _).trans right
    intro ray
    have lo : walk.first.val ≤ c.val := left
    have hi : c.val + 1 ≤ walk.last.val := right
    exact none ⟨c, read ▸ ray, within _ left b, within _ a right, by omega, by omega⟩
  rw [zero] at odd
  exact odd ⟨0, rfl⟩

/-- Adjacent interfaces on the same folded side require an internal
N/S junction in the shared component. In particular, a component
with only internal turns imposes no same-side adjacent-interface check. -/
theorem internal_ray_of_adjacent_interfaces_same_side {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (shared : blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k))
    (side : j.val % 2 = k.val % 2) :
    ∃ c : Fin word.length, (word.get c).switchWalls = true ∧
      blocks.index c.castSucc = blocks.index (rightTunnelColumn word j) ∧
      blocks.index c.succ = blocks.index (rightTunnelColumn word j) := by
  obtain ⟨c, ray, h₁, h₂, _, _⟩ :=
    blocks.nonterminal_ray_of_adjacent_interfaces_same_side order injective stations checked jCross kCross shared side
  exact ⟨c, ray, h₁, h₂⟩

end Blocks
end MapFolding.ComponentAssembly
