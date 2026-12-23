import MapFolding.TwoCeilingRisingAssembly
import MapFolding.LowPrefixRayOrder

/-! Use a shorter checked drawing for the part of a terminal exterior
beyond its last separating ray. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting RayParity StackAssembly TunnelInsertion DiagramSeparator

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- Run data for clipping just beyond a ray in the doubled drawing.
Below the lower ceiling, the earlier runs lie in the window and the
later runs lie outside it. -/
def HasLowPrefixClip (x : WordPoint w → Nat) (h : RunIndex w → Nat) (q : Gap w)
    (j : Fin w.length) : Prop :=
  let ceiling := h (gapRun w q)
  ∃ (pre post : List Run) (r : Run) (lo line hi : Nat),
    drawWord (fun p => 2 * x p) h = pre ++ r :: post ∧
    line % 2 = 1 ∧ (line < 2 * x (markerPoint j) ↔ goingRight w j.val = false) ∧
    lo ≤ r.left ∧ r.left < line ∧ line < r.right ∧ r.right ≤ hi ∧
    (∀ s ∈ pre, s.height < ceiling ∧ if r.start < line then
      lo ≤ s.left ∧ s.right < line else line < s.left ∧ s.right ≤ hi) ∧ r.height < ceiling ∧
    (∀ s ∈ post, s.height < ceiling → if r.start < line then
      s.right ≤ lo ∨ line < s.left else s.right < line ∨ hi ≤ s.left) ∧
    IsSeparator (belowHeight (pre ++ r :: post) ceiling) lo ∧
    IsSeparator (belowHeight (pre ++ r :: post) ceiling) hi ∧
    (word (pre ++ [r.clipBefore lo line hi])).length = j.val + 1

/-- The final upper ceiling has a separating exterior ray. Towards the
lower ceiling there are only turns, and the farther block is the prefix
of a clipped drawing. -/
def HasClippedExteriorPrefix (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  g.val = w.length ∧ ∃ j : Fin w.length,
    j.val + 1 < q.val ∧ (w.get j).switchWalls = true ∧
    (∀ k : Fin w.length, j < k → k.val < q.val → (w.get k).switchWalls = false) ∧
    (∀ k : Fin w.length, k.val < q.val → k ≠ j → x (markerPoint k) ≠ x (markerPoint j)) ∧
    (∀ p : Gap w, p.val < q.val → ¬ InGap x (markerPoint j) p) ∧
    HasLowPrefixClip x h q j

private theorem lowPrefixClip_order (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    {j : Fin w.length} (ray : (w.get j).switchWalls = true) (clip : HasLowPrefixClip x h q j)
    (side : ∀ p : Gap w, p ≤ j.castSucc → OnRaySide x (x (markerPoint j)) (!goingRight w j.val) p)
    (smaller : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ out : PartialWallOrder first w.get (Finset.Iic j.castSucc),
      (∀ {p s : Gap w}, p ≤ j.castSucc → s ≤ j.castSucc →
        GapOverlap x p s → h (gapRun w p) < h (gapRun w s) →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord s)) ∧
      ∀ a, out.Exposed (j.val % 2) (a, j.castSucc) := by
  obtain ⟨pre, post, r, lo, line, hi, drawn, odd, direction, rLeft, begin, finish, rRight,
    before, rLow, after, lower, upper, reads⟩ := clip
  let y (p : WordPoint w) := 2 * x p
  let runs := pre ++ r :: post
  have ord : WordDrawingOrder y h := doubled_drawing_order order
  change drawWord y h = runs at drawn
  have valid : check runs = true := drawn ▸ doubled_drawing_checked checked
  have fresh : line ∉ stationAbscissas runs := by
    rw [← drawn, drawWord_stations]
    rintro hm
    obtain ⟨p, _, eq⟩ := List.mem_map.mp hm
    change 2 * x p = line at eq
    omega
  have clear : ClearCut runs line := by
    intro s mem m marked eq
    obtain ⟨k, color, _, _, mark⟩ := drawWord_mark_origin_of_order ord (drawn.symm ▸ mem) marked
    have coord := (congrArg Prod.fst mark).symm.trans eq
    change 2 * x (markerPoint k) = line at coord
    omega
  have result := (checked_low_prefix_at_isolated_cut valid ⟨begin, finish⟩
    ⟨rLeft.trans (min_le_left _ _), (Nat.le_max_left _ _).trans rRight⟩
    ⟨rLeft.trans_lt begin, finish.trans_le rRight⟩ before rLow after lower upper fresh clear).2
  have clipped : check (pre ++ [r.clipBefore lo line hi]) = true := by
    by_cases start : r.start < line <;> simpa only [Run.clipBefore, start, ↓reduceIte] using result
  have rMem : r ∈ runs := List.mem_append_right _ List.mem_cons_self
  have ordered := List.all_eq_true.mp (ordered_of_check valid) r rMem
  have beforeRay (p : Gap w) (hp : p ≤ j.castSucc) :
      if line < y (markerPoint j) then y (markerPoint j) ≤ y (gapLeft w p) else y (gapRight w p) ≤ y (markerPoint j) := by
    have around := side p hp
    cases heading : goingRight w j.val
    · have reverse := direction.mpr heading
      simp only [y, reverse, ↓reduceIte, OnRaySide, heading, Bool.not_false] at around ⊢
      exact Nat.mul_le_mul_left 2 around
    · have forward : ¬ line < 2 * x (markerPoint j) := fun rev => Bool.noConfusion (heading.symm.trans (direction.mp rev))
      simp only [y, forward, ↓reduceIte, OnRaySide, heading, Bool.not_true, Bool.false_eq_true] at around ⊢
      exact Nat.mul_le_mul_left 2 around
  obtain ⟨out, contains, exposed⟩ := exists_exposed_order_of_prefix_clipped_at_crossing ord drawn ordered
    ⟨begin, finish⟩ ⟨rLeft, rRight⟩ (clear r rMem) clipped reads ray beforeRay
    (fun _ hl => smaller _ (drawingInductionSize_lt_of_drawingSize_lt hl)) first
  exact ⟨out, fun hp hs overlap lt => contains hp hs
    ⟨Nat.mul_lt_mul_of_pos_left overlap.1 (by decide), Nat.mul_lt_mul_of_pos_left overlap.2 (by decide)⟩ lt, exposed⟩

/-- The near exterior is swept under the lower ceiling. The farther
exterior is recovered from the clipped prefix and joined at the ray. -/
theorem enclosed_exterior_order_of_clipped_prefix (cut : TwoCeilingCut x q g)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (separated : q.val + 1 < g.val)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (smaller : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (shape : HasClippedExteriorPrefix x h g q) (first : Bool) :
    let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w q.val)
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p s, p ∈ exterior → s ∈ exterior → h (gapRun w p) < h (gapRun w s) →
        GapOverlap x p s → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord s)) ∧
      ∀ p ∈ exterior, p ≠ g → p ≠ q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q) := by
  obtain ⟨terminal, j, before, ray, near, distinct, noThrough, clip⟩ := shape
  have endMin : min g.val q.val = q.val := min_eq_right (by omega)
  have endMax : max g.val q.val = w.length := (max_eq_left (by omega)).trans terminal
  have extJ : j.val < min g.val q.val ∨ max g.val q.val ≤ j.val := Or.inl (endMin.symm ▸ (Nat.lt_of_succ_lt before))
  have noIncident : ¬ GapIncident q j := by
    rintro (same | same)
    · have eq : q.val = j.val := congrArg Fin.val same
      omega
    · have eq : q.val = j.val + 1 := congrArg Fin.val same
      omega
  have jBefore : ¬ q.val ≤ j.val := by omega
  obtain ⟨split, atRay⟩ := cut.exists_exterior_ray_split_at order separated (Or.inl ⟨rfl, rfl⟩)
    (Or.inr terminal) extJ ray noIncident
    (fun k outside ne => by
      rw [endMin, endMax] at outside
      exact distinct k (outside.resolve_right k.isLt.not_ge) ne)
    (fun p outside => by
      rw [endMin, endMax] at outside
      exact noThrough p (outside.resolve_right (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt))))
  have nearTurns (k : Fin w.length) (kept : RetainedCut split.near k) : (w.get k).switchWalls = false := by
    obtain ⟨outside, _, late⟩ := split.nearRetained k kept
    rw [endMin, endMax] at outside
    rw [atRay] at late
    exact near k (by simpa only [jBefore, ite_false] using late) (outside.resolve_right k.isLt.not_ge)
  have memFar (p : Gap w) : p ∈ split.far ↔ p ≤ j.castSucc := by
    change p ∈ split.far ↔ p.val ≤ j.val
    simpa only [atRay, jBefore, ite_false] using split.farIndices p
  have farIsPrefix : split.far = Finset.Iic j.castSucc := by ext p; rw [memFar, Finset.mem_Iic]
  have side (p : Gap w) (before : p ≤ j.castSucc) :
      OnRaySide x (x (markerPoint j)) (!goingRight w j.val) p := by
    have side := split.farSide p ((memFar p).mpr before)
    simpa only [atRay, jBefore, ite_false] using side
  have farPort : split.farPort = j.castSucc := by
    have p := (memFar _).mp split.farMem
    rcases split.ports with ⟨_, far⟩ | ⟨far, _⟩
    · rw [← far, atRay] at p
      exact ((Nat.lt_succ_self _).not_ge p).elim
    · exact far.symm.trans (congrArg Fin.castSucc atRay)
  obtain ⟨outside, nests, free⟩ := lowPrefixClip_order order checked ray clip side smaller first
  let far : PartialWallOrder first w.get split.far := farIsPrefix.symm ▸ outside
  have coord : far.coord = outside.coord := by
    generalize split.far = cols at farIsPrefix far
    cases farIsPrefix
    rfl
  apply exists_enclosed_order_of_exterior_ray_split split order injective checked low below nearTurns far
  · intro p s hp hs ov ht
    rw [coord]
    exact nests ((memFar p).mp hp) ((memFar s).mp hs) ov ht
  · intro a k kept page b
    have prefixKept : RetainedCut (Finset.Iic j.castSucc) k := farIsPrefix ▸ kept
    have pageEq : k.val % 2 = j.val % 2 := page.trans (congrArg (fun r : Fin w.length => r.val % 2) atRay)
    change ¬ TunnelWallOrder.BetweenWalls (far.coord (link w.get k b).1)
      (far.coord (link w.get k b).2) (far.coord (a, split.farPort))
    rw [coord, farPort]
    exact free a k prefixKept pageEq b

/-- A final upper ceiling can be assembled with a single cap on the
rising interior when the lower ceiling encloses the exterior. -/
theorem exists_layout_of_final_ceiling_with_enclosed_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (exterior : ∃ (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1))
      (short : List Junction), HasExteriorWallOrder e x h g q short)
    (terminal : g.val = w.length) (enoughPrefix : 2 ≤ q.val) (space : q.val + 1 < g.val)
    (assemble : ∀ {e short}, HasExteriorWallOrder e x h g q short →
      goingRight w q.val = e.entering.forward → cut.HasEnclosedExteriorWallOrder h e) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨e, _, exterior⟩ := exterior
  have completeExterior := exterior
  obtain ⟨words, beforeRead, _, _, long, _, ports, _, leftHeight, rightHeight, heading, _⟩ := exterior
  have indices : words.leftPort.val < words.rightPort.val := by
    change words.before.length < words.before.length + words.excursion.length
    omega
  have atPorts : words.leftPort = q ∧ words.rightPort = g := by
    rcases ports with swapped | ordered
    · rw [swapped.1, swapped.2] at indices
      omega
    · exact ordered
  have rise : e.entering.height < e.leaving.height := by
    rw [atPorts.1] at leftHeight
    rw [atPorts.2] at rightHeight
    rwa [← leftHeight, ← rightHeight]
  have count : (e.pre.map (fun s : Run => s.marks.length + 1)).sum ≤
      e.pre.length + 4 * (e.pre.map (fun s : Run => s.marks.length)).sum := by
    induction e.pre with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have leftCount : words.before.length = q.val := congrArg Fin.val atPorts.1
  have oneCap : InteriorCapsFit e .initial := Or.inl (by
    simp only [ReturnCaps.cost, List.length_append, List.map_append, List.sum_append]
    omega)
  have dir : goingRight w q.val = e.entering.forward := by rwa [atPorts.1] at heading
  exact cut.exists_layout_of_rising_exterior_order order injective low below completeExterior rise oneCap
    (Or.inr terminal) (assemble completeExterior dir) first

theorem exists_layout_of_final_ceiling_with_prefix_shortcut (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (smaller : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (exterior : ∃ (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1))
      (short : List Junction), HasExteriorWallOrder e x h g q short)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (shape : HasClippedExteriorPrefix x h g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have terminal := shape.1
  have enoughPrefix : 2 ≤ q.val := by
    obtain ⟨j, before, _⟩ := shape.2
    omega
  have qb := q.isLt
  have different : q.val ≠ g.val := Fin.val_injective.ne cut.different.symm
  have space : q.val + 1 < g.val := by
    have nonAdjacent := fun same => separated (Or.inr same)
    omega
  apply cut.exists_layout_of_final_ceiling_with_enclosed_exterior order injective low below exterior
    terminal enoughPrefix space _ first
  intro e short _ dir
  unfold HasEnclosedExteriorWallOrder
  dsimp only
  rw [← dir]
  exact fun phase => cut.swap.enclosed_exterior_order_of_clipped_prefix order injective checked
    space low below smaller shape phase

/-- A nonadjacent two-ceiling cut with clipped orders has an exterior shortcut. -/
theorem HasClippedOrders.exists_exterior {cut : TwoCeilingCut x g q} (clipped : cut.HasClippedOrders h)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val)) :
    ∃ (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1))
      (short : List Junction), HasExteriorWallOrder e x h g q short := by
  obtain ⟨_, e, _, _, _, _, _, empty | ⟨_, _, _, exterior⟩⟩ := clipped
  · exact (separated empty.2).elim
  · exact ⟨e, _, exterior⟩

theorem exists_layout_of_final_ceiling_with_clipped_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (smaller : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (shape : HasClippedExteriorPrefix x h g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  cut.exists_layout_of_final_ceiling_with_prefix_shortcut order injective checked low below smaller
    (clipped.exists_exterior separated) separated shape first

end MapFolding.ComponentAssembly.TwoCeilingCut
