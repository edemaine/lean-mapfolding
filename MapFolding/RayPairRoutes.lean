import MapFolding.RayBalancePairing

/-! Route the opposite pairs of a balanced gap by raising their endpoints
into a strip just below the gap. Nested pairs are routed at different
heights within the strip. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayParity Cslib.Orthogonal

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

private def upperRoute (a b : Point) (level : Int) : Route :=
  [a, (a.1, level), (b.1, level), b]

private theorem mem_upperRoute {a b : Point} {level : Int} {p : ℝ × ℝ}
    (ab : a.1 ≤ b.1) (la : a.2 ≤ level) (lb : b.2 ≤ level) :
    p ∈ support (upperRoute a b level) ↔
      (p.1 = a.1 ∧ a.2 ≤ p.2 ∧ p.2 ≤ level) ∨
      (p.2 = level ∧ a.1 ≤ p.1 ∧ p.1 ≤ b.1) ∨
      (p.1 = b.1 ∧ b.2 ≤ p.2 ∧ p.2 ≤ level) := by
  have ab' : (a.1 : ℝ) ≤ b.1 := by exact_mod_cast ab
  have la' : (a.2 : ℝ) ≤ level := by exact_mod_cast la
  have lb' : (b.2 : ℝ) ≤ level := by exact_mod_cast lb
  unfold upperRoute
  rw [support_cons_cons, support_cons_cons, support_pair]
  simp only [Set.mem_union, Cslib.Orthogonal.segment, realPoint, mem_vertical, mem_horizontal,
    Set.uIcc_of_le ab', Set.uIcc_of_le la', Set.uIcc_of_ge lb', Set.mem_Icc]

private theorem upperRoute_orthogonal {a b : Point} {level : Int}
    (ab : a.1 < b.1) (la : a.2 < level) (lb : b.2 < level) : IsOrthogonal (upperRoute a b level) := by
  simp [IsOrthogonal, upperRoute, List.consecutivePairs, AxisAligned, Prod.ext_iff]
  rintro _ _ _ _ (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> omega

private theorem upperRoute_simple {a b : Point} {level : Int}
    (ab : a.1 < b.1) (la : a.2 < level) (lb : b.2 < level) : IsSimple (upperRoute a b level) := by
  apply isSimple_of_segmentContactCheck
  · simp [upperRoute, Prod.ext_iff, ab.ne, la.ne, lb.ne.symm]
  · simp only [upperRoute, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) ne <;> try exact (ne rfl).elim
    all_goals simp [segmentContactCheck, consecutiveContact, ab, ab.le, ab.ne.symm, la.le, lb.le, Prod.ext_iff]

private theorem upperRoute_disjoint {a b c d : Point} {s t : Int}
    (ab : a.1 < b.1) (cd : c.1 < d.1)
    (sa : a.2 ≤ s) (sb : b.2 ≤ s) (tc : c.2 ≤ t) (td : d.2 ≤ t)
    (separate : (b.1 : ℝ) < c.1 ∨ (d.1 : ℝ) < a.1 ∨
      ((a.1 : ℝ) < c.1 ∧ (d.1 : ℝ) < b.1 ∧ (t : ℝ) < s) ∨
      ((c.1 : ℝ) < a.1 ∧ (b.1 : ℝ) < d.1 ∧ (s : ℝ) < t)) :
    Disjoint (support (upperRoute a b s)) (support (upperRoute c d t)) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have ab' : (a.1 : ℝ) < b.1 := by exact_mod_cast ab
  have cd' : (c.1 : ℝ) < d.1 := by exact_mod_cast cd
  rw [mem_upperRoute ab.le sa sb] at hp
  rw [mem_upperRoute cd.le tc td] at hq
  rcases separate with left | right | ⟨innerL, innerR, below⟩ | ⟨innerL, innerR, below⟩ <;>
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;>
    obtain ⟨_, _, _⟩ := hp <;> obtain ⟨_, _, _⟩ := hq <;> linarith

/-- Raise a paired marker from its run height, scaled by the strip height. -/
def scaledRayPoint (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (scale : Nat) (j : Fin word.length) : Point :=
  (x (markerPoint j), (scale : Int) * height (gapRun word j.castSucc))

/-- A wider pair is raised higher within the strip below its ceiling. -/
def pairBridgeHeight (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (scale : Nat) (g : Fin (word.length + 1)) (p : Fin word.length × Fin word.length) : Int :=
  (scale : Int) * ((height (gapRun word g) : Int) - 1) +
    x (markerPoint p.2) - x (markerPoint p.1)

/-- Join a pair by vertical legs and a horizontal bridge just under the gap. -/
def rayPairRoute (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (scale : Nat) (g : Fin (word.length + 1)) (p : Fin word.length × Fin word.length) : Route :=
  upperRoute (scaledRayPoint x height scale p.1) (scaledRayPoint x height scale p.2)
    (pairBridgeHeight x height scale g p)

private theorem pairBridgeHeight_above {g : Fin (word.length + 1)} {scale : Nat}
    {p : Fin word.length × Fin word.length} {j : Fin word.length}
    (visible : VisibleToGap x height j g) (ordered : x (markerPoint p.1) < x (markerPoint p.2)) :
    (scaledRayPoint x height scale j).2 < pairBridgeHeight x height scale g p := by
  have below : (height (gapRun word j.castSucc) : Int) < height (gapRun word g) := by
    exact_mod_cast visible.2.2.1
  have scaled := mul_le_mul_of_nonneg_left (show (height (gapRun word j.castSucc) : Int) ≤
    (height (gapRun word g) : Int) - 1 by omega) (show (0 : Int) ≤ scale by positivity)
  have order : (x (markerPoint p.1) : Int) < x (markerPoint p.2) := by exact_mod_cast ordered
  unfold pairBridgeHeight scaledRayPoint
  dsimp only
  omega

theorem rayPairRoute_simple {g : Fin (word.length + 1)} {scale : Nat} {p : Fin word.length × Fin word.length}
    (left : VisibleToGap x height p.1 g) (right : VisibleToGap x height p.2 g)
    (orient : x (markerPoint p.1) < x (markerPoint p.2)) : IsSimple (rayPairRoute x height scale g p) := by
  have increasing : (x (markerPoint p.1) : Int) < x (markerPoint p.2) := by exact_mod_cast orient
  exact upperRoute_simple increasing (pairBridgeHeight_above left orient) (pairBridgeHeight_above right orient)

private theorem pairRoof_lt_ceiling {g : Fin (word.length + 1)} {scale : Nat}
    {p : Fin word.length × Fin word.length}
    (left : VisibleToGap x height p.1 g) (right : VisibleToGap x height p.2 g)
    (wide : x (gapRight word g) < x (gapLeft word g) + scale) :
    pairBridgeHeight x height scale g p < (scale : Int) * height (gapRun word g) := by
  have lo := left.2.1.1
  have hi := right.2.1.2
  have width : (x (markerPoint p.2) : Int) < scale + x (markerPoint p.1) := by
    exact_mod_cast (show x (markerPoint p.2) < scale + x (markerPoint p.1) by omega)
  unfold pairBridgeHeight
  rw [mul_sub, mul_one]
  omega

/-- After scaling run heights, a balanced gap admits mutually disjoint
orthogonal routes joining opposite visible markers. The bridge of each
route stays strictly below the gap and above all lower run heights. -/
theorem exists_disjoint_visible_ray_routes (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1))
    (balanced : indexedVisibleBalance x height g = 0)
    (scale : Nat) (wide : x (gapRight word g) < x (gapLeft word g) + scale) :
    ∃ pairs : List (Fin word.length × Fin word.length),
      (pairs.flatMap fun (a, b) => [a, b]).Nodup ∧
      (∀ j, j ∈ pairs.flatMap (fun (a, b) => [a, b]) ↔ VisibleToGap x height j g) ∧
      (∀ p ∈ pairs, x (markerPoint p.1) < x (markerPoint p.2) ∧
        signedRay (word.get p.1) = -signedRay (word.get p.2) ∧
        IsOrthogonal (rayPairRoute x height scale g p) ∧ IsSimple (rayPairRoute x height scale g p) ∧
        (scale : Int) * ((height (gapRun word g) : Int) - 1) < pairBridgeHeight x height scale g p ∧
        pairBridgeHeight x height scale g p < (scale : Int) * height (gapRun word g)) ∧
      pairs.Pairwise (fun p q => Disjoint (support (rayPairRoute x height scale g p))
        (support (rayPairRoute x height scale g q))) := by
  obtain ⟨pairs, nodup, members, ordered, noncrossing⟩ :=
    exists_noncrossing_visible_ray_pairs order injective g balanced
  let abscissa (j : Fin word.length) := x (markerPoint j)
  let ends (p : Fin word.length × Fin word.length) : List (Fin word.length) := [p.1, p.2]
  have visible {p} (pm : p ∈ pairs) {j} (hj : j ∈ ends p) : VisibleToGap x height j g :=
    (members j).mp (List.mem_flatMap.mpr ⟨p, pm, by simpa only [ends, Prod.eta] using hj⟩)
  have first (p : Fin word.length × Fin word.length) : p.1 ∈ ends p := by simp [ends]
  have last (p : Fin word.length × Fin word.length) : p.2 ∈ ends p := by simp [ends]
  have leg {p} (pm : p ∈ pairs) {j} (jm : j ∈ ends p) :
      (scaledRayPoint x height scale j).2 < pairBridgeHeight x height scale g p :=
    pairBridgeHeight_above (visible pm jm) (ordered p pm).1
  refine ⟨pairs, nodup, members, ?_, ?_⟩
  · intro p pm
    have lr : (abscissa p.1 : Int) < abscissa p.2 := by exact_mod_cast (ordered p pm).1
    refine ⟨(ordered p pm).1, (ordered p pm).2,
      upperRoute_orthogonal lr (leg pm (first p)) (leg pm (last p)),
      upperRoute_simple lr (leg pm (first p)) (leg pm (last p)), ?_, ?_⟩
    · change _ < _ + (abscissa p.2 : Int) - abscissa p.1
      omega
    · exact pairRoof_lt_ceiling (visible pm (first p)) (visible pm (last p)) wide
  · have crossEnds : pairs.Pairwise (fun p q => ∀ i ∈ ends p, ∀ j ∈ ends q, i ≠ j) :=
      (List.pairwise_flatMap.mp (show (pairs.flatMap ends).Nodup from nodup)).2
    apply (noncrossing.and crossEnds).imp_of_mem
    intro p q hp hq ⟨noCross, cross⟩
    have apart {i j} (hi : i ∈ ends p) (hj : j ∈ ends q) : abscissa i ≠ abscissa j :=
      fun same => cross i hi j hj ((visible hp hi).eq_of_same_x order injective (visible hq hj) same)
    have pOrder : abscissa p.1 < abscissa p.2 := (ordered p hp).1
    have qOrder : abscissa q.1 < abscissa q.2 := (ordered q hq).1
    change ¬ Alternates (abscissa p.1) (abscissa p.2) (abscissa q.1) (abscissa q.2) at noCross
    simp only [Alternates, min_eq_left pOrder.le, max_eq_right pOrder.le,
      min_eq_left qOrder.le, max_eq_right qOrder.le] at noCross
    have placement : abscissa p.2 < abscissa q.1 ∨ abscissa q.2 < abscissa p.1 ∨
        (abscissa p.1 < abscissa q.1 ∧ abscissa q.2 < abscissa p.2) ∨
        (abscissa q.1 < abscissa p.1 ∧ abscissa p.2 < abscissa q.2) := by
      have leftLeft := apart (first p) (first q)
      have leftRight := apart (first p) (last q)
      have rightLeft := apart (last p) (first q)
      have rightRight := apart (last p) (last q)
      omega
    have bridge {a b : Fin word.length × Fin word.length}
        (left : abscissa a.1 < abscissa b.1) (right : abscissa b.2 < abscissa a.2) :
        pairBridgeHeight x height scale g b < pairBridgeHeight x height scale g a := by
      have l : (abscissa a.1 : Int) < abscissa b.1 := by exact_mod_cast left
      have r : (abscissa b.2 : Int) < abscissa a.2 := by exact_mod_cast right
      change _ + (abscissa b.2 : Int) - abscissa b.1 < _ + (abscissa a.2 : Int) - abscissa a.1
      omega
    have pq : (abscissa p.1 : Int) < abscissa p.2 := by exact_mod_cast pOrder
    have qr : (abscissa q.1 : Int) < abscissa q.2 := by exact_mod_cast qOrder
    refine upperRoute_disjoint pq qr
      (leg hp (first p)).le (leg hp (last p)).le (leg hq (first q)).le (leg hq (last q)).le ?_
    rcases placement with left | right | ⟨left, right⟩ | ⟨left, right⟩
    · exact Or.inl (by simpa only [scaledRayPoint, Int.cast_natCast] using
        (show (abscissa p.2 : ℝ) < abscissa q.1 by exact_mod_cast left))
    · exact Or.inr (Or.inl (by simpa only [scaledRayPoint, Int.cast_natCast] using
        (show (abscissa q.2 : ℝ) < abscissa p.1 by exact_mod_cast right)))
    · exact Or.inr (Or.inr (Or.inl ⟨by simpa only [scaledRayPoint, Int.cast_natCast] using
        (show (abscissa p.1 : ℝ) < abscissa q.1 by exact_mod_cast left),
        by simpa only [scaledRayPoint, Int.cast_natCast] using
          (show (abscissa q.2 : ℝ) < abscissa p.2 by exact_mod_cast right),
        by exact_mod_cast bridge left right⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simpa only [scaledRayPoint, Int.cast_natCast] using
        (show (abscissa q.1 : ℝ) < abscissa p.1 by exact_mod_cast left),
        by simpa only [scaledRayPoint, Int.cast_natCast] using
          (show (abscissa p.2 : ℝ) < abscissa q.2 by exact_mod_cast right),
        by exact_mod_cast bridge left right⟩))

private theorem mem_rayPairRoute {g : Fin (word.length + 1)} {scale : Nat}
    {p : Fin word.length × Fin word.length} {z : ℝ × ℝ}
    (left : VisibleToGap x height p.1 g) (right : VisibleToGap x height p.2 g)
    (orient : x (markerPoint p.1) < x (markerPoint p.2)) :
    z ∈ support (rayPairRoute x height scale g p) ↔
      (z.1 = x (markerPoint p.1) ∧
        (scale : ℝ) * height (gapRun word p.1.castSucc) ≤ z.2 ∧
        z.2 ≤ pairBridgeHeight x height scale g p) ∨
      (z.2 = pairBridgeHeight x height scale g p ∧ x (markerPoint p.1) ≤ z.1 ∧ z.1 ≤ x (markerPoint p.2)) ∨
      (z.1 = x (markerPoint p.2) ∧
        (scale : ℝ) * height (gapRun word p.2.castSucc) ≤ z.2 ∧
        z.2 ≤ pairBridgeHeight x height scale g p) := by
  have increasing : (x (markerPoint p.1) : Int) ≤ x (markerPoint p.2) := by exact_mod_cast orient.le
  exact (by simpa only [rayPairRoute, scaledRayPoint, Int.cast_natCast, Int.cast_mul] using
    (mem_upperRoute (a := scaledRayPoint x height scale p.1) (b := scaledRayPoint x height scale p.2)
      (p := z) increasing (pairBridgeHeight_above (scale := scale) left orient).le
        (pairBridgeHeight_above (scale := scale) right orient).le))

private theorem pairRoute_under_gap {g : Fin (word.length + 1)} {scale : Nat}
    {p : Fin word.length × Fin word.length} {z : ℝ × ℝ}
    (left : VisibleToGap x height p.1 g) (right : VisibleToGap x height p.2 g)
    (orient : x (markerPoint p.1) < x (markerPoint p.2))
    (present : z ∈ support (rayPairRoute x height scale g p)) :
    x (gapLeft word g) < z.1 ∧ z.1 < x (gapRight word g) ∧ z.2 ≤ pairBridgeHeight x height scale g p := by
  have lo : (x (gapLeft word g) : ℝ) < x (markerPoint p.1) := by exact_mod_cast left.2.1.1
  have hi : (x (markerPoint p.2) : ℝ) < x (gapRight word g) := by exact_mod_cast right.2.1.2
  have increasing : (x (markerPoint p.1) : ℝ) < x (markerPoint p.2) := by exact_mod_cast orient
  rcases (mem_rayPairRoute left right orient).mp present with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem rayPairRoute_disjoint_of_gap_below
    (order : RayDiagram.WordDrawingOrder x height) {g k : Fin (word.length + 1)} {scale : Nat}
    {p q : Fin word.length × Fin word.length} (below : height (gapRun word g) < height (gapRun word k))
    (wide : x (gapRight word g) < x (gapLeft word g) + scale)
    (pl : VisibleToGap x height p.1 g) (pr : VisibleToGap x height p.2 g)
    (ql : VisibleToGap x height q.1 k) (qr : VisibleToGap x height q.2 k)
    (pOrder : x (markerPoint p.1) < x (markerPoint p.2)) (qOrder : x (markerPoint q.1) < x (markerPoint q.2)) :
    Disjoint (support (rayPairRoute x height scale g p)) (support (rayPairRoute x height scale k q)) := by
  apply Set.disjoint_left.mpr
  intro z hz hq
  have ⟨lo, hi, under⟩ := pairRoute_under_gap pl pr pOrder hz
  have room : (scale : ℝ) > 0 := by
    exact_mod_cast (show 0 < scale from Nat.pos_of_ne_zero fun zero => by simp [zero, (order.gaps g).asymm] at wide)
  have roof : (pairBridgeHeight x height scale g p : ℝ) < (scale : ℝ) * height (gapRun word g) := by
    exact_mod_cast pairRoof_lt_ceiling pl pr wide
  have belowBridge : (scale : ℝ) * height (gapRun word g) < pairBridgeHeight x height scale k q := by
    have low : (height (gapRun word g) : Int) ≤ (height (gapRun word k) : Int) - 1 := by omega
    have scaled := mul_le_mul_of_nonneg_left low (show (0 : Int) ≤ scale by positivity)
    have width : (x (markerPoint q.1) : Int) < x (markerPoint q.2) := by exact_mod_cast qOrder
    have strict : (scale : Int) * height (gapRun word g) < pairBridgeHeight x height scale k q := by
      unfold pairBridgeHeight
      omega
    exact_mod_cast strict
  have noLeg {j : Fin word.length} (sees : VisibleToGap x height j k)
      (on : z.1 = x (markerPoint j)) (up : (scale : ℝ) * height (gapRun word j.castSucc) ≤ z.2) : False := by
    have appears : InGap x (markerPoint j) g := by
      rw [on] at lo hi
      exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
    have lowReal := lt_of_mul_lt_mul_left (up.trans_lt (under.trans_lt roof)) room.le
    have low : height (gapRun word j.castSucc) < height (gapRun word g) := by exact_mod_cast lowReal
    have span := Horizontal.gap_in_run_span_of_gaps order.gaps g
    exact sees.2.2.2 ⟨g, low, below, span.1.trans appears.1.le, appears.2.le.trans span.2⟩
  rcases (mem_rayPairRoute ql qr qOrder).mp hq with ⟨on, up, _⟩ | ⟨on, _, _⟩ | ⟨on, up, _⟩
  · exact noLeg ql on up
  · exact (lt_irrefl z.2) (under.trans_lt (roof.trans (belowBridge.trans_eq on.symm)))
  · exact noLeg qr on up

/-- Routes for distinct ceiling gaps are disjoint, regardless of the
choice of pairing at either gap. A lower ceiling would block any ray
reaching a higher ceiling through the lower gap's horizontal span. -/
theorem rayPairRoute_disjoint_of_gap_ne (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {g k : Fin (word.length + 1)} {scale : Nat}
    {p q : Fin word.length × Fin word.length} (distinct : g ≠ k)
    (widthG : x (gapRight word g) < x (gapLeft word g) + scale)
    (widthK : x (gapRight word k) < x (gapLeft word k) + scale)
    (pl : VisibleToGap x height p.1 g) (pr : VisibleToGap x height p.2 g)
    (ql : VisibleToGap x height q.1 k) (qr : VisibleToGap x height q.2 k)
    (pOrder : x (markerPoint p.1) < x (markerPoint p.2)) (qOrder : x (markerPoint q.1) < x (markerPoint q.2)) :
    Disjoint (support (rayPairRoute x height scale g p)) (support (rayPairRoute x height scale k q)) := by
  rcases lt_trichotomy (height (gapRun word g)) (height (gapRun word k)) with lt | eq | gt
  · exact rayPairRoute_disjoint_of_gap_below order lt widthG pl pr ql qr pOrder qOrder
  · let a := gapSegment order injective g
    let b := gapSegment order injective k
    have same : a.run = b.run :=
      RayDiagram.drawWord_run_eq_of_height injective a.runMem b.runMem
        ((gapSegment_height order injective g).trans (eq.trans (gapSegment_height order injective k).symm))
    have endpoints : (a.left, a.right) ≠ (b.left, b.right) := fun e => distinct
      (RayGeometry.gap_eq_of_height_endpoints order injective eq (congrArg Prod.fst e) (congrArg Prod.snd e))
    have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 _ a.runMem
    have apart := a.run.segments_separated ordered a.segmentMem (same ▸ b.segmentMem) endpoints
    apply Set.disjoint_left.mpr
    intro point onG onK
    have ⟨pLeft, pRight, _⟩ := pairRoute_under_gap pl pr pOrder onG
    have ⟨qLeft, qRight, _⟩ := pairRoute_under_gap ql qr qOrder onK
    rcases apart with left | right
    · have before : (x (gapRight word g) : ℝ) ≤ x (gapLeft word k) := by exact_mod_cast left
      exact (lt_irrefl point.1) (pRight.trans_le (before.trans qLeft.le))
    · have before : (x (gapRight word k) : ℝ) ≤ x (gapLeft word g) := by exact_mod_cast right
      exact (lt_irrefl point.1) (qRight.trans_le (before.trans pLeft.le))
  · exact (rayPairRoute_disjoint_of_gap_below order gt widthK ql qr pl pr qOrder pOrder).symm

/-- In a scaled drawing, a pairing route can meet the underlying
ray-contact graph only at the two markers it joins. -/
theorem rayPairRoute_meets_graph_only_at_markers
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (geometry : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {e : Fin (graph x height).edges.length} {g : Fin (word.length + 1)} {scale : Nat}
    {p : Fin word.length × Fin word.length} {z : ℝ × ℝ}
    (left : VisibleToGap x height p.1 g) (right : VisibleToGap x height p.2 g)
    (orient : x (markerPoint p.1) < x (markerPoint p.2))
    (wide : x (gapRight word g) < x (gapLeft word g) + scale)
    (onPair : z ∈ support (rayPairRoute x height scale g p))
    (onGraph : (z.1, z.2 / (scale : ℝ)) ∈ support (RayGeometry.route x height e)) :
    z = realPoint (scaledRayPoint x height scale p.1) ∨
      z = realPoint (scaledRayPoint x height scale p.2) := by
  have ⟨lo, hi, top⟩ := pairRoute_under_gap left right orient onPair
  have pos : (0 : ℝ) < scale :=
    by exact_mod_cast (show 0 < scale from Nat.pos_of_ne_zero fun zero => by simp [zero, (order.gaps g).asymm] at wide)
  have roof : (pairBridgeHeight x height scale g p : ℝ) < height (gapRun word g) * (scale : ℝ) := by
    rw [mul_comm]
    exact_mod_cast pairRoof_lt_ceiling left right wide
  have below : z.2 / (scale : ℝ) < height (gapRun word g) := (div_lt_iff₀ pos).mpr (top.trans_lt roof)
  have atLeg {j : Fin word.length} (sees : VisibleToGap x height j g)
      (atX : z.1 = x (markerPoint j)) (bound : (scale : ℝ) * height (gapRun word j.castSucc) ≤ z.2) :
      z = realPoint (scaledRayPoint x height scale j) := by
    rcases lt_or_eq_of_le bound with above | same
    · have high : (height (gapRun word j.castSucc) : ℝ) < z.2 / (scale : ℝ) :=
        (lt_div_iff₀ pos).mpr (by rwa [mul_comm])
      exact (RayGeometry.route_avoids_visible_column order injective stations geometry (p := (z.1, z.2 / (scale : ℝ)))
        sees.1 sees.2.1 sees.2.2.2 atX high below onGraph).elim
    · simpa only [realPoint, scaledRayPoint, Int.cast_natCast, Int.cast_mul] using Prod.ext atX same.symm
  rcases (mem_rayPairRoute left right orient).mp onPair with ⟨atX, bound, _⟩ | ⟨roofEq, _, _⟩ | ⟨atX, bound, _⟩
  · exact Or.inl (atLeg left atX bound)
  · have width : (x (markerPoint p.1) : ℝ) < x (markerPoint p.2) := by exact_mod_cast orient
    have above : (height (gapRun word g) : ℝ) - 1 < z.2 / (scale : ℝ) := by
      rw [lt_div_iff₀ pos, roofEq, pairBridgeHeight]
      push_cast
      rw [mul_comm (↑scale : ℝ)]
      linarith
    exact (RayGeometry.route_avoids_strip_below_gap order injective stations geometry (p := (z.1, z.2 / (scale : ℝ))) lo hi above below onGraph).elim
  · exact Or.inr (atLeg right atX bound)

end MapFolding.RayFaceAccounting
