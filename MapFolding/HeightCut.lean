import MapFolding.DiagramSlice
import MapFolding.TopComponents

/-! Cutting by height keeps the conditions on rays, segment balance,
and the connectors whose incident runs survive. This allows the
overlap components to be examined one height at a time. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- The runs strictly below the cut, in traversal order. -/
def belowHeight (runs : List Run) (cut : Nat) : List Run :=
  runs.filter (fun r => r.height < cut)

@[simp] theorem mem_belowHeight {r : Run} {runs : List Run} {cut : Nat} :
    r ∈ belowHeight runs cut ↔ r ∈ runs ∧ r.height < cut := by
  simp [belowHeight]

theorem constrained_belowHeight {runs : List Run} {r : Run} {cut : Nat}
    (height : r.height ≤ cut) (lo hi : Nat) :
    constrained (belowHeight runs cut) r lo hi = constrained runs r lo hi := by
  apply Bool.eq_iff_iff.mpr
  rw [constrained_iff, constrained_iff]
  constructor
  · intro cover x left right
    obtain ⟨s, mem, h, sx, xs⟩ := cover x left right
    exact ⟨s, (mem_belowHeight.mp mem).1, h, sx, xs⟩
  · intro cover x left right
    obtain ⟨s, mem, h, sx, xs⟩ := cover x left right
    exact ⟨s, mem_belowHeight.mpr ⟨mem, h.trans_le height⟩, h, sx, xs⟩

theorem visible_belowHeight {runs : List Run} {lower upper : Run} {cut : Nat}
    (height : upper.height ≤ cut) (x : Nat) :
    visible (belowHeight runs cut) lower upper x = visible runs lower upper x := by
  have anyBetween :
      (belowHeight runs cut).any (fun r =>
        lower.height < r.height && r.height < upper.height && r.covers x) =
      runs.any (fun r => lower.height < r.height && r.height < upper.height && r.covers x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, mem_belowHeight, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨r, ⟨mem, _⟩, between⟩
      exact ⟨r, mem, between⟩
    · rintro ⟨r, mem, ⟨⟨low, high⟩, covers⟩⟩
      exact ⟨r, ⟨mem, high.trans_le height⟩, ⟨low, high⟩, covers⟩
  simp only [visible, anyBetween]

private theorem sum_filter_map_of_zero {α : Type*} (p : α → Bool) (weight : α → Int)
    (zero : ∀ a, p a = false → weight a = 0) (xs : List α) :
    ((xs.filter p).map weight).sum = (xs.map weight).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases keep : p a
    · simp [keep, ih, zero a keep]
    · simp [keep, ih]

/-- The signed balance below a run depends only on strictly lower runs. -/
theorem visibleBalance_belowHeight {runs : List Run} {r : Run} {cut : Nat}
    (height : r.height ≤ cut) (lo hi : Nat) :
    visibleBalance (belowHeight runs cut) r lo hi = visibleBalance runs r lo hi := by
  simp only [visibleBalance, visible_belowHeight height]
  apply sum_filter_map_of_zero
  intro low discard
  have high : cut ≤ low.height := by simpa using discard
  have notLower : ¬ low.height < r.height := not_lt_of_ge (height.trans high)
  simp [balanceWhere, balance, visible, notLower]

/-- The checks for inserting one run above a list of lower runs. -/
structure ChecksAgainst (r : Run) (lower : List Run) : Prop where
  ordered : r.wellOrdered = true
  matched : ∀ m ∈ r.marks, ∀ s ∈ lower, s.covers m.1 = true → m ∈ s.marks
  balanced : ∀ lo hi, (lo, hi) ∈ r.segments →
    constrained lower r lo hi = true → visibleBalance lower r lo hi = 0

/-- Each run can be checked against the runs strictly below it. -/
theorem RunConditions.iff_checks_against_lower (runs : List Run) :
    RunConditions runs ↔ (runs.map Run.height).Nodup ∧
      ∀ r ∈ runs, ChecksAgainst r (belowHeight runs r.height) := by
  constructor
  · intro valid
    refine ⟨valid.heights, fun r mem => ⟨List.all_eq_true.mp valid.ordered r mem, ?_, ?_⟩⟩
    · intro m hm s hs covered
      obtain ⟨inRuns, low⟩ := mem_belowHeight.mp hs
      exact match_of_matchingRays valid.matched mem inRuns hm low covered
    · intro lo hi gap covered
      have balanced := List.all_eq_true.mp (List.all_eq_true.mp valid.balanced r mem) (lo, hi) gap
      rw [constrained_belowHeight le_rfl] at covered
      rw [visibleBalance_belowHeight le_rfl]
      simpa [covered] using balanced
  · rintro ⟨distinct, against⟩
    refine ⟨List.all_eq_true.mpr (fun r mem => (against r mem).ordered), distinct, ?_, ?_⟩
    · simp only [matchingRays, List.all_eq_true]
      intro r hr m hm lower hl
      by_cases reaches : lower.height < r.height ∧ lower.covers m.1 = true
      · have matchMark := (against r hr).matched m hm lower
          (mem_belowHeight.mpr ⟨hl, reaches.1⟩) reaches.2
        simp [reaches.1, reaches.2, matchMark]
      · by_cases height : lower.height < r.height
        · have notCovered : lower.covers m.1 = false := Bool.eq_false_iff.mpr fun h => reaches ⟨height, h⟩
          simp [height, notCovered]
        · simp [height]
    · apply List.all_eq_true.mpr
      intro r hr
      apply List.all_eq_true.mpr
      rintro ⟨lo, hi⟩ gap
      cases covered : constrained runs r lo hi
      · simp [covered]
      · have lowerCovered : constrained (belowHeight runs r.height) r lo hi = true :=
          (constrained_belowHeight le_rfl lo hi).trans covered
        have balance := (against r hr).balanced lo hi gap lowerCovered
        rw [visibleBalance_belowHeight le_rfl] at balance
        simp [covered, balance]

/-- Reintroducing a unique highest run adds exactly its own ray and
segment checks to the conditions on the lower diagram. -/
theorem RunConditions.insert_highest_iff {before after : List Run} {top : Run}
    (higher : ∀ r ∈ before ++ after, r.height < top.height) :
    RunConditions (before ++ top :: after) ↔
      RunConditions (before ++ after) ∧ ChecksAgainst top (before ++ after) := by
  let rest := before ++ after
  let all := before ++ top :: after
  have drop (cut : Nat) (notBelow : ¬ top.height < cut) :
      belowHeight all cut = belowHeight rest cut := by
    simp [belowHeight, all, rest, List.filter_append, notBelow]
  have atTop : belowHeight all top.height = rest := by
    rw [drop _ (lt_irrefl _)]
    exact List.filter_eq_self.mpr (fun r hr => decide_eq_true (higher r hr))
  have sub : rest.Sublist all := (List.Sublist.refl before).append (List.sublist_cons_self top after)
  have member {r : Run} : r ∈ all ↔ r = top ∨ r ∈ rest := by
    simp only [all, rest, List.mem_append, List.mem_cons, or_left_comm]
  rw [RunConditions.iff_checks_against_lower all, RunConditions.iff_checks_against_lower rest]
  constructor
  · rintro ⟨distinct, against⟩
    refine ⟨⟨distinct.sublist (sub.map _), ?_⟩, ?_⟩
    · intro r mem
      have checks := against r (sub.subset mem)
      rwa [drop _ (not_lt_of_ge (higher r mem).le)] at checks
    · change ChecksAgainst top rest
      rw [← atTop]
      exact against top (member.mpr (Or.inl rfl))
  · rintro ⟨⟨distinct, against⟩, new⟩
    have noTop : top.height ∉ rest.map Run.height := by
      rintro mark
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp mark
      exact (higher r mem).ne eq
    have distinctAll : (all.map Run.height).Nodup := by
      have absent : top.height ∉ before.map Run.height ++ after.map Run.height := by
        simpa only [rest, List.map_append] using noTop
      obtain ⟨left, right, apart⟩ := List.nodup_append.mp
        (show ((before.map Run.height) ++ after.map Run.height).Nodup by simpa [rest] using distinct)
      change ((before ++ top :: after).map Run.height).Nodup
      rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
      refine ⟨left, ⟨fun mem => absent (List.mem_append_right _ mem), right⟩, ?_⟩
      intro a ha b hb equal
      rcases List.mem_cons.mp hb with rfl | inAfter
      · exact absent (List.mem_append_left _ (equal ▸ ha))
      · exact apart a ha b inAfter equal
    refine ⟨distinctAll, fun r mem => ?_⟩
    rcases member.mp mem with same | mem
    · subst r
      change ChecksAgainst top (belowHeight all top.height)
      rw [atTop]
      exact new
    · change ChecksAgainst r (belowHeight all r.height)
      rw [drop _ (not_lt_of_ge (higher r mem).le)]
      exact against r mem

/-- Restricting the list to lower heights preserves the conditions of
the surviving runs. -/
theorem RunConditions.belowHeight {runs : List Run} (valid : RunConditions runs) (cut : Nat) :
    RunConditions (RayDiagram.belowHeight runs cut) := by
  have sub : (RayDiagram.belowHeight runs cut).Sublist runs := List.filter_sublist
  obtain ⟨distinct, checks⟩ := (RunConditions.iff_checks_against_lower runs).mp valid
  refine (RunConditions.iff_checks_against_lower _).mpr ⟨distinct.sublist (sub.map _), ?_⟩
  intro r mem
  have retained := (mem_belowHeight.mp mem).2
  have same : RayDiagram.belowHeight (RayDiagram.belowHeight runs cut) r.height =
      RayDiagram.belowHeight runs r.height := by
    simp only [RayDiagram.belowHeight, List.filter_filter]
    apply List.filter_congr
    intro u _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [same]
  exact checks r (sub.subset mem)

/-- A connector with both endpoints below the cut has exactly the same
clearance test before and after the cut. -/
theorem joins_belowHeight {runs : List Run} {cut : Nat} {a b : Run}
    (left : a.height < cut) (right : b.height < cut) :
    joins (belowHeight runs cut) a b = joins runs a b := by
  have maxLt := max_lt left right
  have clear :
      (belowHeight runs cut).all (fun r =>
        !(decide (min a.height b.height < r.height ∧ r.height < max a.height b.height) &&
          r.covers a.finish)) =
      runs.all (fun r =>
        !(decide (min a.height b.height < r.height ∧ r.height < max a.height b.height) &&
          r.covers a.finish)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mem_belowHeight]
    constructor
    · intro tested r mem
      by_cases below : r.height < cut
      · exact tested r ⟨mem, below⟩
      · have cannot : ¬ r.height < max a.height b.height := fun h => below (h.trans maxLt)
        simp [cannot]
    · exact fun tested r mem => tested r mem.1
  simp only [joins, clear]

namespace Segment

variable {runs : List Run}

/-- A diagram with one maximal overlap component has a unique
highest gap, on a run without ray markers. -/
theorem exists_highest_gap (valid : check runs = true) (single : Subsingleton (TopComponent runs)) :
    ∃ top : Segment runs, top.run.marks = [] ∧
      (∀ a : Segment runs, a.Within top) ∧ ∀ a : Segment runs, a ≠ top → a.height < top.height := by
  let top := (topComponent valid (ofColumn valid 0)).val
  have within (a : Segment runs) : a.Within top := by
    change a.Within (topComponent valid (ofColumn valid 0)).val
    rw [← single.elim (topComponent valid a) (topComponent valid (ofColumn valid 0))]
    exact within_topComponent valid a
  have lower (a : Segment runs) (ne : a ≠ top) : a.height < top.height :=
    lt_of_le_of_ne (within a).height_le (fun same => ne ((within a).eq_of_height_eq valid same))
  refine ⟨top, ?_, within, lower⟩
  cases marks : top.run.marksLeftToRight with
  | nil =>
    cases heading : top.run.forward <;> simpa [Run.marksLeftToRight, heading] using marks
  | cons m rest =>
    obtain ⟨q, tail, next⟩ := List.exists_cons_of_ne_nil (l := rest.map Prod.fst ++ [top.run.right]) (by simp)
    have pts : top.run.pointsLeftToRight = top.run.left :: m.1 :: q :: tail := by
      rw [Run.pointsLeftToRight_eq, marks]
      simpa only [List.map_cons, List.cons_append, List.cons.injEq, true_and] using next
    have first : (top.run.left, m.1) ∈ top.run.segments := by
      change (top.run.left, m.1) ∈ top.run.pointsLeftToRight.zip top.run.pointsLeftToRight.tail
      simp only [pts, List.tail_cons, List.zip_cons_cons, List.mem_cons, true_or]
    have second : (m.1, q) ∈ top.run.segments := by
      change (m.1, q) ∈ top.run.pointsLeftToRight.zip top.run.pointsLeftToRight.tail
      simp only [pts, List.tail_cons, List.zip_cons_cons, List.mem_cons, true_or, or_true]
    let a : Segment runs := ⟨top.run, top.run.left, m.1, top.runMem, first⟩
    let b : Segment runs := ⟨top.run, m.1, q, top.runMem, second⟩
    have aTop := (within a).eq_of_height_eq valid rfl
    have bTop := (within b).eq_of_height_eq valid rfl
    exact ((a.nonempty valid).ne (congrArg Segment.left (aTop.trans bTop.symm))).elim

/-- In a connected diagram, each lower component has a segment that
overlaps the highest gap. -/
theorem exists_contact_at_height_cut (valid : check runs = true)
    {a top : Segment runs} (below : a.height < top.height) (within : a.Within top) :
    ∃ b : Segment runs, ConnectedBelow (top.height - 1) a b ∧ b.Overlaps top := by
  let cut := top.height - 1
  have search {s : Segment runs} (path : Relation.ReflTransGen (OverlapsBelow top.height) a s) :
      ConnectedBelow cut a s ∨ ∃ b : Segment runs, ConnectedBelow cut a b ∧ b.Overlaps top := by
    induction path with
    | refl => exact Or.inl (.refl (by dsimp [cut]; omega))
    | @tail b c path link ih =>
      rcases ih with lower | contact
      · by_cases low : c.height < top.height
        · exact Or.inl (lower.trans (.of_overlap lower.2.1 (by dsimp [cut]; omega) link.2.2))
        · have same : c.height = top.height := le_antisymm link.2.1 (le_of_not_gt low)
          have reaches : ConnectedBelow top.height a c := ⟨below.le, link.2.1, path.tail link⟩
          have eq := (reaches.symm.trans within).top_unique valid same rfl
          exact Or.inr ⟨b, lower, eq ▸ link.2.2⟩
      · exact Or.inr contact
  exact (search within.2.2).resolve_left (fun h => by have := h.2.1; dsimp [cut] at this; omega)

/-- If there are several lower overlap components and they occupy disjoint
layer blocks, the highest gap encloses every lower tunnel. -/
theorem encloses_lower_of_separate_components (valid : check runs = true)
    {top : Segment runs} (contains : ∀ s : Segment runs, s.Within top)
    (wall : Segment runs → Nat × Nat)
    (ordered : ∀ s, (wall s).1 < (wall s).2)
    (laminar : ∀ {a b}, a ≠ b → LaminarTunnels (wall a) (wall b))
    (respects : ∀ {a b}, a.height < b.height → a.Overlaps b → InsideTunnel (wall a) (wall b))
    (separate : ∀ {a b}, a.height < top.height → b.height < top.height →
      ¬ ConnectedBelow (top.height - 1) a b →
      BelowTunnel (wall a) (wall b) ∨ BelowTunnel (wall b) (wall a))
    (multiple : ∃ a b : Segment runs, a.height < top.height ∧ b.height < top.height ∧
      ¬ ConnectedBelow (top.height - 1) a b) :
    ∀ s : Segment runs, s ≠ top → InsideTunnel (wall s) (wall top) := by
  intro s ne
  have low : s.height < top.height :=
    lt_of_le_of_ne (contains s).height_le (fun eq => ne ((contains s).eq_of_height_eq valid eq))
  have belowCut : s.height ≤ top.height - 1 := by omega
  obtain ⟨a, b, aLow, bLow, split⟩ := multiple
  obtain ⟨other, otherLow, otherSeparate⟩ :
      ∃ u : Segment runs, u.height < top.height ∧ ¬ ConnectedBelow (top.height - 1) s u := by
    by_cases conn : ConnectedBelow (top.height - 1) s a
    · exact ⟨b, bLow, fun sb => split (conn.symm.trans sb)⟩
    · exact ⟨a, aLow, conn⟩
  obtain ⟨c, sc, cOverlap⟩ := exists_contact_at_height_cut valid low (contains s)
  obtain ⟨d, ud, dOverlap⟩ := exists_contact_at_height_cut valid otherLow (contains other)
  have cLow : c.height < top.height := by have := sc.2.1; omega
  have dLow : d.height < top.height := by have := ud.2.1; omega
  have cInside := respects cLow cOverlap
  have dInside := respects dLow dOverlap
  obtain ⟨outer, ⟨reach, outermost⟩, _⟩ :=
    ConnectedBelow.existsUnique_outer_tunnel valid wall ordered laminar respects belowCut
  have outerLow : outer.height < top.height := by have := reach.2.1; omega
  have apart := separate outerLow dLow
    (fun path => otherSeparate (reach.trans (path.trans ud.symm)))
  have outerInside : InsideTunnel (wall outer) (wall top) := by
    rcases outermost c sc with same | cInOuter
    · rw [← same]
      exact cInside
    · have outerNe : outer ≠ top := fun eq => by subst outer; exact lt_irrefl _ outerLow
      have cOrdered := ordered c
      rcases laminar (a := outer) (b := top) outerNe with below | above | inside | encloses
      · unfold BelowTunnel InsideTunnel at *
        omega
      · unfold BelowTunnel InsideTunnel at *
        omega
      · exact inside
      · have dOrdered := ordered d
        rcases apart with apart | apart <;> unfold BelowTunnel InsideTunnel at * <;> omega
  rcases outermost s (.refl belowCut) with same | sInside
  · rwa [same]
  · exact ⟨outerInside.1.trans sInside.1, sInside.2.trans outerInside.2⟩

/-- View a retained segment as a segment of the original diagram. -/
def ofBelowHeight {cut : Nat} (s : Segment (belowHeight runs cut)) : Segment runs :=
  ⟨s.run, s.left, s.right, (mem_belowHeight.mp s.runMem).1, s.segmentMem⟩

/-- Retain a segment strictly below the cut. -/
def toBelowHeight {cut : Nat} (s : Segment runs) (below : s.height < cut) :
    Segment (belowHeight runs cut) :=
  ⟨s.run, s.left, s.right, mem_belowHeight.mpr ⟨s.runMem, below⟩, s.segmentMem⟩

@[simp] theorem ofBelowHeight_toBelowHeight {cut : Nat} (s : Segment runs) (below : s.height < cut) :
    (s.toBelowHeight below).ofBelowHeight = s := by cases s; rfl

@[simp] theorem toBelowHeight_ofBelowHeight {cut : Nat} (s : Segment (belowHeight runs cut)) :
    s.ofBelowHeight.toBelowHeight (mem_belowHeight.mp s.runMem).2 = s := by cases s; rfl

/-- Inclusion of the lower runs preserves every overlap connection. -/
theorem ConnectedBelow.ofBelowHeight {cut h : Nat} {a b : Segment (belowHeight runs cut)}
    (p : ConnectedBelow h a b) : ConnectedBelow h a.ofBelowHeight b.ofBelowHeight :=
  ⟨p.1, p.2.1, Relation.ReflTransGen.lift Segment.ofBelowHeight (fun _ _ edge => edge) a b p.2.2⟩

/-- If the entire connection is below the cut, it is also present in
the retained diagram. -/
theorem ConnectedBelow.toBelowHeight {cut h : Nat} {a b : Segment runs}
    (p : ConnectedBelow h a b) (below : h < cut) :
    ConnectedBelow h (a.toBelowHeight (p.1.trans_lt below)) (b.toBelowHeight (p.2.1.trans_lt below)) := by
  refine ⟨p.1, p.2.1, ?_⟩
  have liftPath {c : Segment runs} (path : Relation.ReflTransGen (OverlapsBelow h) a c)
      (bound : c.height ≤ h) :
      Relation.ReflTransGen (OverlapsBelow h) (a.toBelowHeight (p.1.trans_lt below))
        (c.toBelowHeight (bound.trans_lt below)) := by
    induction path with
    | refl => exact .refl
    | tail _ edge ih =>
      exact (ih edge.1).tail edge
  exact liftPath p.2.2 p.2.1

/-- At a cut that removes only the highest gap, the lower components
contained in that gap's component are exactly those with a contact
with the gap. -/
theorem connects_to_highest_iff_contact (valid : check runs = true)
    {top : Segment runs} {a : Segment (belowHeight runs top.height)} :
    a.ofBelowHeight.Within top ↔
      ∃ b : Segment (belowHeight runs top.height),
        ConnectedBelow (top.height - 1) a b ∧ b.ofBelowHeight.Overlaps top := by
  constructor
  · intro within
    have below : a.ofBelowHeight.height < top.height := (mem_belowHeight.mp a.runMem).2
    obtain ⟨b, connection, overlap⟩ := exists_contact_at_height_cut valid below within
    have cut : top.height - 1 < top.height := by omega
    have inCut := connection.toBelowHeight cut
    exact ⟨b.toBelowHeight (connection.2.1.trans_lt cut), by simpa only [toBelowHeight_ofBelowHeight] using inCut,
      by simpa only [ofBelowHeight_toBelowHeight] using overlap⟩
  · rintro ⟨b, connection, overlap⟩
    have low : b.ofBelowHeight.height < top.height := (mem_belowHeight.mp b.runMem).2
    exact (connection.ofBelowHeight.mono (Nat.sub_le _ _)).trans (.of_overlap low.le le_rfl overlap)

theorem within_ofBelowHeight_iff {cut : Nat} {a b : Segment (belowHeight runs cut)} :
    a.ofBelowHeight.Within b.ofBelowHeight ↔ a.Within b := by
  refine ⟨fun p => ?_, ConnectedBelow.ofBelowHeight⟩
  have cutBound : b.ofBelowHeight.height < cut := (mem_belowHeight.mp b.runMem).2
  change ConnectedBelow b.ofBelowHeight.height a b
  simpa only [toBelowHeight_ofBelowHeight] using p.toBelowHeight cutBound

theorem ofBelowHeight_injective {cut : Nat} :
    Function.Injective (ofBelowHeight (runs := runs) (cut := cut)) := by
  intro a b eq
  cases a
  cases b
  simp_all [ofBelowHeight]

/-- A surviving segment still lies in a maximal component of the
lower diagram, even when the cut has broken the centerline. -/
theorem exists_top_belowHeight (valid : check runs = true) {cut : Nat}
    (a : Segment (belowHeight runs cut)) : ∃ b : TopComponent (belowHeight runs cut), a.Within b.val := by
  classical
  let ancestors := (all (belowHeight runs cut)).toFinset.filter (a.Within ·)
  have member {b : Segment (belowHeight runs cut)} : b ∈ ancestors ↔ a.Within b := by
    simp [ancestors, mem_all]
  obtain ⟨b, hb, maxB⟩ := Finset.exists_max_image ancestors height ⟨a, member.mpr (Within.refl a)⟩
  have ab := member.mp hb
  refine ⟨⟨b, fun c bc => ?_⟩, ab⟩
  have same : b.height = c.height := le_antisymm bc.height_le (maxB c (member.mpr (ab.trans bc)))
  exact ofBelowHeight_injective ((within_ofBelowHeight_iff.mpr bc).eq_of_height_eq valid same)

/-- A maximal component contains every segment connected to its root
by overlaps. The connection may be given at any height. -/
theorem IsTop.contains_connected {a b : Segment runs} {h : Nat}
    (root : a.IsTop) (p : ConnectedBelow h a b) : b.Within a := by
  have path := p.2.2
  clear p
  induction path with
  | refl => exact Within.refl a
  | @tail c d _ edge ih =>
    by_cases low : d.height ≤ a.height
    · exact (ConnectedBelow.of_overlap low ih.height_le edge.2.2.symm).trans ih
    · have higher : a.height ≤ d.height := le_of_lt (lt_of_not_ge low)
      have reaches : a.Within d :=
        (ih.symm.mono higher).trans (.of_overlap (ih.height_le.trans higher) le_rfl edge.2.2)
      exact (low (root d reaches ▸ le_rfl)).elim

/-- Every maximal component immediately below the unique highest gap
has at least one segment touching the interior of that gap. -/
theorem lower_top_has_contact (valid : check runs = true) {top : Segment runs}
    (contains : ∀ a : Segment runs, a.Within top)
    (a : TopComponent (belowHeight runs top.height)) :
    ∃ b : Segment (belowHeight runs top.height), b.Within a.val ∧ b.ofBelowHeight.Overlaps top := by
  obtain ⟨b, connection, overlap⟩ := (connects_to_highest_iff_contact valid).mp (contains a.val.ofBelowHeight)
  exact ⟨b, a.property.contains_connected connection, overlap⟩

/-- An old component has a direct overlap with the new gap exactly
when their horizontal extents overlap. -/
theorem contact_iff_span_overlap (valid : check runs = true) {top : Segment runs}
    (a : Segment (belowHeight runs top.height)) :
    (∃ b : Segment (belowHeight runs top.height), b.Within a ∧ b.ofBelowHeight.Overlaps top) ↔
      a.spanLeft < top.right ∧ top.left < a.spanRight := by
  constructor
  · rintro ⟨b, ba, overlap⟩
    have bounds := span_bounds ba
    exact ⟨bounds.1.trans_lt overlap.1, overlap.2.trans_le bounds.2⟩
  · rintro ⟨left, right⟩
    have aWidth := a.ofBelowHeight.nonempty valid
    have aBounds := span_bounds (Within.refl a)
    have span : a.spanLeft < a.spanRight := aBounds.1.trans_lt (aWidth.trans_le aBounds.2)
    let x := max a.spanLeft top.left
    have xRight : x < top.right := max_lt left (top.nonempty valid)
    have xSpan : x < a.spanRight := max_lt span right
    obtain ⟨b, ba, lower, upper⟩ := a.spans_are_covered (le_max_left a.spanLeft top.left) xSpan
    exact ⟨b, ba, lower.trans_lt xRight, (le_max_right a.spanLeft top.left).trans_lt upper⟩

/-- Once a component's root is retained, all of its descendants and
its horizontal span are retained. -/
theorem spans_ofBelowHeight {cut : Nat} (a : Segment (belowHeight runs cut)) :
    a.ofBelowHeight.spanLeft = a.spanLeft ∧ a.ofBelowHeight.spanRight = a.spanRight := by
  have retain {s : Segment runs} (within : s.Within a.ofBelowHeight) :
      ∃ t : Segment (belowHeight runs cut), t.Within a ∧ t.ofBelowHeight = s := by
    have cutBound : a.ofBelowHeight.height < cut := (mem_belowHeight.mp a.runMem).2
    exact ⟨s.toBelowHeight (within.height_le.trans_lt cutBound),
      by
        change ConnectedBelow a.ofBelowHeight.height _ a
        simpa only [toBelowHeight_ofBelowHeight] using within.toBelowHeight cutBound,
      ofBelowHeight_toBelowHeight _ _⟩
  constructor
  · obtain ⟨l, rel, endpoint⟩ := a.spanLeft_attained
    obtain ⟨old, oldRel, oldEnd⟩ := a.ofBelowHeight.spanLeft_attained
    obtain ⟨t, retained, same⟩ := retain oldRel
    have fromCut := (span_bounds (within_ofBelowHeight_iff.mpr rel)).1
    have fromOriginal := (span_bounds retained).1
    change a.ofBelowHeight.spanLeft ≤ l.left at fromCut
    change a.spanLeft ≤ t.ofBelowHeight.left at fromOriginal
    rw [same, oldEnd] at fromOriginal
    exact le_antisymm (endpoint ▸ fromCut) fromOriginal
  · obtain ⟨r, rel, endpoint⟩ := a.spanRight_attained
    obtain ⟨old, oldRel, oldEnd⟩ := a.ofBelowHeight.spanRight_attained
    obtain ⟨t, retained, same⟩ := retain oldRel
    have fromCut := (span_bounds (within_ofBelowHeight_iff.mpr rel)).2
    have fromOriginal := (span_bounds retained).2
    change r.right ≤ a.ofBelowHeight.spanRight at fromCut
    change t.ofBelowHeight.right ≤ a.spanRight at fromOriginal
    rw [same, oldEnd] at fromOriginal
    exact le_antisymm fromOriginal (endpoint ▸ fromCut)

/-- Distinct maximal components of the retained diagram have disjoint
open spans. -/
theorem below_top_spans_separated (valid : check runs = true) {cut : Nat}
    {a b : TopComponent (belowHeight runs cut)} (different : a ≠ b) :
    a.val.spanRight ≤ b.val.spanLeft ∨ b.val.spanRight ≤ a.val.spanLeft := by
  have aOutside : ¬ a.val.ofBelowHeight.Within b.val.ofBelowHeight := fun p =>
    different (Subtype.ext (a.property _ (within_ofBelowHeight_iff.mp p)))
  have bOutside : ¬ b.val.ofBelowHeight.Within a.val.ofBelowHeight := fun p =>
    different (Subtype.ext (b.property _ (within_ofBelowHeight_iff.mp p)).symm)
  obtain ⟨aLeft, aRight⟩ := spans_ofBelowHeight a.val
  obtain ⟨bLeft, bRight⟩ := spans_ofBelowHeight b.val
  simpa only [aLeft, aRight, bLeft, bRight] using spans_separated valid aOutside bOutside

/-- A lower gap that starts at the left end of the highest gap belongs
to the leftmost lower component that overlaps the highest gap. -/
theorem leftmost_contact_component (valid : check runs = true) {top : Segment runs}
    {a b : TopComponent (belowHeight runs top.height)}
    {g : Segment (belowHeight runs top.height)} (inA : g.Within a.val) (starts : g.left = top.left)
    (bContacts : ∃ s : Segment (belowHeight runs top.height), s.Within b.val ∧ s.ofBelowHeight.Overlaps top) :
    a = b ∨ a.val.spanRight ≤ b.val.spanLeft := by
  by_cases same : a = b
  · exact Or.inl same
  have contact := (contact_iff_span_overlap valid b.val).mp bContacts
  have startsBefore : a.val.spanLeft ≤ top.left := starts ▸ (span_bounds inA).1
  exact Or.inr ((below_top_spans_separated valid same).resolve_right
    (fun apart => contact.2.not_ge (apart.trans startsBefore)))

/-- A lower gap that ends at the right end of the highest gap belongs
to the rightmost lower component that overlaps the highest gap. -/
theorem rightmost_contact_component (valid : check runs = true) {top : Segment runs}
    {a b : TopComponent (belowHeight runs top.height)}
    {g : Segment (belowHeight runs top.height)} (inA : g.Within a.val) (ends : g.right = top.right)
    (bContacts : ∃ s : Segment (belowHeight runs top.height), s.Within b.val ∧ s.ofBelowHeight.Overlaps top) :
    a = b ∨ b.val.spanRight ≤ a.val.spanLeft := by
  by_cases same : a = b
  · exact Or.inl same
  have contact := (contact_iff_span_overlap valid b.val).mp bContacts
  have endsAfter : top.right ≤ a.val.spanRight := ends ▸ (span_bounds inA).2
  exact Or.inr ((below_top_spans_separated valid same).resolve_left
    (fun apart => contact.1.not_ge (endsAfter.trans apart)))

/-- Two gaps in a component that reach the same end of its highest gap
from below already belong to the same lower overlap component. This
also covers gaps extending beyond that end. -/
theorem connected_below_of_same_boundary (valid : check runs = true)
    {a b top : Segment runs} (aLow : a.height < top.height) (bLow : b.height < top.height)
    (aWithin : a.Within top) (bWithin : b.Within top)
    (boundary : (a.left ≤ top.left ∧ b.left ≤ top.left) ∨
      (top.right ≤ a.right ∧ top.right ≤ b.right)) :
    ConnectedBelow (top.height - 1) a b := by
  have contact (s : Segment runs) (low : s.height < top.height) (within : s.Within top) :
      ∃ c : TopComponent (belowHeight runs top.height),
        (s.toBelowHeight low).Within c.val ∧ c.val.spanLeft < top.right ∧ top.left < c.val.spanRight := by
    obtain ⟨c, root⟩ := exists_top_belowHeight valid (s.toBelowHeight low)
    have rootLow : c.val.ofBelowHeight.height < top.height := (mem_belowHeight.mp c.val.runMem).2
    have conn : s.Within c.val.ofBelowHeight := by
      simpa only [ofBelowHeight_toBelowHeight] using (within_ofBelowHeight_iff.mpr root)
    have cWithin : c.val.ofBelowHeight.Within top := (conn.symm.mono rootLow.le).trans within
    obtain ⟨u, connected, overlap⟩ := (connects_to_highest_iff_contact valid).mp cWithin
    exact ⟨c, root, (contact_iff_span_overlap valid c.val).mp
      ⟨u, c.property.contains_connected connected, overlap⟩⟩
  obtain ⟨aRoot, aInRoot, aLeft, aRight⟩ := contact a aLow aWithin
  obtain ⟨bRoot, bInRoot, bLeft, bRight⟩ := contact b bLow bWithin
  have aSpan := span_bounds aInRoot
  have bSpan := span_bounds bInRoot
  change aRoot.val.spanLeft ≤ a.left ∧ a.right ≤ aRoot.val.spanRight at aSpan
  change bRoot.val.spanLeft ≤ b.left ∧ b.right ≤ bRoot.val.spanRight at bSpan
  have same : aRoot = bRoot := by
    by_contra different
    rcases below_top_spans_separated valid different with before | after <;>
      rcases boundary with left | right <;> omega
  have bInSame : (b.toBelowHeight bLow).Within aRoot.val := same.symm ▸ bInRoot
  have both : ConnectedBelow (aRoot.val.height) (a.toBelowHeight aLow) (b.toBelowHeight bLow) :=
    ConnectedBelow.trans aInRoot bInSame.symm
  have rootLow : aRoot.val.height < top.height := (mem_belowHeight.mp aRoot.val.runMem).2
  have connection := both.ofBelowHeight.mono (show aRoot.val.height ≤ top.height - 1 by omega)
  simpa only [ofBelowHeight_toBelowHeight] using connection

end Segment

end MapFolding.RayDiagram
