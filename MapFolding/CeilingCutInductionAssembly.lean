import MapFolding.CeilingCutInductionSlices

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

namespace CeilingCut

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word} (cut : CeilingCut x g)

theorem normalizedSliceInterval_mem (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) (p : Gap word) :
    p ∈ (cut.normalizedSliceInterval order injective checked within b).columns ↔
      if b == goingRight word g.val then p.val ≤ g.val else g.val ≤ p.val := by
  rw [JunctionInterval.mem_columns_iff_bounds]
  have read := cut.word_normalizedSlice order injective checked within b
  have boundG : g.val ≤ word.length := Nat.le_of_lt_succ g.isLt
  by_cases before : (b == goingRight word g.val) = true
  · have length := congrArg List.length (show RayDiagram.word (cut.normalizedSlice height bound b) = word.take g.val by
      simpa only [before, ite_true] using read)
    simp [normalizedSliceInterval, before, length, List.length_take, Nat.min_eq_left boundG]
  · have length := congrArg List.length (show RayDiagram.word (cut.normalizedSlice height bound b) = word.drop g.val by
      simpa only [before, Bool.false_eq_true, ite_false] using read)
    simp [normalizedSliceInterval, before, length, List.length_drop, Nat.add_sub_of_le boundG,
      Nat.le_of_lt_succ p.isLt]

/-- Join compatible orders of the normalized halves of a drawing
at an empty ceiling cut. The orders need only expose the cut on the
inward page, and the resulting layout preserves the original overlaps. -/
theorem exists_layout_of_exposed_normalized_halves {first : Bool}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (halves : ∀ b,
      let short := RayDiagram.word (cut.normalizedSlice height bound b)
      let interval := cut.normalizedSliceInterval order injective checked within b
      ∃ layout : TunnelWallOrder (tunnelPhase first word.get (interval.gap 0)) short.get,
        (∀ p q : Gap short, height (gapRun word (interval.gap p)) < height (gapRun word (interval.gap q)) →
          GapOverlap x (interval.gap p) (interval.gap q) →
          InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q)) ∧
        if b == goingRight word g.val then layout.TerminalPageExposed else layout.InitialPageExposed) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  let cols (b : Bool) := if b == goingRight word g.val then
    (JunctionInterval.beforeGap word g).columns else (JunctionInterval.afterGap word g).columns
  let page (b : Bool) := if b == goingRight word g.val then g.val % 2 else (g.val + 1) % 2
  have placed (b : Bool) : ∃ part : PartialWallOrder first word.get (cols b),
      (∀ p : Wall word.length, p.2 ∈ cols b → part.coord p < 2 * (word.length + 1)) ∧
      (∀ {p q : Gap word}, p ∈ cols b → q ∈ cols b →
        height (gapRun word p) < height (gapRun word q) → GapOverlap x p q →
        InsideTunnel (coordinateInterval part.coord p) (coordinateInterval part.coord q)) ∧
      ∀ a, part.Exposed (page b) (a, g) := by
    let short := RayDiagram.word (cut.normalizedSlice height bound b)
    let interval := cut.normalizedSliceInterval order injective checked within b
    let phase := tunnelPhase first word.get (interval.gap 0)
    obtain ⟨layout, nesting, free⟩ := halves b
    have read : interval.letters word.get = short.get := cut.normalizedSliceInterval_letters order injective checked within b
    let shifted : TunnelWallOrder phase (interval.letters word.get) := read.symm ▸ layout
    have ranks : shifted.wallRank = layout.wallRank := by
      dsimp only [shifted]
      generalize interval.letters word.get = labels at read
      subst labels
      rfl
    have shiftedFree : if b == goingRight word g.val then shifted.TerminalPageExposed else shifted.InitialPageExposed := by
      dsimp only [shifted]
      generalize interval.letters word.get = labels at read
      subst labels
      exact free
    let localWall := PartialWallOrder.restrict shifted Finset.univ
    obtain ⟨out, copied, expose⟩ := interval.exists_transferred_partial_wall_order_for_side localWall
    have columns : interval.columns = cols b := by
      ext p
      rw [cut.normalizedSliceInterval_mem order injective checked within b p]
      by_cases before : (b == goingRight word g.val) = true
      · rw [ite_eq_left before]
        simpa only [cols, before, ite_true] using (JunctionInterval.beforeGap_mem (word := word) (g := g) (p := p)).symm
      · rw [ite_eq_right before]
        simpa only [cols, before, Bool.false_eq_true, ite_false] using (JunctionInterval.afterGap_mem (word := word) (g := g) (p := p)).symm
    have rank (p : Wall short.length) : out.coord (interval.wall p) = (layout.wallRank p).val := by
      rw [copied p (Finset.mem_univ _)]
      exact congrArg Fin.val (congrFun ranks p)
    suffices ∃ part : PartialWallOrder first word.get interval.columns,
        (∀ p : Wall word.length, p.2 ∈ interval.columns → part.coord p < 2 * (word.length + 1)) ∧
        (∀ {p q : Gap word}, p ∈ interval.columns → q ∈ interval.columns →
          height (gapRun word p) < height (gapRun word q) → GapOverlap x p q →
          InsideTunnel (coordinateInterval part.coord p) (coordinateInterval part.coord q)) ∧
        ∀ a, part.Exposed (page b) (a, g) by exact columns ▸ this
    refine ⟨out, ?_, ?_, ?_⟩
    · rintro ⟨a, p⟩ pm
      obtain ⟨q, rfl⟩ := interval.mem_columns.mp pm
      change out.coord (interval.wall (a, q)) < _
      rw [rank]
      have length := interval.fits
      have bound := (layout.wallRank (a, q)).isLt
      omega
    · intro p q pm qm low ov
      obtain ⟨u, rfl⟩ := interval.mem_columns.mp pm
      obtain ⟨v, rfl⟩ := interval.mem_columns.mp qm
      simpa only [InsideTunnel, coordinateInterval, wallInterval, ← rank, JunctionInterval.wall] using
        nesting u v low ov
    · intro a
      have readWord := cut.word_normalizedSlice order injective checked within b
      by_cases before : (b == goingRight word g.val) = true
      · have len : short.length = g.val := by
          change (RayDiagram.word (cut.normalizedSlice height bound b)).length = g.val
          rw [readWord, ite_eq_left before, List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ g.isLt)]
        have seam : interval.wall (a, Fin.last short.length) = (a, g) := by
          simp [JunctionInterval.wall, JunctionInterval.gap, interval, normalizedSliceInterval, before, len]
        have startZero : interval.start = 0 := by simp [interval, normalizedSliceInterval, before]
        rw [ite_eq_left before] at shiftedFree
        have old : localWall.Exposed (short.length % 2) (a, Fin.last short.length) :=
          fun j _ side w => shiftedFree j side a w
        have new := expose short.length (a, Fin.last short.length) (Finset.mem_univ _) old
        change (out : PartialWallOrder first word.get (Finset.univ.map interval.gapEmbedding)).Exposed (page b) (a, g)
        simpa only [page, before, ite_true, startZero, Nat.zero_add, len, seam] using new
      · have seam : interval.wall (a, (0 : Gap short)) = (a, g) := by
          simp [JunctionInterval.wall, JunctionInterval.gap, interval, normalizedSliceInterval, before]
        have starts : interval.start = g.val := by simp [interval, normalizedSliceInterval, before]
        rw [ite_eq_right before] at shiftedFree
        have old : localWall.Exposed (1 % 2) (a, (0 : Gap short)) :=
          fun j _ side w => shiftedFree j side a w
        have new := expose 1 (a, (0 : Gap short)) (Finset.mem_univ _) old
        change (out : PartialWallOrder first word.get (Finset.univ.map interval.gapEmbedding)).Exposed (page b) (a, g)
        simpa only [page, before, Bool.false_eq_true, ite_false, starts, seam] using new
  let dir := goingRight word g.val
  have frontResult := placed dir
  rw [show cols dir = (JunctionInterval.beforeGap word g).columns by simp [cols, dir],
    show page dir = g.val % 2 by simp [page, dir]] at frontResult
  obtain ⟨pre, preBound, preNest, preFree⟩ := frontResult
  have rearResult := placed (!dir)
  rw [show cols (!dir) = (JunctionInterval.afterGap word g).columns by simp [cols, dir],
    show page (!dir) = (g.val + 1) % 2 by simp [page, dir]] at rearResult
  obtain ⟨post, postBound, postNest, postFree⟩ := rearResult
  obtain ⟨layout, nested, _⟩ := cut.exists_layout_join_interval_orders order injective pre post
    (fun p pm => preBound p (JunctionInterval.beforeGap_mem.mpr pm))
    (fun p pm => postBound p (JunctionInterval.afterGap_mem.mpr pm))
    (fun pm qm => preNest (JunctionInterval.beforeGap_mem.mpr pm) (JunctionInterval.beforeGap_mem.mpr qm))
    (fun pm qm => postNest (JunctionInterval.afterGap_mem.mpr pm) (JunctionInterval.afterGap_mem.mpr qm))
    preFree postFree
  exact ⟨layout, nested⟩

/-- A cut endpoint is a strict horizontal extreme in the corresponding
normalized half. This formulation uses the endpoint coordinates from
the indexed clipping construction. -/
theorem normalizedSlice_cut_endpoint_extreme (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (xs : WordPoint (RayDiagram.word (cut.normalizedSlice height bound b)) → Nat)
    (forward : Bool)
    (ends : ∀ p : Gap (RayDiagram.word (cut.normalizedSlice height bound b)),
      let interval := cut.normalizedSliceInterval order injective checked within b
      let window := cut.doubledWindow bound b
      let transform (t : Nat) := if forward then t else 2 * bound - t
      xs p.castSucc = transform (min window.2 (max window.1 (2 * x (interval.gap p).castSucc))) ∧
        xs p.succ = transform (min window.2 (max window.1 (2 * x (interval.gap p).succ)))) :
    let short := RayDiagram.word (cut.normalizedSlice height bound b)
    let endpoint : WordPoint short := if b == goingRight word g.val then Fin.last (short.length + 1) else 0
    (∀ p, p ≠ endpoint → xs p < xs endpoint) ∨ (∀ p, p ≠ endpoint → xs endpoint < xs p) := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  let endpoint : WordPoint short := if b == goingRight word g.val then Fin.last (short.length + 1) else 0
  let window := cut.doubledWindow bound b
  let transform (t : Nat) := if forward then t else 2 * bound - t
  let clip (t : Nat) := min window.2 (max window.1 (2 * t))
  let original (p : WordPoint short) : WordPoint word :=
    ⟨interval.start + p.val, by have h : interval.start + short.length ≤ word.length := interval.fits; have hp := p.isLt; omega⟩
  have maps (p : WordPoint short) : xs p = transform (clip (x (original p))) := by
    cases p using Fin.lastCases with
    | cast p => exact (ends p).1
    | last =>
      let lastGap : Gap short := Fin.last short.length
      have last : lastGap.succ = Fin.last (short.length + 1) := Fin.ext rfl
      rw [← last]
      have same : original lastGap.succ = (interval.gap lastGap).succ := Fin.ext (by
        change interval.start + (lastGap.val + 1) = interval.start + lastGap.val + 1
        omega)
      rw [same]
      exact (ends lastGap).2
  have boundCut : cut.left < bound := cut.inside.2.trans_le (within _)
  have positions : (∀ p : WordPoint short, p ≠ endpoint → (x (original p) ≤ cut.left ↔ b = true)) ∧
      (x (original endpoint) ≤ cut.left ↔ b = false) := by
    have read := cut.word_normalizedSlice order injective checked within b
    by_cases before : (b == goingRight word g.val) = true
    · have len : short.length = g.val := by
        change (RayDiagram.word (cut.normalizedSlice height bound b)).length = g.val
        rw [read, ite_eq_left before, List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ g.isLt)]
      have dir : goingRight word g.val = b := (beq_iff_eq.mp before).symm
      have start : interval.start = 0 := by simp [interval, normalizedSliceInterval, before]
      have last : endpoint = Fin.last (short.length + 1) := by simp [endpoint, before]
      constructor
      · intro p ne
        have early : p.val ≤ g.val := by
          have neVal : p.val ≠ short.length + 1 := fun eq => ne (last.symm ▸ Fin.ext eq)
          have hp := p.isLt
          omega
        have value : (original p).val = p.val := by simp [original, start]
        rw [cut.word_point_le_iff order, value, dir]
        cases b <;> simp <;> omega
      · have value : (original endpoint).val = g.val + 1 := by simp [original, start, last, len]
        rw [cut.word_point_le_iff order, value, dir]
        cases b <;> simp
    · have dir : goingRight word g.val = !b := by
        cases hb : b <;> cases hd : goingRight word g.val <;> simp_all
      have start : interval.start = g.val := by simp [interval, normalizedSliceInterval, before]
      have zero : endpoint = 0 := by simp [endpoint, before]
      constructor
      · intro p ne
        have late : g.val < (original p).val := by
          have pos : 0 < p.val := Nat.pos_of_ne_zero (fun eq => ne (zero.symm ▸ Fin.ext eq))
          change g.val < interval.start + p.val
          omega
        rw [cut.word_point_le_iff order, dir]
        cases b <;> simp <;> omega
      · have value : (original endpoint).val = g.val := by simp [original, start, zero]
        rw [cut.word_point_le_iff order, value, dir]
        cases b <;> simp
  have endpointClip : clip (x (original endpoint)) = 2 * cut.left + 1 := by
    have atEnd := positions.2
    unfold clip window doubledWindow
    cases b <;> simp at atEnd ⊢ <;> omega
  have clipped (p : WordPoint short) (ne : p ≠ endpoint) :
      (if b then clip (x (original p)) < clip (x (original endpoint))
        else clip (x (original endpoint)) < clip (x (original p))) := by
    have atSide := positions.1 p ne
    have atBound := within (original p)
    rw [endpointClip]
    unfold clip window doubledWindow
    cases b <;> simp at atSide ⊢ <;> omega
  have inBound (t : Nat) : clip t ≤ 2 * bound := by
    unfold clip window doubledWindow
    cases b
    · simp
    · simp; omega
  change (∀ p, p ≠ endpoint → xs p < xs endpoint) ∨ (∀ p, p ≠ endpoint → xs endpoint < xs p)
  cases b <;> cases forward
  · left
    intro p ne
    have comp := clipped p ne
    have a := inBound (x (original p))
    have z := inBound (x (original endpoint))
    rw [maps p, maps endpoint]
    simp only [transform, Bool.false_eq_true, ite_false]
    simp only [Bool.false_eq_true, ite_false] at comp
    omega
  · right
    intro p ne
    simpa only [transform, maps, ite_true, Bool.false_eq_true, ite_false] using clipped p ne
  · right
    intro p ne
    have comp := clipped p ne
    have a := inBound (x (original p))
    have z := inBound (x (original endpoint))
    rw [maps p, maps endpoint]
    simp only [transform, Bool.false_eq_true, ite_false]
    simp only [ite_true] at comp
    omega
  · left
    intro p ne
    simpa only [transform, maps, ite_true] using clipped p ne

/-- For a particular checked drawing with an extreme endpoint,
realize its overlaps in a layout exposing that endpoint's next page. -/
def _root_.MapFolding.ComponentAssembly.ExtremeEndpointOrders (u : List Junction) : Prop :=
  ∀ (xs : WordPoint u → Nat) (hs : RunIndex u → Nat),
    WordDrawingOrder xs hs → Function.Injective hs →
    (∀ {s t}, IsStation u s → xs s = xs t → s = t) →
    check (drawWord xs hs) = true →
    ∀ (terminal phase : Bool),
      let endpoint : WordPoint u := if terminal then Fin.last (u.length + 1) else 0
      ((∀ p, p ≠ endpoint → xs p < xs endpoint) ∨ (∀ p, p ≠ endpoint → xs endpoint < xs p)) →
      ∃ layout : TunnelWallOrder phase u.get, RespectsTunnelNesting layout xs hs ∧
        if terminal then layout.TerminalPageExposed else layout.InitialPageExposed

/-- Only the endpoint at the cut needs an exposed order on each half. -/
def _root_.MapFolding.ComponentAssembly.ExtremeEndpointOrdersAt (u : List Junction) (terminal : Bool) : Prop :=
  ∀ (xs : WordPoint u → Nat) (hs : RunIndex u → Nat),
    WordDrawingOrder xs hs → Function.Injective hs →
    (∀ {s t}, IsStation u s → xs s = xs t → s = t) →
    check (drawWord xs hs) = true →
    ∀ phase : Bool,
      let endpoint : WordPoint u := if terminal then Fin.last (u.length + 1) else 0
      ((∀ p, p ≠ endpoint → xs p < xs endpoint) ∨ (∀ p, p ≠ endpoint → xs endpoint < xs p)) →
      ∃ layout : TunnelWallOrder phase u.get, RespectsTunnelNesting layout xs hs ∧
        if terminal then layout.TerminalPageExposed else layout.InitialPageExposed

omit cut in
/-- Assemble a cut from a terminal exposure of the prefix and an
initial exposure of the suffix. -/
theorem exists_layout_of_extreme_orders_for_halves {first : Bool}
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (halves : ∀ terminal, ExtremeEndpointOrdersAt
      (if terminal then word.take g.val else word.drop g.val) terminal) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  classical
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  apply cut.exists_layout_of_exposed_normalized_halves order injective checked within
  intro b
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  obtain ⟨xs, hs, ord, inj, stations, valid, _, overlap, levels, forward, ends⟩ :=
    cut.exists_normalizedSlice_geometry_with_endpoints order injective checked within b
  have extreme := cut.normalizedSlice_cut_endpoint_extreme order injective checked within b xs forward ends
  have exposedOrders : ExtremeEndpointOrdersAt short (b == goingRight word g.val) := by
    dsimp only [short]
    rw [cut.word_normalizedSlice order injective checked within b]
    exact halves _
  obtain ⟨layout, nesting, exposed⟩ := exposedOrders xs hs ord inj
    (fun {_ _} => stations) valid (tunnelPhase first word.get (interval.gap 0)) extreme
  refine ⟨layout, ?_, exposed⟩
  intro p q low ov
  exact nesting p q (by rw [levels p, levels q]; exact low) ((overlap p q).mpr ov)

omit cut in
/-- A clean interior cut reduces compatibility with the original
drawing to exposed orders of strictly shorter drawings. -/
theorem exists_layout_of_extreme_orders_for_subwords {first : Bool}
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (prefixNonempty : 0 < g.val)
    (suffixNonempty : g.val < word.length)
    (smaller : ∀ u : List Junction, u.length < word.length → u.Sublist word → ExtremeEndpointOrders u) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  apply cut.exists_layout_of_extreme_orders_for_halves order injective checked
  intro terminal
  have shortLen : (if terminal then word.take g.val else word.drop g.val).length < word.length := by
    cases terminal <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_take, List.length_drop] <;> omega
  have subword : (if terminal then word.take g.val else word.drop g.val).Sublist word := by
    cases terminal
    · exact List.drop_sublist _ _
    · exact List.take_sublist _ _
  intro xs hs ord inj stations valid phase
  dsimp only
  intro extreme
  exact smaller _ shortLen subword xs hs ord inj (fun {_ _} => stations) valid terminal phase extreme

omit cut in
/-- A clean interior cut reduces compatibility with the original
drawing to exposed orders of strictly shorter drawings, with a
strictly extreme endpoint at the exposed page. -/
theorem exists_layout_of_shorter_extreme_orders {first : Bool}
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (prefixNonempty : 0 < g.val)
    (suffixNonempty : g.val < word.length)
    (smaller : ∀ u : List Junction, u.length < word.length → ExtremeEndpointOrders u) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height :=
  cut.exists_layout_of_extreme_orders_for_subwords order injective checked prefixNonempty suffixNonempty
    (fun u shorter _ => smaller u shorter)

variable {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}

/-- The order of the ceiling's component in a normalized half
transports to the corresponding columns of the original component. -/
theorem exists_half_order_of_shorter_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (smaller : CheckedComponentOrders (RayDiagram.word (cut.normalizedSlice height bound b))) :
    ∃ result : PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)),
      (∀ p ∈ cut.sideColumns blocks i b,
        InsideTunnel (coordinateInterval result.coord p) (coordinateInterval result.coord g)) ∧
      (∀ {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval result.coord p) (coordinateInterval result.coord q)) ∧
      ∀ (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
        blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, result.Exposed (j.val % 2) (a, p) := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  let initial := tunnelPhase first word.get (interval.gap 0)
  obtain ⟨xs, hs, ord, inj, stations, valid, related, overlaps, levels⟩ :=
    cut.exists_normalizedSlice_geometry order injective checked within b
  let seg := gapSegment order injective
  let subSeg := gapSegment ord inj
  obtain ⟨partition, indexed⟩ := exists_blocks initial ord inj stations valid
  have includes : insert g (cut.sideColumns blocks i b) ⊆ interval.columns := by
    intro p pm
    apply (cut.normalizedSliceInterval_mem order injective checked within b p).mpr
    rcases Finset.mem_insert.mp pm with rfl | lower
    · split <;> exact le_rfl
    · have le := cut.side_columns_before_after order lower
      by_cases before : (b == goingRight word g.val) = true <;>
        simp only [before, ite_true, ite_false, Bool.false_eq_true] at le ⊢ <;> exact le.le
  obtain ⟨root, atRoot⟩ := interval.mem_columns.mp (includes (Finset.mem_insert_self _ _))
  let smallBlock := partition.index root
  have oldRoot := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have topRoot : (seg g).IsTop := by
    change (gapSegment order injective g).IsTop
    rw [oldRoot]
    exact (topComponent checked (seg g)).property
  have rootCoord : seg (interval.gap root) = seg g := congrArg seg atRoot
  have topShort : (subSeg root).IsTop := by
    intro s hs
    obtain ⟨q, rfl⟩ := (gapSegment_bijective ord inj).2 s
    have h : (seg g).Within (seg (interval.gap q)) := by
      rw [← rootCoord]
      exact (related root q).mp hs
    have equal := (gapSegment_bijective order injective).1 (topRoot _ h)
    have same : root = q := interval.gapEmbedding.injective (atRoot.trans equal)
    exact congrArg subSeg same
  have rootTop : topComponent valid (subSeg root) = ⟨subSeg root, topShort⟩ := by
    apply Subtype.ext
    exact (topShort _ (within_topComponent valid _)).symm
  have inOld (p : Gap word) : (seg p).Within (seg g) ↔ p ∈ blocks.columns i := by
    rw [show seg g = (topComponent checked (seg g)).val from oldRoot]
    constructor
    · intro h
      have same := topComponent_eq_of_within checked h
      exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top p g).mpr same).symm)
    · intro pm
      have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
      rw [← same]
      exact within_topComponent checked _
  have identifies (p : Gap short) :
      p ∈ partition.columns smallBlock ↔ interval.gap p ∈ blocks.columns i := by
    have small : p ∈ partition.columns smallBlock ↔ (subSeg p).Within (subSeg root) := by
      constructor
      · intro pm
        have same := (indexed p root).mp ((partition.mem_columns.mp pm).symm)
        have h := within_topComponent valid (subSeg p)
        change (subSeg p).Within (topComponent valid (subSeg p)).val at h
        rw [same, rootTop] at h
        exact h
      · intro hp
        have eq := topComponent_eq_of_within valid
          (show (subSeg p).Within (⟨subSeg root, topShort⟩ : TopComponent _) from hp)
        rw [← rootTop] at eq
        exact partition.mem_columns.mpr ((indexed p root).mpr eq).symm
    refine small.trans ((related p root).trans ?_)
    change (seg (interval.gap p)).Within (seg (interval.gap root)) ↔ _
    rw [rootCoord]
    exact inOld _
  have image : (partition.columns smallBlock).map interval.gapEmbedding = insert g (cut.sideColumns blocks i b) := by
    ext p
    constructor
    · intro pm
      obtain ⟨q, qm, rfl⟩ := Finset.mem_map.mp pm
      rcases cut.normalizedSliceInterval_retains order injective checked within b q with eq | side
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · by_cases eq : interval.gap q = g
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (cut.mem_sideColumns.mpr ⟨(identifies q).mp qm, eq, side⟩)
    · intro pm
      obtain ⟨q, rfl⟩ := interval.mem_columns.mp (includes pm)
      refine Finset.mem_map.mpr ⟨q, (identifies q).mpr ?_, rfl⟩
      rcases Finset.mem_insert.mp pm with eq | side
      · exact eq.symm ▸ gm
      · exact (cut.mem_sideColumns.mp side).1
  obtain ⟨subOrder, subContains, _⟩ := smaller initial xs hs ord inj stations valid partition indexed smallBlock
  have sameLetters : interval.letters word.get = short.get := cut.normalizedSliceInterval_letters order injective checked within b
  let adjusted : PartialWallOrder initial (interval.letters word.get) (partition.columns smallBlock) :=
    sameLetters.symm ▸ subOrder.order
  obtain ⟨transferred, rank, exposure⟩ := interval.exists_transferred_partial_wall_order adjusted
  let result : PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)) := image ▸ transferred
  have coords : result.coord = transferred.coord := by
    dsimp only [result]
    generalize insert g (cut.sideColumns blocks i b) = targets at image
    subst targets
    rfl
  have adjustedCoords : adjusted.coord = subOrder.order.coord := by
    dsimp only [adjusted]
    generalize interval.letters word.get = letters at sameLetters
    subst letters
    rfl
  have tunnel (p : Gap short) (pm : p ∈ partition.columns smallBlock) :
      coordinateInterval result.coord (interval.gap p) = coordinateInterval subOrder.order.coord p := by
    rw [coords]
    exact Prod.ext ((rank (false, p) pm).trans (congrFun adjustedCoords _))
      ((rank (true, p) pm).trans (congrFun adjustedCoords _))
  refine ⟨result, ?_, ?_, ?_⟩
  · intro p pm
    obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    have ne := (cut.mem_sideColumns.mp pm).2.1
    have inside := subContains um (partition.mem_columns.mpr rfl) (fun same => ne ((congrArg interval.gap same).trans atRoot))
      topShort
    change InsideTunnel (coordinateInterval result.coord (interval.gap u)) (coordinateInterval result.coord g)
    have atCeiling := congrArg (coordinateInterval result.coord) atRoot
    rw [← atCeiling, tunnel u um, tunnel root (partition.mem_columns.mpr rfl)]
    exact inside
  · intro p q pm qm overlap low
    obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    obtain ⟨v, vm, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem qm)
    have lower : hs (gapRun short u) < hs (gapRun short v) := by
      have lu : hs (gapRun short u) = height (gapRun word (interval.gap u)) := levels u
      have lv : hs (gapRun short v) = height (gapRun word (interval.gap v)) := levels v
      rw [lu, lv]
      exact low
    change InsideTunnel (coordinateInterval result.coord (interval.gap u)) (coordinateInterval result.coord (interval.gap v))
    rw [tunnel u um, tunnel v vm]
    exact subOrder.contains um vm ((overlaps u v).mpr overlap) lower
  · intro j p pm port cross a
    have includesJ : RetainedCut interval.columns j := by
      have side := cut.side_columns_before_after order pm
      have atPort : p.val = j.val ∨ p.val = j.val + 1 := port.imp (congrArg Fin.val) (congrArg Fin.val)
      have left := cut.normalizedSliceInterval_mem order injective checked within b j.castSucc
      have right := cut.normalizedSliceInterval_mem order injective checked within b j.succ
      change j.castSucc ∈ interval.columns ↔ _ at left
      change j.succ ∈ interval.columns ↔ _ at right
      refine ⟨left.mpr ?_, right.mpr ?_⟩
      all_goals
        by_cases before : (b == goingRight word g.val) = true <;>
          simp only [before, ite_true, ite_false, Bool.false_eq_true, Fin.val_castSucc, Fin.val_succ] at side ⊢ <;> omega
    obtain ⟨k, rfl⟩ := interval.junction_of_retained includesJ
    obtain ⟨q, qm, eq⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    change interval.gap q = p at eq
    have shortPort : GapIncident q k := by
      rcases port with left | right
      · exact Or.inl (interval.gapEmbedding.injective (eq.trans (left.trans (interval.gap_castSucc k).symm)))
      · exact Or.inr (interval.gapEmbedding.injective (eq.trans (right.trans (interval.gap_succ k).symm)))
    have shortCross : partition.index k.castSucc ≠ partition.index k.succ := by
      intro same
      have both : k.castSucc ∈ partition.columns smallBlock ∧ k.succ ∈ partition.columns smallBlock := by
        rcases shortPort with rfl | rfl
        · exact ⟨qm, partition.mem_columns.mpr ((partition.mem_columns.mp qm).trans same)⟩
        · exact ⟨partition.mem_columns.mpr ((partition.mem_columns.mp qm).trans same.symm), qm⟩
      have l := (identifies k.castSucc).mp both.1
      have r := (identifies k.succ).mp both.2
      rw [interval.gap_castSucc] at l
      rw [interval.gap_succ] at r
      exact cross ((blocks.mem_columns.mp l).symm.trans (blocks.mem_columns.mp r))
    have free := subOrder.exposed shortCross shortPort qm a
    have castWord {w v : Fin short.length → Junction} (eq : w = v)
        (o : PartialWallOrder initial w (partition.columns smallBlock)) (side : Nat) (p : Wall short.length) :
        (eq ▸ o : PartialWallOrder initial v (partition.columns smallBlock)).Exposed side p ↔ o.Exposed side p := by
      cases eq
      rfl
    have source : adjusted.Exposed (k.val % 2) (a, q) := (castWord sameLetters.symm subOrder.order _ _).mpr free
    have transferredFree := exposure k (a, q) qm source
    have castCols {us vs : Finset (Gap word)} (eq : us = vs)
        (o : PartialWallOrder first word.get us) (side : Nat) (p : Wall word.length) :
        (eq ▸ o : PartialWallOrder first word.get vs).Exposed side p ↔ o.Exposed side p := by
      cases eq
      rfl
    have lifted := (castCols image transferred _ _).mpr transferredFree
    have wallEq : interval.wall (a, q) = (a, p) := Prod.ext rfl eq
    exact wallEq ▸ lifted

/-- An empty cut at a nonterminal ceiling reduces its component to
the component-order property on strictly shorter checked words. -/
theorem assemble_of_shorter_component_orders_with_ordered_ports (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (shareSide : cut.SameSideExteriorTurns blocks i)
    (lowerPorts : ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 = k.val % 2 → rightTunnelColumn word j ≠ g ∧ leftTunnelColumn word k ≠ g)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  have shorter (b : Bool) : (RayDiagram.word (cut.normalizedSlice height bound b)).length < word.length := by
    rw [cut.word_normalizedSlice order injective checked within b]
    split
    · exact (show (word.take g.val).length ≤ g.val by simp).trans_lt nonterminal.2
    · simp only [List.length_drop]
      omega
  have halves (b : Bool) :=
    cut.exists_half_order_of_shorter_components order injective checked top gm highest within b
      (smaller _ (shorter b))
  choose orderHalf specifications using halves
  obtain ⟨leftFirst, direction⟩ := exists_exit_direction blocks i
  obtain ⟨result, _, enclosed, across⟩ := cut.assemble_halves_in_direction order leftFirst gm highest
    orderHalf (fun b => (specifications b).1) (fun b => (specifications b).2.1)
    (fun b => (specifications b).2.2) shareSide
  apply blocks.hasCheckedComponentOrder_of_outermost_and_ports top gm (fun {_} => highest _) result enclosed
  intro j k same jCross kCross enters exits
  obtain ⟨leftNe, rightNe⟩ := lowerPorts jCross kCross enters exits same
  have left := cut.entering_port_mem_left gm jCross enters leftNe
  have right := cut.exiting_port_mem_right gm kCross exits rightNe
  rw [direction kCross exits]
  cases leftFirst
  · exact across (p := (false, rightTunnelColumn word j)) (q := (true, leftTunnelColumn word k)) left right
  · exact across (p := (true, rightTunnelColumn word j)) (q := (false, leftTunnelColumn word k)) left right

/-- With opposite exterior sides the additional port comparison is
vacuous. -/
theorem assemble_of_shorter_component_orders_of_port_separation (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (shareSide : cut.SameSideExteriorTurns blocks i)
    (opposite : ∀ {j k : Fin word.length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  refine cut.assemble_of_shorter_component_orders_with_ordered_ports order injective stations checked top
    gm highest nonterminal shareSide ?_ smaller
  intro j k jCross kCross enters exits same
  exact (opposite jCross kCross enters exits same).elim

/-- Reassemble the aligned nonterminal case by shorter-word induction. -/
theorem assemble_of_shorter_component_orders (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  exact cut.assemble_of_shorter_component_orders_of_port_separation order injective stations checked top
    gm highest nonterminal
    (cut.sameSideExteriorTurns_of_aligned_interfaces order injective stations checked
      highest leftInterface rightInterface)
    (fun {_ _} jCross kCross enters exits =>
      Blocks.opposite_sides_of_spanning_gap order injective stations checked
        (leftInterface jCross enters) (rightInterface kCross exits)) smaller

end CeilingCut

end MapFolding.ComponentAssembly
