import MapFolding.CeilingReversal

/-! A spanning final cap relates wall orders for drawings without
interior cuts to exposed orders for drawings with extreme endpoints. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly

/-- Wall orders for every checked indexed drawing of a word. -/
def CompatibleDrawingOrders (w : List Junction) : Prop :=
  ∀ (x : WordPoint w → Nat) (h : RunIndex w → Nat),
    WordDrawingOrder x h → Function.Injective h →
    (∀ {s t}, IsStation w s → x s = x t → s = t) →
    check (drawWord x h) = true →
    ∀ first, ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

/-- A compatible wall order for each checked drawing of a word without an interior single-gap cut. -/
def CutFreeDrawingOrders (w : List Junction) : Prop :=
  ∀ (x : WordPoint w → Nat) (h : RunIndex w → Nat),
    WordDrawingOrder x h → Function.Injective h →
    (∀ {s t}, IsStation w s → x s = x t → s = t) →
    check (drawWord x h) = true →
    (∀ g : Gap w, 0 < g.val → g.val < w.length → ¬ Nonempty (CeilingCut x g)) →
    ∀ first, ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

/-- Cut-free drawing orders for every word within a length bound. -/
def OrdersWithoutInteriorCut (limit : Nat) : Prop :=
  ∀ w : List Junction, w.length ≤ limit → CutFreeDrawingOrders w

/-- Read the coordinates of a gap in a checked presentation of the
same drawing as a list of runs. -/
private theorem indexedGap_coordinates
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {runs : List Run} (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (valid : check runs = true) (drawn : drawWord x h = runs)
    (p : Gap w) (q : Gap (RayDiagram.word runs)) (index : p.val = q.val) :
    let s := Segment.ofColumn valid q
    s.left = x (gapLeft w p) ∧ s.right = x (gapRight w p) ∧ s.height = h (gapRun w p) := by
  have eq := CeilingCut.cast_gapSegment_eq_ofColumn order injective valid drawn p
  have read : RayDiagram.word runs = w := drawn ▸ word_drawWord_of_order order
  have col : q = Fin.cast (congrArg (fun u => u.length + 1) read.symm) p := Fin.ext index.symm
  rw [← col] at eq
  have castCoords {rs ts : List Run} (e : rs = ts) (s : Segment rs) :
      let t := cast (congrArg Segment e) s
      t.left = s.left ∧ t.right = s.right ∧ t.height = s.height := by
    cases e
    exact ⟨rfl, rfl, rfl⟩
  have coords := castCoords drawn (gapSegment order injective p)
  rw [eq] at coords
  exact ⟨coords.1, coords.2.1, coords.2.2.trans (gapSegment_height order injective p)⟩

/-- A spanning, highest final run over an indexed prefix determines
the geometry of all retained gaps and rules out interior cuts. -/
private theorem spanningCap_geometry
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    {pre : List Run} {cap : Run} (nonempty : pre ≠ [])
    (prefixValid : check pre = true) (valid : check (pre ++ [cap]) = true)
    (prefixDrawn : drawWord x h = pre) (unmarked : cap.marks = [])
    (spans : ∀ r ∈ pre, r.height < cap.height ∧ cap.left ≤ r.left ∧ r.right ≤ cap.right)
    {xs : WordPoint (RayDiagram.word (pre ++ [cap])) → Nat}
    {hs : RunIndex (RayDiagram.word (pre ++ [cap])) → Nat}
    (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
    (drawn : drawWord xs hs = pre ++ [cap])
    (leading : JunctionInterval (RayDiagram.word (pre ++ [cap])).length w.length)
    (starts : leading.start = 0) :
    let long := RayDiagram.word (pre ++ [cap])
    let last : Gap long := Fin.last long.length
    (∀ p : Gap w,
      let q := leading.gap p
      xs (gapLeft long q) = x (gapLeft w p) ∧ xs (gapRight long q) = x (gapRight w p) ∧
        hs (gapRun long q) = h (gapRun w p) ∧ hs (gapRun long q) < hs (gapRun long last) ∧
        xs (gapLeft long last) ≤ xs (gapLeft long q) ∧ xs (gapRight long q) ≤ xs (gapRight long last)) ∧
    ∀ g : Gap long, CeilingCut xs g → g = last := by
  let long := RayDiagram.word (pre ++ [cap])
  let last : Gap long := Fin.last long.length
  have shortRead : RayDiagram.word pre = w := prefixDrawn ▸ word_drawWord_of_order order
  have length : last.val = (RayDiagram.word pre).length + 1 := by
    have read := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) cap unmarked
    rw [List.dropLast_append_getLast nonempty] at read
    change (RayDiagram.word (pre ++ [cap])).length = _
    rw [read, List.length_append, List.length_singleton]
  let roof := Segment.ofColumn valid last
  have roofRun : roof.run = cap :=
    (Segment.ofColumn_first_of_final_run nonempty valid last length).1
  have roofEnds : roof.left = cap.left ∧ roof.right = cap.right := by
    have mem := roof.segmentMem
    rw [roofRun] at mem
    have only : cap.segments = [(cap.left, cap.right)] := by
      simp only [Run.segments, Run.forward, Run.points, unmarked, List.map_nil,
        Run.left, Run.right, Nat.min_def, Nat.max_def]
      split <;> rename_i forward <;> simp at forward ⊢ <;> omega
    rw [only] at mem
    exact Prod.mk.inj (List.mem_singleton.mp mem)
  have roofAt := indexedGap_coordinates ord inj valid drawn last last rfl
  have retained (p : Gap w) :
      let q := leading.gap p
      xs (gapLeft long q) = x (gapLeft w p) ∧ xs (gapRight long q) = x (gapRight w p) ∧
        hs (gapRun long q) = h (gapRun w p) ∧ hs (gapRun long q) < hs (gapRun long last) ∧
        xs (gapLeft long last) ≤ xs (gapLeft long q) ∧ xs (gapRight long q) ≤ xs (gapRight long last) := by
    dsimp only
    let q := leading.gap p
    let i : Gap (RayDiagram.word pre) := Fin.cast (congrArg (fun w => w.length + 1) shortRead.symm) p
    let a := Segment.ofColumn prefixValid i
    have idx : i.val = q.val := by change p.val = leading.start + p.val; simp [starts]
    have agree : a.ofPrefix = Segment.ofColumn valid q :=
      Segment.ofColumn_ofPrefix prefixValid valid i q idx
    have small := indexedGap_coordinates order injective prefixValid prefixDrawn p i rfl
    have large := indexedGap_coordinates ord inj valid drawn q q rfl
    rw [← agree] at large
    change a.left = _ ∧ a.right = _ ∧ a.height = _ at large
    obtain ⟨lower, left, right⟩ := spans a.run a.runMem
    obtain ⟨lo, hi⟩ := a.bounds prefixValid
    refine ⟨large.1.symm.trans small.1, large.2.1.symm.trans small.2.1,
      large.2.2.symm.trans small.2.2, ?_, ?_, ?_⟩
    · rw [← large.2.2, ← roofAt.2.2]
      change a.run.height < roof.run.height
      rwa [roofRun]
    · rw [← roofAt.1, ← large.1, roofEnds.1]
      exact left.trans lo
    · rw [← roofAt.2.1, ← large.2.1, roofEnds.2]
      exact hi.trans right
  refine ⟨retained, fun g cut => ?_⟩
  by_contra ne
  have shorter : g.val < w.length + 1 := by
    have bound := g.isLt
    rw [shortRead] at length
    have neq := fun e : g.val = last.val => ne (Fin.ext e)
    change g.val < long.length + 1 at bound
    change g.val ≠ long.length at neq
    change long.length = w.length + 1 at length
    omega
  let p : Gap w := ⟨g.val, shorter⟩
  have same : leading.gap p = g := Fin.ext (by change leading.start + g.val = g.val; simp [starts])
  obtain ⟨_, _, _, _, lo, hi⟩ := retained p
  rw [same] at lo hi
  rcases cut.excludes last (fun eq => ne eq.symm) with left | right
  · exact cut.inside.2.not_ge (hi.trans left)
  · exact right.not_ge (lo.trans cut.inside.1)

/-- Appending a spanning cap and restricting its wall order preserves
all overlap nestings and exposes the original terminal page. -/
theorem terminal_order_of_cut_free_cap {w : List Junction}
    (orders : CutFreeDrawingOrders (w ++ [.west])) {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (first : Bool)
    (extreme : (∀ p : WordPoint w, p ≠ Fin.last (w.length + 1) → x p < x (Fin.last (w.length + 1))) ∨
      (∀ p : WordPoint w, p ≠ Fin.last (w.length + 1) → x (Fin.last (w.length + 1)) < x p)) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h ∧
      layout.TerminalPageExposed := by
  have existsRuns : drawWord x h ≠ [] := fun eq => by rw [eq] at checked; contradiction
  let past := (drawWord x h).dropLast
  let r := (drawWord x h).getLast existsRuns
  have drawing : drawWord x h = past ++ [r] := (List.dropLast_append_getLast existsRuns).symm
  obtain ⟨pre, cap, valid, read, unmarked, scaled, spans⟩ :=
    check_append_spanning_west_preserving_prefix (drawing ▸ checked)
      (drawWord_earlier_runs_of_extreme_finish drawing extreme)
  let long := RayDiagram.word (pre ++ [cap])
  have longRead : long = w ++ [.west] := read.trans (congrArg (· ++ [.west])
    (drawing ▸ word_drawWord_of_order order))
  have length : long.length = w.length + 1 := by simp [longRead]
  let f (a : Nat) := 3 * a + 1
  let g (a : Nat) := 2 * a + 1
  have before : drawWord (f ∘ x) (g ∘ h) = pre := by rw [drawWord_reindex, drawing, scaled]
  have scaleOrder : CoordinateOrder (drawWord x h) f g := by
    constructor
    · intro a b _ _
      dsimp [f]
      omega
    · intro a b _ _
      dsimp [g]
      omega
  have beforeValid : check pre = true := by
    rw [scaled, ← drawing, scaleOrder.check_reindex]
    exact checked
  have nonempty : pre ≠ [] := fun eq => by rw [eq] at beforeValid; contradiction
  have scaledOrder : WordDrawingOrder (f ∘ x) (g ∘ h) := by
    constructor
    · intro p
      have lt := order.gaps p
      dsimp [f]
      omega
    · intro j label
      have lt := order.east j label
      dsimp [g]
      omega
    · intro j label
      have lt := order.west j label
      dsimp [g]
      omega
  have scaledInj : Function.Injective (g ∘ h) := fun _ _ eq =>
    injective (by dsimp [g] at eq; omega)
  obtain ⟨xs, hs, ord, inj, stations, drawn⟩ := exists_indexed_drawing_of_check valid
  let leading : JunctionInterval long.length w.length := ⟨0, by omega⟩
  obtain ⟨data, noCut⟩ := spanningCap_geometry scaledOrder scaledInj nonempty beforeValid valid
    before unmarked spans ord inj drawn leading rfl
  have capOrders : CutFreeDrawingOrders long := longRead.symm ▸ orders
  obtain ⟨layout, nesting⟩ := capOrders xs hs ord inj (fun {_ _} => stations) (drawn.symm ▸ valid)
    (fun p _ interior ⟨cut⟩ => interior.ne (congrArg Fin.val (noCut p cut))) first
  let j : Fin long.length := ⟨w.length, by omega⟩
  have last : j.succ = Fin.last long.length := Fin.ext length.symm
  have under (p : Gap w) :
      InsideTunnel (wallInterval layout.wallRank (leading.gap p)) (wallInterval layout.wallRank j.succ) := by
    obtain ⟨_, _, _, low, lo, hi⟩ := data p
    have width := ord.gaps (leading.gap p)
    rw [last]
    exact nesting _ _ low ⟨width.trans_le hi, lo.trans_lt width⟩
  have encloses : ∀ q ∈ leading.columns,
      InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank j.succ) := by
    intro q mem
    obtain ⟨p, rfl⟩ := leading.mem_columns.mp mem
    exact under p
  have letters : leading.letters long.get = w.get := by
    funext i
    change long[(0 + i.val)] = w[i.val]
    simp only [Nat.zero_add]
    have eq := congrArg (fun u : List Junction => u[i.val]?) longRead
    simpa only [List.getElem?_eq_getElem (i.isLt.trans_le (by omega : w.length ≤ long.length)),
      List.getElem?_append_left i.isLt, List.getElem?_eq_getElem i.isLt, Option.some.injEq] using eq
  have phase : tunnelPhase first long.get (leading.gap 0) = first := tunnelPhase_zero _ _
  have result := leading.exists_layout_with_terminal_page_of_enclosing_next_preserving_order layout j (by change 0 + w.length = w.length; omega) encloses
  rw [letters, phase] at result
  obtain ⟨out, exposed, compare⟩ := result
  refine ⟨out, ?_, exposed⟩
  intro p q lower overlaps
  obtain ⟨lp, rp, hp, _, _, _⟩ := data p
  obtain ⟨lq, rq, hq, _, _, _⟩ := data q
  have inside := nesting (leading.gap p) (leading.gap q) (by rw [hp, hq]; dsimp [g]; omega)
    ⟨by rw [lp, rq]; have lt := overlaps.1; dsimp [f, GapOverlap] at *; omega,
      by rw [lq, rp]; have lt := overlaps.2; dsimp [f, GapOverlap] at *; omega⟩
  exact ⟨(compare (false, q) (false, p)).mpr inside.1, (compare (true, p) (true, q)).mpr inside.2⟩

/-- Traversal reversal lets the terminal cap expose an extreme
initial endpoint while preserving the same overlap nestings. -/
theorem initial_order_of_cut_free_cap {w : List Junction}
    (orders : CutFreeDrawingOrders (reverseWord w ++ [.west])) {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (first : Bool)
    (extreme : (∀ p : WordPoint w, p ≠ 0 → x p < x 0) ∨ (∀ p : WordPoint w, p ≠ 0 → x 0 < x p)) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h ∧
      layout.InitialPageExposed := by
  obtain ⟨head, tail, drawing⟩ : ∃ head tail, drawWord x h = head :: tail := by
    cases eq : drawWord x h with
    | nil => rw [eq] at checked; contradiction
    | cons head tail => exact ⟨head, tail, rfl⟩
  obtain ⟨pre, cap, bound, mirror, xs, hs, ord, inj, e, points, valid, _, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry order injective checked drawing
  let short := RayDiagram.word (pre ++ [cap])
  have length : short.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let endpoint : WordPoint short := Fin.last (short.length + 1)
  have endEq : points 0 = endpoint := Fin.ext (by simpa [endpoint, length] using (pointData 0).1)
  have bounded (p : WordPoint w) : x p ≤ bound := by
    have edges (q : Gap w) : x q.castSucc ≤ bound ∧ x q.succ ≤ bound := by
      obtain ⟨_, lo, hi, _⟩ := gapData q
      change x (gapLeft w q) ≤ bound at lo
      change x (gapRight w q) ≤ bound at hi
      cases dir : goingRight w q.val <;> simp [gapLeft, gapRight, dir] at lo hi
      · exact ⟨hi, lo⟩
      · exact ⟨lo, hi⟩
    induction p using Fin.lastCases with
    | last => exact (edges (Fin.last w.length)).2
    | cast p => exact (edges p).1
  have terminal : (∀ q : WordPoint short, q ≠ endpoint → xs q < xs endpoint) ∨
      (∀ q : WordPoint short, q ≠ endpoint → xs endpoint < xs q) := by
    have transport (q : WordPoint short) (ne : q ≠ endpoint) :
        ∃ p : WordPoint w, p ≠ 0 ∧ xs q = if mirror then bound - x p else x p := by
      obtain ⟨p, rfl⟩ := points.surjective q
      exact ⟨p, fun eq => ne (eq ▸ endEq), (pointData p).2⟩
    have endX := (pointData 0).2
    rw [endEq] at endX
    cases reflected : mirror <;> rcases extreme with upper | lower
    · left
      intro q ne
      obtain ⟨p, hp, atQ⟩ := transport q ne
      simpa [endX, atQ, reflected] using upper p hp
    · right
      intro q ne
      obtain ⟨p, hp, atQ⟩ := transport q ne
      simpa [endX, atQ, reflected] using lower p hp
    · right
      intro q ne
      obtain ⟨p, hp, atQ⟩ := transport q ne
      have lt := upper p hp
      have le := bounded 0
      simp [endX, atQ, reflected]
      omega
    · left
      intro q ne
      obtain ⟨p, hp, atQ⟩ := transport q ne
      have lt := lower p hp
      have le := bounded p
      simp [endX, atQ, reflected]
      omega
  have capOrders : CutFreeDrawingOrders (short ++ [.west]) :=
    (congrArg (· ++ [.west]) read).symm ▸ orders
  obtain ⟨layout, nesting, exposed⟩ := terminal_order_of_cut_free_cap capOrders ord inj valid false terminal
  have turnBack : reverseWord short = w :=
    (congrArg reverseWord read).trans (reverseWord_reverseWord w)
  obtain ⟨out, free, ranks⟩ := layout.exists_initialPageExposed_reverseWord_with_ranks exposed turnBack
  let phase := tunnelPhase false short.get (Fin.last short.length)
  have same (a : Bool) (p : Gap w) : (out.wallRank (a,p)).val = (layout.wallRank (a,e p)).val := by
    have eq : (e p).rev.cast (congrArg (· + 1) (turnBack ▸ reverseWord_length short).symm) = p := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_rev, index]
      change short.length + 1 - (w.length - p.val + 1) = p.val
      rw [length]
      have bound := p.isLt
      omega
    simpa only [eq] using ranks a (e p)
  obtain ⟨_, _, _, _, overlap⟩ := reversed_gap_span_parity (order := order) (ord := ord)
    (injective := injective) (inj := inj) 0 e points bound mirror pointData gapData
  have compatible : RespectsTunnelNesting out x h := by
    intro p q low overlaps
    have lower (a : Gap w) : hs (gapRun short (e a)) = h (gapRun w a) :=
      (gapSegment_height ord inj (e a)).symm.trans ((gapData a).1.trans (gapSegment_height order injective a))
    have inside := nesting (e p) (e q) (by rw [lower p, lower q]; exact low) ((overlap p q).1.mpr overlaps)
    simpa only [InsideTunnel, wallInterval, same] using inside
  by_cases aligned : first = phase
  · subst first
    exact ⟨out, compatible, free⟩
  · have flipped : first = !phase := by cases first <;> cases eq : phase <;> simp_all
    subst first
    exact ⟨out.flip, fun p q low ov => (out.inside_flip_iff p q).mpr (compatible p q low ov), free.flip⟩

theorem OrdersWithoutInteriorCut.terminal_order {limit : Nat} (orders : OrdersWithoutInteriorCut limit)
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (fits : w.length + 1 ≤ limit) (first : Bool)
    (extreme : (∀ p : WordPoint w, p ≠ Fin.last (w.length + 1) → x p < x (Fin.last (w.length + 1))) ∨
      (∀ p : WordPoint w, p ≠ Fin.last (w.length + 1) → x (Fin.last (w.length + 1)) < x p)) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h ∧
      layout.TerminalPageExposed :=
  terminal_order_of_cut_free_cap (orders _ (by simpa using fits)) order injective checked first extreme

theorem OrdersWithoutInteriorCut.initial_order {limit : Nat} (orders : OrdersWithoutInteriorCut limit)
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (fits : w.length + 1 ≤ limit) (first : Bool)
    (extreme : (∀ p : WordPoint w, p ≠ 0 → x p < x 0) ∨ (∀ p : WordPoint w, p ≠ 0 → x 0 < x p)) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h ∧
      layout.InitialPageExposed :=
  initial_order_of_cut_free_cap (orders _ (by simpa [reverseWord_length] using fits)) order injective checked first extreme

/-- The two capped words provide orders exposing either extreme endpoint. -/
theorem extremeEndpointOrders_of_cut_free_caps (w : List Junction)
    (forward : CutFreeDrawingOrders (w ++ [.west]))
    (backward : CutFreeDrawingOrders (reverseWord w ++ [.west])) : ExtremeEndpointOrders w := by
  intro x h order injective _ checked terminal first
  dsimp only
  intro extreme
  cases terminal
  · exact initial_order_of_cut_free_cap backward order injective checked first extreme
  · exact terminal_order_of_cut_free_cap forward order injective checked first extreme

/-- All exposed extreme orders follow from wall orders for drawings
without interior cuts. -/
theorem OrdersWithoutInteriorCut.extremeEndpointOrders {limit : Nat} (orders : OrdersWithoutInteriorCut limit)
    (w : List Junction) (fits : w.length + 1 ≤ limit) : ExtremeEndpointOrders w :=
  extremeEndpointOrders_of_cut_free_caps w (orders _ (by simpa using fits))
    (orders _ (by simpa [reverseWord_length] using fits))

/-- A checked drawing with an interior cut can use the orders for its
two shorter halves. The cap reduction provides the required exposures. -/
theorem OrdersWithoutInteriorCut.exists_layout {limit : Nat} (orders : OrdersWithoutInteriorCut limit)
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (fits : w.length ≤ limit) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  by_cases split : ∃ p : Gap w, 0 < p.val ∧ p.val < w.length ∧ Nonempty (CeilingCut x p)
  · obtain ⟨_, before, after, ⟨cut⟩⟩ := split
    exact cut.exists_layout_of_shorter_extreme_orders order injective checked before after
      (fun u shorter => orders.extremeEndpointOrders u (by omega))
  · exact orders w fits x h order injective (fun {_ _} => stations) checked
      (fun p before after cut => split ⟨p, before, after, cut⟩) first

/-- In the length induction, only the drawings without interior cuts
need a separate construction. The caps of the clipped half drawings
fit within the current length bound. -/
theorem compatibleDrawingOrders_of_cut_free_induction
    (step : ∀ n, (∀ w : List Junction, w.length < n → CompatibleDrawingOrders w) →
      OrdersWithoutInteriorCut n) :
    ∀ w, CompatibleDrawingOrders w := by
  intro w
  induction w using (measure (fun w : List Junction => w.length)).wf.induction with
  | h w ih =>
    intro x h order injective stations checked first
    exact (step w.length ih).exists_layout order injective (fun {_ _} => stations) checked le_rfl first

/-- Induction size for reductions that can replace rays by turns without
shortening the word. Extra weight on the rays keeps the measure
strict when a separator needs an auxiliary ray and turn. -/
def drawingSize (w : List Junction) : Nat :=
  w.length + 3 * w.countP Junction.switchWalls

private theorem drawingSize_reverseWord (w : List Junction) : drawingSize (reverseWord w) = drawingSize w := by
  simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]

/-- The secondary measure counts a west turn at the start and an east
turn at the finish. Replacing either by an enclosing end cap decreases
this measure even when the drawing size stays the same. -/
def drawingInductionSize (w : List Junction) : Nat :=
  3 * drawingSize w + (if w.head? = some .west then 1 else 0) +
    (if w.getLast? = some .east then 1 else 0)

theorem drawingInductionSize_lt_of_drawingSize_lt {v w : List Junction}
    (less : drawingSize v < drawingSize w) : drawingInductionSize v < drawingInductionSize w := by
  unfold drawingInductionSize
  split <;> split <;> split <;> split <;> omega

@[simp] theorem drawingInductionSize_reverseWord (w : List Junction) :
    drawingInductionSize (reverseWord w) = drawingInductionSize w := by
  have left (j : Option Junction) : j.map Junction.reverseTurn = some .west ↔ j = some .east := by
    cases j with
    | none => simp
    | some j => cases j <;> decide
  have right (j : Option Junction) : j.map Junction.reverseTurn = some .east ↔ j = some .west := by
    cases j with
    | none => simp
    | some j => cases j <;> decide
  unfold drawingInductionSize
  rw [drawingSize_reverseWord]
  simp only [reverseWord, List.head?_map, List.head?_reverse, List.getLast?_map, List.getLast?_reverse, left, right]
  omega

theorem drawingInductionSize_initial_cap (core : List Junction) (nonempty : core ≠ []) :
    drawingInductionSize (.east :: core) < drawingInductionSize (.west :: core) := by
  obtain ⟨j, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  simp [drawingInductionSize, drawingSize, Junction.switchWalls, List.getLast?_cons]

theorem drawingInductionSize_two_caps (core : List Junction) :
    drawingInductionSize (.east :: core ++ [.west]) < drawingInductionSize (.west :: core ++ [.east]) := by
  simp [drawingInductionSize, drawingSize, Junction.switchWalls, List.countP_append,
    List.cons_append, List.getLast?_cons]

theorem drawingInductionSize_two_caps_of_west_pair (core : List Junction) :
    drawingInductionSize (.east :: core ++ [.west]) < drawingInductionSize (.west :: .west :: core) := by
  have same : drawingSize (.east :: core ++ [.west]) = drawingSize (.west :: .west :: core) := by
    simp [drawingSize, Junction.switchWalls, List.countP_append, List.cons_append]
  have finish : (Junction.east :: core ++ [Junction.west]).getLast? = some .west := by
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  unfold drawingInductionSize
  rw [same, finish]
  simp only [List.head?_append, List.head?_cons, Option.some_or, Option.some.injEq, show Junction.east ≠ .west from by decide,
    show Junction.west ≠ .east from by decide, ite_false, ite_true]
  omega

private theorem capped_drawingSize_le {u w : List Junction} (shorter : u.length < w.length)
    (subword : u.Sublist w) :
    drawingSize (u ++ [.west]) ≤ drawingSize w ∧
      drawingSize (reverseWord u ++ [.west]) ≤ drawingSize w := by
  have count := subword.countP_le (p := Junction.switchWalls)
  have reversed : (reverseWord u).countP Junction.switchWalls = u.countP Junction.switchWalls := by
    simp [reverseWord, List.countP_map, Function.comp_def]
  simp only [drawingSize, List.length_append, List.length_singleton, List.countP_append,
    List.countP_cons, Junction.switchWalls, Bool.false_eq_true, ite_false, List.countP_nil,
    Nat.add_zero, reverseWord_length, reversed]
  omega

private theorem capped_prefix_inductionSize_le {w : List Junction} {k : Nat}
    (positive : 0 < k) (interior : k < w.length) :
    drawingInductionSize (w.take k ++ [.west]) ≤ drawingInductionSize w := by
  have short : (w.take k).length < w.length := by simp [List.length_take, min_eq_left interior.le, interior]
  have size := (capped_drawingSize_le short (List.take_sublist k w)).1
  have nonempty : w.head? ≠ none := by cases w <;> simp_all
  cases read : w.head? with
  | none => exact (nonempty read).elim
  | some j =>
    cases j <;> by_cases last : w.getLast? = some .east <;>
      simp [drawingInductionSize, List.head?_take, positive.ne', read, last] <;> omega

private theorem capped_suffix_inductionSize_le {w : List Junction} {k : Nat}
    (positive : 0 < k) (interior : k < w.length) :
    drawingInductionSize (reverseWord (w.drop k) ++ [.west]) ≤ drawingInductionSize w := by
  have short : (w.drop k).length < w.length := by simp only [List.length_drop]; omega
  have size := (capped_drawingSize_le short (List.drop_sublist k w)).2
  have nonempty : w.getLast? ≠ none := by cases w <;> simp_all
  have firstHead : (reverseWord (w.drop k)).head? = w.getLast?.map Junction.reverseTurn := by
    simp [reverseWord, List.getLast?_drop, interior.not_ge]
  have head (j : Option Junction) : (j.map Junction.reverseTurn).or (some .west) = some .west ↔
      j = some .east ∨ j = none := by
    cases j with
    | none => simp
    | some j => cases j <;> decide
  unfold drawingInductionSize
  simp only [List.head?_append, firstHead, List.head?_cons, head, nonempty, or_false,
    List.getLast?_append, List.getLast?_singleton, Option.some_or]
  by_cases start : w.head? = some .west <;> by_cases last : w.getLast? = some .east <;>
    simp [start, last] <;> omega

/-- Induct on drawing size followed by the endpoint turns. A single-gap
cut only uses the capped prefix and the capped reversed suffix. Each is
at most the original size in both parts of the induction measure. -/
theorem compatibleDrawingOrders_of_refined_cut_free_induction
    (step : ∀ w, (∀ u, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u) →
      CutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w := by
  intro w
  induction w using (measure drawingInductionSize).wf.induction with
  | h w ih =>
    have localOrders (u : List Junction) (le : drawingInductionSize u ≤ drawingInductionSize w) :
        CutFreeDrawingOrders u := step u (fun v lt => ih v (lt.trans_le le))
    intro x h order injective stations checked first
    classical
    by_cases split : ∃ p : Gap w, 0 < p.val ∧ p.val < w.length ∧ Nonempty (CeilingCut x p)
    · obtain ⟨_, before, after, ⟨cut⟩⟩ := split
      apply cut.exists_layout_of_extreme_orders_for_halves order injective checked
      intro terminal
      cases terminal
      · intro xs hs ord inj _ valid phase
        exact initial_order_of_cut_free_cap (localOrders _ (capped_suffix_inductionSize_le before after))
          ord inj valid phase
      · intro xs hs ord inj _ valid phase
        exact terminal_order_of_cut_free_cap (localOrders _ (capped_prefix_inductionSize_le before after))
          ord inj valid phase
    · exact localOrders w le_rfl x h order injective (fun {_ _} => stations) checked
        (fun p before after cut => split ⟨p, before, after, cut⟩) first

/-- It suffices to construct cut-free orders at the current induction size.
A single-gap cut produces two subwords whose spanning caps stay within
that size, even if a cap leaves the size unchanged. -/
theorem compatibleDrawingOrders_of_cut_free_size_induction
    (step : ∀ n, (∀ w : List Junction, drawingSize w < n → CompatibleDrawingOrders w) →
      ∀ w, drawingSize w ≤ n → CutFreeDrawingOrders w) :
    ∀ w, CompatibleDrawingOrders w := by
  intro w
  induction w using (measure drawingSize).wf.induction with
  | h w ih =>
    have localOrders := step (drawingSize w) ih
    intro x h order injective stations checked first
    classical
    by_cases split : ∃ p : Gap w, 0 < p.val ∧ p.val < w.length ∧ Nonempty (CeilingCut x p)
    · obtain ⟨_, before, after, ⟨cut⟩⟩ := split
      apply cut.exists_layout_of_extreme_orders_for_subwords order injective checked before after
      intro u shorter subword
      obtain ⟨forward, backward⟩ := capped_drawingSize_le shorter subword
      exact extremeEndpointOrders_of_cut_free_caps u (localOrders _ forward) (localOrders _ backward)
    · exact localOrders w le_rfl x h order injective (fun {_ _} => stations) checked
        (fun p before after cut => split ⟨p, before, after, cut⟩) first

/-- A compatible wall order for each checked drawing supplies
soundness of the cached search. -/
theorem solveAssignment_sound_of_compatible_drawing_orders
    (orders : ∀ w, CompatibleDrawingOrders w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv := by
  apply solveAssignment_sound_iff_word.mpr
  intro w accepted
  obtain ⟨x, h, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  obtain ⟨layout, _⟩ := orders w x h order injective (fun {_ _} => stations) checked false
  exact (flatFoldable_iff_tunnelWallOrder false w.get).mpr ⟨layout⟩

/-- Soundness of the cached search reduces to the cut-free
induction step. -/
theorem solveAssignment_sound_of_orders_without_interior_cut
    (step : ∀ n, (∀ w : List Junction, w.length < n → CompatibleDrawingOrders w) →
      OrdersWithoutInteriorCut n) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_of_compatible_drawing_orders (compatibleDrawingOrders_of_cut_free_induction step)

/-- In the remaining cut-free drawings, a maximal component with an
interior maximum must have that gap covered from below. -/
theorem Blocks.gapCovered_of_no_interior_cut
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)} {g : Gap w}
    (order : WordDrawingOrder x h) (mem : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (noCut : ∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p))
    (before : 0 < g.val) (after : g.val < w.length) : GapCovered x h g := by
  by_contra uncovered
  exact noCut g before after (blocks.exists_ceiling_cut_of_uncovered order mem uncovered highest)

/-- Small components, components with few disjoint pairs, and turn-only
components already have wall orders. In a cut-free drawing any interior
maximum in a remaining component is covered. -/
theorem exists_layout_of_large_uncut_component_orders {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (first : Bool) (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (noCut : ∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p))
    (remaining : ∀ (blocks : Blocks first x),
      (∀ a b : Gap w, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) =
          topComponent checked (gapSegment order injective b)) →
      ∀ i, 4 < (blocks.columns i).card → blocks.HasTwoDisjointPairs i →
        ¬ blocks.InternalTurns i →
        (∀ g ∈ blocks.columns i,
          (∀ p ∈ blocks.columns i, p ≠ g → h (gapRun w p) < h (gapRun w g)) →
          0 < g.val → g.val < w.length → GapCovered x h g) →
        blocks.HasLocalOrderWithOppositeInterfaces h i) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨blocks, top⟩ := exists_blocks first order injective stations checked
  apply blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_opposite_interfaces
    order injective stations checked top
  intro i
  classical
  by_cases small : (blocks.columns i).card ≤ 3
  · exact Or.inl small
  by_cases pairs : blocks.HasTwoDisjointPairs i
  swap
  · exact Or.inr ((blocks.commonSection_or_oneDisjointPair_of_not_two order.gaps pairs).imp_right Or.inl)
  refine Or.inr (Or.inr (Or.inr ?_))
  by_cases turns : blocks.InternalTurns i
  · obtain ⟨out, _, _⟩ := blocks.hasCheckedComponentOrder_of_internal_turns
      order injective stations checked top turns
    exact Blocks.HasLocalOrderWithTerminalRays.withOppositeInterfaces blocks
      (order := order) (injective := injective) (stations := stations) (checked := checked)
      ⟨⟨out⟩, fun j kept ray => Bool.noConfusion ((turns j kept).symm.trans ray)⟩
  by_cases four : (blocks.columns i).card = 4
  · exact blocks.hasLocalOrderWithOppositeInterfaces_of_four_gaps order injective stations checked
      top four pairs turns
  exact remaining blocks top i (by omega) pairs turns
    (fun _ mem highest => blocks.gapCovered_of_no_interior_cut order mem highest noCut)

/-- For the cut-free induction step, the standard small-component and
turn-only constructions leave only larger components with internal
rays and at least two disjoint pairs. -/
theorem compatibleDrawingOrders_of_uncut_component_induction
    (remaining : ∀ (w : List Junction),
      (∀ u : List Junction, u.length < w.length → CompatibleDrawingOrders u) →
      ∀ (first : Bool) (x : WordPoint w → Nat) (h : RunIndex w → Nat),
      ∀ (order : WordDrawingOrder x h) (injective : Function.Injective h),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : check (drawWord x h) = true),
      (∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) →
      ∀ (blocks : Blocks first x),
      (∀ a b : Gap w, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) =
          topComponent checked (gapSegment order injective b)) →
      ∀ i, 4 < (blocks.columns i).card → blocks.HasTwoDisjointPairs i →
        ¬ blocks.InternalTurns i →
        (∀ g ∈ blocks.columns i,
          (∀ p ∈ blocks.columns i, p ≠ g → h (gapRun w p) < h (gapRun w g)) →
          0 < g.val → g.val < w.length → GapCovered x h g) →
        blocks.HasLocalOrderWithOppositeInterfaces h i) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_cut_free_induction
  intro n shorter w fits x h order injective stations checked noCut first
  exact exists_layout_of_large_uncut_component_orders first order injective (fun {_ _} => stations)
    checked noCut (remaining w (fun u lt => shorter u (lt.trans_le fits)) first x h order injective
      (fun {_ _} => stations) checked noCut)

end MapFolding.ComponentAssembly
