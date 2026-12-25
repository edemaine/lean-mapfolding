import MapFolding.FinalCeilingOrders
import MapFolding.TerminalPruning
import MapFolding.WordIntervalOrders

/-! Restore a terminal ceiling inside an enclosing retained tunnel. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly TunnelInsertion TunnelWallOrder

/-- A checked prefix inherits the indexed overlap conditions of the full
drawing when all deleted gaps are beyond the retained interval. -/
private theorem exists_order_of_checked_terminal_prefix {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    {pre : List Run} {r : Run}
    (drawn : drawWord x h = pre ++ [r]) (prefixValid : check pre = true)
    (read : w = word pre ++ [Junction.west])
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    let cols := Finset.univ.erase (Fin.last w.length)
    ∃ base : PartialWallOrder first w.get cols,
      ∀ a ∈ cols, ∀ b ∈ cols, h (gapRun w a) < h (gapRun w b) → GapOverlap x a b →
        InsideTunnel (coordinateInterval base.coord a) (coordinateInterval base.coord b) := by
  let v := word pre
  have valid := drawn ▸ checked
  have len : v.length + 1 = w.length := by simp [v, read]
  have small : drawingSize v < drawingSize w := by rw [read]; simp [v, drawingSize, Junction.switchWalls]
  let interval : JunctionInterval w.length v.length := ⟨0, by omega⟩
  have letters : interval.letters w.get = v.get := by
    funext i
    change w[(interval.junction i).val] = v[i.val]
    have index : (interval.junction i).val = i.val := by simp [interval, JunctionInterval.junction]
    have bound : (interval.junction i).val < (word pre).length := index.symm ▸ i.isLt
    rw [List.getElem_of_eq read, List.getElem_append_left bound]
    exact congrArg v.get (Fin.ext index)
  have keep : interval.columns = Finset.univ.erase (Fin.last w.length) := by
    ext p
    rw [JunctionInterval.mem_columns_iff_bounds]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    change (0 ≤ p.val ∧ p.val ≤ 0 + v.length) ↔ p ≠ Fin.last w.length
    simp only [Nat.zero_le, true_and, Nat.zero_add, ne_eq, ← Fin.val_inj, Fin.val_last]
    have := p.isLt
    omega
  obtain ⟨xs,hs,ord,inj',stations,prefixDrawn⟩ := exists_indexed_drawing_of_check prefixValid
  obtain ⟨rank,nested⟩ := smaller v small xs hs ord inj' (fun {_ _} => stations)
    (prefixDrawn.symm ▸ prefixValid) (tunnelPhase first w.get (interval.gap 0))
  let adjusted : TunnelWallOrder (tunnelPhase first w.get (interval.gap 0)) (interval.letters w.get) :=
    cast (congrArg (TunnelWallOrder (tunnelPhase first w.get (interval.gap 0))) letters.symm) rank
  obtain ⟨base,coords⟩ := interval.exists_partial_wall_order adjusted
  have castRank {a b : Fin v.length → Junction} (eq : a = b)
      (layout : TunnelWallOrder (tunnelPhase first w.get (interval.gap 0)) a) :
      (cast (congrArg (TunnelWallOrder (tunnelPhase first w.get (interval.gap 0))) eq) layout).wallRank =
        layout.wallRank := by cases eq; rfl
  have sameRank : adjusted.wallRank = rank.wallRank := castRank letters.symm rank
  have geometry (p : Gap v) :
      hs (gapRun v p) = h (gapRun w (interval.gap p)) ∧
      xs (gapLeft v p) = x (gapLeft w (interval.gap p)) ∧
      xs (gapRight v p) = x (gapRight w (interval.gap p)) := by
    let s := cast (congrArg Segment prefixDrawn) (gapSegment ord inj' p)
    let t := cast (congrArg Segment drawn) (gapSegment order inj (interval.gap p))
    have eq : s.ofPrefix = t := by
      dsimp only [s, t]
      rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj' prefixValid prefixDrawn,
        CeilingCut.cast_gapSegment_eq_ofColumn order inj valid drawn]
      exact ofColumn_ofPrefix prefixValid valid _ _ (by simp [interval, JunctionInterval.gap])
    let data {runs : List Run} (q : Segment runs) := (q.height, q.left, q.right)
    have castData {rs ts : List Run} (eq : rs = ts) (q : Segment rs) :
        data (cast (congrArg Segment eq) q) = data q := by cases eq; rfl
    have same := congrArg (fun q : Segment (pre ++ [r]) => data q) eq
    change data s = data t at same
    dsimp only [s,t] at same
    rw [castData prefixDrawn, castData drawn] at same
    exact ⟨by simpa only [data, Segment.height, gapSegment_height] using congrArg Prod.fst same,
      congrArg (fun d => d.2.1) same, congrArg (fun d => d.2.2) same⟩
  suffices result : ∃ base : PartialWallOrder first w.get interval.columns,
      ∀ a ∈ interval.columns, ∀ b ∈ interval.columns, h (gapRun w a) < h (gapRun w b) →
        GapOverlap x a b → InsideTunnel (coordinateInterval base.coord a) (coordinateInterval base.coord b) by
    rwa [keep] at result
  refine ⟨base, fun a am b bm lt ov => ?_⟩
  obtain ⟨p, rfl⟩ := interval.mem_columns.mp am
  obtain ⟨q, rfl⟩ := interval.mem_columns.mp bm
  have inside := nested p q (by rwa [(geometry p).1, (geometry q).1]) (by
    unfold GapOverlap
    rwa [(geometry p).2.1, (geometry p).2.2, (geometry q).2.1, (geometry q).2.2])
  change base.coord (interval.wall (false,q)) < base.coord (interval.wall (false,p)) ∧
    base.coord (interval.wall (true,p)) < base.coord (interval.wall (true,q))
  simpa only [coords, sameRank, wallInterval, InsideTunnel] using inside

/-- An order for the retained gaps preserves every nesting required by
their overlaps. -/
abbrev HasLowerOrderBelowCeilings {w : List Junction} (first : Bool)
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g c : Gap w) : Prop :=
  let cols := (Finset.univ.erase g).erase c
  ∃ old : PartialWallOrder first w.get cols,
    ∀ a ∈ cols, ∀ b ∈ cols, h (gapRun w a) < h (gapRun w b) → GapOverlap x a b →
      InsideTunnel (coordinateInterval old.coord a) (coordinateInterval old.coord b)

/-- A checked terminal pruning gives the order below both removed
ceilings by also restricting away the retained ceiling's walls. -/
theorem exists_lower_order_of_checked_terminal_prefix {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g q : Gap w}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true) (final : q = Fin.last w.length)
    {pre : List Run} {tip : Run} (drawn : drawWord x h = pre ++ [tip])
    (valid : check pre = true) (read : w = word pre ++ [Junction.west])
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) : HasLowerOrderBelowCeilings first x h g q := by
  classical
  subst q
  obtain ⟨base, nested⟩ := exists_order_of_checked_terminal_prefix order inj checked drawn valid read smaller first
  let cols := (Finset.univ.erase g).erase (Fin.last w.length)
  have keep : cols ⊆ Finset.univ.erase (Fin.last w.length) := by
    intro p mem
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mem).1, Finset.mem_univ _⟩
  let old : PartialWallOrder first w.get cols :=
    ⟨base.coord, fun _ am _ bm => base.distinct (keep am) (keep bm),
      fun i im => base.ordered i (keep im), fun am bm => base.laminar (keep am) (keep bm),
      fun j kept => base.step j ⟨keep kept.1, keep kept.2⟩,
      fun j k jk kk => base.links j k ⟨keep jk.1, keep jk.2⟩ ⟨keep kk.1, keep kk.2⟩⟩
  exact ⟨old, fun a am b bm => nested a (keep am) b (keep bm)⟩

/-- If the last run is the unique highest gap, it can be pruned before
restricting to the walls below both ceilings. -/
theorem exists_lower_order_of_final_highest_ceiling {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g c : Gap w}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true) (final : g = Fin.last w.length)
    (positive : 0 < w.length)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) : HasLowerOrderBelowCeilings first x h g c := by
  let roof := gapSegment order inj g
  have alone (i : Gap w) (same : gapRun w i = gapRun w g) : i = g := by
    by_contra ne
    exact (highest i ne).ne (congrArg h same)
  have blank := gapSegment_unmarked_of_unique_gap order inj checked alone
  obtain ⟨pre, tip, drawn, same⟩ := final_run_of_unmarked_gap order inj checked (final ▸ blank)
  rw [← final] at same
  have unmarked : tip.marks = [] := same ▸ blank
  have nonempty : pre ≠ [] := by
    intro empty
    have read := word_drawWord_of_order order
    rw [drawn, empty, List.nil_append] at read
    have len := congrArg List.length read
    simp [word, unmarked] at len
    omega
  have heights (s : Run) (sm : s ∈ pre) : s.height < tip.height := by
    have mem : s ∈ drawWord x h := drawn.symm ▸ List.mem_append_left _ sm
    obtain ⟨p, level, _, _⟩ := drawWord_run_span_of_gaps order.gaps mem
    have valid : check (pre ++ [tip]) = true := drawn ▸ checked
    have distinct := (RunConditions.of_check valid).heights
    have ne : s.height ≠ tip.height := by
      rw [List.map_append, List.nodup_append] at distinct
      exact distinct.2.2 _ (List.mem_map_of_mem sm) _ (by simp)
    have top : tip.height = h (gapRun w g) := same ▸ gapSegment_height order inj g
    exact level.trans_lt ((highest p (fun eq => ne (level.trans (eq ▸ top.symm)))).trans_eq top.symm)
  have valid := check_prefix_of_unmarked_terminal_separate_from_upper_runs (drawn ▸ checked) nonempty unmarked
    (fun s sm higher => ((heights s sm).not_gt higher).elim)
  have read : w = word pre ++ [Junction.west] := by
    have snoc := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) tip unmarked
    rw [List.dropLast_append_getLast nonempty, ite_eq_right (heights _ (List.getLast_mem nonempty)).not_gt] at snoc
    exact (word_drawWord_of_order order).symm.trans ((congrArg word drawn).trans snoc)
  unfold HasLowerOrderBelowCeilings
  rw [Finset.erase_right_comm]
  exact exists_lower_order_of_checked_terminal_prefix order inj checked final drawn valid read smaller first

/-- The port lies in one side of a retained ray and both ends of the
other link lie in the opposite side. -/
def PortSeparatedFromLink {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (port : Gap w) (k : Fin w.length) : Prop :=
  ∃ (r : Fin w.length) (side : Bool), (w.get r).switchWalls = true ∧
    (port = rayEnd r side ∨ Rising x h port (rayEnd r side)) ∧
    (k.castSucc = rayEnd r (!side) ∨ Rising x h k.castSucc (rayEnd r (!side))) ∧
    (k.succ = rayEnd r (!side) ∨ Rising x h k.succ (rayEnd r (!side)))

/-- The path enters the roof from a retained gap below the deleted ceiling. -/
def ReachesRetainedCeiling {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (roof deleted i : Gap w) : Prop :=
  GapOverlap x i roof ∨
    ∃ a : Gap w, a ≠ roof ∧ a ≠ deleted ∧ GapOverlap x a roof ∧ Rising x h i a

/-- A same-page retained link either follows the roof's turn bands or
leaves both port walls outside the link. -/
def TerminalCeilingClearPorts {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g port : Gap w) (turn : Fin w.length) : Prop :=
  ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
    (k.castSucc = g ∧ w.get k = .east ∧ Rising x h k.succ port) ∨
    (k.succ = g ∧ w.get k = .west ∧ Rising x h k.castSucc port) ∨
    (k.castSucc ≠ g ∧ k.succ ≠ g ∧
      (PortSeparatedFromLink x h port k ∨ GapExposesLink x h port k))

abbrev NestedCeilingClearPorts {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g : Gap w) (turn : Fin w.length) : Prop :=
  TerminalCeilingClearPorts x h g turn.castSucc turn

/-- Only the port and lower overlap contacts must lie inside the roof.
A retained link away from the roof either has both incident gaps inside
it or is exposed at the port of a same-page roof turn. -/
structure TerminalCeilingSlots {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g removed port : Gap w) (turn : Fin w.length) : Prop where
  reaches : ∀ i : Gap w, i ≠ g → i ≠ removed →
    (i = port ∨ GapOverlap x i removed) → ReachesRetainedCeiling x h g removed i
  bands : TerminalCeilingClearPorts x h g port turn
  roofLinks : ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
    k.castSucc ≠ g → k.succ ≠ g →
    (ReachesRetainedCeiling x h g removed k.castSucc ∧
      ReachesRetainedCeiling x h g removed k.succ) ∨
    ∃ j : Fin w.length, j ≠ turn ∧ GapIncident g j ∧ j.val % 2 = k.val % 2 ∧
      (PortSeparatedFromLink x h (portColumn g j) k ∨ GapExposesLink x h (portColumn g j) k)

abbrev NestedCeilingSlots {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g : Gap w) (turn : Fin w.length) : Prop :=
  TerminalCeilingSlots x h g turn.succ turn.castSucc turn

/-- The attaching port and the anchor agree at every retained link
on the attaching page. -/
def TerminalCeilingAnchorLinks {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g p a : Gap w) (turn : Fin w.length) : Prop :=
  ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
    (GapIncident g k ∧ (Rising x h a (portColumn g k) ∨ Rising x h (portColumn g k) p)) ∨
    (k.castSucc ≠ g ∧ k.succ ≠ g ∧ GapLinkRegionAgreement x h p a k)

/-- A retained tunnel inside the roof can supply the slots for the
terminal ceiling. On a shared roof turn, the anchor and attaching
port must stay in the same link regions. -/
structure TerminalCeilingAnchor {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g removed attachingPort : Gap w) (turn : Fin w.length) (anchor : Gap w) : Prop where
  belowRoof : anchor ≠ g ∧ anchor ≠ removed ∧ ReachesRetainedCeiling x h g removed anchor
  port : Rising x h attachingPort anchor
  covers : ∀ i : Gap w, i ≠ g → i ≠ removed → GapOverlap x i removed →
    i = anchor ∨ Rising x h i anchor
  links : TerminalCeilingAnchorLinks x h g attachingPort anchor turn

abbrev TerminalCeilingAnchorInside {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g : Gap w) (turn : Fin w.length) (anchor : Gap w) : Prop :=
  TerminalCeilingAnchor x h g turn.succ turn.castSucc turn anchor

abbrev InitialTerminalCeilingAnchorInside {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g : Gap w) (turn : Fin w.length) (anchor : Gap w) : Prop :=
  TerminalCeilingAnchor x h g turn.castSucc turn.succ turn anchor

/-- The terminal ceiling may use the slots just inside the roof or
enclose a retained tunnel strictly inside the roof. -/
def TerminalCeilingPlacementAt {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g removed port : Gap w) (turn : Fin w.length) : Prop :=
  TerminalCeilingSlots x h g removed port turn ∨
  (ReachesRetainedCeiling x h g removed port ∧
    (∀ i : Gap w, i ≠ g → i ≠ removed → i ≠ port → GapOverlap x i removed →
      Rising x h i port)) ∨
  ∃ anchor, TerminalCeilingAnchor x h g removed port turn anchor

abbrev TerminalCeilingPlacement {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g : Gap w) (turn : Fin w.length) : Prop :=
  TerminalCeilingPlacementAt x h g turn.succ turn.castSucc turn

abbrev InitialTerminalCeilingPlacement {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g : Gap w) (turn : Fin w.length) : Prop :=
  TerminalCeilingPlacementAt x h g turn.castSucc turn.succ turn

theorem NestedCeilingSlots.of_reaches {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (reaches : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → ReachesRetainedCeiling x h g turn.succ i)
    (bands : NestedCeilingClearPorts x h g turn) :
    NestedCeilingSlots x h g turn := by
  refine ⟨fun i ig iq _ => reaches i ig iq, bands, ?_⟩
  intro k old _ awayL awayR
  exact Or.inl ⟨reaches _ awayL (fun eq => Fin.castSucc_ne_last k (eq.trans terminal)),
    reaches _ awayR (fun eq => old (Fin.succ_injective _ eq))⟩

set_option maxHeartbeats 650000 in
/-- A terminal ceiling can be restored inside a retained highest gap
if both attaching walls use the matching slots just inside that gap. -/
private theorem exists_layout_of_terminal_beneath_ceiling {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (terminal : turn.succ = Fin.last w.length)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    {pre : List Run} {r : Run} (drawn : drawWord x h = pre ++ [r])
    (prefixValid : check pre = true) (read : w = word pre ++ [Junction.west])
    (portNotRoof : turn.castSucc ≠ g)
    (placement : TerminalCeilingPlacement x h g turn)
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let q := turn.succ
  let cols : Finset (Gap w) := Finset.univ.erase q
  have retained := exists_order_of_checked_terminal_prefix order inj checked drawn prefixValid read smaller first
  dsimp only at retained
  rw [← terminal] at retained
  obtain ⟨base, nested⟩ := retained
  have keep (i : Gap w) : i ∈ cols ↔ i ≠ q := by simp [cols]
  have gm : g ∈ cols := (keep g).mpr (fun eq => (Nat.lt_irrefl _) (eq ▸ high))
  have portMem : turn.castSucc ∈ cols := (keep _).mpr (by
    intro eq
    have val := congrArg Fin.val eq
    change turn.val = turn.val + 1 at val
    omega)
  have index : turn.val + 1 = w.length := congrArg Fin.val terminal
  have turnKind : w.get turn = .west := by
    change w[turn.val] = .west
    have len : turn.val = (word pre).length := by have := congrArg List.length read; simp at this; omega
    simp [List.getElem_of_eq read, List.getElem_append_right, len]
  have onlyIncident (j : Fin w.length) (inc : IncidentCut cols q j) : j = turn := by
    rcases inc with ⟨before,_⟩ | ⟨after,_⟩
    · have eq := congrArg Fin.val before
      change j.val = turn.val + 1 at eq
      have := j.isLt
      omega
    · exact Fin.ext (Nat.succ.inj (congrArg Fin.val after))
  have atPort : portColumn q turn = turn.castSucc := by simp [portColumn, (keep _).mp portMem]
  have rise {i j : Gap w} (path : Rising x h i j) (jm : j ∈ cols)
      (belowTip : h (gapRun w j) ≤ h (gapRun w q)) :
      InsideTunnel (coordinateInterval base.coord i) (coordinateInterval base.coord j) := by
    induction path with
    | single edge =>
      have im := (keep _).mpr (fun eq => belowTip.not_gt (eq ▸ edge.2))
      exact nested _ im _ jm edge.2 edge.1
    | @tail m j path edge ih =>
      have mm := (keep _).mpr (fun eq => belowTip.not_gt (eq ▸ edge.2))
      have earlier := ih mm (edge.2.le.trans belowTip)
      have step := nested _ mm _ jm edge.2 edge.1
      exact ⟨step.1.trans earlier.1, earlier.2.trans step.2⟩
  have reachesInside (i : Gap w) (im : i ∈ cols) (old : i ≠ g)
      (reaches : ReachesRetainedCeiling x h g q i) :
      InsideTunnel (coordinateInterval base.coord i) (coordinateInterval base.coord g) := by
    have iq := (keep i).mp im
    rcases reaches with touch | ⟨a, ag, aq, touch, path⟩
    · exact nested i im g gm ((lower i old iq).trans high) touch
    · have am := (keep a).mpr aq
      have aLow := lower a ag aq
      have ia := rise path am aLow.le
      have ag := nested a am g gm (aLow.trans high) touch
      exact ⟨ag.1.trans ia.1, ia.2.trans ag.2⟩
  have keepsCut (k : Fin w.length) (old : k ≠ turn) : RetainedCut cols k :=
    ⟨(keep _).mpr (fun eq => Fin.castSucc_ne_last k (eq.trans terminal)),
      (keep _).mpr (fun eq => old (Fin.succ_injective _ eq))⟩
  have portLow : h (gapRun w turn.castSucc) ≤ h (gapRun w q) :=
    (lower _ portNotRoof ((keep _).mp portMem)).le
  have rayKept (r : Fin w.length) (ray : (w.get r).switchWalls = true) : RetainedCut cols r := by
    have rOld : r ≠ turn := fun eq => by rw [eq, turnKind] at ray; contradiction
    exact keepsCut r rOld
  have rayLow (r : Fin w.length) (ray : (w.get r).switchWalls = true) (b : Bool) :
      h (gapRun w (rayEnd r b)) < h (gapRun w q) := by
    have both := rayKept r ray
    have different : r.castSucc ≠ r.succ := fun eq => Nat.succ_ne_self r.val (congrArg Fin.val eq).symm
    have same := congrArg h (ray_same_run r ray)
    have leftNotRoof : r.castSucc ≠ g := by
      intro eq
      have rightNotRoof : r.succ ≠ g := fun x => different (eq.trans x.symm)
      exact ((lower _ rightNotRoof ((keep _).mp both.2)).trans high).ne (by rw [eq] at same; exact same.symm)
    have leftLow := lower _ leftNotRoof ((keep _).mp both.1)
    cases b
    · exact leftLow
    · simpa only [rayEnd, ite_true, ← same] using leftLow
  have endMem (r : Fin w.length) (ray : (w.get r).switchWalls = true) (b : Bool) : rayEnd r b ∈ cols := by
    cases b
    · exact (rayKept r ray).1
    · exact (rayKept r ray).2
  have apart {r : Fin w.length} (kept : RetainedCut cols r) (ray : (w.get r).switchWalls = true) :
      BelowTunnel (coordinateInterval base.coord r.castSucc) (coordinateInterval base.coord r.succ) ∨
      BelowTunnel (coordinateInterval base.coord r.succ) (coordinateInterval base.coord r.castSucc) := by
    have step := base.step r kept
    cases kind : w.get r <;> cases phase : tunnelPhase first w.get r.castSucc <;>
      simp only [kind, phase, Junction.switchWalls, TunnelStep, Bool.false_eq_true, ite_false, ite_true] at ray step
    all_goals first | exact Or.inl step | exact Or.inr step
  have portExposed {p : Gap w} (pm : p ∈ cols) {k : Fin w.length} (kept : RetainedCut cols k)
      (separate : PortSeparatedFromLink x h p k) (a b : Bool) :
      let e := link w.get k b
      ¬ TunnelWallOrder.BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (a,p)) := by
    obtain ⟨r, side, ray, portSide, left, right⟩ := separate
    have fits {i : Gap w} (b : Bool) (rel : i = rayEnd r b ∨ Rising x h i (rayEnd r b)) :
        base.coord (false,rayEnd r b) ≤ base.coord (false,i) ∧
          base.coord (true,i) ≤ base.coord (true,rayEnd r b) := by
      rcases rel with rfl | path
      · exact ⟨le_rfl,le_rfl⟩
      · have inside := rise path (endMem r ray b) (rayLow r ray b).le
        exact ⟨inside.1.le, inside.2.le⟩
    have portFits := fits side portSide
    have l := fits (!side) left
    have rr := fits (!side) right
    have disjoint : BelowTunnel (coordinateInterval base.coord (rayEnd r side))
        (coordinateInterval base.coord (rayEnd r (!side))) ∨
        BelowTunnel (coordinateInterval base.coord (rayEnd r (!side)))
        (coordinateInterval base.coord (rayEnd r side)) := by
      cases side <;> simpa [rayEnd, or_comm] using apart (rayKept r ray) ray
    have pWidth := base.ordered _ pm
    have lWidth := base.ordered _ kept.1
    have rWidth := base.ordered _ kept.2
    cases a <;> cases b <;> cases rayK : (w.get k).switchWalls <;> rcases disjoint with disjoint | disjoint <;>
      simp only [link, rayK, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        coordinateInterval, BelowTunnel, TunnelWallOrder.BetweenWalls] at disjoint ⊢ <;> omega
  have geometricPortExposed {p : Gap w} (pm : p ∈ cols) (pg : p ≠ g)
      {k : Fin w.length} (kept : RetainedCut cols k)
      (awayL : k.castSucc ≠ g) (awayR : k.succ ≠ g)
      (free : GapExposesLink x h p k) (a b : Bool) :
      let e := link w.get k b
      ¬ TunnelWallOrder.BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (a,p)) := by
    let e := link w.get k b
    have low := (lower p pg ((keep _).mp pm)).le
    have belowPort (l : Rising x h k.castSucc p) (r : Rising x h k.succ p) :
        ¬ TunnelWallOrder.BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (a,p)) := by
      have lInside := rise l pm low
      have rInside := rise r pm low
      have lWide := base.ordered _ kept.1
      have rWide := base.ordered _ kept.2
      cases a <;> cases b <;> cases ray : (w.get k).switchWalls <;>
        simp only [e, link, ray, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          InsideTunnel, coordinateInterval, TunnelWallOrder.BetweenWalls] at lInside rInside ⊢ <;> omega
    have abovePort (l : Rising x h p k.castSucc) (r : Rising x h p k.succ) :
        ¬ TunnelWallOrder.BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (a,p)) := by
      have lInside := rise l kept.1 (lower _ awayL ((keep _).mp kept.1)).le
      have rInside := rise r kept.2 (lower _ awayR ((keep _).mp kept.2)).le
      have width := base.ordered _ pm
      cases ray : (w.get k).switchWalls
      · cases a <;> cases b <;>
          simp only [e, link, ray, Bool.xor_false, InsideTunnel, coordinateInterval,
            TunnelWallOrder.BetweenWalls] at lInside rInside ⊢ <;> omega
      · rcases apart kept ray with sep | sep <;>
          simp only [BelowTunnel, InsideTunnel, coordinateInterval] at sep lInside rInside <;> omega
    rcases free with through | ⟨l,r⟩ | ⟨l,r⟩ | ⟨j,far,host,rayK,rayJ,opposite,_,along,across⟩
    · have left := gap_overlap_at_end through (order.gaps k.castSucc) (Or.inr rfl)
      have right := gap_overlap_at_end through (order.gaps k.succ) (Or.inl rfl)
      cases ray : (w.get k).switchWalls
      · have clear := (simpleCenterline_drawWord_iff_of_order order inj (fun {_ _} => stations)).mp
          (geometryValid_of_check checked).1
        rcases height_outside_turn_of_through order inj (fun {_ _} => stations) clear ray through with
          ⟨l,r⟩ | ⟨l,r⟩
        · exact belowPort (.single ⟨left.symm,l⟩) (.single ⟨right.symm,r⟩)
        · exact abovePort (.single ⟨left,l⟩) (.single ⟨right,r⟩)
      · have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
        have higher := RayStationStack.through_higher order inj matched ray through
        exact belowPort (.single ⟨left.symm,higher⟩)
          (.single ⟨right.symm,by rwa [← ray_same_run k ray]⟩)
    · exact belowPort l r
    · exact abovePort l r
    · have asNest {i : Gap w} {d : Bool} (rel : i = rayEnd j d ∨ Rising x h i (rayEnd j d)) :
          i = rayEnd j d ∨ InsideTunnel (coordinateInterval base.coord i)
            (coordinateInterval base.coord (rayEnd j d)) :=
        rel.imp id (fun path => rise path (endMem j rayJ d) (rayLow j rayJ d).le)
      exact ray_side_exposes_link base.coord (base.ordered _ pm)
        (fun d => base.ordered _ (endMem k rayK d)) rayK rayJ
        (base.step k kept) (base.step j (rayKept j rayJ)) (opposite first)
        (asNest along) (asNest across) a b
  have roofExposed {j k : Fin w.length} (jOld : j ≠ turn) (kept : RetainedCut cols k)
      (atRoof : GapIncident g j) (page : j.val % 2 = k.val % 2)
      (awayL : k.castSucc ≠ g) (awayR : k.succ ≠ g)
      (free : PortSeparatedFromLink x h (portColumn g j) k ∨
        GapExposesLink x h (portColumn g j) k) (a b : Bool) :
      let e := link w.get k b
      ¬ BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (a,g)) := by
    have different : j ≠ k := fun eq => atRoof.elim
      (fun left => awayL (eq ▸ left).symm) (fun right => awayR (eq ▸ right).symm)
    have jm := keepsCut j jOld
    have separate := separated_cuts different page
    have distinct {p r : Wall w.length} (pm : p.2 ∈ cols) (rm : r.2 ∈ cols) (ne : r.2 ≠ p.2) :
        base.coord p ≠ base.coord r := fun eq => ne (congrArg Prod.snd (base.distinct pm rm eq)).symm
    have region (d : Bool) :
        let e := link w.get k b
        let l := link w.get j d
        BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord l.1) ↔
          BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord l.2) :=
      (not_alternates_iff_between_walls (distinct kept.1 jm.1 separate.1)
        (distinct kept.1 jm.2 separate.2.2.1)
        (distinct kept.2 jm.1 separate.2.1)
        (distinct kept.2 jm.2 separate.2.2.2)).mp
        (base.links k j kept jm different.symm page.symm b d)
    rcases atRoof with atL | atR
    · have port : portColumn g j = j.succ := by simp [portColumn, ← atL]
      rw [port] at free
      have ne : j.succ ≠ g := fun eq => (Fin.castSucc_lt_succ (i := j)).ne (atL.symm.trans eq.symm)
      have outside := free.elim (portExposed jm.2 kept) (geometricPortExposed jm.2 ne kept awayL awayR)
        (a ^^ (w.get j).switchWalls) b
      simpa only [link, atL] using fun hit => outside ((region a).mp hit)
    · have ne : j.castSucc ≠ g := fun eq => (Fin.castSucc_lt_succ (i := j)).ne (eq.trans atR)
      have port : portColumn g j = j.castSucc := by simp [portColumn, ne]
      rw [port] at free
      cases a <;> cases dir : (w.get j).switchWalls
      all_goals
        first
        | exact (by
            have outside := free.elim (portExposed jm.1 kept)
              (geometricPortExposed jm.1 ne kept awayL awayR) false b
            simpa only [link, dir, Bool.false_xor, atR] using fun hit => outside ((region false).mpr hit))
        | exact (by
            have outside := free.elim (portExposed jm.1 kept)
              (geometricPortExposed jm.1 ne kept awayL awayR) true b
            simpa only [link, dir, Bool.true_xor, Bool.not_true, Bool.not_false, atR] using
              fun hit => outside ((region true).mpr hit))
  have full (i : Gap w) : i ∈ insert q cols := by
    by_cases eq : i = q
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert.mpr (Or.inr ((keep _).mpr eq))
  have turns : EnclosingTurns cols q w.get := by
    intro j inc
    rw [onlyIncident j inc, turnKind]
    simp [(keep _).mp portMem]
  let required := (highestGapContacts x q).erase g
  have requiredMem : required ⊆ cols := fun _ mem =>
    (keep _).mpr (mem_highestGapContacts.mp (Finset.mem_of_mem_erase mem)).1
  have insideSlots (slotsFit : NestedCeilingSlots x h g turn) :
      InsertionSlots base q required (base.coord (false,g) + 1) (base.coord (true,g)) := by
    have portInside := reachesInside _ portMem portNotRoof
      (slotsFit.reaches _ portNotRoof ((keep _).mp portMem) (Or.inl rfl))
    have requiredInside (p : Gap w) (mem : p ∈ required) :
        InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord g) :=
      reachesInside p (requiredMem mem) (Finset.ne_of_mem_erase mem)
        (slotsFit.reaches p (Finset.ne_of_mem_erase mem) ((keep _).mp (requiredMem mem))
          (Or.inr (mem_highestGapContacts.mp (Finset.mem_of_mem_erase mem)).2))
    apply InsertionSlots.inside_anchor base gm requiredInside (fun j inc => by
      rw [onlyIncident j inc, atPort]
      exact portInside)
    intro j k inc kept side a b
    rw [onlyIncident j inc, atPort]
    have different : k ≠ turn := fun eq => (keep _).mp kept.2 (congrArg (fun i : Fin w.length => i.succ) eq)
    have samePage : k.val % 2 = turn.val % 2 := by rwa [onlyIncident j inc, eq_comm] at side
    have insidePort := portInside
    have portWide := base.ordered _ portMem
    have leftWide := base.ordered _ kept.1
    have rightWide := base.ordered _ kept.2
    rcases slotsFit.bands k different samePage with ⟨hinge, kind, path⟩ | ⟨hinge, kind, path⟩ |
      ⟨awayL, awayR, sep⟩
    · have inner := rise path portMem portLow
      cases a <;> cases b <;>
        simp only [link, kind, Junction.switchWalls, Bool.xor_false, hinge, BetweenInnerSlot, BetweenSlot,
          BetweenWalls, coordinateInterval, InsideTunnel, Bool.false_eq_true, ite_false, ite_true]
          at inner insidePort ⊢ <;> omega
    · have inner := rise path portMem portLow
      cases a <;> cases b <;>
        simp only [link, kind, Junction.switchWalls, Bool.xor_false, hinge, BetweenInnerSlot, BetweenSlot,
          BetweenWalls, coordinateInterval, InsideTunnel, Bool.false_eq_true, ite_false, ite_true]
          at inner insidePort ⊢ <;> omega
    · refine iff_of_false ?_ (sep.elim (portExposed portMem kept)
        (geometricPortExposed portMem portNotRoof kept awayL awayR) a b)
      rcases slotsFit.roofLinks k different samePage awayL awayR with ⟨reachL, reachR⟩ |
        ⟨j, jOld, incident, page, free⟩
      · have left := reachesInside _ kept.1 awayL reachL
        have right := reachesInside _ kept.2 awayR reachR
        cases a <;> cases b <;> cases ray : (w.get k).switchWalls <;>
          simp only [link, ray, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
            BetweenInnerSlot, BetweenSlot, coordinateInterval, InsideTunnel, Bool.false_eq_true,
            ite_false, ite_true] at left right ⊢ <;> omega
      · let e := link w.get k b
        have leftNe : base.coord e.1 ≠ base.coord (a,g) :=
          fun eq => awayL (congrArg Prod.snd (base.distinct kept.1 gm eq))
        have rightNe : base.coord e.2 ≠ base.coord (a,g) :=
          fun eq => awayR (congrArg Prod.snd (base.distinct kept.2 gm eq))
        have exposed := roofExposed jOld kept incident page awayL awayR free a b
        change ¬ BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (a,g)) at exposed
        change ¬ BetweenInnerSlot (base.coord e.1) (base.coord e.2) (base.coord (a,g)) a
        cases a <;> simp only [BetweenInnerSlot, BetweenSlot, BetweenWalls, Bool.false_eq_true,
          ite_false, ite_true] at exposed ⊢ <;> omega
  obtain ⟨lo, hi, slots, floor, ceiling⟩ :
      ∃ lo hi, InsertionSlots base q required lo hi ∧ base.coord (false,g) < lo ∧ hi ≤ base.coord (true,g) := by
    rcases placement with slotsFit | ⟨portReaches, contacts⟩ | ⟨anchor, fit⟩
    · exact ⟨_, _, insideSlots slotsFit, Nat.lt_succ_self _, le_rfl⟩
    · have inside := reachesInside _ portMem portNotRoof portReaches
      refine ⟨base.coord (false,turn.castSucc), base.coord (true,turn.castSucc) + 1, ?_,
        inside.1, Nat.succ_le_of_lt inside.2⟩
      apply InsertionSlots.around_anchor base portMem (fun j inc => Or.inl (by rw [onlyIncident j inc, atPort]))
      · intro j k inc kept page a b
        rw [onlyIncident j inc] at page ⊢
        rw [atPort]
        have ne : k ≠ turn := fun eq => (keep _).mp kept.2 (congrArg (fun i : Fin w.length => i.succ) eq)
        obtain ⟨left, _, right, _⟩ := separated_cuts ne page.symm
        exact betweenOuterSlot_iff_of_ne a
          (fun eq => left (congrArg Prod.snd (base.distinct kept.1 portMem eq)))
          (fun eq => right (congrArg Prod.snd (base.distinct kept.2 portMem eq)))
      · intro i im
        by_cases atPort : i = turn.castSucc
        · exact Or.inl atPort
        exact Or.inr (rise (contacts i (Finset.ne_of_mem_erase im) ((keep _).mp (requiredMem im)) atPort
          (mem_highestGapContacts.mp (Finset.mem_of_mem_erase im)).2) portMem portLow)
    · obtain ⟨notRoof, notTip, reaches⟩ := fit.belowRoof
      have anchorMem : anchor ∈ cols := (keep _).mpr notTip
      have anchorLow := (lower anchor notRoof notTip).le
      have inside := reachesInside _ anchorMem notRoof reaches
      refine ⟨base.coord (false,anchor), base.coord (true,anchor) + 1, ?_,
        inside.1, Nat.succ_le_of_lt inside.2⟩
      apply InsertionSlots.around_anchor base anchorMem
        (fun j inc => by
          rw [onlyIncident j inc, atPort]
          exact Or.inr (rise fit.port anchorMem anchorLow))
      · intro j k inc kept page a b
        rw [onlyIncident j inc] at page ⊢
        rw [atPort]
        have kOld : k ≠ turn := fun eq => (keep _).mp kept.2 (congrArg (fun i : Fin w.length => i.succ) eq)
        rcases fit.links k kOld page.symm with ⟨incident, aligned⟩ | ⟨awayL, awayR, agree⟩
        · let roofPort := portColumn g k
          have top (p : Gap w) (ne : p ≠ g) : h (gapRun w p) < h (gapRun w g) := by
            by_cases same : p = q
            · exact same ▸ high
            · exact (lower p ne same).trans high
          obtain ⟨west, east⟩ := highest_column_incident_turns order top
          let e := link w.get k b
          have roofLink : (e.1 = (b,g) ∧ e.2 = (b,roofPort)) ∨
              (e.1 = (b,roofPort) ∧ e.2 = (b,g)) := by
            rcases incident with atL | atR
            · have kind := east k atL.symm
              exact Or.inl (by simp only [e, link, kind, Junction.switchWalls, Bool.xor_false,
                roofPort, portColumn, atL, ite_true, and_self])
            · have ne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
              have kind := west k atR.symm
              exact Or.inr (by simp only [e, link, kind, Junction.switchWalls, Bool.xor_false,
                roofPort, portColumn, atR, ne, ite_false, and_self])
          have roofPortMem : roofPort ∈ cols := by
            unfold roofPort portColumn
            split
            · exact kept.2
            · exact kept.1
          have roofPortOld : roofPort ≠ g := by
            unfold roofPort portColumn
            split
            · next same => exact fun eq => (Fin.castSucc_lt_succ (i := k)).ne (same.trans eq.symm)
            · assumption
          have roofPortLow := (lower _ roofPortOld ((keep _).mp roofPortMem)).le
          have portInRoof : InsideTunnel (coordinateInterval base.coord roofPort)
              (coordinateInterval base.coord g) := by
            have step := base.step k kept
            rcases incident with atL | atR
            · have kind := east k atL.symm
              rw [kind] at step
              simpa only [TunnelStep, atL, roofPort, portColumn, ite_true] using step
            · have ne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
              have kind := west k atR.symm
              rw [kind] at step
              simpa only [TunnelStep, atR, ne, roofPort, portColumn, ite_false] using step
          have portInside := rise fit.port anchorMem anchorLow
          have portWidth := base.ordered _ portMem
          have roofPortWidth := base.ordered _ roofPortMem
          have anchorWidth := base.ordered _ anchorMem
          have bounds : InsideTunnel (coordinateInterval base.coord anchor) (coordinateInterval base.coord roofPort) ∨
              InsideTunnel (coordinateInterval base.coord roofPort) (coordinateInterval base.coord turn.castSucc) :=
            aligned.imp (fun path => rise path roofPortMem roofPortLow) (fun path => rise path portMem portLow)
          change BetweenOuterSlot (base.coord e.1) (base.coord e.2) (base.coord (a,anchor)) a ↔
            BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (a,turn.castSucc))
          rcases bounds with anchorInside | roofPortInside <;> rcases roofLink with ⟨l,r⟩ | ⟨l,r⟩ <;>
            rw [l,r] <;> cases a <;> cases b <;>
            simp only [InsideTunnel, coordinateInterval, BetweenOuterSlot, BetweenWalls,
              Bool.false_eq_true, ite_false, ite_true] at * <;> omega
        · let below := cols.erase g
          have retain {i : Gap w} (mem : i ∈ below) : i ∈ cols := Finset.mem_of_mem_erase mem
          let old : PartialWallOrder first w.get below :=
            ⟨base.coord, fun _ pm _ rm => base.distinct (retain pm) (retain rm),
              fun i im => base.ordered i (retain im),
              fun pm rm => base.laminar (retain pm) (retain rm),
              fun j kept => base.step j ⟨retain kept.1, retain kept.2⟩,
              fun j k jm km => base.links j k ⟨retain jm.1, retain jm.2⟩ ⟨retain km.1, retain km.2⟩⟩
          have nest {i j : Gap w} (path : Rising x h i j) (mem : j ∈ below) :
              InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j) :=
            rise path (retain mem) (lower j (Finset.ne_of_mem_erase mem) ((keep _).mp (retain mem))).le
          exact GapLinkRegionAgreement.compare_around_anchor old (@nest)
            (Finset.mem_erase.mpr ⟨notRoof,anchorMem⟩) (Finset.mem_erase.mpr ⟨portNotRoof,portMem⟩)
            fit.port ⟨Finset.mem_erase.mpr ⟨awayL,kept.1⟩, Finset.mem_erase.mpr ⟨awayR,kept.2⟩⟩
            (fun im => geometricPortExposed (retain im) (Finset.ne_of_mem_erase im) kept awayL awayR)
            agree a b
      · intro i im
        exact (fit.covers i (Finset.ne_of_mem_erase im) ((keep _).mp (requiredMem im))
          (mem_highestGapContacts.mp (Finset.mem_of_mem_erase im)).2).imp id
          (fun path => rise path anchorMem anchorLow)
  have absent : q ∉ cols := by simp [cols]
  let out := insertTunnel base absent turns slots
  have compares := insertTunnel_preserves base absent turns slots requiredMem
  obtain ⟨layout, cmp⟩ := out.complete full
  have ranks (a b : Wall w.length) : layout.wallRank a < layout.wallRank b ↔ out.coord a < out.coord b :=
    cmp (full a.2) (full b.2)
  have roof : InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank g) := by
    refine ⟨(ranks (false,g) (false,q)).mpr ?_, (ranks (true,q) (true,g)).mpr ?_⟩
    · change insertCoord base.coord q _ _ (false,g) < insertCoord base.coord q _ _ (false,q)
      simp [insertCoord, (keep _).mp gm]
      omega
    · change insertCoord base.coord q _ _ (true,q) < insertCoord base.coord q _ _ (true,g)
      simpa [insertCoord, (keep _).mp gm] using ceiling
  refine ⟨layout, fun a b lt ov => ?_⟩
  by_cases atA : a = q
  · rw [atA] at lt ⊢
    by_cases atB : b = g
    · rw [atB]
      exact roof
    · have bNe : b ≠ q := fun eq => (Nat.lt_irrefl _) (eq ▸ lt)
      exact ((lower b atB bNe).not_gt lt).elim
  by_cases atB : b = q
  · rw [atB] at lt ov ⊢
    have notRoof : a ≠ g := fun eq => high.not_gt (eq ▸ lt)
    have mem : a ∈ required := Finset.mem_erase.mpr
      ⟨notRoof, mem_highestGapContacts.mpr ⟨atA, ov⟩⟩
    have inside := compares.2 a mem
    exact ⟨(ranks (false,q) (false,a)).mpr inside.1, (ranks (true,a) (true,q)).mpr inside.2⟩
  have aMem := (keep _).mpr atA
  have bMem := (keep _).mpr atB
  have under := nested _ aMem _ bMem lt ov
  exact ⟨(ranks (false,b) (false,a)).mpr ((compares.1 bMem aMem).mpr under.1),
    (ranks (true,a) (true,b)).mpr ((compares.1 aMem bMem).mpr under.2)⟩

/-- A nonadjacent second-highest gap cannot straddle either turn of
an interior highest gap. If the gaps overlap, the higher span
contains the lower one. -/
theorem second_highest_span_inside_of_overlap
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g q : Gap w}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (interior : 0 < g.val ∧ g.val < w.length)
    (notAdjacent : q.val + 1 ≠ g.val ∧ g.val + 1 ≠ q.val)
    (high : h (gapRun w q) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ q → h (gapRun w i) < h (gapRun w q))
    (overlap : GapOverlap x g q) :
    x (gapLeft w g) ≤ x (gapLeft w q) ∧ x (gapRight w q) ≤ x (gapRight w g) := by
  have highest (p : Gap w) (ne : p ≠ g) : h (gapRun w p) < h (gapRun w g) := by
    by_cases same : p = q
    · exact same ▸ high
    · exact (lower p ne same).trans high
  obtain ⟨west, east⟩ := highest_column_incident_turns order highest
  have clear := (simpleCenterline_drawWord_iff_of_order order inj stations).mp
    (geometryValid_of_check checked).1
  let before : Fin w.length := ⟨g.val - 1, by omega⟩
  let after : Fin w.length := ⟨g.val, interior.2⟩
  have beforeAt : before.succ = g := Fin.ext (by simp only [before, Fin.val_succ]; omega)
  have afterAt : after.castSucc = g := rfl
  have beforeLow : h (gapRun w before.castSucc) < h (gapRun w q) := by
    apply lower
    · intro eq
      have vals := congrArg Fin.val eq
      simp only [Fin.val_castSucc, before] at vals
      omega
    · intro eq
      have vals := congrArg Fin.val eq
      simp only [Fin.val_castSucc, before] at vals
      omega
  have afterLow : h (gapRun w after.succ) < h (gapRun w q) := by
    apply lower
    · intro eq
      have vals := congrArg Fin.val eq
      simp only [Fin.val_succ, after] at vals
      omega
    · intro eq
      exact notAdjacent.2 (congrArg Fin.val eq)
  have beforeStation : markerPoint before = g.castSucc :=
    congrArg Fin.castSucc beforeAt
  have afterStation : markerPoint after = g.succ :=
    congrArg Fin.succ afterAt
  have notBefore : ¬ InGap x g.castSucc q := by
    intro pass
    have outside := height_outside_turn_of_through order inj stations clear
      (by rw [west before beforeAt]; rfl) (beforeStation.symm ▸ pass)
    rw [beforeAt] at outside
    exact outside.elim (fun h => high.not_gt h.2) (fun h => beforeLow.not_gt h.1)
  have notAfter : ¬ InGap x g.succ q := by
    intro pass
    have outside := height_outside_turn_of_through order inj stations clear
      (by rw [east after afterAt]; rfl) (afterStation.symm ▸ pass)
    rw [afterAt] at outside
    exact outside.elim (fun h => high.not_gt h.1) (fun h => afterLow.not_gt h.2)
  unfold GapOverlap at overlap
  have left : ¬ InGap x (gapLeft w g) q := by
    cases dir : goingRight w g.val
    · simpa only [gapLeft, dir, Bool.false_eq_true, ite_false] using notAfter
    · simpa only [gapLeft, dir, ite_true] using notBefore
  have right : ¬ InGap x (gapRight w g) q := by
    cases dir : goingRight w g.val
    · simpa only [gapRight, dir, Bool.false_eq_true, ite_false] using notBefore
    · simpa only [gapRight, dir, ite_true] using notAfter
  unfold InGap at left right
  omega

/-- The second-highest tunnel ends at a west turn. Its deletion leaves
a checked drawing, and the retained highest gap contains the wall
slots needed to restore the deleted tunnel. -/
def TerminalBeneathCeiling {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  ∃ (turn : Fin w.length) (pre : List Run) (tip : Run),
    turn.succ = q ∧ q = Fin.last w.length ∧
    drawWord x h = pre ++ [tip] ∧ pre ≠ [] ∧ tip.marks = [] ∧
    w = word pre ++ [Junction.west] ∧ turn.castSucc ≠ g ∧
    check pre = true ∧
    (∀ {a b}, IsStation w a → x a = x b → a = b) ∧
    TerminalCeilingPlacement x h g turn

theorem TerminalBeneathCeiling.exists_layout {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g q : Gap w}
    (shape : TerminalBeneathCeiling x h g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (high : h (gapRun w q) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ q → h (gapRun w i) < h (gapRun w q))
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨turn, pre, tip, rfl, final, drawn, _, _, read, port, prefixChecked, stations, fits⟩ := shape
  exact exists_layout_of_terminal_beneath_ceiling order inj (fun {_ _} => stations) checked final high lower drawn
    prefixChecked read port fits smaller first

/-- Some point of the higher gap is outside the spans of all runs
that remain below it after the lower ceiling is pruned. -/
def GapUncoveredAfterRemovingCeiling {w : List Junction} (x : WordPoint w → Nat) (g q : Gap w) : Prop :=
  ∃ p : WordPoint w, x (gapLeft w g) ≤ x p ∧ x p < x (gapRight w g) ∧
    ∀ k : Gap w, k ≠ g → k ≠ q → ¬ (x (runLeftPoint k).val ≤ x p ∧ x p < x (runRightPoint k).val)

/-- A second-highest final run can be deleted below an interior
highest gap, or when the highest gap is uncovered after pruning. -/
theorem exists_checked_final_prefix_below_highest {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (roof : (0 < g.val ∧ g.val < w.length) ∨ GapUncoveredAfterRemovingCeiling x g turn.succ)
    (terminal : turn.succ = Fin.last w.length) (port : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ)) :
    ∃ (pre : List Run) (tip : Run), drawWord x h = pre ++ [tip] ∧ pre ≠ [] ∧
      tip.marks = [] ∧ w = word pre ++ [Junction.west] ∧ check pre = true := by
  let q := turn.succ
  let cap := (gapSegment order inj g).run
  have notAdjacent : q.val + 1 ≠ g.val ∧ g.val + 1 ≠ q.val := by
    have index := congrArg Fin.val terminal
    simp only [Fin.val_succ, Fin.val_last] at index
    change turn.val + 1 + 1 ≠ g.val ∧ g.val + 1 ≠ turn.val + 1
    exact ⟨by omega, fun eq => port (Fin.ext (by simp only [Fin.val_castSucc]; omega))⟩
  have aloneQ (i : Gap w) (same : gapRun w i = gapRun w q) : i = q := by
    by_contra ne
    have heightEq := congrArg h same
    by_cases sameG : i = g
    · rw [sameG] at heightEq
      exact high.ne heightEq.symm
    · exact (lower i sameG ne).ne heightEq
  have aloneG (i : Gap w) (same : gapRun w i = gapRun w g) : i = g := by
    by_contra ne
    have heightEq := congrArg h same
    by_cases sameQ : i = q
    · rw [sameQ] at heightEq
      exact high.ne heightEq
    · exact ((lower i ne sameQ).trans high).ne heightEq
  have emptyQ := gapSegment_unmarked_of_unique_gap order inj checked aloneQ
  have emptyG := gapSegment_unmarked_of_unique_gap order inj checked aloneG
  obtain ⟨pre, tip, drawn, tipEq⟩ := final_run_of_unmarked_gap order inj checked (terminal ▸ emptyQ)
  rw [← terminal] at tipEq
  have emptyTip : tip.marks = [] := tipEq ▸ emptyQ
  have qLevel : tip.height = h (gapRun w q) := tipEq ▸ gapSegment_height order inj q
  have gLevel : cap.height = h (gapRun w g) := gapSegment_height order inj g
  have capMem : cap ∈ pre := by
    have mem : cap ∈ pre ++ [tip] := Eq.mp (congrArg (fun runs : List Run => cap ∈ runs) drawn)
      (gapSegment order inj g).runMem
    rcases List.mem_append.mp mem with kept | removed
    · exact kept
    · have eq : cap = tip := List.mem_singleton.mp removed
      exact (high.ne (qLevel.symm.trans ((congrArg Run.height eq).symm.trans gLevel))).elim
  have notEmpty := List.ne_nil_of_mem capMem
  have capBounds : cap.left = x (gapLeft w g) ∧ cap.right = x (gapRight w g) :=
    ⟨(unmarked_gap_run_endpoints order inj checked emptyG).1.1.symm,
      (unmarked_gap_run_endpoints order inj checked emptyG).1.2.symm⟩
  have tipBounds : tip.left = x (gapLeft w q) ∧ tip.right = x (gapRight w q) := by
    obtain ⟨edges, _, _⟩ := unmarked_gap_run_endpoints order inj checked emptyQ
    rw [tipEq] at edges
    exact ⟨edges.1.symm, edges.2.symm⟩
  have capGap : cap.segments = [(cap.left, cap.right)] := by
    have blank : cap.marks = [] := emptyG
    simp only [Run.segments, Run.forward, Run.points, blank, List.map_nil, Run.left, Run.right,
      Nat.min_def, Nat.max_def]
    split <;> simp_all <;> omega
  have onlyUpper (s : Run) (mem : s ∈ pre) (above : tip.height < s.height) : s = cap := by
    have member : s ∈ drawWord x h := drawn.symm ▸ List.mem_append_left _ mem
    obtain ⟨i, level, _, _⟩ := drawWord_run_span_of_gaps order.gaps member
    have atG : i = g := by
      by_contra ne
      have notQ : i ≠ q := fun eq => above.ne (qLevel.trans ((congrArg (h ∘ gapRun w) eq).symm.trans level.symm))
      exact above.not_gt (level.trans_lt ((lower i ne notQ).trans_eq qLevel.symm))
    apply drawWord_run_eq_of_height inj member (gapSegment order inj g).runMem
    rw [level, atG, gLevel]
  have prefixChecked : check pre = true := by
    rcases roof with interior | uncovered
    · by_cases overlap : GapOverlap x g q
      · have spans := second_highest_span_inside_of_overlap order inj (fun {_ _} => stations)
          checked interior notAdjacent high lower overlap
        exact check_prefix_of_unmarked_terminal_beneath_only_ceiling
          (drawn ▸ checked) emptyTip capMem (by rwa [qLevel, gLevel]) capGap
          (by rwa [capBounds.1, capBounds.2, tipBounds.1, tipBounds.2]) onlyUpper
      · apply check_prefix_of_unmarked_terminal_separate_from_upper_runs (drawn ▸ checked) notEmpty emptyTip
        intro t mem above
        have eq := onlyUpper t mem above
        subst t
        rw [tipBounds.1, tipBounds.2, capBounds.1, capBounds.2]
        unfold GapOverlap at overlap
        omega
    · apply check_prefix_of_unconstrained_upper_runs (drawn ▸ checked) notEmpty emptyTip
      intro t mem above a b segment
      obtain rfl := (onlyUpper t mem above).symm
      rw [capGap] at segment
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp segment)
      apply Bool.eq_false_iff.mpr
      intro covered
      obtain ⟨point, left, right, absent⟩ := uncovered
      obtain ⟨u, old, low, before, after⟩ := (constrained_iff _ _ _ _).mp covered (x point)
        (capBounds.1.trans_le left) (right.trans_eq capBounds.2.symm)
      obtain ⟨k, level, lo, hi⟩ := drawWord_run_span_of_gaps order.gaps
        (drawn.symm ▸ List.mem_append_left [tip] old)
      have notG : k ≠ g := fun eq => low.ne (level.trans (eq ▸ gLevel.symm))
      have notQ : k ≠ q := by
        intro eq
        have heights := heights_nodup_of_check (drawn ▸ checked)
        rw [List.map_append, List.nodup_append] at heights
        exact heights.2.2 _ (List.mem_map_of_mem old) _ (by simp) (level.trans (eq ▸ qLevel.symm))
      exact absent k notG notQ ⟨lo ▸ before, hi ▸ after⟩
  have rising : h (gapRun w turn.castSucc) < h (gapRun w turn.succ) := by
    refine lower _ port (fun eq => Nat.succ_ne_self turn.val (congrArg Fin.val eq).symm)
  have west : w.get turn = .west := by
    have notRay : ¬ (w.get turn).switchWalls = true :=
      fun ray => rising.ne (congrArg h (ray_same_run turn ray))
    cases letter : w.get turn with
    | north => exact (notRay (by rw [letter]; rfl)).elim
    | south => exact (notRay (by rw [letter]; rfl)).elim
    | east => exact (rising.not_gt (order.east turn letter)).elim
    | west => rfl
  let tag := if tip.height < (pre.getLast notEmpty).height then Junction.east else .west
  have rawRead : w = word pre ++ [tag] := by
    have snoc := word_snoc_unmarked pre.dropLast (pre.getLast notEmpty) tip emptyTip
    rw [List.dropLast_append_getLast notEmpty] at snoc
    exact (word_drawWord_of_order order).symm.trans ((congrArg word drawn).trans snoc)
  have index : turn.val = (word pre).length := by
    have endIndex := congrArg Fin.val terminal
    have length := congrArg List.length rawRead
    simp only [Fin.val_succ, Fin.val_last, List.length_append, List.length_singleton] at endIndex length
    omega
  have readsTag : w.get turn = tag := by
    change w[turn.val] = tag
    simp [List.getElem_of_eq rawRead, List.getElem_append_right, index]
  exact ⟨pre, tip, drawn, notEmpty, emptyTip, by rwa [← readsTag, west] at rawRead, prefixChecked⟩

/-- When the highest gap is interior, its connectors prevent a nonadjacent
overlapping final run from extending past either end of that gap. -/
theorem exists_checked_final_prefix_of_interior_highest {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (interior : 0 < g.val ∧ g.val < w.length)
    (terminal : turn.succ = Fin.last w.length) (port : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ)) :
    ∃ (pre : List Run) (tip : Run), drawWord x h = pre ++ [tip] ∧ pre ≠ [] ∧
      tip.marks = [] ∧ w = word pre ++ [Junction.west] ∧ check pre = true :=
  exists_checked_final_prefix_below_highest order inj (fun {_ _} => stations) checked
    (Or.inl interior) terminal port high lower

/-- Pruning the second-highest final run leaves an order that can also
be restricted away from the interior roof. -/
theorem exists_lower_order_of_final_lower_ceiling {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g c : Gap w}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (final : c = Fin.last w.length) (interior : 0 < g.val) (away : g.val + 1 < w.length)
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) : HasLowerOrderBelowCeilings first x h g c := by
  let turn : Fin w.length := ⟨w.length - 1, by omega⟩
  have terminal : turn.succ = c := by
    apply Fin.ext
    simp only [final, Fin.val_last, Fin.val_succ, turn]
    omega
  have port : turn.castSucc ≠ g := by
    intro eq
    have vals := congrArg Fin.val eq
    simp only [Fin.val_castSucc, turn] at vals
    omega
  obtain ⟨pre, tip, drawn, _, _, read, valid⟩ :=
    exists_checked_final_prefix_of_interior_highest order inj (fun {_ _} => stations) checked
      ⟨interior, by omega⟩ (terminal.trans final) port (terminal.symm ▸ low)
      (fun p pg pt => terminal.symm ▸ below p pg (terminal ▸ pt))
  exact exists_lower_order_of_checked_terminal_prefix order inj checked final drawn valid read smaller first

/-- The two ceilings are nonadjacent and one is terminal. When both
are terminal, either direction can prune the higher one. -/
def SeparatedTerminalCeilings {w : List Junction} (g c : Gap w) : Prop :=
  ((g = Fin.last w.length ∧ c.val + 1 < w.length) ∨
    (c = Fin.last w.length ∧ 0 < g.val ∧ g.val + 1 < w.length)) ∨
  ((g = 0 ∧ 1 < c.val) ∨ (c = 0 ∧ 1 < g.val ∧ g.val < w.length))

theorem SeparatedTerminalCeilings.separate {w : List Junction} {g c : Gap w}
    (ends : SeparatedTerminalCeilings g c) (j : Fin w.length) :
    ¬ (j.castSucc = g ∧ j.succ = c) ∧ ¬ (j.castSucc = c ∧ j.succ = g) := by
  have apart : g.val + 1 ≠ c.val ∧ c.val + 1 ≠ g.val := by
    rcases ends with (⟨rfl, away⟩ | ⟨rfl, _, away⟩) | (⟨rfl, away⟩ | ⟨rfl, away, _⟩) <;>
      simp only [Fin.val_last, Fin.val_zero] at * <;> omega
  exact ⟨fun ⟨left,right⟩ => apart.1 (by rw [← left, ← right]; rfl),
    fun ⟨left,right⟩ => apart.2 (by rw [← left, ← right]; rfl)⟩

private theorem exists_lower_order_below_final_ceilings {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g c : Gap w}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (final : (g = Fin.last w.length ∧ c.val + 1 < w.length) ∨
      (c = Fin.last w.length ∧ 0 < g.val ∧ g.val + 1 < w.length))
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) : HasLowerOrderBelowCeilings first x h g c := by
  rcases final with ⟨atEnd, away⟩ | ⟨atEnd, interior, away⟩
  · have top (p : Gap w) (pg : p ≠ g) : h (gapRun w p) < h (gapRun w g) := by
      by_cases pc : p = c
      · exact pc ▸ low
      · exact (below p pg pc).trans low
    exact exists_lower_order_of_final_highest_ceiling order inj checked atEnd (by omega) top smaller first
  · exact exists_lower_order_of_final_lower_ceiling order inj
      (fun {_ _} => drawWord_stations_separate_of_check order checked) checked atEnd interior away low below smaller first

/-- For an initial ceiling, reverse the drawing to prune the last run,
then transport the lower order back before attaching the ceilings. -/
theorem SeparatedTerminalCeilings.exists_lower_order {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g c : Gap w}
    (ends : SeparatedTerminalCeilings g c)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (low : h (gapRun w c) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) : HasLowerOrderBelowCeilings first x h g c := by
  classical
  rcases ends with final | initial
  · exact exists_lower_order_below_final_ceilings order inj checked final low below smaller first
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, tip, bound, mirror, xs, hs, ord, inj', e, points, valid, _, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry order inj checked drawn
  let v := word (pre ++ [tip])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  have level (p : Gap w) : hs (gapRun v (e p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (gapData p).1
  have last : e 0 = Fin.last v.length := Fin.ext (by rw [index]; simp [length])
  have final : ((e g = Fin.last v.length ∧ (e c).val + 1 < v.length) ∨
      (e c = Fin.last v.length ∧ 0 < (e g).val ∧ (e g).val + 1 < v.length)) := by
    rcases initial with ⟨rfl, away⟩ | ⟨rfl, away, interior⟩
    · exact Or.inl ⟨last, by rw [index, length]; omega⟩
    · exact Or.inr ⟨last, by rw [index]; omega, by rw [index, length]; omega⟩
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨back, nested⟩ := exists_lower_order_below_final_ceilings ord inj' valid final
    (by rwa [level, level]) (by
      intro p pg pc
      obtain ⟨i, rfl⟩ := e.surjective p
      rw [level, level]
      exact below i (pg ∘ congrArg e) (pc ∘ congrArg e))
    (fun u lt => smaller u (lt.trans_eq size)) (tunnelPhase first w.get (Fin.last w.length))
  let cols := (Finset.univ.erase g).erase c
  let backCols := (Finset.univ.erase (e g)).erase (e c)
  let reverse := reverseIndex (congrArg (· + 1) length)
  have same (p : Gap w) : reverse p = e p := by
    apply Fin.ext
    simp [reverse, index]
  have letters (j : Fin w.length) : v.get (reverseIndex length j) = (w.get j).reverseTurn := by
    change v[(reverseIndex length j).val] = (w.get j).reverseTurn
    rw [List.getElem_of_eq (show v = reverseWord w from read)]
    simp only [reverseWord, List.get_eq_getElem, List.getElem_map, List.getElem_reverse]
    congr 2
    have := j.isLt
    simp only [reverseIndex_val]
    omega
  have keep (p : Gap w) : e p ∈ backCols ↔ p ∈ cols := by
    simp [backCols, cols, e.injective.ne_iff]
  have image : cols.map reverse.toEmbedding = backCols := by
    ext p
    obtain ⟨i, rfl⟩ := reverse.surjective p
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, same, keep]
  obtain ⟨out, coords, _⟩ := PartialWallOrder.exists_of_reversed_read length letters image back
  have coord (p : Wall w.length) : out.coord p = back.coord (p.1, e p.2) := by
    exact (coords p).trans (congrArg (fun i => back.coord (p.1, i)) (same p.2))
  have overlaps := (reversed_gap_span_parity g e points bound mirror pointData gapData).2.2.2.2
  refine ⟨out, fun p pm q qm lt ov => ?_⟩
  have inside := nested (e p) ((keep p).mpr pm) (e q) ((keep q).mpr qm)
    (by rwa [level, level]) ((overlaps p q).1.mpr ov)
  simpa only [InsideTunnel, coordinateInterval, coord] using inside

/-- The second-highest terminal run gives a shorter accepted word without
requiring a wall order for the original drawing. -/
theorem prunableLastTurn_of_interior_highest {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (interior : 0 < g.val ∧ g.val < w.length)
    (terminal : turn.succ = Fin.last w.length) (port : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ)) :
    PrunableLastTurn w := by
  obtain ⟨pre, tip, drawn, nonempty, blank, _, prefixChecked⟩ :=
    exists_checked_final_prefix_of_interior_highest order inj (fun {_ _} => stations)
      checked interior terminal port high lower
  exact ⟨pre, tip, nonempty, blank, drawn ▸ word_drawWord_of_order order, drawn ▸ checked,
    Or.inr (Or.inr (Or.inr prefixChecked))⟩

theorem TerminalBeneathCeiling.of_nonadjacent_highest {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (roof : (0 < g.val ∧ g.val < w.length) ∨ GapUncoveredAfterRemovingCeiling x g turn.succ)
    (terminal : turn.succ = Fin.last w.length) (port : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (fits : TerminalCeilingPlacement x h g turn) :
    TerminalBeneathCeiling x h g turn.succ := by
  obtain ⟨pre, tip, drawn, nonempty, blank, read, prefixChecked⟩ :=
    exists_checked_final_prefix_below_highest order inj (fun {_ _} => stations)
      checked roof terminal port high lower
  exact ⟨turn, pre, tip, rfl, terminal, drawn, nonempty, blank, read, port, prefixChecked,
    fun {_ _} => stations, fits⟩

/-- The two ceiling spans supply a checked prefix for the inner
slot construction, including when the retained roof stays covered. -/
theorem TerminalBeneathCeiling.of_interior_highest_of_placement {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (interior : 0 < g.val ∧ g.val < w.length)
    (terminal : turn.succ = Fin.last w.length) (port : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (fits : TerminalCeilingPlacement x h g turn) :
    TerminalBeneathCeiling x h g turn.succ :=
  .of_nonadjacent_highest order inj (fun {_ _} => stations) checked (Or.inl interior) terminal port high lower fits

theorem TerminalBeneathCeiling.of_interior_highest_of_slots {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (interior : 0 < g.val ∧ g.val < w.length)
    (terminal : turn.succ = Fin.last w.length) (port : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (fits : NestedCeilingSlots x h g turn) :
    TerminalBeneathCeiling x h g turn.succ :=
  .of_interior_highest_of_placement order inj (fun {_ _} => stations) checked interior terminal port high lower
    (Or.inl fits)

theorem TerminalBeneathCeiling.of_interior_highest {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
    (checked : check (drawWord x h) = true)
    (interior : 0 < g.val ∧ g.val < w.length)
    (terminal : turn.succ = Fin.last w.length) (port : turn.castSucc ≠ g)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    (reaches : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → ReachesRetainedCeiling x h g turn.succ i)
    (bands : NestedCeilingClearPorts x h g turn) :
    TerminalBeneathCeiling x h g turn.succ :=
  .of_interior_highest_of_slots order inj (fun {_ _} => stations) checked interior terminal port high lower
    (.of_reaches terminal reaches bands)

/-- The same interior-slot certificate can be read from the initial end
by reversing columns, which preserves levels and overlap obligations. -/
def ReversedTerminalBeneathCeiling {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  ∃ (v : List Junction) (xs : WordPoint v → Nat) (hs : RunIndex v → Nat) (e : Gap w ≃ Gap v),
    v = reverseWord w ∧
    (∀ i : Gap w, (e i).val = w.length - i.val) ∧
    (∀ i : Gap w, hs (gapRun v (e i)) = h (gapRun w i)) ∧
    (∀ i j : Gap w, GapOverlap x i j → GapOverlap xs (e i) (e j)) ∧
    WordDrawingOrder xs hs ∧ Function.Injective hs ∧ check (drawWord xs hs) = true ∧
    TerminalBeneathCeiling xs hs (e g) (e q)

theorem ReversedTerminalBeneathCeiling.exists_layout {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g q : Gap w}
    (shape : ReversedTerminalBeneathCeiling x h g q)
    (high : h (gapRun w q) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ q → h (gapRun w i) < h (gapRun w q))
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨v,xs,hs,e,read,index,levels,overlaps,order,inj,checked,inside⟩ := shape
  have size : drawingSize v = drawingSize w := by
    rw [read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nested⟩ := inside.exists_layout order inj checked
    (by rwa [levels, levels]) (by
      intro p oldG oldQ
      obtain ⟨i, rfl⟩ := e.surjective p
      rw [levels, levels]
      exact lower i (oldG ∘ congrArg e) (oldQ ∘ congrArg e)) (fun u lt => smaller u (lt.trans_eq size)) first
  exact exists_layout_of_reversed_nesting read e index levels overlaps layout nested first

end MapFolding.ComponentAssembly
