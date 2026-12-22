import MapFolding.FinalCeilingOrders
import MapFolding.TerminalPruning
import MapFolding.WordIntervalOrders

/-! Restore a terminal ceiling inside an enclosing retained tunnel. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly TunnelInsertion

/-- A checked prefix inherits the indexed overlap conditions of the full
drawing when all deleted gaps are beyond the retained interval. -/
private theorem exists_order_of_checked_terminal_prefix {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    {pre : List Run} {r : Run}
    (drawn : drawWord x h = pre ++ [r]) (prefixValid : check pre = true)
    (read : w = word pre ++ [.west])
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

/-- The port lies in one side of a retained ray and both ends of the
other link lie in the opposite side. -/
def PortSeparatedFromLink {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (port : Gap w) (k : Fin w.length) : Prop :=
  ∃ (r : Fin w.length) (side : Bool), (w.get r).switchWalls = true ∧
    (port = rayEnd r side ∨ Rising x h port (rayEnd r side)) ∧
    (k.castSucc = rayEnd r (!side) ∨ Rising x h k.castSucc (rayEnd r (!side))) ∧
    (k.succ = rayEnd r (!side) ∨ Rising x h k.succ (rayEnd r (!side)))

set_option maxHeartbeats 650000 in
/-- A terminal ceiling can be restored inside a retained highest gap
if both attaching walls use the matching slots just inside that gap. -/
private theorem exists_layout_of_terminal_beneath_ceiling {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w} {turn : Fin w.length}
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (terminal : turn.succ = Fin.last w.length)
    (high : h (gapRun w turn.succ) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → h (gapRun w i) < h (gapRun w turn.succ))
    {pre : List Run} {r : Run} (drawn : drawWord x h = pre ++ [r])
    (prefixValid : check pre = true) (read : w = word pre ++ [.west])
    (portNotRoof : turn.castSucc ≠ g)
    (overlaps : ∀ i : Gap w, i ≠ g → i ≠ turn.succ → GapOverlap x i g)
    (bands : ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
      (k.castSucc = g ∧ w.get k = .east ∧ Rising x h k.succ turn.castSucc) ∨
      (k.succ = g ∧ w.get k = .west ∧ Rising x h k.castSucc turn.castSucc) ∨
      (k.castSucc ≠ g ∧ k.succ ≠ g ∧ PortSeparatedFromLink x h turn.castSucc k))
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
  have all (i : Gap w) (im : i ∈ cols) (old : i ≠ g) :
      InsideTunnel (coordinateInterval base.coord i) (coordinateInterval base.coord g) :=
    nested i im g gm ((lower i old ((keep i).mp im)).trans high) (overlaps i old ((keep i).mp im))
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
  have portLow : h (gapRun w turn.castSucc) ≤ h (gapRun w q) :=
    (lower _ portNotRoof ((keep _).mp portMem)).le
  have portExposed {k : Fin w.length} (kept : RetainedCut cols k)
      (separate : PortSeparatedFromLink x h turn.castSucc k) (a b : Bool) :
      let e := link w.get k b
      ¬ TunnelWallOrder.BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (a,turn.castSucc)) := by
    obtain ⟨r, side, ray, portSide, left, right⟩ := separate
    have rOld : r ≠ turn := fun eq => by rw [eq, turnKind] at ray; contradiction
    have rKept : RetainedCut cols r := by
      constructor <;> apply (keep _).mpr <;> intro eq
      · have val := congrArg Fin.val eq
        change r.val = turn.val + 1 at val
        have := r.isLt
        omega
      · exact rOld (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))
    have rNoRoof : rayEnd r side ≠ g ∧ rayEnd r (!side) ≠ g := by
      have same := congrArg h (ray_same_run r ray)
      have different : r.castSucc ≠ r.succ := by
        intro eq
        have val := congrArg Fin.val eq
        change r.val = r.val + 1 at val
        omega
      have leftNotRoof : r.castSucc ≠ g := by
        intro eq
        have rightNotRoof : r.succ ≠ g := fun x => different (eq.trans x.symm)
        exact ((lower _ rightNotRoof ((keep _).mp rKept.2)).trans high).ne (by rw [eq] at same; exact same.symm)
      have rightNotRoof : r.succ ≠ g := by
        intro eq
        exact ((lower _ leftNotRoof ((keep _).mp rKept.1)).trans high).ne (by rwa [eq] at same)
      cases side
      · exact ⟨leftNotRoof,rightNotRoof⟩
      · exact ⟨rightNotRoof,leftNotRoof⟩
    have endMem (b : Bool) : rayEnd r b ∈ cols := by
      cases b
      · exact rKept.1
      · exact rKept.2
    have fits {i j : Gap w} (jm : j ∈ cols) (low : j ≠ g)
        (rel : i = j ∨ Rising x h i j) :
        base.coord (false,j) ≤ base.coord (false,i) ∧ base.coord (true,i) ≤ base.coord (true,j) := by
      rcases rel with rfl | path
      · exact ⟨le_rfl,le_rfl⟩
      · have inside := rise path jm (lower j low ((keep j).mp jm)).le
        exact ⟨inside.1.le, inside.2.le⟩
    have p := fits (endMem side) rNoRoof.1 portSide
    have l := fits (endMem (!side)) rNoRoof.2 left
    have rr := fits (endMem (!side)) rNoRoof.2 right
    have step := base.step r rKept
    change TunnelStep (w.get r) (tunnelPhase first w.get r.castSucc)
      (coordinateInterval base.coord r.castSucc) (coordinateInterval base.coord r.succ) at step
    have apart : BelowTunnel (coordinateInterval base.coord r.castSucc) (coordinateInterval base.coord r.succ) ∨
        BelowTunnel (coordinateInterval base.coord r.succ) (coordinateInterval base.coord r.castSucc) := by
      cases kind : w.get r <;> cases phase : tunnelPhase first w.get r.castSucc <;>
        simp only [kind, phase, Junction.switchWalls, TunnelStep, Bool.false_eq_true, ite_false, ite_true] at ray step
      all_goals first | exact Or.inl step | exact Or.inr step
    have disjoint : BelowTunnel (coordinateInterval base.coord (rayEnd r side))
        (coordinateInterval base.coord (rayEnd r (!side))) ∨
        BelowTunnel (coordinateInterval base.coord (rayEnd r (!side)))
        (coordinateInterval base.coord (rayEnd r side)) := by
      cases side <;> simpa [rayEnd, or_comm] using apart
    have pWidth := base.ordered _ portMem
    have lWidth := base.ordered _ kept.1
    have rWidth := base.ordered _ kept.2
    cases a <;> cases b <;> cases rayK : (w.get k).switchWalls <;> rcases disjoint with disjoint | disjoint <;>
      simp only [link, rayK, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        coordinateInterval, BelowTunnel, TunnelWallOrder.BetweenWalls] at disjoint ⊢ <;> omega
  have full (i : Gap w) : i ∈ insert q cols := by
    by_cases eq : i = q
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert.mpr (Or.inr ((keep _).mpr eq))
  have turns : EnclosingTurns cols q w.get := by
    intro j inc
    rw [onlyIncident j inc, turnKind]
    simp [(keep _).mp portMem]
  obtain ⟨layout, cmp, roof, contains⟩ := exists_layout_inside_only_anchor base gm (by simp [q]) full turns
    all (fun j inc => by rw [onlyIncident j inc, atPort]; exact portNotRoof) (by
      intro j k inc kept side
      rw [onlyIncident j inc, atPort]
      have different : k ≠ turn := fun eq => (keep _).mp kept.2 (congrArg (fun i : Fin w.length => i.succ) eq)
      have shape := bands k different (by rwa [onlyIncident j inc, eq_comm] at side)
      rcases shape with ⟨hinge, kind, path⟩ | ⟨hinge, kind, path⟩ | ⟨awayL, awayR, sep⟩
      · exact Or.inl ⟨hinge, kind, rise path portMem portLow⟩
      · exact Or.inr (Or.inl ⟨hinge, kind, rise path portMem portLow⟩)
      · exact Or.inr (Or.inr ⟨awayL,awayR,portExposed kept sep⟩))
  refine ⟨layout, fun a b lt ov => ?_⟩
  by_cases atA : a = q
  · rw [atA] at lt ⊢
    by_cases atB : b = g
    · rw [atB]
      exact roof
    · have bNe : b ≠ q := fun eq => (Nat.lt_irrefl _) (eq ▸ lt)
      exact ((lower b atB bNe).not_gt lt).elim
  by_cases atB : b = q
  · rw [atB] at lt ⊢
    have notRoof : a ≠ g := fun eq => high.not_gt (eq ▸ lt)
    exact contains a ((keep _).mpr atA) notRoof
  have aMem := (keep _).mpr atA
  have bMem := (keep _).mpr atB
  have under := nested _ aMem _ bMem lt ov
  exact ⟨(cmp (false,b) (false,a) bMem aMem).mpr under.1, (cmp (true,a) (true,b) aMem bMem).mpr under.2⟩

/-- The second-highest tunnel ends at a west turn. The retained highest
gap overlaps every other retained gap, and any run whose balance can
change on deletion is unconstrained in the remaining drawing. -/
def TerminalBeneathCeiling {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  ∃ (turn : Fin w.length) (pre : List Run) (tip : Run),
    turn.succ = q ∧ q = Fin.last w.length ∧
    drawWord x h = pre ++ [tip] ∧ pre ≠ [] ∧ tip.marks = [] ∧
    w = word pre ++ [.west] ∧ turn.castSucc ≠ g ∧
    (∀ top ∈ pre, tip.height < top.height → ∀ a b, (a,b) ∈ top.segments → constrained pre top a b = false) ∧
    (∀ i : Gap w, i ≠ g → i ≠ q → GapOverlap x i g) ∧
    ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
      (k.castSucc = g ∧ w.get k = .east ∧ Rising x h k.succ turn.castSucc) ∨
      (k.succ = g ∧ w.get k = .west ∧ Rising x h k.castSucc turn.castSucc) ∨
      (k.castSucc ≠ g ∧ k.succ ≠ g ∧ PortSeparatedFromLink x h turn.castSucc k)

theorem TerminalBeneathCeiling.exists_layout {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g q : Gap w}
    (shape : TerminalBeneathCeiling x h g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (high : h (gapRun w q) < h (gapRun w g))
    (lower : ∀ i : Gap w, i ≠ g → i ≠ q → h (gapRun w i) < h (gapRun w q))
    (smaller : ∀ v, drawingSize v < drawingSize w → CompatibleDrawingOrders v) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨turn, pre, tip, rfl, final, drawn, nonempty, unmarked, read, port, free, overlaps, bands⟩ := shape
  exact exists_layout_of_terminal_beneath_ceiling order inj checked final high lower drawn
    (check_prefix_of_unconstrained_upper_runs (drawn ▸ checked) nonempty unmarked free)
    read port overlaps bands smaller first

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
