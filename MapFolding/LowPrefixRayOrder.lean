import MapFolding.LowPrefixSlice
import MapFolding.RaySeparatorInduction

/-! Obtain an exposed order for the columns retained before the last ray
of a checked clipped prefix. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion DiagramSeparator

private def gapRecords (runs : List Run) : List (Nat × Nat × Nat) :=
  (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))

private theorem gapRecords_at {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (p : Gap w) :
    (gapRecords (drawWord x h))[p.val]? = some (h (gapRun w p), x p.castSucc, x p.succ) := by
  rw [gapRecords, Segment.all_traversalData, drawWord_traversalData order, List.getElem?_map]
  have within : p.val < (List.finRange (w.length + 1)).length := by simpa using p.isLt
  rw [List.getElem?_eq_getElem within, show (List.finRange (w.length + 1))[p.val] = p from Fin.ext (by simp)]
  rfl

private theorem extrema {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (p : Gap w) :
    min (x p.castSucc) (x p.succ) = x (gapLeft w p) ∧
      max (x p.castSucc) (x p.succ) = x (gapRight w p) := by
  have width := order.gaps p
  cases dir : goingRight w p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at width ⊢
  · exact ⟨min_eq_right width.le, max_eq_left width.le⟩
  · exact ⟨min_eq_left width.le, max_eq_right width.le⟩

private theorem cast_partial_order_data {n : Nat} {first first' : Bool} {u v : Fin n → Junction}
    {columns : Finset (Column n)} (phase : first = first') (letters : u = v)
    (old : PartialWallOrder first' v columns) :
    let transported : PartialWallOrder first u columns := phase.symm ▸ letters.symm ▸ old
    transported.coord = old.coord ∧
      ∀ page wall, transported.Exposed page wall ↔ old.Exposed page wall := by
  cases phase
  cases letters
  exact ⟨rfl, fun _ _ => Iff.rfl⟩

/-- If a clip ends just beyond a ray and all preceding columns lie on
the other side, the separator induction supplies the order before that ray
with its two port walls exposed. The earlier gaps keep their original
endpoints and heights. -/
theorem exists_exposed_order_of_prefix_clipped_at_crossing
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {pre post : List Run} {r : Run} {lo line bound : Nat}
    (drawn : drawWord x h = pre ++ r :: post)
    (ordered : r.wellOrdered = true) (cross : r.left < line ∧ line < r.right)
    (bounded : lo ≤ r.left ∧ r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line)
    (valid : check (pre ++ [r.clipBefore lo line bound]) = true)
    {j : Fin w.length} (length : (word (pre ++ [r.clipBefore lo line bound])).length = j.val + 1)
    (ray : (w.get j).switchWalls = true)
    (beforeMark : ∀ p : Gap w, p ≤ j.castSucc →
      if line < x (markerPoint j) then x (markerPoint j) ≤ x (gapLeft w p)
      else x (gapRight w p) ≤ x (markerPoint j))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ out : PartialWallOrder first w.get (Finset.Iic j.castSucc),
      (∀ {p q}, p ≤ j.castSucc → q ≤ j.castSucc →
        GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ a, out.Exposed (j.val % 2) (a, j.castSucc) := by
  let shortRuns := pre ++ [r.clipBefore lo line bound]
  let v := word shortRuns
  let t := x (markerPoint j)
  have lengthV : v.length = j.val + 1 := length
  have concat : w = v ++ word (r.clipAfter lo line bound :: post) :=
    (word_drawWord_of_order order).symm.trans (by rw [drawn]; exact word_clip_at_crossing ordered cross bounded clear)
  have fits : v.length ≤ w.length := by rw [concat]; simp
  let interval : JunctionInterval w.length v.length := ⟨0, by simpa using fits⟩
  have gapIndex (p : Gap v) : (interval.gap p).val = p.val := by simp [interval, JunctionInterval.gap]
  have junctionIndex (k : Fin v.length) : (interval.junction k).val = k.val := by simp [interval, JunctionInterval.junction]
  have reads (k : Fin v.length) : w.get (interval.junction k) = v.get k := by
    have seen := congrArg (fun l : List Junction => l[k.val]?) concat
    rw [List.getElem?_append_left k.isLt, List.getElem?_eq_getElem k.isLt] at seen
    have atK : w[k.val]? = some (w.get (interval.junction k)) := by
      rw [← junctionIndex k, List.getElem?_eq_getElem (interval.junction k).isLt]
      rfl
    exact Option.some.inj (atK.symm.trans seen)
  have letters : interval.letters w.get = v.get := funext reads
  let k : Fin v.length := ⟨j.val, by rw [lengthV]; omega⟩
  have joinsAt : interval.junction k = j := Fin.ext (junctionIndex k)
  have lastGap : (Fin.last v.length) = k.succ := Fin.ext (by simpa [k] using lengthV)
  obtain ⟨ys, hs, ord, inj, stations, clipDraw⟩ := exists_indexed_drawing_of_check valid
  change drawWord ys hs = shortRuns at clipDraw
  have clipValid : check (drawWord ys hs) = true := clipDraw.symm ▸ valid
  obtain ⟨prefixData, suffixData, start, finish, raw, clip⟩ :=
    traversal_data_clip_at_crossing (pre := pre) (post := post) ordered cross bounded clear
  change gapRecords (pre ++ r :: post) = _ at raw
  change gapRecords shortRuns = _ at clip
  rw [← drawn] at raw
  rw [← clipDraw] at clip
  have count : prefixData.length = v.length := by
    have n := congrArg List.length clip
    change (gapRecords (drawWord ys hs)).length = _ at n
    rw [clipDraw] at n
    simp only [gapRecords, List.length_map, Segment.all_length
      (show shortRuns ≠ [] by simp [shortRuns]), List.length_append, List.length_singleton] at n
    exact Nat.add_right_cancel n.symm
  have completeGap (p : Gap v) (before : p.val < v.length) :
      hs (gapRun v p) = h (gapRun w (interval.gap p)) ∧
      ys p.castSucc = x (interval.gap p).castSucc ∧ ys p.succ = x (interval.gap p).succ := by
    have atClip := (gapRecords_at ord p).symm
    have atOld := gapRecords_at order (interval.gap p)
    rw [gapIndex, raw] at atOld
    rw [clip] at atClip
    have here : p.val < prefixData.length := count.symm ▸ before
    rw [List.getElem?_append_left here] at atClip atOld
    have data := Option.some.inj (atClip.trans atOld)
    exact ⟨congrArg Prod.fst data, congrArg (Prod.fst ∘ Prod.snd) data, congrArg (Prod.snd ∘ Prod.snd) data⟩
  have oldLast : (gapRecords (drawWord x h))[v.length]? =
      some (r.height, start, finish) := by rw [← count, raw]; simp
  have atTip := gapRecords_at order (interval.gap (Fin.last v.length))
  rw [gapIndex, Fin.val_last, oldLast] at atTip
  have lastRecord : (gapRecords (drawWord ys hs))[v.length]? = some (r.height, start, line) := by
    rw [← count, clip]
    simp
  have atLast := gapRecords_at ord (Fin.last v.length)
  rw [Fin.val_last, lastRecord] at atLast
  have oldStart : start = t := by
    have eq : start = x (interval.gap (Fin.last v.length)).castSucc :=
      congrArg (Prod.fst ∘ Prod.snd) (Option.some.inj atTip)
    have port : interval.gap (Fin.last v.length) = j.succ := Fin.ext ((gapIndex _).trans lengthV)
    have marker : j.succ.castSucc = markerPoint j := Fin.ext rfl
    rw [port, marker] at eq
    exact eq
  have tipStart : ys (markerPoint k) = t := by
    have eq : start = ys (Fin.last v.length).castSucc :=
      congrArg (Prod.fst ∘ Prod.snd) (Option.some.inj atLast)
    rw [lastGap] at eq
    exact eq.symm.trans oldStart
  have tipFinish : ys (Fin.last (v.length + 1)) = line :=
    (congrArg (Prod.snd ∘ Prod.snd) (Option.some.inj atLast)).symm
  have bounds (p : Gap v) (before : p.val < v.length) :
      ys (gapLeft v p) = x (gapLeft w (interval.gap p)) ∧
        ys (gapRight v p) = x (gapRight w (interval.gap p)) := by
    obtain ⟨_, startEq, finishEq⟩ := completeGap p before
    obtain ⟨l, r⟩ := extrema ord p
    obtain ⟨l', r'⟩ := extrema order (interval.gap p)
    rw [startEq, finishEq] at l r
    exact ⟨l.symm.trans l', r.symm.trans r'⟩
  have beforeJ (p : Gap v) (before : p.val < v.length) : interval.gap p ≤ j.castSucc := by
    change (interval.gap p).val ≤ j.val
    rw [gapIndex]
    exact Nat.le_of_lt_succ (before.trans_le lengthV.le)
  have front (p : Gap v) (before : p.val < v.length) :
      if line < t then t ≤ ys (gapLeft v p) else ys (gapRight v p) ≤ t := by
    rw [(bounds p before).1, (bounds p before).2]
    exact beforeMark _ (beforeJ p before)
  have tipEdges : ys (gapLeft v (Fin.last v.length)) = min t line ∧
      ys (gapRight v (Fin.last v.length)) = max t line := by
    have lo : (Fin.last v.length).castSucc = markerPoint k := by rw [lastGap]; rfl
    simpa only [lo, Fin.succ_last, tipStart, tipFinish] using
      And.intro (extrema ord (Fin.last v.length)).1.symm (extrema ord (Fin.last v.length)).2.symm
  have separator : DiagramSeparator ys t := ⟨ord.gaps, fun p => by
    by_cases before : p.val < v.length
    · have side := front p before
      by_cases rev : line < t
      · exact Or.inr (by simpa only [ite_eq_left rev] using side)
      · exact Or.inl (by simpa only [ite_eq_right rev] using side)
    · have eq : p = Fin.last v.length := Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ p.isLt) (Nat.le_of_not_gt before))
      by_cases rev : line < t
      · exact Or.inl (by rw [eq, tipEdges.2, max_eq_left rev.le])
      · exact Or.inr (by rw [eq, tipEdges.1, min_eq_left (Nat.le_of_not_gt rev)])⟩
  let right := decide (line < t)
  have side (p : Gap v) : p ∈ sideColumns ys t right ↔ p.val < v.length := by
    rw [mem_sideColumns, rightBlock]
    change decide (t ≤ ys (gapLeft v p)) = decide (line < t) ↔ p.val < v.length
    by_cases before : p.val < v.length
    · have endSide := front p before
      by_cases rev : line < t
      · have here : t ≤ ys (gapLeft v p) := by simpa only [ite_eq_left rev] using endSide
        exact iff_of_true ((decide_eq_true here).trans (decide_eq_true rev).symm) before
      · have there : ys (gapRight v p) ≤ t := by simpa only [ite_eq_right rev] using endSide
        have left := (ord.gaps p).trans_le there
        exact iff_of_true ((decide_eq_false left.not_ge).trans (decide_eq_false rev).symm) before
    · have eq : p = Fin.last v.length := Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ p.isLt) (Nat.le_of_not_gt before))
      rw [eq, tipEdges.1]
      by_cases rev : line < t
      · simp [rev, min_eq_right rev.le, rev.not_ge, before, ← eq]
      · simp [rev, min_eq_left (Nat.le_of_not_gt rev), before, ← eq]
  have shortRay : (v.get k).switchWalls = true := by rwa [← reads, joinsAt]
  have junction : joinsBlocks (rightBlock ys t) k := separator.joinsBlocks_iff.mpr ⟨shortRay, tipStart⟩
  have rays : (raysAt ys t).Nonempty := ⟨k, mem_raysAt.mpr ⟨shortRay, tipStart⟩⟩
  obtain ⟨extra, vRead⟩ : ∃ extra, w = v ++ extra := ⟨_, concat⟩
  have size : drawingSize v ≤ drawingSize w := by rw [vRead]; simp [drawingSize, List.countP_append]; omega
  obtain ⟨localOrder⟩ : Nonempty (SideWallOrder ys t hs first right) := by
    have budget (u : List Junction) (fit : drawingSize u + 3 * (raysAt ys t).card ≤ drawingSize v + 1) :
        CompatibleDrawingOrders u := smaller u (by have := Finset.card_pos.mpr rays; omega)
    by_cases rev : line < t
    · simpa only [right, rev, decide_true] using exists_right_side_order_of_ray_separator_with_budget separator rays ord
        (fun {_ _} => stations) clipValid budget first
    · simpa only [right, rev, decide_false] using exists_left_side_order_of_ray_separator separator rays ord inj
        (fun {_ _} => stations) clipValid (fun u fit => budget u (fit.trans (Nat.le_succ _))) first
  have fitPhase : tunnelPhase first w.get (interval.gap 0) = first := by
    have zero : interval.gap 0 = 0 := Fin.ext (gapIndex _)
    rw [zero, tunnelPhase_zero]
  let localCast : PartialWallOrder (tunnelPhase first w.get (interval.gap 0))
      (interval.letters w.get) (sideColumns ys t right) := fitPhase.symm ▸ letters.symm ▸ localOrder.order
  have castData := cast_partial_order_data fitPhase letters localOrder.order
  obtain ⟨transferred, coords, exposed⟩ :=
    interval.exists_transferred_partial_wall_order_for_side localCast
  have columns : (sideColumns ys t right).map interval.gapEmbedding = Finset.Iic j.castSucc := by
    ext p
    rw [Finset.mem_map, Finset.mem_Iic]
    constructor
    · rintro ⟨q, mem, rfl⟩
      exact beforeJ q ((side q).mp mem)
    · intro hp
      have before : p.val < v.length := (Nat.lt_succ_of_le hp).trans_le lengthV.ge
      let q : Gap v := ⟨p.val, by omega⟩
      have hm : q ∈ sideColumns ys t right := (side q).mpr before
      exact ⟨q, hm, Fin.ext (gapIndex q)⟩
  let out : PartialWallOrder first w.get (Finset.Iic j.castSucc) := columns ▸ transferred
  have coordEq : out.coord = transferred.coord := by
    generalize (sideColumns ys t right).map interval.gapEmbedding = cs at columns transferred out
    cases columns
    rfl
  refine ⟨out, ?_, ?_⟩
  · intro p q hp hq overlap lower
    have hpMem : p ∈ (sideColumns ys t right).map interval.gapEmbedding := columns.symm ▸ Finset.mem_Iic.mpr hp
    have hqMem : q ∈ (sideColumns ys t right).map interval.gapEmbedding := columns.symm ▸ Finset.mem_Iic.mpr hq
    obtain ⟨ip, pm, rfl⟩ := Finset.mem_map.mp hpMem
    obtain ⟨iq, qm, rfl⟩ := Finset.mem_map.mp hqMem
    have pBefore := (side ip).mp pm
    have qBefore := (side iq).mp qm
    have ov : GapOverlap ys ip iq := by
      constructor
      · change ys (gapLeft v ip) < ys (gapRight v iq)
        rw [(bounds ip pBefore).1, (bounds iq qBefore).2]
        exact overlap.1
      · change ys (gapLeft v iq) < ys (gapRight v ip)
        rw [(bounds iq qBefore).1, (bounds ip pBefore).2]
        exact overlap.2
    have nesting := localOrder.contains pm qm ov
      (by rwa [(completeGap ip pBefore).1, (completeGap iq qBefore).1])
    have carried (p : Gap v) (hp : p ∈ sideColumns ys t right) :
        coordinateInterval out.coord (interval.gap p) = coordinateInterval localOrder.order.coord p := by
      rw [coordEq]
      exact Prod.ext ((coords (false, p) hp).trans (congrFun castData.1 _))
        ((coords (true, p) hp).trans (congrFun castData.1 _))
    change InsideTunnel (coordinateInterval out.coord (interval.gap ip)) (coordinateInterval out.coord (interval.gap iq))
    rwa [carried ip pm, carried iq qm]
  · intro a
    have km := (side k.castSucc).mpr k.isLt
    have port := localOrder.exposed junction (Or.inl rfl) km a
    have saved := exposed k.val (a, k.castSucc) km ((castData.2 _ _).mpr port)
    have wall : interval.wall (a, k.castSucc) = (a, j.castSucc) := by
      simp [JunctionInterval.wall, joinsAt]
    have same : ((interval.start + k.val) % 2) = j.val % 2 := by simp [interval, k]
    intro l kept page b
    have old : RetainedCut ((sideColumns ys t right).map interval.gapEmbedding) l := columns.symm ▸ kept
    rw [wall, same] at saved
    simpa only [coordEq] using saved l old page b

theorem exists_exposed_order_of_clipped_ray_prefix
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {pre post : List Run} {r : Run} {lo line bound : Nat}
    (drawn : drawWord x h = pre ++ r :: post)
    (ordered : r.wellOrdered = true) (cross : r.start < line ∧ line < r.finish)
    (bounded : lo ≤ r.left ∧ r.right ≤ bound) (clear : ∀ m ∈ r.marks, m.1 ≠ line)
    (valid : check (pre ++ [r.clipped lo line]) = true)
    {j : Fin w.length} (length : (word (pre ++ [r.clipped lo line])).length = j.val + 1)
    (ray : (w.get j).switchWalls = true)
    (afterMark : x (markerPoint j) < line)
    (left : ∀ p : Gap w, p ≤ j.castSucc → x (gapRight w p) ≤ x (markerPoint j))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ out : PartialWallOrder first w.get (Finset.Iic j.castSucc),
      (∀ {p q}, p ≤ j.castSucc → q ≤ j.castSucc →
        GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ a, out.Exposed (j.val % 2) (a, j.castSucc) := by
  have forward := cross.1.trans cross.2
  have physical : r.left < line ∧ line < r.right := by
    simpa only [Run.left, Run.right, min_eq_left forward.le, max_eq_right forward.le] using cross
  apply exists_exposed_order_of_prefix_clipped_at_crossing order drawn ordered physical bounded clear
    (by simpa only [Run.clipBefore, cross.1, ↓reduceIte] using valid)
    (by simpa only [Run.clipBefore, cross.1, ↓reduceIte] using length) ray _ smaller first
  intro p before
  simpa only [afterMark.not_gt, ↓reduceIte] using left p before

end MapFolding.ComponentAssembly
