import MapFolding.SeparatorInductionReversal

/-! Rescaling and appending a short west turn run for separator induction. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion DiagramSeparator
open SeparatorInductionInternal

def spaceForTurn : Run → Run :=
  Run.reindex (fun x => 3 * x) (fun h => 2 * h + 1)

def shortWestRun (r : Run) : Run :=
  ⟨3 * r.finish, if r.forward then 3 * r.finish - 1 else 3 * r.finish + 1, 2 * r.height + 2, []⟩

theorem spaceForTurn_bounds (r : Run) :
    (spaceForTurn r).left = 3 * r.left ∧ (spaceForTurn r).right = 3 * r.right ∧
    (spaceForTurn r).forward = r.forward := by
  constructor
  · change min (3 * r.start) (3 * r.finish) = 3 * min r.start r.finish
    omega
  constructor
  · change max (3 * r.start) (3 * r.finish) = 3 * max r.start r.finish
    omega
  · simp [spaceForTurn, Run.reindex, Run.forward]

theorem shortWestRun_forward (r : Run) : (shortWestRun r).forward = !r.forward := by
  have finish : (shortWestRun r).finish = (if r.forward then 3 * r.finish - 1 else 3 * r.finish + 1) := rfl
  change decide (3 * r.finish < (shortWestRun r).finish) = !r.forward
  cases heading : r.forward <;> simp [finish, heading]

theorem shortWestRun_apart {r : Run} {line : Nat} (different : r.finish ≠ line) :
    (shortWestRun r).right < 3 * line ∨ 3 * line < (shortWestRun r).left := by
  have endAt : (shortWestRun r).finish = (if r.forward then 3 * r.finish - 1 else 3 * r.finish + 1) := rfl
  change max (3 * r.finish) (shortWestRun r).finish < 3 * line ∨
    3 * line < min (3 * r.finish) (shortWestRun r).finish
  cases heading : r.forward <;> simp only [endAt, heading, Bool.false_eq_true, ite_false, ite_true] <;>
    omega

private theorem scaled_columnData {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) :
    columnData ((drawWord x h).map spaceForTurn) =
      (columnData (drawWord x h)).map (fun (level, p, q) => (2 * level + 1, 3 * p, 3 * q)) := by
  let f (x : Nat) := 3 * x
  let g (h : Nat) := 2 * h + 1
  have ord : WordDrawingOrder (f ∘ x) (g ∘ h) := by
    constructor
    · intro p
      have width := order.gaps p
      dsimp [f]
      omega
    · intro j letter
      have low := order.east j letter
      dsimp [g]
      omega
    · intro j letter
      have low := order.west j letter
      dsimp [g]
      omega
  have scaled : columnData (drawWord (f ∘ x) (g ∘ h)) =
      (List.finRange (w.length + 1)).map (fun p => (g (h (gapRun w p)), f (x p.castSucc), f (x p.succ))) :=
    (Segment.all_traversalData _).trans (drawWord_traversalData ord)
  have unscaled : columnData (drawWord x h) =
      (List.finRange (w.length + 1)).map (fun p => (h (gapRun w p), x p.castSucc, x p.succ)) :=
    (Segment.all_traversalData _).trans (drawWord_traversalData order)
  calc
    _ = columnData (drawWord (f ∘ x) (g ∘ h)) := congrArg columnData (drawWord_reindex x h f g).symm
    _ = _ := by rw [unscaled, List.map_map]; exact scaled

private theorem append_columnData (a b : List Run) :
    columnData (a ++ b) = columnData a ++ columnData b := by
  change ((Segment.all (a ++ b)).map (fun s => (s.run.height, s.traversalEndpoints))) =
    (Segment.all a).map (fun s => (s.run.height, s.traversalEndpoints)) ++
      (Segment.all b).map (fun s => (s.run.height, s.traversalEndpoints))
  simp only [Segment.all_traversalData, List.flatMap_append]


theorem indexed_shortWest_geometry {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : WordDrawingOrder x h) (ord : WordDrawingOrder xs hs) (r : Run)
    (draw : drawWord xs hs = (drawWord x h).map spaceForTurn ++ [shortWestRun r])
    (read : v = w ++ [.west]) :
    ∃ interval : JunctionInterval v.length w.length,
      interval.start = 0 ∧ interval.letters v.get = w.get ∧
      (∀ g, hs (gapRun v (interval.gap g)) = 2 * h (gapRun w g) + 1) ∧
      (∀ g, xs (gapLeft v (interval.gap g)) = 3 * x (gapLeft w g) ∧
        xs (gapRight v (interval.gap g)) = 3 * x (gapRight w g)) ∧
      (xs (gapLeft v (Fin.last v.length)) = (shortWestRun r).left ∧
        xs (gapRight v (Fin.last v.length)) = (shortWestRun r).right) ∧
      ∀ line, (raysAt xs (3 * line)).card = (raysAt x line).card := by
  classical
  subst v
  let v := w ++ [.west]
  let interval : JunctionInterval v.length w.length := ⟨0, by simp [v]⟩
  let cap := shortWestRun r
  let original := (columnData (drawWord x h)).map (fun (level,p,q) => (2 * level + 1, 3 * p, 3 * q))
  have len : original.length = w.length + 1 := by
    have length := congrArg List.length ((Segment.all_traversalData (drawWord x h)).trans
      (drawWord_traversalData order))
    simpa [original, columnData] using length
  have sameData : columnData (drawWord xs hs) = original ++ [(cap.height, cap.start, cap.finish)] := by
    have lastData : columnData [cap] = [(cap.height, cap.start, cap.finish)] := by
      change (Segment.all [cap]).map (fun s => (s.run.height, s.traversalEndpoints)) = _
      rw [Segment.all_traversalData]
      rfl
    rw [draw, append_columnData, scaled_columnData order]
    exact congrArg (original ++ ·) lastData
  have same (g : Gap w) :
      (hs (gapRun v (interval.gap g)), xs (interval.gap g).castSucc, xs (interval.gap g).succ) =
        (2 * h (gapRun w g) + 1, 3 * x g.castSucc, 3 * x g.succ) := by
    have eq := congrArg (fun data : List (Nat × Nat × Nat) => data[(interval.gap g).val]?) sameData
    have index : (interval.gap g).val = g.val := Nat.zero_add _
    have lt : g.val < original.length := len.symm ▸ g.isLt
    rw [columnDataAtGap ord, index, List.getElem?_append_left lt] at eq
    change _ = ((columnData (drawWord x h)).map _)[g.val]? at eq
    rw [List.getElem?_map, columnDataAtGap order] at eq
    exact Option.some.inj eq
  have final : (hs (gapRun v (Fin.last v.length)), xs (Fin.last v.length).castSucc, xs (Fin.last v.length).succ) =
      (cap.height, cap.start, cap.finish) := by
    have eq := congrArg (fun data : List (Nat × Nat × Nat) => data[v.length]?) sameData
    have size : v.length = original.length := by simp [v, len]
    have index : (Fin.last v.length).val = v.length := rfl
    have zero : v.length - original.length = 0 := Nat.sub_eq_zero_of_le size.le
    rw [← index, columnDataAtGap ord, index, List.getElem?_append_right size.ge, zero] at eq
    exact Option.some.inj eq
  have label (j : Fin w.length) : v.get (interval.junction j) = w.get j := by
    change v[(interval.junction j).val] = w[j.val]
    have index : (interval.junction j).val = j.val := Nat.zero_add _
    simp only [index, v, List.getElem_append_left j.isLt]
  refine ⟨interval, rfl, funext label, fun g => congrArg Prod.fst (same g), ?_, ?_, ?_⟩
  · intro g
    obtain ⟨left, right⟩ := gap_endpoints_min_max order g
    obtain ⟨newLeft, newRight⟩ := gap_endpoints_min_max ord (interval.gap g)
    obtain ⟨start, finish⟩ := Prod.mk.inj (congrArg Prod.snd (same g))
    change xs (interval.gap g).castSucc = 3 * x g.castSucc at start
    change xs (interval.gap g).succ = 3 * x g.succ at finish
    rw [← newLeft, ← newRight, start, finish, ← left, ← right]
    omega
  · obtain ⟨left, right⟩ := gap_endpoints_min_max ord (Fin.last v.length)
    obtain ⟨start, finish⟩ := Prod.mk.inj (congrArg Prod.snd final)
    change xs (Fin.last v.length).castSucc = cap.start at start
    change xs (Fin.last v.length).succ = cap.finish at finish
    rw [← left, ← right, start, finish]
    exact ⟨rfl, rfl⟩
  · intro line
    let embed : Fin w.length ↪ Fin v.length :=
      ⟨interval.junction, fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
    have marker (j : Fin w.length) : xs (markerPoint (embed j)) = 3 * x (markerPoint j) := by
      have atMarker := congrArg (fun triple : Nat × Nat × Nat => triple.2.1) (same j.succ)
      change xs (markerPoint (interval.junction j)) = 3 * x (markerPoint j)
      simpa only [markerPoint, interval.gap_succ] using atMarker
    have mapRay : (raysAt x line).map embed = raysAt xs (3 * line) := by
      ext j
      by_cases within : j.val < w.length
      · let i : Fin w.length := ⟨j.val, within⟩
        have eq : j = embed i := Fin.ext (Nat.zero_add _).symm
        rw [eq, Finset.mem_map, mem_raysAt, marker i]
        change (∃ a ∈ raysAt x line, embed a = embed i) ↔
          (v.get (interval.junction i)).switchWalls = true ∧ 3 * x (markerPoint i) = 3 * line
        rw [label i]
        simp only [Function.Embedding.apply_eq_iff_eq, exists_eq_right, mem_raysAt]
        constructor <;> intro ⟨ray, coord⟩ <;> exact ⟨ray, by omega⟩
      · have index : j.val = w.length := by have := j.isLt; simp [v] at this; omega
        have noRay : (v.get j).switchWalls = false := by
          change v[j.val].switchWalls = false
          have letter : v[j.val] = .west := by simp [v, index]
          rw [letter]
          rfl
        rw [Finset.mem_map, mem_raysAt, noRay]
        simp only [Bool.false_eq_true, false_and, iff_false]
        rintro ⟨i, _, same⟩
        have eq : (embed i).val = j.val := congrArg Fin.val same
        have index : (embed i).val = i.val := Nat.zero_add _
        rw [index] at eq
        exact within (eq ▸ i.isLt)
    rw [← mapRay, Finset.card_map]

end MapFolding.ComponentAssembly
