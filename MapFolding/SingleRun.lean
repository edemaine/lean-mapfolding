import MapFolding.RayDiagram
import MapFolding.StripStack

namespace MapFolding.RayDiagram

open RayMatching

private theorem indices_zipIdx (rays : List Ray) (start : Nat) :
    (rays.zipIdx start).map Prod.snd = List.range' start rays.length := by
  induction rays generalizing start with
  | nil => rfl
  | cons ray rays ih => simp [List.zipIdx_cons, List.range'_succ, ih]

private theorem adjacent_lt {points : List Nat} (h : points.Pairwise (· < ·)) :
    (points.zip points.tail).all (fun (a, b) => decide (a < b)) = true := by
  induction points with
  | nil => rfl
  | cons a points ih =>
    cases points with
    | nil => rfl
    | cons b points =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp h
      have ab := first b List.mem_cons_self
      simpa [ab] using ih rest

/-- Put the rays of a single tunnel on a horizontal run in traversal order. -/
def singleRun (rays : List Ray) : Run :=
  ⟨0, rays.length + 1, 0, (rays.zipIdx 1).map fun (ray, i) => (i, ray)⟩

private theorem singleRun_points (rays : List Ray) :
    (singleRun rays).points = List.range' 0 (rays.length + 2) := by
  have coordinates : (singleRun rays).marks.map Prod.fst = List.range' 1 rays.length := by
    simp [singleRun, List.map_map, Function.comp_def]
  change 0 :: (singleRun rays).marks.map Prod.fst ++ [rays.length + 1] = _
  rw [coordinates, List.range'_succ, List.range'_1_concat, Nat.add_comm 1 rays.length]
  rfl

theorem singleRun_check (rays : List Ray) : check [singleRun rays] = true := by
  let r := singleRun rays
  have forward : r.forward = true := by simp [r, singleRun, Run.forward]
  have ordered : r.wellOrdered = true := by
    unfold Run.wellOrdered
    simp only [forward, ↓reduceIte]
    rw [singleRun_points rays]
    exact adjacent_lt (List.pairwise_lt_range' 1)
  have missCut : r.marks.all (fun mark => !((stationAbscissas [r]).contains mark.1)) = true := by
    rw [List.all_eq_true]
    intro mark mem
    obtain ⟨⟨ray, i⟩, pair, rfl⟩ := List.mem_map.mp mem
    have index : i ∈ List.range' 1 rays.length := by
      rw [← indices_zipIdx rays 1]
      exact List.mem_map_of_mem pair
    have bound := List.mem_range'.mp index
    have start : i ≠ 0 := by omega
    have finish : i ≠ rays.length + 1 := by omega
    simp [stationAbscissas, r, singleRun, start, finish]
  have center : simpleCenterline [r] = true := by
    have ends : (stationAbscissas [r]).Nodup := by simp [stationAbscissas, r, singleRun]
    simpa [simpleCenterline, forward, ordered, ends] using missCut
  have matching : matchingRays [r] = true := by
    simp [matchingRays]
  have balance (l u : Nat) : constrained [r] r l u = true → visibleBalance [r] r l u = 0 := by
    intro _
    have empty (marks : List (Nat × Ray)) :
        (marks.filter fun (x, _) => l < x && x < u && visible [r] r r x) = [] := by
      induction marks with
      | nil => rfl
      | cons mark marks ih =>
        rcases mark with ⟨x, ray⟩
        rw [List.filter_cons]
        simp [visible]
    simp [visibleBalance, balanceWhere, empty, RayMatching.balance]
  change check [r] = true
  simp only [check, center, matching, Bool.true_and, balancedSegments, List.all_cons,
    List.all_nil, Bool.and_true]
  apply List.all_eq_true.mpr
  rintro ⟨l, u⟩ _
  cases h : constrained [r] r l u <;> simp [h, balance l u]

/-- The single-run diagram reads exactly the compass word of its rays. -/
theorem singleRun_word (rays : List Ray) :
    word [singleRun rays] = rays.map (fun ray => if ray = .north then .north else .south) := by
  let label := fun ray => if ray = Ray.north then Junction.north else .south
  simp only [word, singleRun, List.append_nil, List.map_map]
  change (rays.zipIdx 1).map (label ∘ Prod.fst) = rays.map label
  rw [← List.map_map, List.zipIdx_map_fst]

/-- Any compass word without a turn has a one-run ray diagram. -/
theorem exists_of_north_south (letters : List Junction)
    (onlyNS : ∀ j ∈ letters, j = .north ∨ j = .south) :
    ∃ runs, word runs = letters ∧ check runs = true := by
  let rays := letters.map (fun j => if j = .north then Ray.north else Ray.south)
  refine ⟨[singleRun rays], ?_, singleRun_check rays⟩
  rw [singleRun_word]
  simp only [rays, List.map_map]
  refine Eq.trans ?_ (List.map_id (l := letters))
  apply List.map_congr_left
  intro j hj
  rcases onlyNS j hj with rfl | rfl <;> rfl

end MapFolding.RayDiagram

namespace MapFolding

/-- The stack and ray-diagram models agree for every N/S-only word. -/
theorem flatFoldable_iff_rayDiagram_of_north_south {m : Nat} (first : Bool)
    (letters : Fin m → Junction) (onlyNS : ∀ j, letters j = .north ∨ letters j = .south) :
    FlatFoldable (Assignment.fromJunctions first letters) ↔
      ∃ runs, RayDiagram.word runs = (List.finRange m).map letters ∧
        RayDiagram.check runs = true := by
  constructor
  · intro _
    apply RayDiagram.exists_of_north_south
    intro letter h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact onlyNS j
  · intro _
    exact flatFoldable_of_north_south first letters onlyNS

end MapFolding
