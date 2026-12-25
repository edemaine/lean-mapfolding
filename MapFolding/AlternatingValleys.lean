import MapFolding.AlternatingValleyObstruction
import MapFolding.TurnContraction
import Mathlib.Tactic.IntervalCases

/-! Locate a maximal alternating valley block around an adjacent
east and west between two rays of a reduced word. -/

namespace MapFolding.GluingCandidate

open List

/-- In a word with no adjacent equal turns, an adjacent E W between
two rays belongs to an obstructed alternating valley block. -/
theorem RayBoundedAlternatingValleys.of_interior_east_west {w : List Junction}
    (different : ∀ (k : Nat) (bound : k+1 < w.length),
      (w[k]'(by omega)).switchWalls = false → w[k]'(by omega) ≠ w[k+1])
    {left right : Fin w.length} {i : Nat} (lo : left.val < i) (hi : i+1 < right.val)
    (leftRay : (w.get left).switchWalls = true) (rightRay : (w.get right).switchWalls = true)
    (east : w[i]'(by have := right.isLt; omega) = .east)
    (west : w[i+1]'(by have := right.isLt; omega) = .west) :
    RayBoundedAlternatingValleys w := by
  classical
  let lefts := Finset.univ.filter fun k : Fin w.length => k.val < i ∧ (w.get k).switchWalls = true
  let rights := Finset.univ.filter fun k : Fin w.length => i+1 < k.val ∧ (w.get k).switchWalls = true
  obtain ⟨a,am,largest⟩ := Finset.exists_max_image lefts Fin.val
    ⟨left, by simpa only [lefts,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro lo leftRay⟩
  obtain ⟨b,bm,smallest⟩ := Finset.exists_min_image rights Fin.val
    ⟨right, by simpa only [rights,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro hi rightRay⟩
  have aInfo : a.val < i ∧ (w.get a).switchWalls = true := by simpa [lefts] using am
  have bInfo : i+1 < b.val ∧ (w.get b).switchWalls = true := by simpa [rights] using bm
  have bBound := b.isLt
  have turns (k : Nat) (after : a.val < k) (before : k < b.val) :
      (w[k]'(by omega)).switchWalls = false := by
    apply Bool.eq_false_iff.mpr
    intro ray
    let t : Fin w.length := ⟨k,by omega⟩
    by_cases first : k < i
    · have mem : t ∈ lefts := by simp only [lefts,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨first,ray⟩
      exact after.not_ge (largest t mem)
    · by_cases last : i+1 < k
      · have mem : t ∈ rights := by simp only [rights,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨last,ray⟩
        exact before.not_ge (smallest t mem)
      · have pos : k = i ∨ k = i+1 := by omega
        rcases pos with rfl | rfl
        · simp [east,Junction.switchWalls] at ray
        · simp [west,Junction.switchWalls] at ray
  have step (k : Nat) (after : a.val < k) (before : k+1 < b.val) :
      w[k+1]'(by omega) = (w[k]'(by omega)).reverseTurn := by
    have t := turns k after (by omega)
    have u := turns (k+1) (by omega) before
    have ne := different k (by omega) t
    generalize w[k]'(by omega) = p at t ne ⊢
    generalize w[k+1]'(by omega) = q at u ne ⊢
    cases p <;> cases q <;> simp [Junction.switchWalls, Junction.reverseTurn] at t u ne ⊢
  let start := if w[a.val+1]'(by omega) = .east then a.val+1 else a.val+2
  have start_le : start ≤ i := by
    by_cases near : a.val+1 = i
    · simp [start,near,east]
    · dsimp [start]; split <;> omega
  have start_pos : a.val < start := by dsimp [start]; split <;> omega
  have start_east : w[start]'(by omega) = .east := by
    by_cases e : w[a.val+1]'(by omega) = .east
    · simp [start,e]
    · have wst : w[a.val+1]'(by omega) = .west := by
        have turn := turns (a.val+1) (by omega) (by omega)
        generalize w[a.val+1]'(by omega) = t at turn e ⊢
        cases t <;> simp [Junction.switchWalls] at turn e ⊢
      simpa [start,e,wst,Junction.reverseTurn] using step (a.val+1) (by omega) (by omega)
  have alternates (j : Nat) (inside : start+j < b.val) :
      w[start+j]'(by omega) = if j%2 = 0 then .east else .west := by
    induction j with
    | zero => exact start_east
    | succ j ih =>
      have next := step (start+j) (by omega) (by omega)
      have prev := ih (by omega)
      change w[start+j+1]'(by omega) = _
      rw [next,prev]
      by_cases even : j%2 = 0
      · simp [even,show (j+1)%2 ≠ 0 by omega,Junction.reverseTurn]
      · simp [even,show (j+1)%2 = 0 by omega,Junction.reverseTurn]
  let count := (b.val-start)/2
  have positive : 0 < count := by dsimp [count]; omega
  have end_le : start + 2 * count ≤ b.val := by dsimp [count]; omega
  have end_bound : start + 2 * count < w.length := end_le.trans_lt bBound
  refine ⟨⟨start,count,positive,a,b,end_bound,aInfo.2,bInfo.2,?_,?_,?_,?_⟩⟩
  · intro j
    have := j.isLt
    simpa using alternates (2*j.val) (by omega)
  · intro j
    have := j.isLt
    simpa [Nat.add_assoc] using alternates (2*j.val+1) (by omega)
  · by_cases e : w[a.val+1]'(by omega) = .east
    · exact Or.inl (by simp [start,e])
    · refine Or.inr ⟨⟨a.val+1,by omega⟩,rfl,by simp [start,e,Nat.add_assoc],?_⟩
      have turn := turns (a.val+1) (by omega) (by omega)
      change w[a.val+1]'(by omega) = .west
      generalize w[a.val+1]'(by omega) = t at turn e ⊢
      cases t <;> simp [Junction.switchWalls] at turn e ⊢
  · by_cases atEnd : b.val = start + 2 * count
    · exact Or.inl atEnd
    · refine Or.inr ⟨⟨start+2*count,end_bound⟩,rfl,by dsimp [count] at *; omega,?_⟩
      change w[start+2*count]'(by omega) = .east
      simpa using alternates (2*count) (by omega)

/-- Equivalently, a reduced word is obstructed if a ray-bounded
factor contains adjacent E W. -/
theorem RayBoundedAlternatingValleys.of_ray_bounded_factor {w core : List Junction}
    (different : ∀ (k : Nat) (bound : k+1 < w.length),
      (w[k]'(by omega)).switchWalls = false → w[k]'(by omega) ≠ w[k+1])
    (factor : core <:+: w) (firstRay : core.head?.any Junction.switchWalls = true)
    (lastRay : core.getLast?.any Junction.switchWalls = true) (valley : [.east,.west] <:+: core) :
    RayBoundedAlternatingValleys w := by
  obtain ⟨l, fits, atCore⟩ := List.infix_iff_getElem?.mp factor
  obtain ⟨j, within, atValley⟩ := List.infix_iff_getElem?.mp valley
  have width : j+2 ≤ core.length := by simpa [Nat.add_comm] using within
  have leftBound : l < w.length := by omega
  have rightBound : l + (core.length-1) < w.length := by omega
  have read (k : Nat) (inside : k < core.length) :
      w[l+k]'(by omega) = core[k] := by
    have eq := atCore k inside
    rw [Nat.add_comm k l,List.getElem?_eq_getElem (by omega)] at eq
    exact Option.some.inj eq
  have first : (core[0]'(by omega)).switchWalls = true := by
    simpa [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega : 0 < core.length)] using firstRay
  have last : (core[core.length-1]'(by omega)).switchWalls = true := by
    have nonempty : core ≠ [] := by rintro rfl; simp at width
    simpa [List.getLast?_eq_some_getLast nonempty,List.getLast_eq_getElem] using lastRay
  have east : core[j]'(by omega) = .east := by
    simpa [List.getElem?_eq_getElem (by omega : j < core.length)] using atValley 0 (by decide)
  have west : core[j+1]'(by omega) = .west := by
    simpa [Nat.add_comm 1 j,List.getElem?_eq_getElem (by omega : j+1 < core.length)] using atValley 1 (by decide)
  have jPos : 0 < j := by
    by_contra! h
    have eq : j = 0 := by omega
    simp [eq] at east
    simp [east,Junction.switchWalls] at first
  have jLast : j+1 < core.length-1 := by
    by_contra! h
    have eq : core.length-1 = j+1 := by omega
    simp [eq,west,Junction.switchWalls] at last
  have firstRead : (w.get ⟨l,leftBound⟩).switchWalls = true := by
    have letter := read 0 (by omega)
    simpa only [List.get_eq_getElem,Nat.add_zero] using (congrArg Junction.switchWalls letter).trans first
  have lastRead : (w.get ⟨l+(core.length-1),rightBound⟩).switchWalls = true := by
    exact (congrArg Junction.switchWalls (read (core.length-1) (by omega))).trans last
  have ab : w[l+j]'(by omega) = .east := (read j (by omega)).trans east
  have bc : w[l+j+1]'(by omega) = .west := by
    simpa only [Nat.add_assoc] using (read (j+1) (by omega)).trans west
  exact RayBoundedAlternatingValleys.of_interior_east_west different
    (left := ⟨l,leftBound⟩) (right := ⟨l+(core.length-1),rightBound⟩)
    (i := l+j) (by dsimp; omega) (by dsimp; omega) firstRead lastRead ab bc

/-- A reduced word avoiding the alternating valley obstruction has
no adjacent E W inside a ray-bounded factor. -/
theorem RayBoundedAlternatingValleys.not_infix_east_west {w core : List Junction}
    (noValley : ¬ RayBoundedAlternatingValleys w) (reduced : TurnContraction.NoEqualTurnPair w)
    (factor : core <:+: w) (firstRay : core.head?.any Junction.switchWalls = true)
    (lastRay : core.getLast?.any Junction.switchWalls = true) : ¬ [.east,.west] <:+: core := by
  intro valley
  refine noValley (RayBoundedAlternatingValleys.of_ray_bounded_factor ?_ factor firstRay lastRay valley)
  intro i bound turn same
  let j := w[i]'(by omega)
  have found : [j,j] <:+: w := by
    refine List.infix_iff_getElem?.mpr ⟨i,by simp; omega,?_⟩
    intro k inside
    have kLt : k < 2 := inside
    interval_cases k
    · simp [j,List.getElem?_eq_getElem (show i < w.length by omega)]
    · simp [j,Nat.add_comm 1 i,List.getElem?_eq_getElem bound,same]
  obtain ⟨pre,post,reads⟩ := found
  have kind : j.switchWalls = false := turn
  cases label : j with
  | north | south => simp [label,Junction.switchWalls] at kind
  | east => exact reduced ⟨pre,post,true,by simpa [label] using reads.symm⟩
  | west => exact reduced ⟨pre,post,false,by simpa [label] using reads.symm⟩

end MapFolding.GluingCandidate
