import MapFolding.ValleyProjectionBalance

/-! Signed contributions of rays and turns in a projected path. -/

namespace MapFolding.JunctionInterval.RayProjection

open RayMatching RayFaceAccounting GluingCandidate

def turnParity : List Junction → Bool
  | [] => false
  | j :: rest => !j.switchWalls ^^ turnParity rest

theorem turnParity_append (left right : List Junction) :
    turnParity (left ++ right) = (turnParity left ^^ turnParity right) := by
  induction left with
  | nil => simp [turnParity]
  | cons j left ih => simp [turnParity, ih]

def pathWeight (face odd : Bool) (j : Junction) : Int :=
  if j.switchWalls then
    if odd then -signedRay j else signedRay j
  else
    if face ^^ odd ^^ (j == .east) then 1 else -1

def pathSum (face odd : Bool) : List Junction → Int
  | [] => 0
  | j :: rest => pathWeight face odd j + pathSum face (odd ^^ !j.switchWalls) rest

theorem pathSum_append (face odd : Bool) (left right : List Junction) :
    pathSum face odd (left ++ right) =
      pathSum face odd left + pathSum face (odd ^^ turnParity left) right := by
  induction left generalizing odd with
  | nil => simp [pathSum, turnParity]
  | cons j left ih => simp [pathSum, turnParity, ih, Int.add_assoc]

theorem turnParity_ray_labels (rays : List Ray) :
    turnParity (valleyLabels rays) = false := by
  induction rays with
  | nil => rfl
  | cons r rays ih =>
    change turnParity (r.junction :: valleyLabels rays) = false
    cases r <;> simp [Ray.junction, turnParity, Junction.switchWalls, ih]

theorem pathSum_ray_labels (face odd : Bool) (rays : List Ray) :
    pathSum face odd (valleyLabels rays) = if odd then -balance rays else balance rays := by
  induction rays with
  | nil => cases odd <;> rfl
  | cons r rays ih =>
    change pathSum face odd (r.junction :: valleyLabels rays) = _
    cases odd <;> cases r <;> simp [Ray.junction, pathSum, pathWeight, signedRay,
      GluingCandidate.toRay, Junction.switchWalls, Ray.turn, balance, ih] <;> omega

private theorem phase_turnParity_take {m : Nat} (letters : Fin m → Junction) (p : Fin (m+1)) :
    (tunnelPhase false letters p ^^ decide (p.val % 2 = 1)) =
      turnParity ((List.ofFn letters).take p.val) := by
  induction p using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have pOdd : decide (j.succ.val % 2 = 1) = !decide (j.castSucc.val % 2 = 1) := by
      by_cases odd : j.val % 2 = 1 <;>
        simp [Fin.val_succ, Fin.val_castSucc, odd, show (j.val+1)%2=1 ↔ j.val%2 ≠ 1 by omega]
    have cut : j.val < (List.ofFn letters).length := by simp
    have before : (tunnelPhase false letters j.castSucc ^^ decide (j.val % 2 = 1)) =
        turnParity ((List.ofFn letters).take j.val) := by
      simpa only [Fin.val_castSucc] using ih
    have next : decide ((j.val + 1) % 2 = 1) = !decide (j.val % 2 = 1) := pOdd
    simp only [tunnelPhase_succ, Fin.val_succ, List.take_succ_eq_append_getElem cut,
      turnParity_append, List.getElem_ofFn, turnParity, Bool.xor_false]
    rw [next, ← before]
    generalize tunnelPhase false letters j.castSucc = t
    generalize decide (j.val % 2 = 1) = parity
    generalize (letters j).switchWalls = ray
    cases t <;> cases parity <;> cases ray <;> decide

theorem adjustedWeight_eq_pathWeight {n m : Nat} (middle : JunctionInterval n m)
    (word : Fin n → Junction) (face : Bool) (j : Fin m) :
    adjustedWeight middle word face j = pathWeight face
      (turnParity ((List.ofFn (middle.letters word)).take j.val)) (word (middle.junction j)) := by
  have parity := phase_turnParity_take (middle.letters word) j.castSucc
  change _ = turnParity ((List.ofFn (middle.letters word)).take j.val) at parity
  rw [← parity]
  have calculation (tag ordinal : Bool) (kind : Junction) :
      (if kind.switchWalls then
        if tag = ordinal then signedRay kind else -signedRay kind
      else if (face ^^ ordinal) ^^ decide (tag = (if kind = .east then false else true))
        then 1 else -1) = pathWeight face (tag ^^ ordinal) kind := by
    cases kind <;> cases tag <;> cases ordinal <;> cases face <;> decide
  exact calculation (tunnelPhase false (middle.letters word) j.castSucc)
    (decide (j.val % 2 = 1)) (word (middle.junction j))

theorem adjustedPrefixWeight_eq_pathSum {n m : Nat} (middle : JunctionInterval n m)
    (word : Fin n → Junction) (face : Bool) (p : Nat) (bound : p ≤ m) :
    adjustedPrefixWeight middle word face p =
      pathSum face false ((List.ofFn (middle.letters word)).take p) := by
  induction p with
  | zero => simp [adjustedPrefixWeight, pathSum]
  | succ p ih =>
    have cut : p < m := bound
    have mem : p < (List.ofFn (middle.letters word)).length := by simpa using cut
    rw [adjustedPrefixWeight, Finset.sum_range_succ, dite_eq_left cut,
      show (∑ j ∈ Finset.range p, if h : j < m then adjustedWeight middle word face ⟨j,h⟩ else 0) =
        adjustedPrefixWeight middle word face p from rfl,
      ih cut.le, List.take_succ_eq_append_getElem mem, pathSum_append, adjustedWeight_eq_pathWeight]
    simp [pathSum, List.getElem_ofFn, JunctionInterval.letters]



/-- A west turn between ray runs contributes one signed unit and
reverses the signs of the following run. -/
theorem adjustedPrefixWeight_single_west {n m : Nat} (middle : JunctionInterval n m)
    (word : Fin n → Junction) (face : Bool) (prior opening : List Ray)
    (read : List.ofFn (middle.letters word) = valleyLabels prior ++ [Junction.west] ++ valleyLabels opening) :
    adjustedPrefixWeight middle word face m =
      balance prior + (if face then 1 else -1) - balance opening := by
  rw [adjustedPrefixWeight_eq_pathSum middle word face m le_rfl,
    List.take_of_length_le (by simp),read,List.append_assoc,pathSum_append,
    pathSum_ray_labels,turnParity_ray_labels]
  simp only [Bool.xor_false,Bool.false_eq_true,ite_false,List.singleton_append,pathSum,
    pathWeight,Junction.switchWalls,Bool.not_false,Bool.false_xor,pathSum_ray_labels,ite_true]
  cases face <;> simp <;> omega

/-- An odd path containing one west turn preserves the wall phase. -/
theorem final_phase_of_odd_single_west {n m : Nat} (middle : JunctionInterval n m)
    (word : Fin n → Junction) (prior opening : List Ray)
    (read : List.ofFn (middle.letters word) = valleyLabels prior ++ [Junction.west] ++ valleyLabels opening)
    (odd : m%2 = 1) :
    tunnelPhase false (middle.letters word) (Fin.last m) = false := by
  have phase := phase_turnParity_take (middle.letters word) (Fin.last m)
  simp only [Fin.val_last,odd,decide_true,Bool.xor_true] at phase
  rw [List.take_of_length_le (by rw [List.length_ofFn]),read,List.append_assoc,turnParity_append,
    turnParity_ray_labels,Bool.false_xor,List.singleton_append] at phase
  simpa only [turnParity,Junction.switchWalls,Bool.not_false,turnParity_ray_labels,Bool.xor_false,
    Bool.not_eq_true'] using phase

end MapFolding.JunctionInterval.RayProjection
