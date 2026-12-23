import MapFolding.AdjustedProjectionWeights
import MapFolding.RayReflection

/-! Read adjusted projection weights as an ordinary ray sequence. -/

namespace MapFolding.JunctionInterval.RayProjection

open RayMatching RayFaceAccounting GluingCandidate

private def pathRayLabel (face odd : Bool) (j : Junction) : Ray :=
  if pathWeight face odd j = 1 then .north else .south

private theorem pathRayLabel_turn (face odd : Bool) (j : Junction) :
    (pathRayLabel face odd j).turn = pathWeight face odd j := by
  cases face <;> cases odd <;> cases j <;> rfl

private def pathRayLabels (face odd : Bool) : List Junction → List Ray
  | [] => []
  | j :: rest => pathRayLabel face odd j :: pathRayLabels face (odd ^^ !j.switchWalls) rest

private theorem pathRayLabels_append (face odd : Bool) (a b : List Junction) :
    pathRayLabels face odd (a ++ b) =
      pathRayLabels face odd a ++ pathRayLabels face (odd ^^ turnParity a) b := by
  induction a generalizing odd with
  | nil => simp [pathRayLabels,turnParity]
  | cons j a ih => simp [pathRayLabels,turnParity,ih]

private theorem pathRayLabels_length (face odd : Bool) (w : List Junction) :
    (pathRayLabels face odd w).length = w.length := by
  induction w generalizing odd with
  | nil => rfl
  | cons j w ih => simp only [pathRayLabels,List.length_cons,ih]

private theorem pathRayLabels_take (face odd : Bool) (w : List Junction) (p : Nat) :
    (pathRayLabels face odd w).take p = pathRayLabels face odd (w.take p) := by
  induction w generalizing odd p with
  | nil => simp [pathRayLabels]
  | cons j w ih =>
    cases p with
    | zero => rfl
    | succ p => simp only [pathRayLabels,List.take_succ_cons,ih]

private theorem balance_pathRayLabels (face odd : Bool) (w : List Junction) :
    balance (pathRayLabels face odd w) = pathSum face odd w := by
  induction w generalizing odd with
  | nil => rfl
  | cons j w ih => simp only [pathRayLabels,balance,pathSum,pathRayLabel_turn,ih]

private theorem pathRayLabels_at (face odd : Bool) (w : List Junction) (j : Fin w.length) :
    (pathRayLabels face odd w)[j.val]'((pathRayLabels_length face odd w).symm ▸ j.isLt) =
      pathRayLabel face (odd ^^ turnParity (w.take j.val)) (w.get j) := by
  induction w generalizing odd with
  | nil => exact j.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [pathRayLabels,turnParity]
    · simpa only [pathRayLabels,Fin.val_succ,List.getElem_cons_succ,List.get_eq_getElem,
        List.take_succ_cons,turnParity,Bool.xor_assoc] using ih (odd ^^ !x.switchWalls) i

private theorem pathRayLabels_of_rays (face odd : Bool) (rays : List Ray) :
    pathRayLabels face odd (valleyLabels rays) = if odd then rays.map Ray.reflectRows else rays := by
  induction rays with
  | nil => cases odd <;> rfl
  | cons r rs ih =>
    have label : pathRayLabel face odd r.junction =
        if odd then r.reflectRows else r := by
      cases odd <;> cases r <;> cases face <;> rfl
    have ray : r.junction.switchWalls = true := by cases r <;> rfl
    change pathRayLabels face odd (r.junction :: valleyLabels rs) = _
    rw [pathRayLabels,label,ray,Bool.not_true,Bool.xor_false,ih]
    cases odd <;> rfl

private theorem pathRayLabels_of_single_west (face : Bool) (prior opening : List Ray) :
    pathRayLabels face false (valleyLabels prior ++ [Junction.west] ++ valleyLabels opening) =
      prior ++ (if face then Ray.north else Ray.south) :: opening.map Ray.reflectRows := by
  rw [List.append_assoc,pathRayLabels_append,turnParity_ray_labels]
  simp only [Bool.xor_false,pathRayLabels_of_rays,Bool.false_eq_true,ite_false,List.singleton_append,
    pathRayLabels,Junction.switchWalls,Bool.not_false,Bool.false_xor,ite_true]
  cases face <;> rfl


/-- An adjusted match across one west turn is a ray match in which the
turn contributes one signed unit and the rays after it change sign.
Every selected cut is a ray of the original path. -/
theorem AdjustedRayMatch.indexed_match_across_single_west
    {n m : Nat} {first : Bool} {word : Fin n → Junction} {tail prior opening : List Ray}
    {outer : JunctionInterval n tail.length} {middle : JunctionInterval n m}
    (outerReads : ∀ j, word (outer.junction j) = (tail.get j).junction)
    (middleReads : List.ofFn (middle.letters word) = valleyLabels prior ++ [Junction.west] ++ valleyLabels opening)
    (matched : AdjustedRayMatch outer middle first word) :
    let face := tunnelPhase first word (middle.gap 0)
    let marker := if face then Ray.north else Ray.south
    let lower := prior ++ marker :: opening.map Ray.reflectRows
    ∃ matchIndex : Fin tail.reverse.length ↪o Fin lower.length,
      (∀ i, (matchIndex i).val ≠ prior.length) ∧
      (∀ i, tail.reverse.get i = lower.get (matchIndex i)) ∧
      ∀ i, balance (tail.reverse.take i.val) = balance (lower.take (matchIndex i).val) := by
  let face := tunnelPhase first word (middle.gap 0)
  let letters := List.ofFn (middle.letters word)
  let lower := pathRayLabels face false letters
  have lowerLength : lower.length = m := (pathRayLabels_length _ _ _).trans List.length_ofFn
  have lowerRead : lower = prior ++ (if face then Ray.north else Ray.south) :: opening.map Ray.reflectRows := by
    change pathRayLabels face false letters = _
    rw [show letters = _ from middleReads,pathRayLabels_of_single_west]
  obtain ⟨cuts,read⟩ := matched
  let matchIndex : Fin tail.reverse.length ↪o Fin lower.length :=
    ((Fin.castOrderIso List.length_reverse).toOrderEmbedding.trans cuts).trans
      (Fin.castOrderIso lowerLength.symm).toOrderEmbedding
  have selects (i : Fin tail.reverse.length) : (matchIndex i).val = (cuts (i.cast List.length_reverse)).val := rfl
  have labels : ∀ i, tail.reverse.get i = lower.get (matchIndex i) := by
    intro i
    let j := cuts (i.cast List.length_reverse)
    let l : Fin letters.length := j.cast List.length_ofFn.symm
    have chosen : lower.get (matchIndex i) = pathRayLabel face (turnParity (letters.take j.val))
        (word (middle.junction j)) := by
      have readLetter : letters.get l = word (middle.junction j) := by
        simp only [letters,l,Fin.cast,List.get_eq_getElem,List.getElem_ofFn,JunctionInterval.letters,Function.comp_apply]
      have get := pathRayLabels_at face false letters l
      rw [readLetter,Bool.false_xor] at get
      exact get
    have weight := (read (i.cast List.length_reverse)).2.1
    change adjustedWeight middle word face j = _ at weight
    rw [adjustedWeight_eq_pathWeight,outerReads] at weight
    have raySign (r : Ray) : signedRay r.junction = r.turn := by cases r <;> rfl
    rw [raySign] at weight
    rw [chosen]
    have sign : (pathRayLabel face (turnParity (letters.take j.val)) (word (middle.junction j))).turn =
        (tail.get (i.cast List.length_reverse).rev).turn := by
      rw [pathRayLabel_turn]
      exact weight
    have label : pathRayLabel face (turnParity (letters.take j.val)) (word (middle.junction j)) =
        tail.get (i.cast List.length_reverse).rev := by
      generalize pathRayLabel face (turnParity (letters.take j.val)) (word (middle.junction j)) = a at sign ⊢
      generalize tail.get (i.cast List.length_reverse).rev = b at sign ⊢
      cases a <;> cases b <;> simp_all [Ray.turn]
    rw [label]
    simp only [List.get_eq_getElem,List.getElem_reverse,Fin.val_rev,Fin.val_cast,Nat.sub_sub,
      Nat.add_comm 1]
  have levels : ∀ i, balance (tail.reverse.take i.val) = balance (lower.take (matchIndex i).val) := by
    intro i
    let j := cuts (i.cast List.length_reverse)
    have level := (read (i.cast List.length_reverse)).2.2
    change adjustedPrefixWeight middle word face j.val = _ at level
    rw [adjustedPrefixWeight_eq_pathSum middle word face _ j.isLt.le,
      signedSuffix_eq_balance_drop outer outerReads] at level
    change balance (tail.reverse.take i.val) = balance ((pathRayLabels face false letters).take (matchIndex i).val)
    rw [selects,pathRayLabels_take,balance_pathRayLabels]
    have reversePrefix : (tail.reverse.take i.val).reverse = tail.drop (tail.length-i.val) := by
      simp [List.reverse_take]
    have offset : (i.cast List.length_reverse).rev.succ.val = tail.length-i.val := by
      have bound := (i.cast List.length_reverse).isLt
      simp only [Fin.val_succ,Fin.val_rev,Fin.val_cast] at *
      omega
    rw [offset] at level
    have balanced := congrArg balance reversePrefix
    rw [balance_reverse] at balanced
    exact balanced.trans level.symm
  have skipTurn (i : Fin tail.reverse.length) : (matchIndex i).val ≠ prior.length := by
    intro atTurn
    let j := cuts (i.cast List.length_reverse)
    let l : Fin letters.length := j.cast List.length_ofFn.symm
    have jAt : l.val = prior.length := atTurn
    have west : letters.get l = .west := by
      have bound : l.val < letters.length := l.isLt
      have result := List.getElem_of_eq (show letters = _ from middleReads) bound
      change letters.get ⟨l.val,bound⟩ = _ at result
      rw [result]
      simp only [List.append_assoc,List.singleton_append]
      rw [List.getElem_append_right (by simp [valleyLabels,jAt])]
      simp [valleyLabels,jAt]
    have readLetter : letters.get l = word (middle.junction j) := by
      simp only [letters,l,Fin.cast,List.get_eq_getElem,List.getElem_ofFn,JunctionInterval.letters,Function.comp_apply]
    have real := (read (i.cast List.length_reverse)).1
    change (word (middle.junction j)).switchWalls = true at real
    rw [← readLetter,west] at real
    contradiction
  dsimp only
  rw [← lowerRead]
  exact ⟨matchIndex,skipTurn,labels,levels⟩

end MapFolding.JunctionInterval.RayProjection
namespace MapFolding.RayMatching

/-- Split an indexed match at a bottom marker that is skipped. The marker
shifts the starting balance of the second match. -/
theorem split_indexed_match_at_skipped_ray
    {top prior rest : List Ray} {marker : Ray}
    (matchIndex : Fin top.length ↪o Fin (prior ++ marker :: rest).length)
    (skipped : ∀ i, (matchIndex i).val ≠ prior.length)
    (labels : ∀ i, top.get i = (prior ++ marker :: rest).get (matchIndex i))
    (levels : ∀ i, balance (top.take i.val) = balance ((prior ++ marker :: rest).take (matchIndex i).val)) :
    ∃ before after : List Ray, ∃ cut : Int,
      top = before ++ after ∧ Arrangable 0 cut before prior ∧
      Arrangable (-cut-marker.turn) (balance (prior ++ marker :: rest)-balance top) after rest := by
  classical
  let later := Finset.univ.filter fun i : Fin top.length => prior.length < (matchIndex i).val
  let split := if h : later.Nonempty then (later.min' h).val else top.length
  have fits : split ≤ top.length := by
    unfold split
    split
    · exact Nat.le_of_lt (Fin.isLt _)
    · exact le_rfl
  have early {i : Fin top.length} (before : i.val < split) : (matchIndex i).val < prior.length := by
    by_contra! notEarly
    have laterI : i ∈ later := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := skipped i; omega⟩
    have nonempty : later.Nonempty := ⟨i,laterI⟩
    have le : (later.min' nonempty).val ≤ i.val := Finset.min'_le _ _ laterI
    rw [show split = (later.min' nonempty).val from dite_eq_left nonempty] at before
    omega
  have late {i : Fin top.length} (after : split ≤ i.val) : prior.length+1 ≤ (matchIndex i).val := by
    by_cases h : later.Nonempty
    · have minIn := (Finset.mem_filter.mp (Finset.min'_mem later h)).2
      have before : later.min' h ≤ i := by
        change (later.min' h).val ≤ i.val
        rwa [show split = (later.min' h).val from dite_eq_left h] at after
      have chosen := matchIndex.monotone before
      exact (Nat.succ_le_of_lt minIn).trans chosen
    · have bound := i.isLt
      rw [show split = top.length from dite_eq_right h] at after
      omega
  let before := top.take split
  let after := top.drop split
  let preIndex (i : Fin before.length) : Fin top.length := ⟨i.val,by
    have bound := i.isLt
    simp only [before,List.length_take,min_eq_left fits] at bound
    omega⟩
  let postIndex (i : Fin after.length) : Fin top.length := ⟨split+i.val,by
    have bound := i.isLt
    simp only [after,List.length_drop] at bound
    omega⟩
  have beforeBounds (i : Fin before.length) : (matchIndex (preIndex i)).val < prior.length := by
    apply early
    simpa only [preIndex,before,List.length_take,min_eq_left fits] using i.isLt
  have afterBounds (i : Fin after.length) : prior.length+1 ≤ (matchIndex (postIndex i)).val := by
    apply late
    exact Nat.le_add_right _ _
  let prePlace : Fin before.length ↪o Fin prior.length :=
    OrderEmbedding.ofStrictMono (fun i => ⟨(matchIndex (preIndex i)).val,beforeBounds i⟩)
      (fun _ _ h => matchIndex.strictMono h)
  let postPlace : Fin after.length ↪o Fin rest.length :=
    OrderEmbedding.ofStrictMono (fun i => ⟨(matchIndex (postIndex i)).val-(prior.length+1),by
      have bound := (matchIndex (postIndex i)).isLt
      have atRest := afterBounds i
      simp only [List.length_append,List.length_cons] at bound
      omega⟩)
      (fun i j h => by
        have increasing : (matchIndex (postIndex i)).val < (matchIndex (postIndex j)).val :=
          matchIndex.strictMono (show split+i.val < split+j.val by omega)
        have := afterBounds i
        show (matchIndex (postIndex i)).val-(prior.length+1) < (matchIndex (postIndex j)).val-(prior.length+1)
        omega)
  let cut := balance prior - balance before
  refine ⟨before,after,cut,(List.take_append_drop _ _).symm,?_,?_⟩
  · apply arrangable_of_equal_prefix_balances prePlace
    · intro i
      have read := labels (preIndex i)
      rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_append_left (beforeBounds i)] at read
      change before[i.val] = prior[(matchIndex (preIndex i)).val]'(beforeBounds i)
      rw [show before[i.val] = top[(preIndex i).val] from List.getElem_take]
      exact read
    · intro i
      have read := levels (preIndex i)
      rw [List.take_append_of_le_length (beforeBounds i).le] at read
      change balance ((top.take split).take i.val) = balance (prior.take _)
      rw [List.take_take,min_eq_left (by
        have bound := i.isLt
        simp only [before,List.length_take,min_eq_left fits] at bound
        exact bound.le)]
      exact read
  · have splitBalance : balance top = balance before + balance after := by
      rw [← balance_append]
      exact congrArg balance (List.take_append_drop _ _).symm
    have remaining : balance rest - (-cut-marker.turn) - balance after =
        balance (prior ++ marker :: rest)-balance top := by
      simp only [cut,balance_append,balance,splitBalance]
      omega
    rw [← remaining]
    apply arrangable_of_offset_prefix_balances _ postPlace
    · intro i
      have read := labels (postIndex i)
      have bound := afterBounds i
      rw [List.get_eq_getElem,List.get_eq_getElem,
        List.getElem_append_right (show prior.length ≤ (matchIndex (postIndex i)).val by omega),
        List.getElem_cons] at read
      simp only [dite_eq_right (show (matchIndex (postIndex i)).val-prior.length ≠ 0 by omega)] at read
      have index : (matchIndex (postIndex i)).val-prior.length-1 =
          (matchIndex (postIndex i)).val-(prior.length+1) := by omega
      simp only [index] at read
      change after[i.val] = rest[(matchIndex (postIndex i)).val-(prior.length+1)]'(by
        have ord := (postPlace i).isLt
        exact ord)
      rw [show after[i.val] = top[(postIndex i).val] from List.getElem_drop]
      exact read
    · intro i
      have read := levels (postIndex i)
      have bound := afterBounds i
      have splitTop : top.take (split+i.val) = before ++ after.take i.val := by
        have whole := List.take_append_drop split top
        conv_lhs => rw [← whole]
        rw [List.take_append,List.take_of_length_le (by
          simp only [List.length_take,min_eq_left fits]
          omega)]
        simp only [before,after,List.length_take,min_eq_left fits,Nat.add_sub_cancel_left]
      have splitBottom : (prior ++ marker :: rest).take (matchIndex (postIndex i)).val =
          prior ++ marker :: rest.take (postPlace i).val := by
        have ordinal : (matchIndex (postIndex i)).val-prior.length =
            (matchIndex (postIndex i)).val-(prior.length+1)+1 := by omega
        rw [List.take_append,List.take_of_length_le (by omega),ordinal,List.take_succ_cons]
        rfl
      change balance (top.take (split+i.val)) = _ at read
      rw [splitTop,splitBottom,balance_append,balance_append,balance] at read
      dsimp only [cut]
      omega

end MapFolding.RayMatching
