import MapFolding.ValleyArrangement
import MapFolding.OneTurnBalance
import Mathlib.Data.List.NodupEquivFin

/-! Read an anchored valley match from compatible ray passages in
a static wall order. -/

namespace MapFolding.RayMatching

/-- Read a north or south ray as a compass junction. -/
def Ray.junction (r : Ray) : Junction :=
  if r = .north then .north else .south

private theorem annotate_length' (start : Int) (rays : List Ray) :
    (annotate start rays).length = rays.length := by
  induction rays generalizing start with
  | nil => rfl
  | cons r rest ih => simp [annotate, ih]

private theorem annotate_at (start : Int) (rays : List Ray) (i : Nat) (bound : i < rays.length) :
    (annotate start rays)[i]'(annotate_length' start rays ▸ bound) =
      (start + balance (rays.take i), rays[i]) := by
  induction rays generalizing start i with
  | nil => simp at bound
  | cons r rest ih =>
    cases i with
    | zero => simp [annotate, balance]
    | succ i =>
      simpa [annotate, balance, Int.add_assoc] using ih (start + r.turn) i (by simpa using bound)

/-- An increasing match with a fixed offset between prefix balances gives
an arrangement with that leading balance. -/
theorem arrangable_of_offset_prefix_balances {top bottom : List Ray} (offset : Int)
    (matchIndex : Fin top.length ↪o Fin bottom.length)
    (labels : ∀ i, top.get i = bottom.get (matchIndex i))
    (levels : ∀ i, offset + balance (top.take i.val) = balance (bottom.take (matchIndex i).val)) :
    Arrangable offset (balance bottom - offset - balance top) top bottom := by
  have sub : (annotate offset top).Sublist (annotate 0 bottom) := by
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    let e₁ := Fin.castOrderIso (annotate_length' offset top)
    let e₂ := Fin.castOrderIso (annotate_length' 0 bottom)
    refine ⟨e₁.toOrderEmbedding.trans (matchIndex.trans e₂.symm.toOrderEmbedding), ?_⟩
    intro i
    have first : (annotate offset top).get i = (offset + balance (top.take (e₁ i).val), top.get (e₁ i)) :=
      annotate_at offset top i.val (e₁ i).isLt
    have second :
        (annotate 0 bottom).get (e₂.symm (matchIndex (e₁ i))) =
          (0 + balance (bottom.take (matchIndex (e₁ i)).val), bottom.get (matchIndex (e₁ i))) :=
      annotate_at 0 bottom _ (matchIndex (e₁ i)).isLt
    exact first.trans ((Prod.ext (by simpa only [Int.zero_add] using levels (e₁ i)) (labels (e₁ i))).trans second.symm)
  apply (check_iff _ _ _ _).mp
  rw [check, Bool.and_eq_true, List.isSublist_iff_sublist, decide_eq_true_eq]
  exact ⟨sub, by omega⟩

/-- An increasing match of rays at equal prefix balances gives an
anchored arrangement, with the unused balance at the end. -/
theorem arrangable_of_equal_prefix_balances {top bottom : List Ray}
    (matchIndex : Fin top.length ↪o Fin bottom.length)
    (labels : ∀ i, top.get i = bottom.get (matchIndex i))
    (levels : ∀ i, balance (top.take i.val) = balance (bottom.take (matchIndex i).val)) :
    Arrangable 0 (balance bottom - balance top) top bottom := by
  simpa only [Int.zero_add,Int.sub_zero] using
    arrangable_of_offset_prefix_balances 0 matchIndex labels (by simpa only [Int.zero_add] using levels)

/-- Compress a balanced prefix at a specified cut. The resulting match
records the original position of each retained ray used by the outer match. -/
theorem annotated_match_of_compressed_prefix {d c floor : List Ray} (k : Nat)
    (dMatch : Fin d.length ↪o Fin floor.length) (cMatch : Fin c.length ↪o Fin floor.length)
    (dLabels : ∀ i, d.get i = floor.get (dMatch i))
    (cLabels : ∀ i, c.get i = floor.get (cMatch i))
    (dLevels : ∀ i, balance (d.take i.val) = balance (floor.take (dMatch i).val))
    (cLevels : ∀ i, balance (c.take i.val) = balance (floor.take (cMatch i).val))
    (fits : k ≤ floor.length) (dInside : ∀ i, (dMatch i).val < k)
    (equalPrefix : balance (floor.take k) = balance d) (full : balance floor = balance c)
    (selected : ∀ i, (cMatch i).val < k → ∃ j, dMatch j = cMatch i) :
    Arrangable 0 0 d (floor.take k) ∧
      ∃ matching : Fin c.length ↪o Fin (d ++ floor.drop k).length,
        (∀ i, c.get i = (d ++ floor.drop k).get (matching i)) ∧
        (∀ i, balance (c.take i.val) = balance ((d ++ floor.drop k).take (matching i).val)) ∧
        balance (d ++ floor.drop k) = balance c ∧
        ∀ i, (matching i).val < d.length → ∃ j, (matching i).val = j.val ∧ dMatch j = cMatch i := by
  classical
  let u := floor.take k
  let v := floor.drop k
  have lenU : u.length = k := by simp [u, List.length_take, Nat.min_eq_left fits]
  have lenV : v.length = floor.length - k := by simp [v]
  have split : u ++ v = floor := List.take_append_drop _ _
  have equalU : balance u = balance d := equalPrefix
  let insideMatch : Fin d.length ↪o Fin u.length := OrderEmbedding.ofStrictMono
    (fun i => ⟨(dMatch i).val,lenU.symm ▸ dInside i⟩) (fun _ _ h => dMatch.strictMono h)
  have inner := arrangable_of_equal_prefix_balances insideMatch (fun i => by
    change d.get i = (floor.take k)[(dMatch i).val]'(by
      simpa [List.length_take,Nat.min_eq_left fits] using dInside i)
    rw [List.getElem_take]
    exact dLabels i) (fun i => by
    change balance (d.take i.val) = balance ((floor.take k).take (dMatch i).val)
    rw [List.take_take,Nat.min_eq_left (dInside i).le]
    exact dLevels i)
  rw [equalU,sub_self] at inner
  have inRange (i : Fin c.length) (h : (cMatch i).val < k) : ∃ j, dMatch j = cMatch i :=
    selected i h
  let replace (i : Fin c.length) : Fin (d ++ v).length :=
    if h : (cMatch i).val < k then
      ⟨(inRange i h).choose.val,by simp only [List.length_append]; have := (inRange i h).choose.isLt; omega⟩
    else
      ⟨d.length+((cMatch i).val-k),by
        simp only [List.length_append,lenV]
        have := (cMatch i).isLt
        omega⟩
  have increasing : StrictMono replace := by
    intro i j early
    have step : (cMatch i).val < (cMatch j).val := cMatch.strictMono early
    change (replace i).val < (replace j).val
    by_cases iIn : (cMatch i).val < k <;> by_cases jIn : (cMatch j).val < k
    · simp only [replace,dite_eq_left iIn,dite_eq_left jIn]
      apply dMatch.lt_iff_lt.mp
      rw [(inRange i iIn).choose_spec,(inRange j jIn).choose_spec]
      exact step
    · simp only [replace,dite_eq_left iIn,dite_eq_right jIn]
      have bound := (inRange i iIn).choose.isLt
      omega
    · omega
    · simp only [replace,dite_eq_right iIn,dite_eq_right jIn]
      omega
  let matching := OrderEmbedding.ofStrictMono replace increasing
  have labels (i : Fin c.length) : c.get i = (d ++ v).get (matching i) := by
    rw [cLabels]
    by_cases h : (cMatch i).val < k
    · let j := (inRange i h).choose
      have atJ : dMatch j = cMatch i := (inRange i h).choose_spec
      simp only [List.get_eq_getElem]
      change floor[(cMatch i).val] = (d ++ v)[(replace i).val]
      simp only [replace,dite_eq_left h]
      rw [List.getElem_append_left j.isLt]
      exact ((dLabels j).trans (congrArg floor.get atJ)).symm
    · have atRest : (replace i).val = d.length+((cMatch i).val-k) := by simp [replace,h]
      simp only [List.get_eq_getElem]
      change floor[(cMatch i).val] = (d ++ v)[(replace i).val]
      rw [List.getElem_append_right (by rw [atRest]; omega)]
      simp only [atRest,Nat.add_sub_cancel_left,v,List.getElem_drop]
      congr 1
      omega
  have levels (i : Fin c.length) : balance (c.take i.val) = balance ((d ++ v).take (matching i).val) := by
    rw [cLevels]
    change balance (floor.take (cMatch i).val) = balance ((d ++ v).take (replace i).val)
    by_cases h : (cMatch i).val < k
    · let j := (inRange i h).choose
      have atJ : dMatch j = cMatch i := (inRange i h).choose_spec
      simp only [replace,dite_eq_left h]
      rw [List.take_append_of_le_length j.isLt.le,dLevels j,atJ]
    · have atRest : (replace i).val = d.length+((cMatch i).val-k) := by simp [replace,h]
      have count : (cMatch i).val = k+((cMatch i).val-k) := by omega
      calc
        balance (floor.take (cMatch i).val) = balance u + balance (v.take ((cMatch i).val-k)) :=
          congrArg (fun t => balance (floor.take t)) count |>.trans (by rw [List.take_add,balance_append])
        _ = balance ((d ++ v).take (replace i).val) := by
          rw [atRest,List.take_append,List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
            balance_append,equalU]
  have equalTotal : balance (d ++ v) = balance c := by
    rw [← full, ← split, balance_append, balance_append, equalU]
  refine ⟨inner, matching, labels, levels, equalTotal, ?_⟩
  intro i inside
  change (replace i).val < d.length at inside
  by_cases used : (cMatch i).val < k
  · exact ⟨(inRange i used).choose, by simp [matching, replace, used], (inRange i used).choose_spec⟩
  · simp only [replace, dite_eq_right used] at inside
    omega

/-- The prefix ending at the last selected ray has the balanced match total. -/
theorem balance_through_last_match {d floor : List Ray}
    (dMatch : Fin d.length ↪o Fin floor.length)
    (labels : ∀ i, d.get i = floor.get (dMatch i))
    (levels : ∀ i, balance (d.take i.val) = balance (floor.take (dMatch i).val))
    (marked : 0 < d.length) :
    balance (floor.take ((dMatch ⟨d.length - 1, by omega⟩).val + 1)) = balance d := by
  let last : Fin d.length := ⟨d.length - 1, by omega⟩
  have size : last.val+1 = d.length := by dsimp [last]; omega
  have expands : d = d.take last.val ++ [d.get last] := by
    simpa only [size,List.take_length,List.get_eq_getElem] using
      (List.take_succ_eq_append_getElem last.isLt)
  change balance (floor.take ((dMatch last).val+1)) = balance d
  rw [List.take_succ_eq_append_getElem (dMatch last).isLt,balance_append,← List.get_eq_getElem,
    ← labels last,← levels last,← balance_append,← expands]


/-- Replace a matched prefix by its selected rays. A second match
survives when it uses only selected rays in the replaced prefix. -/
theorem arrangable_of_compressed_prefix {d c floor : List Ray}
    (dMatch : Fin d.length ↪o Fin floor.length) (cMatch : Fin c.length ↪o Fin floor.length)
    (dLabels : ∀ i, d.get i = floor.get (dMatch i))
    (cLabels : ∀ i, c.get i = floor.get (cMatch i))
    (dLevels : ∀ i, balance (d.take i.val) = balance (floor.take (dMatch i).val))
    (cLevels : ∀ i, balance (c.take i.val) = balance (floor.take (cMatch i).val))
    (marked : 0 < d.length) (full : balance floor = balance c)
    (selected : ∀ i, (cMatch i).val ≤ (dMatch ⟨d.length-1,by omega⟩).val →
      ∃ j, dMatch j = cMatch i) :
    ∃ u v, floor = u ++ v ∧ Arrangable 0 0 d u ∧ Arrangable 0 0 c (d ++ v) := by
  classical
  let last : Fin d.length := ⟨d.length-1,by omega⟩
  let k := (dMatch last).val+1
  have fits : k ≤ floor.length := (dMatch last).isLt
  have dInside (i : Fin d.length) : (dMatch i).val < k := by
    have far : i ≤ last := by change i.val ≤ d.length-1; have := i.isLt; omega
    exact Nat.lt_succ_of_le (dMatch.monotone far)
  have equalU : balance (floor.take k) = balance d := balance_through_last_match dMatch dLabels dLevels marked
  obtain ⟨inner, matching, labels, levels, total, _⟩ :=
    annotated_match_of_compressed_prefix k dMatch cMatch dLabels cLabels dLevels cLevels
      fits dInside equalU full (fun i hi => selected i (Nat.le_of_lt_succ hi))
  have outer := arrangable_of_equal_prefix_balances matching labels levels
  rw [total, sub_self] at outer
  exact ⟨floor.take k, floor.drop k, (List.take_append_drop _ _).symm, inner, outer⟩

/-- Compress a balanced block after an unchanged prefix. An overlapping
match survives when all its rays in that block are retained. -/
theorem arrangable_of_compressed_block_at {before d c floor : List Ray} (k : Nat)
    (dMatch : Fin d.length ↪o Fin floor.length)
    (cMatch : Fin c.length ↪o Fin (before ++ floor).length)
    (dLabels : ∀ i, d.get i = floor.get (dMatch i))
    (cLabels : ∀ i, c.get i = (before ++ floor).get (cMatch i))
    (dLevels : ∀ i, balance (d.take i.val) = balance (floor.take (dMatch i).val))
    (cLevels : ∀ i, balance (c.take i.val) = balance ((before ++ floor).take (cMatch i).val))
    (marked : 0 < d.length) (fits : k ≤ floor.length) (dInside : ∀ i, (dMatch i).val < k)
    (equalPrefix : balance (floor.take k) = balance d) (full : balance (before ++ floor) = balance c)
    (selected : ∀ i, before.length ≤ (cMatch i).val → (cMatch i).val < before.length + k →
      ∃ j, before.length + (dMatch j).val = (cMatch i).val) :
    Arrangable 0 0 d (floor.take k) ∧ Arrangable 0 0 c (before ++ d ++ floor.drop k) := by
  let index (i : Fin (before ++ d).length) : Fin d.length :=
    ⟨i.val - before.length, by have := i.isLt; simp only [List.length_append] at this; omega⟩
  let place (i : Fin (before ++ d).length) : Fin (before ++ floor).length :=
    if h : i.val < before.length then
      ⟨i.val, by simpa only [List.length_append] using h.trans_le (Nat.le_add_right _ floor.length)⟩
    else
      ⟨before.length + (dMatch (index i)).val, by
        simp only [List.length_append]
        exact Nat.add_lt_add_left (dMatch (index i)).isLt _⟩
  have atPrefix (i : Fin (before ++ d).length) (h : i.val < before.length) :
      (place i).val = i.val := by simp [place, h]
  have atBlock (i : Fin (before ++ d).length) (h : before.length ≤ i.val) :
      (place i).val = before.length + (dMatch (index i)).val := by
    simp [place, Nat.not_lt.mpr h]
  have increasing : StrictMono place := by
    intro i j hij
    change i.val < j.val at hij
    change (place i).val < (place j).val
    by_cases hj : j.val < before.length
    · rw [atPrefix i (hij.trans hj), atPrefix j hj]
      exact hij
    have hj' := Nat.le_of_not_gt hj
    by_cases hi : i.val < before.length
    · rw [atPrefix i hi, atBlock j hj']
      omega
    have hi' := Nat.le_of_not_gt hi
    rw [atBlock i hi', atBlock j hj']
    apply Nat.add_lt_add_left
    apply dMatch.strictMono
    change i.val - before.length < j.val - before.length
    omega
  let padded := OrderEmbedding.ofStrictMono place increasing
  have labels (i : Fin (before ++ d).length) :
      (before ++ d).get i = (before ++ floor).get (padded i) := by
    simp only [List.get_eq_getElem]
    change (before ++ d)[i.val] = (before ++ floor)[(place i).val]
    by_cases h : i.val < before.length
    · rw [List.getElem_append_left h, List.getElem_append_left (by rw [atPrefix i h]; exact h)]
      congr 1
      exact (atPrefix i h).symm
    have hi := Nat.le_of_not_gt h
    rw [List.getElem_append_right hi, List.getElem_append_right (by rw [atBlock i hi]; omega)]
    simpa only [atBlock i hi, Nat.add_sub_cancel_left, List.get_eq_getElem] using dLabels (index i)
  have levels (i : Fin (before ++ d).length) :
      balance ((before ++ d).take i.val) = balance ((before ++ floor).take (padded i).val) := by
    change balance ((before ++ d).take i.val) = balance ((before ++ floor).take (place i).val)
    by_cases h : i.val < before.length
    · rw [atPrefix i h, List.take_append_of_le_length h.le, List.take_append_of_le_length h.le]
    have hi := Nat.le_of_not_gt h
    rw [atBlock i hi, List.take_append, List.take_append, List.take_of_length_le hi,
      List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, balance_append,
      balance_append]
    exact congrArg (balance before + ·) (dLevels (index i))
  have chosen (i : Fin c.length) (hi : (cMatch i).val < before.length + k) :
      ∃ j, padded j = cMatch i := by
    by_cases h : (cMatch i).val < before.length
    · let j : Fin (before ++ d).length := ⟨(cMatch i).val, by simp only [List.length_append]; omega⟩
      exact ⟨j, Fin.ext (atPrefix j h)⟩
    obtain ⟨j, hj⟩ := selected i (Nat.le_of_not_gt h) hi
    let k : Fin (before ++ d).length := ⟨before.length + j.val, by
      simp only [List.length_append]
      exact Nat.add_lt_add_left j.isLt _⟩
    have idx : index k = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    exact ⟨k, Fin.ext ((atBlock k (Nat.le_add_right _ _)).trans (by rw [idx, hj]))⟩
  have bound : before.length + k ≤ (before ++ floor).length := by
    simpa only [List.length_append] using Nat.add_le_add_left fits before.length
  have retained (i : Fin (before ++ d).length) : (padded i).val < before.length + k := by
    change (place i).val < before.length + k
    by_cases h : i.val < before.length
    · rw [atPrefix i h]
      omega
    · rw [atBlock i (Nat.le_of_not_gt h)]
      exact Nat.add_lt_add_left (dInside (index i)) _
  have take : (before ++ floor).take (before.length + k) = before ++ floor.take k := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have drop : (before ++ floor).drop (before.length + k) = floor.drop k := by
    rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
  have equalPadded : balance ((before ++ floor).take (before.length + k)) = balance (before ++ d) := by
    rw [take, balance_append, balance_append, equalPrefix]
  obtain ⟨inner, matching, upperLabels, upperLevels, total, _⟩ := annotated_match_of_compressed_prefix
    (before.length + k) padded cMatch labels cLabels levels cLevels bound retained equalPadded full chosen
  rw [take] at inner
  have outer := arrangable_of_equal_prefix_balances matching upperLabels upperLevels
  rw [total, sub_self, drop] at outer
  exact ⟨inner.cancel_common_prefix, by simpa only [List.append_assoc] using outer⟩

/-- Compress a matched block immediately after a prefix. An overlapping
match survives if every ray it uses in the block is retained. -/
theorem arrangable_of_compressed_block {before d c floor : List Ray}
    (dMatch : Fin d.length ↪o Fin floor.length)
    (cMatch : Fin c.length ↪o Fin (before ++ floor).length)
    (dLabels : ∀ i, d.get i = floor.get (dMatch i))
    (cLabels : ∀ i, c.get i = (before ++ floor).get (cMatch i))
    (dLevels : ∀ i, balance (d.take i.val) = balance (floor.take (dMatch i).val))
    (cLevels : ∀ i, balance (c.take i.val) = balance ((before ++ floor).take (cMatch i).val))
    (marked : 0 < d.length) (full : balance (before ++ floor) = balance c)
    (selected : ∀ i, before.length ≤ (cMatch i).val →
      (cMatch i).val ≤ before.length + (dMatch ⟨d.length - 1, by omega⟩).val →
      ∃ j, before.length + (dMatch j).val = (cMatch i).val) :
    ∃ u v, floor = u ++ v ∧ Arrangable 0 0 d u ∧ Arrangable 0 0 c (before ++ d ++ v) := by
  let last : Fin d.length := ⟨d.length - 1, by omega⟩
  let k := (dMatch last).val + 1
  have fits : k ≤ floor.length := (dMatch last).isLt
  have retained (i : Fin d.length) : (dMatch i).val < k := by
    have far : i ≤ last := by change i.val ≤ d.length - 1; have := i.isLt; omega
    exact Nat.lt_succ_of_le (dMatch.monotone far)
  obtain ⟨inner, outer⟩ := arrangable_of_compressed_block_at k dMatch cMatch dLabels cLabels dLevels cLevels
    marked fits retained (balance_through_last_match dMatch dLabels dLevels marked) full
    (fun i before after => selected i before (by dsimp [k, last] at after; omega))
  exact ⟨floor.take k, floor.drop k, (List.take_append_drop _ _).symm, inner, outer⟩

end MapFolding.RayMatching

namespace MapFolding.GluingCandidate

open RayMatching RayFaceAccounting StackAssembly TunnelInsertion TunnelWallOrder

private theorem rayLetter_injective : Function.Injective Ray.junction := by
  intro a b h
  cases a <;> cases b <;> simp_all [Ray.junction]

private theorem rayLetter_switches (r : Ray) : (Ray.junction r).switchWalls = true := by cases r <;> rfl

private theorem signed_rayLetter (r : Ray) : signedRay (Ray.junction r) = r.turn := by cases r <;> rfl

private theorem balance_as_sum (rays : List Ray) : balance rays = ∑ j : Fin rays.length, (rays.get j).turn := by
  induction rays with
  | nil => simp [balance]
  | cons r tail ih =>
    change balance (r :: tail) = ∑ j : Fin (tail.length+1), ((r :: tail).get j).turn
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, balance, ih]
    rfl

private theorem rays_around_east {n : Nat} {word : Fin n → Junction}
    {left right : List Ray} (interval : JunctionInterval n (left.length + (right.length + 1)))
    (leftAt : ∀ i : Fin left.length,
      word (interval.junction (i.castAdd (right.length+1))) = Ray.junction (left.get i))
    (rightAt : ∀ i : Fin right.length,
      word (interval.junction (Fin.natAdd left.length i.succ)) = Ray.junction (right.get i))
    (j : Fin (left.length + (right.length+1)))
    (ne : j ≠ Fin.natAdd left.length (0 : Fin (right.length+1))) :
    (word (interval.junction j)).switchWalls = true := by
  refine Fin.addCases (m := left.length) (n := right.length+1) ?_ ?_ j ne
  · intro i _
    rw [leftAt]
    exact rayLetter_switches _
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact fun neq => (neq rfl).elim
    · intro k _
      rw [rightAt]
      exact rayLetter_switches _

/-- If an east turn lies between two ray sequences, its enclosing end
tunnels have the same signed ray count on an exposed wall path. -/
private theorem balance_of_ray_lists_across_east {n : Nat} {first : Bool} {word : Fin n → Junction}
    {left right : List Ray} (interval : JunctionInterval n (left.length + (right.length + 1)))
    (old : PartialWallOrder first word interval.columns)
    (leftAt : ∀ i : Fin left.length,
      word (interval.junction (i.castAdd (right.length+1))) = Ray.junction (left.get i))
    (eastAt : word (interval.junction (Fin.natAdd left.length (0 : Fin (right.length+1)))) = .east)
    (rightAt : ∀ i : Fin right.length,
      word (interval.junction (Fin.natAdd left.length i.succ)) = Ray.junction (right.get i))
    (odd : (left.length + (right.length+1)) % 2 = 1)
    (startExposed : old.Exposed ((interval.start+1)%2) (false, interval.gap 0))
    (finishExposed : old.Exposed ((interval.start+1)%2) (false, interval.gap (Fin.last _)))
    (nested : InsideTunnel (coordinateInterval old.coord (interval.gap (Fin.last _)))
      (coordinateInterval old.coord (interval.gap 0))) :
    balance left = balance right := by
  let turn := Fin.natAdd left.length (0 : Fin (right.length+1))
  have rest := rays_around_east interval leftAt rightAt
  have count := interval.balance_across_one_turn old turn (by rw [eastAt]; rfl)
    rest odd startExposed finishExposed (by rw [ite_eq_left eastAt]; exact nested)
  rw [Fin.sum_univ_add, Fin.sum_univ_succ] at count
  have l : (∑ i : Fin left.length,
      if i.castAdd (right.length+1) < turn then signedRay (word (interval.junction (i.castAdd _)))
      else -signedRay (word (interval.junction (i.castAdd _)))) = balance left := by
    rw [balance_as_sum]
    apply Finset.sum_congr rfl
    intro i _
    have before : i.castAdd (right.length+1) < turn := i.isLt
    rw [ite_eq_left before, leftAt, signed_rayLetter]
  have r : (∑ i : Fin right.length,
      if Fin.natAdd left.length i.succ < turn then signedRay (word (interval.junction (Fin.natAdd _ i.succ)))
      else -signedRay (word (interval.junction (Fin.natAdd _ i.succ)))) = -balance right := by
    rw [balance_as_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have after : ¬ Fin.natAdd left.length i.succ < turn := by
      change ¬ left.length+(i.val+1) < left.length+0
      omega
    rw [ite_eq_right after, rightAt, signed_rayLetter]
  rw [l, r, ite_eq_right (lt_irrefl turn), eastAt] at count
  change balance left + (-0 + -balance right) = 0 at count
  omega

/-- A matched pair of static ray cuts bounds a one-turn interval.
Reversed nesting identifies the compass labels, and exposure of the
two intervening end walls equates the preceding ray balances. -/
private theorem balance_and_label_of_exposed_east_contact {n : Nat} {first : Bool} {word : Fin n → Junction}
    {left right : List Ray} (interval : JunctionInterval n (left.length + (right.length + 1)))
    (layout : TunnelWallOrder first word)
    (leftAt : ∀ i : Fin left.length,
      word (interval.junction (i.castAdd (right.length+1))) = Ray.junction (left.get i))
    (eastAt : word (interval.junction (Fin.natAdd left.length (0 : Fin (right.length+1)))) = .east)
    (rightAt : ∀ i : Fin right.length,
      word (interval.junction (Fin.natAdd left.length i.succ)) = Ray.junction (right.get i))
    {a b : Fin n}
    (aAt : interval.gap 0 = a.succ) (bAt : interval.gap (Fin.last _) = b.castSucc)
    (rayA : (word a).switchWalls = true) (rayB : (word b).switchWalls = true)
    (sameSide : a.val % 2 = b.val % 2)
    (nestedBefore : InsideTunnel (wallInterval layout.wallRank b.castSucc) (wallInterval layout.wallRank a.succ))
    (nestedAfter : InsideTunnel (wallInterval layout.wallRank b.succ) (wallInterval layout.wallRank a.castSucc))
    (startExposed : (PartialWallOrder.restrict layout interval.columns).Exposed (a.val%2) (false, a.succ))
    (finishExposed : (PartialWallOrder.restrict layout interval.columns).Exposed (b.val%2) (false, b.castSucc)) :
    balance left = balance right ∧ word a = word b := by
  have start : interval.start = a.val+1 := by
    have values := congrArg Fin.val aAt
    simpa [JunctionInterval.gap] using values
  have finish : interval.start + (left.length+(right.length+1)) = b.val := congrArg Fin.val bAt
  have odd : (left.length+(right.length+1)) % 2 = 1 := by omega
  have side : (interval.start+1)%2 = a.val%2 := by omega
  refine ⟨balance_of_ray_lists_across_east interval (PartialWallOrder.restrict layout interval.columns)
    leftAt eastAt rightAt odd ?_ ?_ ?_, ?_⟩
  · rwa [side, aAt]
  · rwa [side, sameSide, bAt]
  · rw [aAt, bAt]
    exact nestedBefore
  let turn := Fin.natAdd left.length (0 : Fin (right.length + 1))
  have noSwitch : ((interval.letters word) turn).switchWalls = false := by
    change (word (interval.junction turn)).switchWalls = false
    rw [eastAt]
    rfl
  have switches := rays_around_east interval leftAt rightAt
  have samePhase := phase_at_end_of_one_turn (tunnelPhase first word (interval.gap 0))
    noSwitch switches odd
  rw [interval.phase_at, aAt, bAt, tunnelPhase_succ, rayA, Bool.xor_true] at samePhase
  have stepA := layout.step a
  have stepB := layout.step b
  have orderedBefore := layout.ordered b.castSucc
  have orderedAfter := layout.ordered b.succ
  rw [samePhase] at stepB
  cases readA : word a <;> cases readB : word b <;>
    simp only [readA, readB, Junction.switchWalls, Bool.false_eq_true] at rayA rayB ⊢
  all_goals
    cases phase : tunnelPhase first word a.castSucc <;>
      simp only [phase, readA, readB, TunnelStep, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, BelowTunnel] at stepA stepB
  all_goals simp only [InsideTunnel, wallInterval] at nestedBefore nestedAfter
  all_goals simp only [wallInterval] at stepA stepB
  all_goals omega

/-- Two reversely nested ray cuts with an exposed single east turn
between them. The interval reads the two ray prefixes being compared. -/
structure ExposedEastRayContact {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (left right : List Ray) (outer inner : Ray) where
  interval : JunctionInterval n (left.length + (right.length + 1))
  a : Fin n
  b : Fin n
  aAt : interval.gap 0 = a.succ
  bAt : interval.gap (Fin.last _) = b.castSucc
  aLabel : word a = outer.junction
  bLabel : word b = inner.junction
  leftAt : ∀ i : Fin left.length,
    word (interval.junction (i.castAdd (right.length+1))) = (left.get i).junction
  eastAt : word (interval.junction (Fin.natAdd left.length (0 : Fin (right.length+1)))) = .east
  rightAt : ∀ i : Fin right.length,
    word (interval.junction (Fin.natAdd left.length i.succ)) = (right.get i).junction
  sameSide : a.val % 2 = b.val % 2
  nestedBefore : InsideTunnel (wallInterval layout.wallRank b.castSucc) (wallInterval layout.wallRank a.succ)
  nestedAfter : InsideTunnel (wallInterval layout.wallRank b.succ) (wallInterval layout.wallRank a.castSucc)
  startExposed : (PartialWallOrder.restrict layout interval.columns).Exposed (a.val%2) (false, a.succ)
  finishExposed : (PartialWallOrder.restrict layout interval.columns).Exposed (b.val%2) (false, b.castSucc)

/-- The contact supplies the two comparisons of an annotated ray. -/
theorem ExposedEastRayContact.balance_and_label {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {left right : List Ray} {outer inner : Ray}
    (contact : ExposedEastRayContact layout left right outer inner) :
    balance left = balance right ∧ outer = inner := by
  obtain ⟨balances, label⟩ := balance_and_label_of_exposed_east_contact contact.interval layout
    contact.leftAt contact.eastAt contact.rightAt contact.aAt contact.bAt
    (contact.aLabel.symm ▸ rayLetter_switches outer) (contact.bLabel.symm ▸ rayLetter_switches inner)
    contact.sameSide contact.nestedBefore contact.nestedAfter contact.startExposed contact.finishExposed
  exact ⟨balances, rayLetter_injective (contact.aLabel.symm.trans (label.trans contact.bLabel))⟩

/-- Increasing exposed contacts for the entire outer run give the
anchored match used by the cached gluing search. -/
theorem arrangable_of_exposed_east_contacts {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {left middle : List Ray}
    (matchIndex : Fin left.reverse.length ↪o Fin middle.length)
    (contacts : ∀ i, ExposedEastRayContact layout ((left.reverse.take i.val).reverse)
      (middle.take (matchIndex i).val) (left.reverse.get i) (middle.get (matchIndex i))) :
    Arrangable 0 (balance middle - balance left) left.reverse middle := by
  rw [← balance_reverse left]
  exact arrangable_of_equal_prefix_balances matchIndex (fun i => (contacts i).balance_and_label.2)
    (fun i => (balance_reverse _).symm.trans (contacts i).balance_and_label.1)

/-- A static valley with an increasing exposed contact for every ray
of its left run passes the cached search. -/
theorem solveWordCached_of_exposed_east_contacts {left middle right : List Ray}
    (nonempty : left ≠ []) {first : Bool}
    (layout : TunnelWallOrder first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right).get)
    (matchIndex : Fin left.reverse.length ↪o Fin middle.length)
    (contacts : ∀ i, ExposedEastRayContact layout ((left.reverse.take i.val).reverse)
      (middle.take (matchIndex i).val) (left.reverse.get i) (middle.get (matchIndex i))) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) = true :=
  solveWordCached_of_valley_arrangable right nonempty (arrangable_of_exposed_east_contacts matchIndex contacts)

end MapFolding.GluingCandidate
