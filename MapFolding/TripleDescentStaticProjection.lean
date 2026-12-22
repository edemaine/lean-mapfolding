import MapFolding.TripleDescentCombinedFloor
import MapFolding.ValleyProjectionBalance

/-! Read a combined-floor match from a static valley projection. A balanced
section contributes neither a phase change nor an offset to the retained
crossings. -/

namespace MapFolding.JunctionInterval.RayProjection

open RayMatching RayFaceAccounting GluingCandidate

private def turnParity : List Junction → Bool
  | [] => false
  | j :: rest => !j.switchWalls ^^ turnParity rest

private theorem turnParity_append (left right : List Junction) :
    turnParity (left ++ right) = (turnParity left ^^ turnParity right) := by
  induction left with
  | nil => simp [turnParity]
  | cons j left ih => simp [turnParity, ih]

private def pathWeight (face odd : Bool) (j : Junction) : Int :=
  if j.switchWalls then
    if odd then -signedRay j else signedRay j
  else
    if face ^^ odd ^^ (j == .east) then 1 else -1

private def pathSum (face odd : Bool) : List Junction → Int
  | [] => 0
  | j :: rest => pathWeight face odd j + pathSum face (odd ^^ !j.switchWalls) rest

private theorem pathSum_append (face odd : Bool) (left right : List Junction) :
    pathSum face odd (left ++ right) =
      pathSum face odd left + pathSum face (odd ^^ turnParity left) right := by
  induction left generalizing odd with
  | nil => simp [pathSum, turnParity]
  | cons j left ih => simp [pathSum, turnParity, ih, Int.add_assoc]

private theorem turnParity_ray_labels (rays : List Ray) :
    turnParity (valleyLabels rays) = false := by
  induction rays with
  | nil => rfl
  | cons r rays ih =>
    change turnParity (r.junction :: valleyLabels rays) = false
    cases r <;> simp [Ray.junction, turnParity, Junction.switchWalls, ih]

private theorem pathSum_ray_labels (face odd : Bool) (rays : List Ray) :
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

private theorem adjustedWeight_eq_pathWeight {n m : Nat} (middle : JunctionInterval n m)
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

private theorem adjustedPrefixWeight_eq_pathSum {n m : Nat} (middle : JunctionInterval n m)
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


private theorem equal_turns_cancel (before inside after : List Ray) (turn : Junction)
    (kind : turn = .east ∨ turn = .west)
    (balanced : balance inside = balance before + balance after) :
    let removed := valleyLabels before ++ [turn] ++ valleyLabels inside ++ [turn] ++ valleyLabels after
    turnParity removed = false ∧ ∀ face, pathSum face false removed = 0 := by
  dsimp
  rcases kind with rfl | rfl
  all_goals
    constructor
    · simp only [turnParity_append, turnParity_ray_labels, turnParity, Junction.switchWalls]
      rfl
    · intro face
      simp only [pathSum_append, turnParity_append, turnParity_ray_labels, turnParity, Junction.switchWalls]
      cases face <;> simp [pathSum_ray_labels, pathSum, pathWeight, Junction.switchWalls] <;> omega

private theorem signedRay_junction (r : Ray) : signedRay r.junction = r.turn := by cases r <;> rfl

private theorem valleyLabels_take (rays : List Ray) (p : Nat) :
    (valleyLabels rays).take p = valleyLabels (rays.take p) := by
  exact List.map_take.symm

private theorem pathSum_taken_rays (face : Bool) (rays : List Ray) (p : Nat) :
    pathSum face false ((valleyLabels rays).take p) = balance (rays.take p) := by
  simp only [valleyLabels_take, pathSum_ray_labels, Bool.false_eq_true, ite_false]

private theorem at_retained_cut (pre post : List Ray) (removed : List Junction)
    (even : turnParity removed = false) (sum : ∀ face, pathSum face false removed = 0)
    (face : Bool) (p q : Nat)
    (pFits : p < (valleyLabels pre ++ removed ++ valleyLabels post).length)
    (qFits : q < (pre ++ post).length)
    (position : p < pre.length ∧ q = p ∨ pre.length + removed.length ≤ p ∧ q = p - removed.length) :
    (valleyLabels pre ++ removed ++ valleyLabels post)[p] = ((pre ++ post)[q]).junction ∧
    pathSum face false ((valleyLabels pre ++ removed ++ valleyLabels post).take p) =
      balance ((pre ++ post).take q) := by
  have preLen : (valleyLabels pre).length = pre.length := List.length_map _
  have skipLen : (valleyLabels pre ++ removed).length = pre.length + removed.length := by simp [preLen]
  rcases position with ⟨atPre,same⟩ | ⟨atPost,same⟩
  · subst q
    have inLabels : p < (valleyLabels pre).length := by rwa [preLen]
    have inFirst : p < (valleyLabels pre ++ removed).length := by rw [skipLen]; omega
    constructor
    · rw [List.getElem_append_left inFirst, List.getElem_append_left inLabels, List.getElem_append_left atPre]
      simp [valleyLabels, Ray.junction]
    · rw [List.take_append_of_le_length inFirst.le, List.take_append_of_le_length inLabels.le,
        List.take_append_of_le_length atPre.le]
      exact pathSum_taken_rays face pre p
  · subst q
    have skipLe : (valleyLabels pre ++ removed).length ≤ p := by rwa [skipLen]
    have beforeCut : pre.length ≤ p - removed.length := by omega
    have offset : p - (valleyLabels pre ++ removed).length = p - removed.length - pre.length := by
      rw [skipLen]
      omega
    constructor
    · rw [List.getElem_append_right skipLe, List.getElem_append_right beforeCut]
      simp only [valleyLabels, List.getElem_map, Ray.junction]
      congr 2
      exact congrArg post.get (Fin.ext offset)
    · rw [List.take_append, List.take_of_length_le skipLe, List.take_append,
        List.take_of_length_le beforeCut, pathSum_append, pathSum_append,
        turnParity_append, turnParity_ray_labels, even, Bool.xor_false, sum, Int.add_zero,
        balance_append, offset]
      simp [pathSum_ray_labels, pathSum_taken_rays]


private theorem takePrefix_letters {n m k : Nat} (middle : JunctionInterval n m)
    (within : k ≤ m) (word : Fin n → Junction) :
    List.ofFn ((middle.takePrefix k within).letters word) = (List.ofFn (middle.letters word)).take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left within]
  · intro i left right
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_ofFn]
    rfl

private theorem arrangable_of_projection_avoiding_balanced_block
    {n m : Nat} {word : Fin n → Junction} {first : Bool}
    {layout : TunnelWallOrder first word} {arm pre post : List Ray}
    {outer : JunctionInterval n arm.length} {middle : JunctionInterval n m}
    {k : Nat} {within : k ≤ m} (proj : outer.RayProjection (middle.takePrefix k within) layout)
    (readsOuter : ∀ i, word (outer.junction i) = (arm.get i).junction)
    (removed : List Junction)
    (reads : List.ofFn (middle.letters word) = valleyLabels pre ++ removed ++ valleyLabels post)
    (even : turnParity removed = false) (sum : ∀ face, pathSum face false removed = 0)
    {east : Fin n} (outerEnd : outer.start + arm.length = east.val)
    (middleStart : middle.start = east.val + 1) (eastKind : word east = .east)
    (starts : proj.host 0 = Fin.last arm.length) (finishes : proj.host (Fin.last k) = 0)
    (stays : ∀ entry p : Fin (k+1), entry.val = pre.length → entry.val ≤ p.val →
      p.val ≤ pre.length + removed.length → (proj.host entry).val ≤ (proj.host p).val) :
    Arrangable 0 (balance (pre ++ post) - balance arm.reverse) arm.reverse (pre ++ post) := by
  let readArm (i : Fin arm.reverse.length) : Fin arm.length := (Fin.cast List.length_reverse i).rev
  let hit (i : Fin arm.reverse.length) := proj.firstCrossing starts finishes (readArm i)
  have size : m = pre.length + removed.length + post.length := by
    simpa [valleyLabels, Nat.add_assoc] using congrArg List.length reads
  have outside (i : Fin arm.reverse.length) :
      (hit i).cut.val < pre.length ∨ pre.length + removed.length ≤ (hit i).cut.val := by
    by_cases early : (hit i).cut.val < pre.length
    · exact Or.inl early
    by_cases late : pre.length + removed.length ≤ (hit i).cut.val
    · exact Or.inr late
    have inPrefix := (hit i).cut.isLt
    let entry : Fin (k+1) := ⟨pre.length, by omega⟩
    have before := (hit i).above entry (Nat.le_of_not_gt early)
    have held := stays entry (hit i).cut.succ rfl
      (by change pre.length ≤ (hit i).cut.val + 1; omega)
      (by change (hit i).cut.val + 1 ≤ pre.length + removed.length; omega)
    rw [(hit i).target] at held
    exact (before.not_ge held).elim
  let shift (i : Fin arm.reverse.length) : Nat :=
    let p := (hit i).cut.val
    if p < pre.length then p else p - removed.length
  have loc (i : Fin arm.reverse.length) :
      (hit i).cut.val < pre.length ∧ shift i = (hit i).cut.val ∨
      pre.length + removed.length ≤ (hit i).cut.val ∧ shift i = (hit i).cut.val - removed.length := by
    rcases outside i with early | late
    · exact Or.inl ⟨early, by simp [shift, early]⟩
    · exact Or.inr ⟨late, by simp [shift, show ¬ (hit i).cut.val < pre.length by omega]⟩
  have bound (i : Fin arm.reverse.length) : shift i < (pre ++ post).length := by
    have pos := (hit i).cut.isLt
    simp only [List.length_append]
    rcases loc i with ⟨early, atCut⟩ | ⟨late, atCut⟩ <;> omega
  have increasing : StrictMono (fun i => (⟨shift i, bound i⟩ : Fin (pre ++ post).length)) := by
    intro i j order
    change shift i < shift j
    have reverseOrder : readArm j < readArm i := Fin.rev_lt_rev.mpr order
    have progress : (hit i).cut.val < (hit j).cut.val := FirstCrossing.order proj (hit i) (hit j) reverseOrder
    rcases loc i with ⟨iEarly, iAt⟩ | ⟨iLate, iAt⟩ <;>
      rcases loc j with ⟨jEarly, jAt⟩ | ⟨jLate, jAt⟩ <;> omega
  let matching := OrderEmbedding.ofStrictMono _ increasing
  have outerRays (i : Fin arm.length) : (word (outer.junction i)).switchWalls = true := by
    rw [readsOuter]
    cases arm.get i <;> rfl
  have outerLabel (i : Fin arm.reverse.length) : arm.reverse.get i = arm.get (readArm i) := by
    simp [List.get_eq_getElem, List.getElem_reverse, readArm, Fin.val_rev]
    congr 1
    omega
  have outerLevel (i : Fin arm.reverse.length) :
      signedSuffix outer word (readArm i).succ = balance (arm.reverse.take i.val) := by
    rw [signedSuffix_eq_balance_drop outer readsOuter, List.take_reverse, balance_reverse]
    congr 2
    change arm.length - (i.val + 1) + 1 = arm.length - i.val
    have bound : i.val < arm.length := by simpa using i.isLt
    omega
  let part := middle.takePrefix k within
  have retained (i : Fin arm.reverse.length) :
      word (part.junction (hit i).cut) = ((pre ++ post).get (matching i)).junction ∧
      adjustedPrefixWeight part word (tunnelPhase first word (part.gap 0)) (hit i).cut.val =
        balance ((pre ++ post).take (matching i).val) := by
    have cutBound : (hit i).cut.val < (valleyLabels pre ++ removed ++ valleyLabels post).length := by
      rw [← reads, List.length_ofFn]
      exact (hit i).cut.isLt.trans_le within
    have info := at_retained_cut pre post removed even sum (tunnelPhase first word (part.gap 0))
      (hit i).cut.val (shift i) cutBound (bound i) (loc i)
    refine ⟨?_, ?_⟩
    · have atCut := List.getElem_of_eq reads (i := (hit i).cut.val)
      have bound : (hit i).cut.val < (List.ofFn (middle.letters word)).length := by
        rw [List.length_ofFn]; exact (hit i).cut.isLt.trans_le within
      have cutRead := atCut bound
      rw [List.getElem_ofFn] at cutRead
      exact cutRead.trans info.1
    · rw [adjustedPrefixWeight_eq_pathSum part word _ _ (hit i).cut.isLt.le,
        show List.ofFn (part.letters word) = _ from takePrefix_letters middle within word,
        List.take_take, Nat.min_eq_left (hit i).cut.isLt.le, reads]
      exact info.2
  apply arrangable_of_equal_prefix_balances matching
  · intro i
    have weight := FirstCrossing.adjusted_label proj (hit i) outerRays outerEnd middleStart eastKind
    have parity : turnParity ((List.ofFn (part.letters word)).take (hit i).cut.val) = false := by
      rw [show List.ofFn (part.letters word) = _ from takePrefix_letters middle within word,
        List.take_take, Nat.min_eq_left (hit i).cut.isLt.le, reads]
      have beforeLen : (valleyLabels pre).length = pre.length := List.length_map _
      have skipLen : (valleyLabels pre ++ removed).length = pre.length + removed.length := by simp [beforeLen]
      rcases outside i with early | late
      · have inLabels : (hit i).cut.val ≤ (valleyLabels pre).length := by rw [beforeLen]; exact early.le
        have inFirst : (hit i).cut.val ≤ (valleyLabels pre ++ removed).length := by rw [skipLen]; omega
        rw [List.take_append_of_le_length inFirst, List.take_append_of_le_length inLabels, valleyLabels_take]
        exact turnParity_ray_labels _
      · have after : (valleyLabels pre ++ removed).length ≤ (hit i).cut.val := skipLen.symm ▸ late
        rw [List.take_append, List.take_of_length_le after, turnParity_append, turnParity_append,
          turnParity_ray_labels, even, valleyLabels_take, turnParity_ray_labels]
        rfl
    rw [adjustedWeight_eq_pathWeight, parity, (retained i).1, readsOuter, ← outerLabel] at weight
    have rayWeight (face : Bool) (r : Ray) : pathWeight face false r.junction = r.turn := by
      cases r <;> rfl
    rw [rayWeight, signedRay_junction] at weight
    generalize arm.reverse.get i = a at weight ⊢
    generalize (pre ++ post).get (matching i) = b at weight ⊢
    cases a <;> cases b <;> simp_all [Ray.turn]
  · intro i
    have weight := FirstCrossing.adjusted_prefix_balance proj (hit i) outerRays outerEnd middleStart eastKind starts
    rw [(retained i).2, outerLevel] at weight
    exact weight.symm


/-- A projected path can erase a pair of equal turns and the intervening
balanced excursion when no first crossing takes place there. It suffices
that the projection never falls below the entering host within the erased
block. The path may stop at the first visit to the far end. -/
theorem arrangable_after_balanced_excursion
    {n m : Nat} {word : Fin n → Junction} {first : Bool}
    {layout : TunnelWallOrder first word} {arm pre post : List Ray}
    {outer : JunctionInterval n arm.length} {middle : JunctionInterval n m}
    {k : Nat} {within : k ≤ m} (proj : outer.RayProjection (middle.takePrefix k within) layout)
    (readsOuter : ∀ i, word (outer.junction i) = (arm.get i).junction)
    (before inside after : List Ray) (turn : Junction) (kind : turn = .east ∨ turn = .west)
    (balanced : balance inside = balance before + balance after)
    (reads : List.ofFn (middle.letters word) = valleyLabels pre ++
      (valleyLabels before ++ [turn] ++ valleyLabels inside ++ [turn] ++ valleyLabels after) ++ valleyLabels post)
    {east : Fin n} (outerEnd : outer.start + arm.length = east.val)
    (middleStart : middle.start = east.val + 1) (eastKind : word east = .east)
    (starts : proj.host 0 = Fin.last arm.length) (finishes : proj.host (Fin.last k) = 0)
    (stays : ∀ entry p : Fin (k+1), entry.val = pre.length → entry.val ≤ p.val →
      p.val ≤ pre.length + before.length + inside.length + after.length + 2 →
      (proj.host entry).val ≤ (proj.host p).val) :
    Arrangable 0 (balance (pre ++ post) - balance arm.reverse) arm.reverse (pre ++ post) := by
  obtain ⟨even, zero⟩ := equal_turns_cancel before inside after turn kind balanced
  apply arrangable_of_projection_avoiding_balanced_block proj readsOuter _ reads even zero
    outerEnd middleStart eastKind starts finishes
  intro entry p atStart le atEnd
  apply stays entry p atStart le
  simp only [List.length_append, List.length_singleton, valleyLabels, List.length_map] at atEnd
  omega

/-- If the entering host contains every gap along an interval, it remains
the host throughout that interval. -/
theorem host_eq_on_contained_interval {n r m : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {outer : JunctionInterval n r} {middle : JunctionInterval n m}
    (route : outer.RayProjection middle layout)
    (rays : ∀ j, (word (outer.junction j)).switchWalls = true)
    (entry p : Fin (m+1)) (ordered : entry ≤ p)
    (inside : ∀ q, entry ≤ q → q ≤ p → outer.ContainsGap layout (route.host entry) (middle.gap q)) :
    route.host p = route.host entry := by
  induction p using Fin.induction with
  | zero =>
    have same : entry = 0 := Fin.ext (Nat.eq_zero_of_le_zero ordered)
    rw [same]
  | succ j ih =>
    by_cases same : entry = j.succ
    · rw [same]
    have before : entry ≤ j.castSucc := by
      have le : entry.val ≤ j.val+1 := ordered
      have ne : entry.val ≠ j.val+1 := fun h => same (Fin.ext h)
      exact show entry.val ≤ j.val by omega
    have contained : j.castSucc ≤ j.succ :=
      show j.val ≤ j.val+1 from Nat.le_succ _
    exact outer.follows_ray_unique layout rays (route.follows j)
      (Or.inl (ih before (fun q after prior => inside q after (prior.trans contained))).symm)
      (route.contains j.succ) (inside j.succ ordered le_rfl)

end MapFolding.JunctionInterval.RayProjection

namespace MapFolding.GluingCandidate

open RayMatching JunctionInterval

private theorem reverse_interval_letters {n m : Nat} (middle : JunctionInterval n m)
    (word : Fin n → Junction) :
    List.ofFn (middle.reversed.letters (fun j => (word j.rev).reverseTurn)) =
      reverseWord (List.ofFn (middle.letters word)) := by
  apply List.ext_getElem
  · simp
  · intro i lo hi
    simp only [reverseWord, List.getElem_map, List.getElem_reverse, List.getElem_ofFn,
      letters, Function.comp_apply, reversed_junction, Fin.rev_rev]
    congr 3
    apply Fin.ext
    simp [Fin.val_rev, List.length_ofFn]
    omega

private theorem reverse_ray_letters (rays : List Ray) :
    reverseWord (valleyLabels rays) = valleyLabels rays.reverse := by
  unfold reverseWord valleyLabels
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro r _
  cases r <;> rfl

private theorem count_turns_in_rays (rays : List Ray) :
    (valleyLabels rays).countP (fun j => !j.switchWalls) = 0 := by
  induction rays with
  | nil => rfl
  | cons r rays ih =>
    change (r.junction :: valleyLabels rays).countP (fun j => !j.switchWalls) = 0
    rw [List.countP_cons, ih]
    cases r <;> rfl

/-- An opening and a closing projection through a triple descent yield
one of the combined-floor matches if neither passes its entering host
while crossing the matched middle descent and its lower prefix. Each
projection may stop as soon as it reaches its far end. -/
theorem CombinedTripleDescentFloor.of_two_anchored_projections
    {w : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    {left earlier middle lower tail final : List Ray}
    (shape : w = valleyLabels left ++ [.east] ++ valleyLabels earlier ++ [.east] ++
      valleyLabels middle ++ [.east] ++ valleyLabels (lower ++ tail) ++ [.west] ++ valleyLabels final)
    (center : Arrangable 0 0 middle.reverse lower)
    {m : Nat} {a : JunctionInterval w.length left.length} {host : JunctionInterval w.length m}
    {f : JunctionInterval w.length final.length}
    {p q : Nat} {openingFits : p ≤ m} {closingFits : q ≤ m}
    (opening : a.RayProjection (host.takePrefix p openingFits) layout)
    (closing : f.reversed.RayProjection (host.reversed.takePrefix q closingFits) layout.reverse)
    (leftRays : ∀ i, w.get (a.junction i) = (left.get i).junction)
    (finalRays : ∀ i, w.get (f.junction i) = (final.get i).junction)
    (floorRead : List.ofFn (host.letters w.get) = valleyLabels earlier ++
      ([Junction.east] ++ valleyLabels middle ++ [Junction.east] ++ valleyLabels lower) ++ valleyLabels tail)
    {east west : Fin w.length} (eastKind : w.get east = .east) (westKind : w.get west = .west)
    (leftEnd : a.start + left.length = east.val) (floorStart : host.start = east.val+1)
    (floorEnd : host.start + m = west.val) (finalStart : f.start = west.val+1)
    (openingStart : opening.host 0 = Fin.last left.length) (closingStart : closing.host 0 = Fin.last final.length)
    (openingStops : opening.host (Fin.last p) = 0 ∨ p = m)
    (closingStops : closing.host (Fin.last q) = 0 ∨ q = m)
    (openingStays : ∀ entry p : Fin (p+1), entry.val = earlier.length → entry.val ≤ p.val →
      p.val ≤ earlier.length + middle.length + lower.length + 2 →
      (opening.host entry).val ≤ (opening.host p).val)
    (closingStays : ∀ entry p : Fin (q+1), entry.val = tail.length → entry.val ≤ p.val →
      p.val ≤ tail.length + lower.length + middle.length + 2 →
      (closing.host entry).val ≤ (closing.host p).val) :
    CombinedTripleDescentFloor w := by
  let backwardWord := fun j : Fin w.length => (w.get j.rev).reverseTurn
  have reverseRead : List.ofFn (host.reversed.letters backwardWord) = valleyLabels tail.reverse ++
      (valleyLabels lower.reverse ++ [.west] ++ valleyLabels middle.reverse ++ [.west]) ++
      valleyLabels earlier.reverse := by
    rw [show List.ofFn (host.reversed.letters backwardWord) = _ from reverse_interval_letters host w.get, floorRead]
    simp only [reverseWord_append, reverse_ray_letters,
      show reverseWord [Junction.east] = [.west] from rfl, List.append_assoc]
  have even : Even (Finset.univ.filter (fun i : Fin m => !(w.get (host.junction i)).switchWalls)).card := by
    change Even (Finset.univ.filter (fun i : Fin m => !(host.letters w.get i).switchWalls)).card
    rw [← List.countP_ofFn (host.letters w.get) (fun j => !j.switchWalls), floorRead]
    simp only [List.countP_append, count_turns_in_rays]
    decide
  have readsLeft (i : Fin left.length) : (w.get (a.junction i)).switchWalls = true := by
    rw [leftRays]
    cases left.get i <;> rfl
  have readsFinal (i : Fin final.length) : (w.get (f.junction i)).switchWalls = true := by
    rw [finalRays]
    cases final.get i <;> rfl
  have balanceCenter : balance middle = balance lower := by
    simpa only [Int.zero_add, Int.add_zero, balance_reverse] using center.total_balance.symm
  refine ⟨left, earlier, middle, lower, tail, final, shape, center, ?_⟩
  have reachable : opening.host (Fin.last p) = 0 ∨ closing.host (Fin.last q) = 0 := by
    rcases openingStops with far | full
    · exact Or.inl far
    rcases closingStops with far | backFull
    · exact Or.inr far
    subst p q
    exact one_anchored_projection_reaches_of_even_turns layout opening closing readsLeft readsFinal
      eastKind westKind leftEnd floorStart floorEnd finalStart openingStart closingStart even
  rcases reachable with reaches | reaches
  · apply Or.inl
    refine ⟨_, RayProjection.arrangable_after_balanced_excursion (within := openingFits) opening leftRays
      [] middle lower .east (Or.inl rfl) (by simpa [balance] using balanceCenter)
      (by simpa only [valleyLabels, List.map_nil, List.nil_append] using floorRead)
      leftEnd floorStart eastKind openingStart reaches ?_⟩
    simpa using openingStays
  · apply Or.inr
    have outerRead (i : Fin final.reverse.length) :
        backwardWord (f.reversed.junction (i.cast List.length_reverse)) = (final.reverse.get i).junction := by
      simp only [backwardWord, reversed_junction, Fin.rev_rev, finalRays]
      have rayRead : final.get (i.cast List.length_reverse).rev = final.reverse.get i := by
        simp only [List.get_eq_getElem, List.getElem_reverse, Fin.val_rev, Fin.val_cast]
        exact congrArg final.get (Fin.ext (by
          change final.length - (i.val+1) = final.length - 1 - i.val
          omega))
      rw [rayRead]
      cases final.reverse.get i <;> rfl
    let reverseFinal : JunctionInterval w.length final.reverse.length :=
      List.length_reverse.symm ▸ f.reversed
    have direction : backwardWord west.rev = .east := by
      change (w.get west.rev.rev).reverseTurn = .east
      rw [Fin.rev_rev, westKind]
      rfl
    have revEnd : f.reversed.start + final.length = west.rev.val := by
      have fit := f.fits
      simp only [reversed, Fin.val_rev]
      omega
    have revStart : host.reversed.start = west.rev.val+1 := by
      have bound := west.isLt
      simp only [reversed, Fin.val_rev]
      omega
    have castJunction {x y : Nat} (eq : x = y) (s : JunctionInterval w.length y) (i : Fin x) :
        (eq ▸ s).junction i = s.junction (i.cast eq) := by
      subst x
      rfl
    have readCast (i : Fin final.reverse.length) :
        backwardWord (reverseFinal.junction i) = (final.reverse.get i).junction := by
      rw [castJunction List.length_reverse f.reversed i]
      exact outerRead i
    have reindexed {x y : Nat} (eq : x = y) (s : JunctionInterval w.length y)
        (route : s.RayProjection (host.reversed.takePrefix q closingFits) layout.reverse) :
        ∃ moved : (eq ▸ s).RayProjection (host.reversed.takePrefix q closingFits) layout.reverse,
          ∀ p, (moved.host p).val = (route.host p).val := by
      subst x
      exact ⟨route, fun _ => rfl⟩
    obtain ⟨moved, same⟩ := reindexed List.length_reverse f.reversed closing
    have start : moved.host 0 = Fin.last final.reverse.length := by
      apply Fin.ext
      rw [same, closingStart, Fin.val_last, Fin.val_last, List.length_reverse]
    have finish : moved.host (Fin.last q) = 0 := by
      apply Fin.ext
      rw [same, reaches]
      rfl
    have startCast {x y : Nat} (eq : x = y) (s : JunctionInterval w.length y) :
        (eq ▸ s).start = s.start := by
      subst x
      rfl
    have endAt : reverseFinal.start + final.reverse.length = west.rev.val := by
      rw [startCast List.length_reverse f.reversed, List.length_reverse]
      exact revEnd
    have arrange := RayProjection.arrangable_after_balanced_excursion (within := closingFits) moved readCast
      lower.reverse middle.reverse [] .west (Or.inr rfl)
      (by simpa [balance_reverse, balance] using balanceCenter)
      (by simpa only [valleyLabels, List.map_nil, List.append_nil] using reverseRead)
      endAt revStart direction start finish (by
        intro entry p eq le bound
        rw [same entry, same p]
        exact closingStays entry p (by simpa using eq) le (by simpa using bound))
    exact ⟨_, by simpa only [List.reverse_reverse] using arrange⟩

end MapFolding.GluingCandidate
