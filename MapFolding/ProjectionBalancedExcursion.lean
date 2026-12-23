import MapFolding.AdjustedProjectionWeights

/-! Remove a balanced excursion from the adjusted weights of a projection. -/

namespace MapFolding.JunctionInterval.RayProjection

open RayMatching RayFaceAccounting GluingCandidate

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
