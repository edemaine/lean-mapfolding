import MapFolding.ValleyProjectionBalance

/-! Correctness of Morgan's cached solver on ray-bounded two-turn valleys. -/

namespace MapFolding.GluingCandidate

open JunctionInterval JunctionInterval.RayProjection RayMatching StackAssembly TunnelWallOrder

private theorem arrange_cast {n a b : Nat} {word : Fin n → Junction} {first : Bool}
    {left middle : List Ray} (la : left.length = a) (lb : middle.length = b)
    (outer : JunctionInterval n a) (inside : JunctionInterval n b)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (left.get (j.cast la.symm)).junction)
    (middleReads : ∀ j, word (inside.junction j) = (middle.get (j.cast lb.symm)).junction)
    {east : Fin n} (outerEnd : outer.start+a = east.val)
    (starts : inside.start = east.val+1) (eastKind : word east = Junction.east)
    (reaches : outer.ReachesFarEnd inside layout) :
    Arrangable 0 (balance middle-balance left.reverse) left.reverse middle := by
  subst a
  subst b
  exact arrangable_of_reaches_far_end outer inside layout outerReads middleReads outerEnd starts eastKind reaches

private theorem reflectedRay_reads {n : Nat} {word : Fin n → Junction}
    {rays : List Ray} (run : JunctionInterval n rays.length)
    (read : ∀ j, word (run.junction j) = (rays.get j).junction) (j : Fin rays.length) :
    (word (run.reversed.junction j).rev).reverseTurn =
      (rays.reverse.get (j.cast List.length_reverse.symm)).junction := by
  rw [reversed_junction, Fin.rev_rev, read]
  have kind (r : Ray) : r.junction.reverseTurn = r.junction := by cases r <;> rfl
  simp only [kind, List.get_eq_getElem, List.getElem_reverse, Fin.val_cast, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1]

/-- Every static stack of a ray-bounded two-turn valley supplies one of
the two whole-run matches tested by the cached solver. -/
theorem solveWordCached_complete_of_valley (first : Bool) (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  let w := valleyLabels left ++ Junction.east :: (valleyLabels middle ++ Junction.west :: valleyLabels right)
  have shape : w = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right := by
    simp only [w, List.append_assoc, List.cons_append, List.nil_append]
  rw [← shape]
  change FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true
  intro folded
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
  have size : w.length = left.length+1+middle.length+1+right.length := by
    simp only [w, valleyLabels, List.length_append, List.length_cons, List.length_map]
    omega
  let a : JunctionInterval w.length left.length := ⟨0, by omega⟩
  let b : JunctionInterval w.length middle.length := ⟨left.length+1, by omega⟩
  let c : JunctionInterval w.length right.length := ⟨left.length+1+middle.length+1, by omega⟩
  let e : Fin w.length := ⟨left.length, by omega⟩
  let f : Fin w.length := ⟨left.length+1+middle.length, by omega⟩
  have rayOn (r : Ray) : r.junction.switchWalls = true := by cases r <;> rfl
  have aRead (j : Fin left.length) : w.get (a.junction j) = (left.get j).junction := by
    have bound : j.val < (valleyLabels left).length := by simp [valleyLabels]
    simp only [List.get_eq_getElem, a, junction, Nat.zero_add, w]
    rw [List.getElem_append_left bound]
    simp only [valleyLabels, List.getElem_map, Ray.junction]
  have bRead (j : Fin middle.length) : w.get (b.junction j) = (middle.get j).junction := by
    change w[left.length+1+j.val] = _
    have bound : j.val < (valleyLabels middle).length := by simp [valleyLabels]
    have tail : (valleyLabels left).length ≤ left.length+1+j.val := by simp [valleyLabels]; omega
    simp only [w]
    rw [List.getElem_append_right tail]
    have atJ : left.length+1+j.val-(valleyLabels left).length = j.val+1 := by simp [valleyLabels]; omega
    simp only [atJ, List.getElem_cons_succ]
    rw [List.getElem_append_left bound]
    simp only [valleyLabels, List.getElem_map, Ray.junction, List.get_eq_getElem]
  have cRead (j : Fin right.length) : w.get (c.junction j) = (right.get j).junction := by
    change w[left.length+1+middle.length+1+j.val] = _
    have afterLeft : (valleyLabels left).length ≤ left.length+1+middle.length+1+j.val := by
      simp [valleyLabels]; omega
    simp only [w]
    rw [List.getElem_append_right afterLeft]
    have atR : left.length+1+middle.length+1+j.val-(valleyLabels left).length = (middle.length+1+j.val)+1 := by
      simp [valleyLabels]; omega
    simp only [atR, List.getElem_cons_succ]
    have afterMiddle : (valleyLabels middle).length ≤ middle.length+1+j.val := by simp [valleyLabels]; omega
    rw [List.getElem_append_right afterMiddle]
    have atJ : middle.length+1+j.val-(valleyLabels middle).length = j.val+1 := by simp [valleyLabels]; omega
    simp only [atJ, List.getElem_cons_succ]
    simp only [valleyLabels, List.getElem_map, Ray.junction, List.get_eq_getElem]
  have eastKind : w.get e = Junction.east := by
    change w[left.length] = Junction.east
    have atE : (valleyLabels left).length = left.length := by simp [valleyLabels]
    simp only [w]
    rw [List.getElem_append_right atE.le]
    simp [atE]
  have westKind : w.get f = Junction.west := by
    change w[left.length+1+middle.length] = Junction.west
    have atE : (valleyLabels left).length = left.length := by simp [valleyLabels]
    have atW : (valleyLabels middle).length = middle.length := by simp [valleyLabels]
    simp only [w]
    rw [List.getElem_append_right (by rw [atE]; omega)]
    have atJ : left.length+1+middle.length-(valleyLabels left).length = middle.length+1 := by omega
    simp only [atJ, List.getElem_cons_succ]
    rw [List.getElem_append_right atW.le]
    simp [atW]
  have reaches := a.valley_reaches_far_end b c layout (fun j => aRead j ▸ rayOn _) (fun j => bRead j ▸ rayOn _)
    (fun j => cRead j ▸ rayOn _) eastKind westKind (by simp [a, e]) rfl rfl rfl
  rw [shape]
  apply (solveWordCached_iff_arrangable_valley left middle right nonemptyLeft nonemptyRight).mpr
  rcases reaches with climb | climb
  · exact Or.inl ⟨_, arrangable_of_reaches_far_end a b layout aRead bRead (by simp [a, e]) rfl eastKind climb⟩
  · have eastRev : (w.get f.rev.rev).reverseTurn = Junction.east := by rw [Fin.rev_rev, westKind]; rfl
    have endRev : c.reversed.start+right.length = f.rev.val := by simp [reversed, c, f, size, Fin.val_rev]
    have startsRev : b.reversed.start = f.rev.val+1 := by simp [reversed, b, f, size, Fin.val_rev]; omega
    have arranged := arrange_cast List.length_reverse List.length_reverse c.reversed b.reversed layout.reverse
      (reflectedRay_reads c cRead) (reflectedRay_reads b bRead) endRev startsRev eastRev climb
    exact Or.inr ⟨_, by simpa only [List.reverse_reverse] using arranged⟩

/-- Morgan's cached solver decides flat foldability of every two-turn
valley whose two outer runs are nonempty. -/
theorem solveWordCached_iff_flatFoldable_valley (first : Bool) (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) :=
  ⟨solveWordCached_sound_of_valley first left middle right nonemptyLeft nonemptyRight,
    solveWordCached_complete_of_valley first left middle right nonemptyLeft nonemptyRight⟩

/-- An unarranged valley cannot occur as a contiguous factor of a
statically foldable word. -/
theorem not_flatFoldable_of_unarranged_valley_factor {w : List Junction}
    (first : Bool) (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ [])
    (factor : (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) <:+: w)
    (noLeft : ¬ ∃ v, Arrangable 0 v left.reverse middle)
    (noRight : ¬ ∃ v, Arrangable 0 v right middle.reverse) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let valley := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right
  change valley <:+: w at factor
  obtain ⟨leading, trailing, rfl⟩ := factor
  intro fold
  have prefixFold : FlatFoldable (Assignment.fromJunctions first (leading ++ valley).get) := by
    apply flatFoldable_of_append _ _ trailing
    simpa only [List.append_assoc] using fold
  have reflected := (flatFoldable_iff_reverseWord first (leading ++ valley)).mp prefixFold
  rw [reverseWord_append] at reflected
  have restricted := (flatFoldable_iff_reverseWord first valley).mpr
    (flatFoldable_of_append first _ _ reflected)
  have accepted := solveWordCached_complete_of_valley first left middle right nonemptyLeft nonemptyRight restricted
  exact ((solveWordCached_iff_arrangable_valley left middle right nonemptyLeft nonemptyRight).mp accepted).elim
    noLeft noRight

/-- A static valley with paired middle turns and the projection parity
conditions matches all rays of at least one outer run against the
middle rays. The match retains the compass labels and prefix levels. -/
theorem valley_arrangable_of_turn_pairs {n b : Nat} {word : Fin n → Junction} {first : Bool}
    {leftRays middleRays rightRays : List Ray}
    (left : JunctionInterval n leftRays.length) (middle : JunctionInterval n b)
    (right : JunctionInterval n rightRays.length) (layout : TunnelWallOrder first word)
    (leftReads : ∀ j, word (left.junction j) = (leftRays.get j).junction)
    (rightReads : ∀ j, word (right.junction j) = (rightRays.get j).junction)
    (cuts : Fin middleRays.length ↪o Fin b)
    (reads : ∀ i, word (middle.junction (cuts i)) = (middleRays.get i).junction)
    (onto : ∀ j, (word (middle.junction j)).switchWalls = true → ∃ i, cuts i = j)
    {east west : Fin n} (eastKind : word east = Junction.east) (westKind : word west = Junction.west)
    (leftEnd : left.start+leftRays.length = east.val) (middleStart : middle.start = east.val+1)
    (middleEnd : middle.start+b = west.val) (rightStart : right.start = west.val+1)
    (evenForward : middle.EvenPrefixesOnSide word (east.val%2))
    (evenBackward : middle.reversed.EvenPrefixesOnSide (fun j => (word j.rev).reverseTurn) (west.rev.val%2))
    (evenTurns : Even (Finset.univ.filter fun j : Fin b => !(word (middle.junction j)).switchWalls).card)
    (forwardPairs : TurnsInPairs middle word)
    (backwardPairs : TurnsInPairs middle.reversed (fun j => (word j.rev).reverseTurn)) :
    Arrangable 0 (balance middleRays-balance leftRays.reverse) leftRays.reverse middleRays ∨
      Arrangable 0 (balance middleRays.reverse-balance rightRays) rightRays middleRays.reverse := by
  have rayOn (r : Ray) : r.junction.switchWalls = true := by cases r <;> rfl
  rcases valley_reaches_far_end_of_even_prefixes left middle right layout
    (fun j => (congrArg Junction.switchWalls (leftReads j)).trans (rayOn _))
    (fun j => (congrArg Junction.switchWalls (rightReads j)).trans (rayOn _))
    eastKind westKind leftEnd middleStart middleEnd rightStart evenForward evenBackward evenTurns with climb | climb
  · exact Or.inl (arrangable_of_reaches_far_end_of_turn_pairs left middle layout leftReads cuts reads onto
      forwardPairs leftEnd middleStart eastKind climb)
  · let reverseWord := fun j : Fin n => (word j.rev).reverseTurn
    have reverseEast : reverseWord west.rev = Junction.east := by simp [reverseWord, westKind, Junction.reverseTurn]
    have endAt : right.reversed.start+rightRays.length = west.rev.val := by
      have bound := right.fits
      simp only [JunctionInterval.reversed, Fin.val_rev]
      omega
    have startAt : middle.reversed.start = west.rev.val+1 := by
      have bound := middle.fits
      simp only [JunctionInterval.reversed, Fin.val_rev]
      omega
    let backCut (i : Fin middleRays.reverse.length) : Fin b :=
      (cuts (i.cast List.length_reverse).rev).rev
    have backMono : StrictMono backCut := by
      intro i j lt
      exact Fin.rev_lt_rev.mpr (cuts.strictMono (Fin.rev_lt_rev.mpr lt))
    let backCuts := OrderEmbedding.ofStrictMono backCut backMono
    have backRead (i : Fin middleRays.reverse.length) :
        reverseWord (middle.reversed.junction (backCuts i)) = (middleRays.reverse.get i).junction := by
      change (word (middle.reversed.junction (cuts (i.cast List.length_reverse).rev).rev).rev).reverseTurn = _
      rw [reversed_junction, Fin.rev_rev, Fin.rev_rev, reads]
      have fixed (r : Ray) : r.junction.reverseTurn = r.junction := by cases r <;> rfl
      simp only [fixed, List.get_eq_getElem, List.getElem_reverse, Fin.val_rev, Fin.val_cast, Nat.sub_sub,
        Nat.add_comm 1]
    have backOnto (j : Fin b) (ray : (reverseWord (middle.reversed.junction j)).switchWalls = true) :
        ∃ i, backCuts i = j := by
      have readsRay : (word (middle.junction j.rev)).switchWalls = true := by
        simpa only [reverseWord, reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn] using ray
      obtain ⟨i, eq⟩ := onto _ readsRay
      refine ⟨i.rev.cast List.length_reverse.symm, ?_⟩
      change (cuts ((i.rev.cast List.length_reverse.symm).cast List.length_reverse).rev).rev = j
      simpa only [Fin.cast_cast, Fin.cast_eq_self, Fin.rev_rev] using congrArg Fin.rev eq
    have cast {a : Nat} {rays : List Ray} (length : rays.length = a)
        (run : JunctionInterval n a)
        (runRead : ∀ j, reverseWord (run.junction j) = (rays.get (j.cast length.symm)).junction)
        (runEnd : run.start+a = west.rev.val)
        (climb : run.ReachesFarEnd middle.reversed layout.reverse) :
        Arrangable 0 (balance middleRays.reverse-balance rays.reverse) rays.reverse middleRays.reverse := by
      subst a
      exact arrangable_of_reaches_far_end_of_turn_pairs run middle.reversed layout.reverse runRead
        backCuts backRead backOnto backwardPairs runEnd startAt reverseEast climb
    apply Or.inr
    simpa only [List.reverse_reverse] using
      cast List.length_reverse right.reversed (reflectedRay_reads right rightReads) endAt climb

/-- If both projections satisfy the parity conditions, an arbitrary
middle path matches one outer run at phase-adjusted labels and levels. -/
theorem valley_adjusted_match_of_even_prefixes {n a b c : Nat}
    {word : Fin n → Junction} {first : Bool}
    (left : JunctionInterval n a) (middle : JunctionInterval n b)
    (right : JunctionInterval n c) (layout : TunnelWallOrder first word)
    (leftRays : ∀ j, (word (left.junction j)).switchWalls = true)
    (rightRays : ∀ j, (word (right.junction j)).switchWalls = true)
    {east west : Fin n} (eastKind : word east = Junction.east) (westKind : word west = Junction.west)
    (leftEnd : left.start+a = east.val) (middleStart : middle.start = east.val+1)
    (middleEnd : middle.start+b = west.val) (rightStart : right.start = west.val+1)
    (forward : middle.EvenPrefixesOnSide word (east.val%2))
    (backward : middle.reversed.EvenPrefixesOnSide (fun j => (word j.rev).reverseTurn) (west.rev.val%2))
    (evenTurns : Even (Finset.univ.filter fun j : Fin b => !(word (middle.junction j)).switchWalls).card) :
    AdjustedRayMatch left middle first word ∨
      AdjustedRayMatch right.reversed middle.reversed (tunnelPhase first word (Fin.last n))
        (fun j => (word j.rev).reverseTurn) := by
  rcases valley_reaches_far_end_of_even_prefixes left middle right layout leftRays rightRays
    eastKind westKind leftEnd middleStart middleEnd rightStart forward backward evenTurns with climb | climb
  · exact Or.inl (adjusted_match_of_reaches_far_end left middle layout leftRays leftEnd middleStart eastKind climb)
  · let rev := fun j : Fin n => (word j.rev).reverseTurn
    have revEast : rev west.rev = Junction.east := by simp [rev,westKind,Junction.reverseTurn]
    have endAt : right.reversed.start+c = west.rev.val := by
      have bound := right.fits
      simp only [JunctionInterval.reversed, Fin.val_rev]
      omega
    have startAt : middle.reversed.start = west.rev.val+1 := by
      have bound := middle.fits
      simp only [JunctionInterval.reversed, Fin.val_rev]
      omega
    have rays (j : Fin c) : (rev (right.reversed.junction j)).switchWalls = true := by
      simpa only [rev, reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn] using rightRays j.rev
    exact Or.inr (adjusted_match_of_reaches_far_end right.reversed middle.reversed layout.reverse rays
      endAt startAt revEast climb)

/-- Failure of both phase-adjusted ray matches obstructs a static
fold. The valley can sit inside an arbitrary enclosing word. -/
def ValleyAdjustedMatchObstruction (w : List Junction) : Prop :=
  ∃ (first : Bool) (a b c : Nat) (left : JunctionInterval w.length a) (middle : JunctionInterval w.length b)
    (right : JunctionInterval w.length c) (east west : Fin w.length),
    (∀ j, (w.get (left.junction j)).switchWalls = true) ∧
    (∀ j, (w.get (right.junction j)).switchWalls = true) ∧
    w.get east = Junction.east ∧ w.get west = Junction.west ∧ left.start+a = east.val ∧ middle.start = east.val+1 ∧
    middle.start+b = west.val ∧ right.start = west.val+1 ∧
    middle.EvenPrefixesOnSide w.get (east.val%2) ∧
    middle.reversed.EvenPrefixesOnSide (fun j => (w.get j.rev).reverseTurn) (west.rev.val%2) ∧
    Even (Finset.univ.filter fun j : Fin b => !(w.get (middle.junction j)).switchWalls).card ∧
    ¬ AdjustedRayMatch left middle first w.get ∧
      ¬ AdjustedRayMatch right.reversed middle.reversed (tunnelPhase first w.get (Fin.last w.length))
        (fun j => (w.get j.rev).reverseTurn)

theorem ValleyAdjustedMatchObstruction.not_flatFoldable {w : List Junction}
    (obstruction : ValleyAdjustedMatchObstruction w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro folded
  obtain ⟨phase, _, _, _, left, middle, right, east, west, leftRays, rightRays, eastKind, westKind,
    leftEnd, middleStart, middleEnd, rightStart, forward, backward, evenTurns, noLeft, noRight⟩ := obstruction
  have changed : FlatFoldable (Assignment.fromJunctions phase w.get) :=
    (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode phase w.get)).mpr
      ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first w.get)).mp folded)
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder phase w.get).mp changed
  exact (valley_adjusted_match_of_even_prefixes left middle right layout leftRays rightRays
    eastKind westKind leftEnd middleStart middleEnd rightStart forward backward evenTurns).elim noLeft noRight

/-- A valley path satisfying the projection parity conditions cannot
have fewer rays than both outer runs of a static fold. The valley
can lie anywhere in the original word. -/
def ValleyRayCountObstruction (w : List Junction) : Prop :=
  ∃ (a b c : Nat) (left : JunctionInterval w.length a) (middle : JunctionInterval w.length b)
    (right : JunctionInterval w.length c) (east west : Fin w.length),
    (∀ j, (w.get (left.junction j)).switchWalls = true) ∧
    (∀ j, (w.get (right.junction j)).switchWalls = true) ∧
    w.get east = Junction.east ∧ w.get west = Junction.west ∧ left.start+a = east.val ∧ middle.start = east.val+1 ∧
    middle.start+b = west.val ∧ right.start = west.val+1 ∧
    middle.EvenPrefixesOnSide w.get (east.val%2) ∧
    middle.reversed.EvenPrefixesOnSide (fun j => (w.get j.rev).reverseTurn) (west.rev.val%2) ∧
    Even (Finset.univ.filter fun j : Fin b => !(w.get (middle.junction j)).switchWalls).card ∧
    (Finset.univ.filter fun j : Fin b => (w.get (middle.junction j)).switchWalls).card < min a c

theorem ValleyRayCountObstruction.not_flatFoldable {w : List Junction}
    (obstruction : ValleyRayCountObstruction w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro folded
  obtain ⟨_, _, _, left, middle, right, east, west, leftRays, rightRays, eastKind, westKind,
    leftEnd, middleStart, middleEnd, rightStart, forward, backward, evenTurns, shortage⟩ := obstruction
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first w.get).mp folded
  have enough := valley_outer_length_le_ray_count_of_even_prefixes left middle right layout
    leftRays rightRays eastKind westKind leftEnd middleStart middleEnd rightStart forward backward evenTurns
  exact enough.elim ((shortage.trans_le (min_le_left _ _)).not_ge)
    ((shortage.trans_le (min_le_right _ _)).not_ge)

end MapFolding.GluingCandidate
