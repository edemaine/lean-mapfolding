import MapFolding.AcceptedBoundary
import Init.Data.List.Nat.Pairwise

/-! Ray matches on a checked strip, with letter indices retained until
one common horizontal coordinate is chosen for each matched pair. -/

namespace MapFolding.GluingCandidate

open RayMatching

/-- Enumerate the letters of a wall slice in physical left-to-right order. -/
def sliceIndices (word : List Junction) (left right : Fin (word.length + 1)) : List (Fin word.length) :=
  let first := min left.val right.val
  let last := max left.val right.val
  let indices := ((List.finRange word.length).drop first).take (last - first)
  if goingRight word first then indices else indices.reverse

private theorem option_map_of_mapM {α β : Type} (read : α → Option β) {letters : List α} {rays : List β}
    (found : letters.mapM read = some rays) : letters.map read = rays.map some := by
  induction letters generalizing rays with
  | nil =>
    have : [] = rays := by simpa using found
    simp [← this]
  | cons a letters ih =>
    cases code : read a with
    | none => simp [List.mapM_cons, code] at found
    | some label =>
      cases tail : letters.mapM read with
      | none => simp [List.mapM_cons, code, tail] at found
      | some labels =>
        have eq : label :: labels = rays := by simpa [List.mapM_cons, code, tail] using found
        subst rays
        simp [code, ih tail]

/-- A successful slice reads the rays at exactly its enumerated indices. -/
theorem runSlice_indexed {word : List Junction} {left right : Fin (word.length + 1)} {rays : List Ray}
    (read : runSlice word left right = some rays) :
    (sliceIndices word left right).map (fun j => toRay word[j.val]) = rays.map some := by
  let first := min left.val right.val
  let last := max left.val right.val
  let block := (word.drop first).take (last - first)
  let indices := ((List.finRange word.length).drop first).take (last - first)
  have letters : indices.map word.get = block := by
    simp [indices, block, List.map_take, List.map_drop]
  have decoded : indices.map (fun j => toRay word[j.val]) = block.map toRay := by
    rw [← letters, List.map_map]
    rfl
  unfold runSlice at read
  dsimp only at read
  change (if (if goingRight word first then left.val ≤ right.val else right.val ≤ left.val) then
    (block.mapM toRay).bind (fun labels => some (if goingRight word first then labels else labels.reverse))
    else none) = some rays at read
  cases dir : goingRight word first <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at read
  all_goals
    split at read
    next yes =>
      cases h : block.mapM toRay with
      | none => simp [h] at read
      | some labels =>
        have colors := option_map_of_mapM toRay h
        simp only [h, Option.bind_some, Option.some.injEq] at read
        subst rays
        simp only [sliceIndices, show min left.val right.val = first from rfl,
          show max left.val right.val = last from rfl, dir, Bool.false_eq_true, ↓reduceIte,
          List.map_reverse]
        first | exact decoded.trans colors | exact congrArg List.reverse (decoded.trans colors)
    next no => contradiction

/-- The interval bounds of a slice describe its letter indices even
when the physical traversal is reversed. -/
theorem mem_sliceIndices {word : List Junction} (left right : Fin (word.length + 1)) (j : Fin word.length) :
    j ∈ sliceIndices word left right ↔
      min left.val right.val ≤ j.val ∧ j.val < max left.val right.val := by
  let first := min left.val right.val
  let last := max left.val right.val
  let indices := ((List.finRange word.length).drop first).take (last - first)
  have block : j ∈ indices ↔ first ≤ j.val ∧ j.val < last := by
    rw [show indices = ((List.finRange word.length).drop first).take (last - first) from rfl,
      List.mem_take_iff_getElem]
    constructor
    · rintro ⟨i, bound, eq⟩
      rw [List.getElem_drop, List.getElem_finRange] at eq
      have value : first + i = j.val := congrArg Fin.val eq
      omega
    · rintro ⟨lo, hi⟩
      have bound := j.isLt
      refine ⟨j.val - first, ?_, ?_⟩
      · simp only [List.length_drop, List.length_finRange]
        omega
      · rw [List.getElem_drop, List.getElem_finRange]
        exact Fin.ext (by change first + (j.val - first) = j.val; omega)
  change j ∈ (if goingRight word first then indices else indices.reverse) ↔ first ≤ j.val ∧ j.val < last
  cases h : goingRight word first <;> simpa only [h, Bool.false_eq_true, ↓reduceIte, List.mem_reverse] using block

/-- Number a letter by its physical order on a wall. The numbering gives
strictly increasing coordinates for the indexed slice. -/
def sliceOrdinal (word : List Junction) (left right : Fin (word.length + 1)) (j : Fin word.length) :
    Fin word.length :=
  if goingRight word (min left.val right.val) then j else j.rev

theorem sliceOrdinal_involutive (word : List Junction) (left right : Fin (word.length + 1)) :
    Function.Involutive (sliceOrdinal word left right) := by
  intro j
  unfold sliceOrdinal
  split <;> simp_all

theorem sliceIndices_ordered (word : List Junction) (left right : Fin (word.length + 1)) :
    (sliceIndices word left right).Pairwise (fun i j => sliceOrdinal word left right i < sliceOrdinal word left right j) := by
  let first := min left.val right.val
  let last := max left.val right.val
  let indices := ((List.finRange word.length).drop first).take (last - first)
  have inc : indices.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange word.length).sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  change (if goingRight word first then indices else indices.reverse).Pairwise _
  cases h : goingRight word first
  · simp only [sliceOrdinal, show min left.val right.val = first from rfl, h, Bool.false_eq_true,
      ↓reduceIte, List.pairwise_reverse]
    exact inc.imp (fun ij => Fin.rev_lt_rev.mpr ij)
  · simpa [sliceOrdinal, first, h] using inc

/-- Place every ray of a slice at the position supplied for its letter. -/
def indexedMarks (word : List Junction) (indices : List (Fin word.length))
    (atLetter : Fin word.length → Nat) : List Mark :=
  indices.filterMap fun j => (toRay word[j.val]).map (fun ray => (atLetter j, ray))

theorem indexedMarks_word {word : List Junction} {indices : List (Fin word.length)}
    {rays : List Ray} (read : indices.map (fun j => toRay word[j.val]) = rays.map some)
    (atLetter : Fin word.length → Nat) : (indexedMarks word indices atLetter).map Prod.snd = rays := by
  rw [indexedMarks, List.map_filterMap]
  have projection : (fun j : Fin word.length => ((toRay word[j.val]).map (fun r => (atLetter j, r))).map Prod.snd) =
      fun j => toRay word[j.val] := by
    funext j
    cases toRay word[j.val] <;> rfl
  rw [projection]
  simpa only [List.filterMap_map, Function.id_comp, List.filterMap_some] using congrArg (List.filterMap id) read

theorem indexedMarks_ordered {word : List Junction} {indices : List (Fin word.length)}
    {atLetter : Fin word.length → Nat} (ordered : indices.Pairwise (fun a b => atLetter a < atLetter b)) :
    (indexedMarks word indices atLetter).Pairwise (fun a b => a.1 < b.1) := by
  apply List.pairwise_filterMap.mpr
  apply ordered.imp
  intro a b lt x hx y hy
  cases h₁ : toRay word[a.val] <;> cases h₂ : toRay word[b.val] <;> simp [h₁, h₂] at hx hy
  simpa [← hx, ← hy] using lt

/-- Every listed index of a checked finite wall is a ray. -/
theorem sliceIndex_isRay {word : List Junction} {left right : Fin (word.length + 1)} {rays : List Ray}
    (read : runSlice word left right = some rays) {j : Fin word.length}
    (mem : j ∈ sliceIndices word left right) : (toRay word[j.val]).isSome = true := by
  have color : toRay word[j.val] ∈ (sliceIndices word left right).map (fun k => toRay word[k.val]) :=
    List.mem_map.mpr ⟨j, mem, rfl⟩
  rw [runSlice_indexed read] at color
  obtain ⟨r, _, h⟩ := List.mem_map.mp color
  simp [← h]

theorem sliceIndices_comm (word : List Junction) (left right : Fin (word.length + 1)) :
    sliceIndices word left right = sliceIndices word right left := by
  simp only [sliceIndices, Nat.min_comm left.val right.val, Nat.max_comm left.val right.val]

/-- Every index between two gaps on the same run lies on that run. -/
theorem runNumber_sliceIndex_of_same_run {word : List Junction} {left right : Fin (word.length + 1)}
    (same : runNumber word left.val = runNumber word right.val) {j : Fin word.length}
    (mem : j ∈ sliceIndices word left right) : runNumber word j.val = runNumber word left.val := by
  obtain ⟨lo, hi⟩ := (mem_sliceIndices left right j).mp mem
  rcases Nat.le_total left.val right.val with order | order
  · rw [Nat.min_eq_left order] at lo
    rw [Nat.max_eq_right order] at hi
    exact Nat.le_antisymm ((runNumber_mono word hi.le).trans_eq same.symm) (runNumber_mono word lo)
  · rw [Nat.min_eq_right order] at lo
    rw [Nat.max_eq_left order] at hi
    exact Nat.le_antisymm (runNumber_mono word hi.le) (same.le.trans (runNumber_mono word lo))

/-- Every index in a finite wall lies on the run of its boundary gaps. -/
theorem runNumber_sliceIndex {word : List Junction} {left right : Fin (word.length + 1)}
    (span : WallSpan word (some left) (some right)) {j : Fin word.length}
    (mem : j ∈ sliceIndices word left right) : runNumber word j.val = runNumber word left.val :=
  runNumber_sliceIndex_of_same_run span.1 mem

/-- Physical left-to-right order agrees with the opened boundary order
on a run's upper face and reverses it on the lower face. -/
theorem slice_boundary_order {word : List Junction} {exterior : WordPoint word} {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin) {l r : Fin (word.length + 1)}
    (span : WallSpan word (some l) (some r)) (above : Bool) {i j : Fin word.length}
    (hi : i ∈ sliceIndices word l r) (hj : j ∈ sliceIndices word l r)
    (lt : sliceOrdinal word l r i < sliceOrdinal word l r j) :
    let face (k : Fin word.length) := if above then goingRight word k.val else !goingRight word k.val
    let code (k : Fin word.length) := rotated (4 * (word.length + 1)) origin
      (AcceptedBoundary.letterCode word k (face k))
    if above then code i < code j else code j < code i := by
  let face := if above then goingRight word l.val else !goingRight word l.val
  let raw (k : Fin word.length) := AcceptedBoundary.letterCode word k face
  let code (k : Fin word.length) := rotated (4 * (word.length + 1)) origin (raw k)
  let L := rawWallPosition l true false above
  let R := rawWallPosition r false false above
  have faceEq {k : Fin word.length} (mem : k ∈ sliceIndices word l r) : goingRight word k.val = goingRight word l.val :=
    congrArg (fun n : Nat => n % 2 == 0) (runNumber_sliceIndex span mem)
  have inside {k : Fin word.length} (mem : k ∈ sliceIndices word l r) : raw k ∈ Set.uIoo L R := by
    obtain ⟨first, last⟩ := (mem_sliceIndices l r k).mp mem
    exact (AcceptedBoundary.letterCode_inside_finite_wall span false false above k face).mpr ⟨first, last, rfl⟩
  have originOutside : origin ∉ Set.uIoo L R := rawWallPosition_no_station span _ _ _ opened
  have rotate {a b : Fin word.length} (ha : raw a ∈ Set.uIoo L R) (hb : raw b ∈ Set.uIoo L R)
      (order : raw a < raw b) : code a < code b := by
    have clear : origin ∉ Set.uIoo (raw b) (raw a) := by
      intro interior
      apply originOutside
      simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at ha hb interior ⊢
      omega
    have le := rotated_le_iff (stationOnBoundary_bounds opened).1
      (fun eq => originOutside (eq ▸ hb)) (fun eq => originOutside (eq ▸ ha)) clear
    exact lt_of_not_ge (fun back => (Nat.not_le_of_gt order) (le.mp back))
  have atLeft : goingRight word (min l.val r.val) = goingRight word l.val := by
    rcases Nat.le_total l.val r.val with lr | rl
    · rw [Nat.min_eq_left lr]
    · rw [Nat.min_eq_right rl]
      exact congrArg (fun n : Nat => n % 2 == 0) span.1.symm
  have rawOrder : if above then raw i < raw j else raw j < raw i := by
    have iBound := i.isLt
    have jBound := j.isLt
    unfold sliceOrdinal at lt
    rw [atLeft] at lt
    cases above <;> cases dir : goingRight word l.val <;>
      simp only [raw, face, dir, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        AcceptedBoundary.letterCode, onFace, Fin.lt_def, Fin.val_rev] at lt ⊢ <;> omega
  dsimp only
  rw [faceEq hi, faceEq hj]
  change if above then code i < code j else code j < code i
  cases above
  · exact rotate (inside hj) (inside hi) rawOrder
  · exact rotate (inside hi) (inside hj) rawOrder

private theorem indexedMarks_colors {word : List Junction} {indices : List (Fin word.length)}
    (atLetter : Fin word.length → Nat) (rays : ∀ j ∈ indices, (toRay word[j.val]).isSome = true) :
    ((indexedMarks word indices atLetter).map Prod.snd).map some = indices.map (fun j => toRay word[j.val]) := by
  induction indices with
  | nil => rfl
  | cons j tail ih =>
    have head := rays j List.mem_cons_self
    cases h : toRay word[j.val] with
    | none => simp [h] at head
    | some color => simp [indexedMarks, h, ← ih (fun k hk => rays k (List.mem_cons_of_mem _ hk))]

/-- A checked strip matching records the selected bottom indices in
physical order. They correspond position by position to its top wall.
The state record retains the balance conditions of the local check. -/
structure IndexedStripMatch (word : List Junction)
    (topLeft topRight bottomLeft bottomRight : Fin (word.length + 1)) (before after : Option GapState) where
  selected : List (Fin word.length)
  fromBottom : selected.Sublist (sliceIndices word bottomLeft bottomRight)
  letters : (sliceIndices word topLeft topRight).map (fun j => toRay word[j.val]) =
    selected.map (fun j => toRay word[j.val])
  exitState : GapState
  transition : PositionedTransition (before.getD GapState.initial) exitState
    (indexedMarks word selected (fun j => (sliceOrdinal word bottomLeft bottomRight j).val))
    (indexedMarks word (sliceIndices word bottomLeft bottomRight) (fun j => (sliceOrdinal word bottomLeft bottomRight j).val))
  finished : match after with
    | none => exitState.valid = true
    | some required => exitState = required

private theorem boundarySlice_finite {word : List Junction} {l r : Fin (word.length + 1)} {s : List Ray}
    (read : boundarySlice word (some l) (some r) = some (some s)) : runSlice word l r = some s := by
  cases h : runSlice word l r <;> simp [boundarySlice, h] at read ⊢
  exact read

/-- A checked finite strip supplies a matching of actual word indices,
with the bounds and balances carried by the reusable gap state. -/
theorem checkFacingWithCoverage_indexed {word : List Junction} {left right : Mouth word.length}
    {before after : Option GapState} {top bottom : List Ray}
    (read : readStrip word left right = some (some top, some bottom))
    (checked : checkFacingWithCoverage word left right before after = true)
    {topLeft topRight bottomLeft bottomRight : Fin (word.length + 1)}
    (topL : left.upper = some topLeft) (topR : right.upper = some topRight)
    (botL : left.lower = some bottomLeft) (botR : right.lower = some bottomRight) :
    Nonempty (IndexedStripMatch word topLeft topRight bottomLeft bottomRight before after) := by
  obtain ⟨_, _, upper, lower⟩ := readStrip_fields read
  rw [topL, topR] at upper
  rw [botL, botR] at lower
  have upperRead := boundarySlice_finite upper
  have lowerRead := boundarySlice_finite lower
  let bottomIndices := sliceIndices word bottomLeft bottomRight
  let atLetter (j : Fin word.length) := (sliceOrdinal word bottomLeft bottomRight j).val
  let bottomMarks := indexedMarks word bottomIndices atLetter
  have bottomWord : bottomMarks.map Prod.snd = bottom := indexedMarks_word (runSlice_indexed lowerRead) _
  have bottomSorted : bottomMarks.Pairwise (fun a b => a.1 < b.1) :=
    indexedMarks_ordered (sliceIndices_ordered word bottomLeft bottomRight)
  obtain ⟨state, matched, topWord, positioned, finished⟩ :=
    checkFacingWithCoverage_positioned read checked bottomMarks bottomWord bottomSorted
  obtain ⟨indices, sub, selected⟩ := List.sublist_filterMap_iff.mp positioned.1
  change matched = indexedMarks word indices atLetter at selected
  refine ⟨⟨indices, sub, ?_, state, ?_, finished⟩⟩
  · rw [runSlice_indexed upperRead, ← topWord, selected, indexedMarks_colors _]
    exact fun j mem => sliceIndex_isRay lowerRead (sub.subset mem)
  · rw [selected] at positioned
    exact positioned

/-- Relate the upper and lower wall indices of a checked port strip. -/
theorem PortStrip.indexed_match {word : List Junction} {v u : CandidateState word.length} {p q : Port}
    (strip : PortStrip word v u p q) {top bottom : List Ray}
    (upper : strip.top = some top) (lower : strip.bottom = some bottom)
    {topLeft topRight bottomLeft bottomRight : Fin (word.length + 1)}
    (topL : strip.left.upper = some topLeft) (topR : strip.right.upper = some topRight)
    (botL : strip.left.lower = some bottomLeft) (botR : strip.right.lower = some bottomRight) :
    Nonempty (IndexedStripMatch word topLeft topRight bottomLeft bottomRight strip.before strip.after) := by
  have read := strip.read
  rw [upper, lower] at read
  exact checkFacingWithCoverage_indexed read strip.checked topL topR botL botR

end MapFolding.GluingCandidate

namespace MapFolding.RayMatching

/-- Replace the horizontal coordinate of a marker. -/
def mapPosition (f : Nat → Nat) (a : Mark) : Mark := (f a.1, a.2)

private theorem balanceWhere_mapPosition (f : Nat → Nat) (marks : List Mark) (p q : Mark → Bool)
    (same : ∀ a ∈ marks, p (mapPosition f a) = q a) :
    balanceWhere p (marks.map (mapPosition f)) = balanceWhere q marks := by
  unfold balanceWhere
  rw [List.filter_map, List.map_map]
  change balance ((marks.filter (fun a => p (mapPosition f a))).map Prod.snd) =
    balance ((marks.filter q).map Prod.snd)
  rw [List.filter_congr same]

/-- The positioned strip conditions depend only on the order along its
bottom wall. Replacing those coordinates by any placement with the same
strict order preserves the chosen matches and all gap balances. -/
theorem PositionedTransition.reposition {before after : GapState} {top bottom : List Mark}
    (transition : PositionedTransition before after top bottom) (f : Nat → Nat)
    (inc : ∀ a ∈ bottom, ∀ b ∈ bottom, a.1 < b.1 → f a.1 < f b.1) :
    PositionedTransition before after (top.map (mapPosition f)) (bottom.map (mapPosition f)) := by
  obtain ⟨matched, placed⟩ := transition
  have lt_iff {a b : Mark} (ha : a ∈ bottom) (hb : b ∈ bottom) : f a.1 < f b.1 ↔ a.1 < b.1 := by
    refine ⟨?_, inc a ha b hb⟩
    intro lt
    rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
    · exact h
    · rw [h] at lt
      exact (Nat.lt_irrefl _ lt).elim
    · exact (Nat.lt_asymm lt (inc b hb a ha h)).elim
  refine ⟨matched.map _, ?_⟩
  cases top with
  | nil => simpa [mapPosition, Function.comp_def] using placed
  | cons head tail =>
    obtain ⟨covered, lead, trail, gaps⟩ := placed
    have headBottom := matched.subset (List.mem_cons_self (a := head) (l := tail))
    have leadingEq : leading ((head :: tail).map (mapPosition f)) (bottom.map (mapPosition f)) =
        leading (head :: tail) bottom := by
      change balanceWhere (fun a => a.1 < f head.1) (bottom.map (mapPosition f)) =
        balanceWhere (fun a => a.1 < head.1) bottom
      exact balanceWhere_mapPosition f bottom _ _ (fun a ha => by simp [mapPosition, lt_iff ha headBottom])
    have trailingEq : trailing ((head :: tail).map (mapPosition f)) (bottom.map (mapPosition f)) =
        trailing (head :: tail) bottom := by
      unfold trailing
      rw [List.getLast?_map]
      cases h : (head :: tail).getLast? with
      | none => rfl
      | some last =>
        have lastBottom := matched.subset (List.mem_of_getLast? h)
        exact balanceWhere_mapPosition f bottom _ _ (fun a ha => by simp [mapPosition, lt_iff lastBottom ha])
    refine ⟨covered, by rwa [leadingEq], by rwa [trailingEq], ?_⟩
    intro pair mem
    rw [← List.map_tail, List.zip_map] at mem
    obtain ⟨original, inZip, rfl⟩ := List.mem_map.mp mem
    have ends := List.of_mem_zip inZip
    have firstBottom := matched.subset ends.1
    have secondBottom := matched.subset (List.mem_cons_of_mem _ ends.2)
    unfold gapBalance
    rw [← gaps original inZip]
    exact balanceWhere_mapPosition f bottom _ _ (fun a ha => by
      simp [mapPosition, Prod.map, lt_iff firstBottom ha, lt_iff ha secondBottom])

end MapFolding.RayMatching

namespace MapFolding.GluingCandidate

open RayMatching

theorem mem_indexedMarks {word : List Junction} {indices : List (Fin word.length)}
    {atLetter : Fin word.length → Nat} {mark : Mark} (mem : mark ∈ indexedMarks word indices atLetter) :
    ∃ j ∈ indices, atLetter j = mark.1 ∧ toRay word[j.val] = some mark.2 := by
  obtain ⟨j, fromList, formed⟩ := List.mem_filterMap.mp mem
  cases color : toRay word[j.val] with
  | none => simp [color] at formed
  | some r =>
    simp [color] at formed
    subst mark
    exact ⟨j, fromList, rfl, color⟩

private theorem indexedMarks_reposition {word : List Junction} {indices : List (Fin word.length)}
    {old new : Fin word.length → Nat} {f : Nat → Nat} (decode : ∀ j, f (old j) = new j) :
    (indexedMarks word indices old).map (mapPosition f) = indexedMarks word indices new := by
  simp only [indexedMarks, List.map_filterMap]
  congr 1
  funext j
  cases toRay word[j.val] <;> simp [mapPosition, decode]

private theorem indexedMarks_eq_of_aligned {word : List Junction}
    (x : Fin word.length → Nat) {as bs : List (Fin word.length)}
    (letters : as.map (fun j => toRay word[j.val]) = bs.map (fun j => toRay word[j.val]))
    (aligned : ∀ pair ∈ as.zip bs, x pair.1 = x pair.2) :
    indexedMarks word as x = indexedMarks word bs x := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [indexedMarks]
  | cons a rest ih =>
    cases bs with
    | nil => simp at letters
    | cons b bs =>
      obtain ⟨head, tail⟩ := List.cons.inj letters
      have same : x a = x b := aligned (a, b) List.mem_cons_self
      have after := ih tail (fun pair mem => aligned pair (List.mem_cons_of_mem _ mem))
      simp only [indexedMarks, List.filterMap_cons]
      change toRay word[a.val] = toRay word[b.val] at head
      rw [head, same]
      unfold indexedMarks at after
      rw [after]

private theorem lt_of_pairwise_positions {α : Type} {items : List α} {old new : α → Nat}
    (oldOrder : items.Pairwise (fun a b => old a < old b))
    (newOrder : items.Pairwise (fun a b => new a < new b))
    {a b : α} (ha : a ∈ items) (hb : b ∈ items) (lt : old a < old b) : new a < new b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  rcases lt_trichotomy i j with h | h | h
  · exact List.pairwise_iff_getElem.mp newOrder i j hi hj h
  · subst j
    exact (Nat.lt_irrefl _ lt).elim
  · exact (Nat.lt_asymm lt (List.pairwise_iff_getElem.mp oldOrder j i hj hi h)).elim

/-- Once the selected pairs share coordinates and the bottom wall is
strictly ordered, the indexed matching realizes the exact positioned
transition required by the strip checker. -/
theorem IndexedStripMatch.positioned {word : List Junction}
    {topLeft topRight bottomLeft bottomRight : Fin (word.length + 1)} {before after : Option GapState}
    (matching : IndexedStripMatch word topLeft topRight bottomLeft bottomRight before after)
    (x : Fin word.length → Nat)
    (ordered : (sliceIndices word bottomLeft bottomRight).Pairwise (fun i j => x i < x j))
    (aligned : ∀ pair ∈ (sliceIndices word topLeft topRight).zip matching.selected, x pair.1 = x pair.2) :
    PositionedTransition (before.getD GapState.initial) matching.exitState
      (indexedMarks word (sliceIndices word topLeft topRight) x)
      (indexedMarks word (sliceIndices word bottomLeft bottomRight) x) := by
  let ordinal := sliceOrdinal word bottomLeft bottomRight
  let old (j : Fin word.length) := (ordinal j).val
  let f (i : Nat) := if bound : i < word.length then x (ordinal ⟨i, bound⟩) else 0
  have decode (j : Fin word.length) : f (old j) = x j := by
    dsimp only [f, old]
    rw [dite_eq_left (ordinal j).isLt]
    exact congrArg x (sliceOrdinal_involutive word bottomLeft bottomRight j)
  have oldOrder : (sliceIndices word bottomLeft bottomRight).Pairwise (fun i j => old i < old j) :=
    sliceIndices_ordered word bottomLeft bottomRight
  have inc : ∀ a ∈ indexedMarks word (sliceIndices word bottomLeft bottomRight) old,
      ∀ b ∈ indexedMarks word (sliceIndices word bottomLeft bottomRight) old, a.1 < b.1 → f a.1 < f b.1 := by
    intro a am b bm lt
    obtain ⟨i, hi, ia, _⟩ := mem_indexedMarks am
    obtain ⟨j, hj, jb, _⟩ := mem_indexedMarks bm
    rw [← ia, ← jb] at lt ⊢
    rw [decode i, decode j]
    exact lt_of_pairwise_positions oldOrder ordered hi hj lt
  have placed := matching.transition.reposition f inc
  rw [indexedMarks_reposition decode, indexedMarks_reposition decode] at placed
  rw [indexedMarks_eq_of_aligned x matching.letters aligned]
  exact placed

/-- The indexed pairs whose two rays must receive the same coordinate. -/
def IndexedStripMatch.Matches {word : List Junction}
    {tl tr bl br : Fin (word.length + 1)} {before after : Option GapState}
    (matching : IndexedStripMatch word tl tr bl br before after) (upper lower : Fin word.length) : Prop :=
  (upper, lower) ∈ (sliceIndices word tl tr).zip matching.selected

private theorem zip_get_of_mem {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (mem : (a, b) ∈ xs.zip ys) :
    ∃ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), xs[i] = a ∧ ys[i] = b := by
  obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp mem
  have small : i < min xs.length ys.length := by simpa only [List.length_zip] using bound
  have hx := lt_of_lt_of_le small (min_le_left _ _)
  have hy := lt_of_lt_of_le small (min_le_right _ _)
  rw [List.getElem_zip] at same
  exact ⟨i, hx, hy, Prod.mk.inj same⟩

private theorem sliceIndices_nodup (word : List Junction) (l r : Fin (word.length + 1)) :
    (sliceIndices word l r).Nodup :=
  (sliceIndices_ordered word l r).imp (fun lt eq => (Fin.ne_of_lt lt) (congrArg _ eq))

/-- Every ray in the upper slice has a partner in the selected lower slice. -/
theorem IndexedStripMatch.exists_lower {word : List Junction}
    {tl tr bl br : Fin (word.length + 1)} {before after : Option GapState}
    (matching : IndexedStripMatch word tl tr bl br before after) {a : Fin word.length}
    (mem : a ∈ sliceIndices word tl tr) : ∃ b, matching.Matches a b := by
  have length := congrArg List.length matching.letters
  simp only [List.length_map] at length
  obtain ⟨i, h, eq⟩ := List.mem_iff_getElem.mp mem
  have lower : i < matching.selected.length := length ▸ h
  refine ⟨matching.selected[i], List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩⟩
  · simpa only [List.length_zip] using lt_min h lower
  · simp only [List.getElem_zip, eq]

/-- A matching assigns each upper marker to at most one lower marker. -/
theorem IndexedStripMatch.unique_lower {word : List Junction}
    {tl tr bl br : Fin (word.length + 1)} {before after : Option GapState}
    (matching : IndexedStripMatch word tl tr bl br before after) {a b c : Fin word.length}
    (ab : matching.Matches a b) (ac : matching.Matches a c) : b = c := by
  obtain ⟨i, hi, ib, left, right⟩ := zip_get_of_mem ab
  obtain ⟨j, hj, jc, left', right'⟩ := zip_get_of_mem ac
  have same := (sliceIndices_nodup word tl tr).getElem_inj.mp (left.trans left'.symm)
  subst j
  exact right.symm.trans right'

/-- A matching uses each lower marker at most once. -/
theorem IndexedStripMatch.unique_upper {word : List Junction}
    {tl tr bl br : Fin (word.length + 1)} {before after : Option GapState}
    (matching : IndexedStripMatch word tl tr bl br before after) {a b c : Fin word.length}
    (ac : matching.Matches a c) (bc : matching.Matches b c) : a = b := by
  obtain ⟨i, ia, hi, left, right⟩ := zip_get_of_mem ac
  obtain ⟨j, jb, hj, left', right'⟩ := zip_get_of_mem bc
  have selectedDistinct := (sliceIndices_nodup word bl br).sublist matching.fromBottom
  have same := selectedDistinct.getElem_inj.mp (right.trans right'.symm)
  subst j
  exact left.symm.trans left'

/-- Passing from the upper wall to the selected lower markers preserves
the physical order. -/
theorem IndexedStripMatch.order_preserving {word : List Junction}
    {tl tr bl br : Fin (word.length + 1)} {before after : Option GapState}
    (matching : IndexedStripMatch word tl tr bl br before after) {a b c d : Fin word.length}
    (ac : matching.Matches a c) (bd : matching.Matches b d)
    (order : sliceOrdinal word tl tr a < sliceOrdinal word tl tr b) :
    sliceOrdinal word bl br c < sliceOrdinal word bl br d := by
  obtain ⟨i, ia, ic, left, right⟩ := zip_get_of_mem ac
  obtain ⟨j, jb, jd, left', right'⟩ := zip_get_of_mem bd
  have top := List.pairwise_iff_getElem.mp (sliceIndices_ordered word tl tr)
  have ij : i < j := by
    rcases lt_trichotomy i j with lt | same | gt
    · exact lt
    · subst j
      have eq : a = b := left.symm.trans left'
      exact ((ne_of_lt order) (congrArg (sliceOrdinal word tl tr) eq)).elim
    · have contrary := top j i jb ia gt
      rw [left, left'] at contrary
      exact (lt_asymm order contrary).elim
  have bottom := (sliceIndices_ordered word bl br).sublist matching.fromBottom
  have ranked := List.pairwise_iff_getElem.mp bottom i j ic jd ij
  rwa [right, right'] at ranked

/-- A matched pair carries the same ray letter at both occurrences. -/
theorem IndexedStripMatch.matched_color {word : List Junction}
    {tl tr bl br : Fin (word.length + 1)} {before after : Option GapState}
    (matching : IndexedStripMatch word tl tr bl br before after) {a b : Fin word.length}
    (paired : matching.Matches a b) : toRay word[a.val] = toRay word[b.val] := by
  obtain ⟨i, hi, hs, left, right⟩ := zip_get_of_mem paired
  have atIndex := congrArg (fun colors : List (Option Ray) => colors[i]?) matching.letters
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hs, Option.map_some,
    left, right, Option.some.injEq] at atIndex
  exact atIndex

/-- A letter at index `j` is the word point between its two neighboring gaps. -/
def markerPoint {word : List Junction} (j : Fin word.length) : WordPoint word :=
  j.succ.castSucc

theorem markerPoint_injective {word : List Junction} : Function.Injective (markerPoint (word := word)) := by
  intro a b eq
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val eq))

/-- A ray marker is strictly inside a run, hence separate from the
stations at its turns and endpoints. -/
theorem markerPoint_not_station {word : List Junction} {j : Fin word.length}
    (ray : (toRay word[j.val]).isSome = true) : ¬ IsStation word (markerPoint j) := by
  have index : (markerPoint j).val - 1 = j.val := by simp [markerPoint]
  rw [IsStation, index, List.getElem?_eq_getElem j.isLt]
  have pos : markerPoint j ≠ 0 := fun eq => by
    have val := congrArg Fin.val eq
    change j.val + 1 = 0 at val
    omega
  have beforeFinish : (markerPoint j).val ≠ word.length + 1 := by
    change j.val + 1 ≠ word.length + 1
    have bound := j.isLt
    omega
  cases h : word[j.val] <;> simp [h, toRay, pos, beforeFinish] at ray ⊢

/-- Any assignment satisfying the word's horizontal inequalities
orders the markers of a finite wall from left to right. -/
theorem Horizontal.ordered_slice_placement {word : List Junction} {exterior : Fin (word.length + 2)}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3} {x : WordPoint word → Nat}
    (ordered : ∀ a b, Before t a b → x a < x b)
    {l r : Fin (word.length + 1)} {rays : List Ray} (read : runSlice word l r = some rays) :
    (sliceIndices word l r).Pairwise (fun i j => x (markerPoint i) < x (markerPoint j)) := by
  have span : WallSpan word (some l) (some r) := runSlice_span read
  have sameFirst : runNumber word l.val = runNumber word (min l.val r.val) := by
    rcases Nat.le_total l.val r.val with lr | rl
    · rw [Nat.min_eq_left lr]
    · rw [Nat.min_eq_right rl]
      exact span.1
  have nextIndex (j : Fin word.length) (mem : j ∈ sliceIndices word l r) :
      runNumber word j.succ.val = runNumber word l.val := by
    have step := runNumber_step (word := word) j.isLt
    rw [sliceIndex_isRay read mem] at step
    exact step.trans (runNumber_sliceIndex span mem)
  have nextDirection (j : Fin word.length) (mem : j ∈ sliceIndices word l r) :
      goingRight word j.succ.val = goingRight word (min l.val r.val) :=
    congrArg (fun n : Nat => n % 2 == 0) ((nextIndex j mem).trans sameFirst)
  apply (sliceIndices_ordered word l r).imp_of_mem
  intro i j hi hj order
  unfold sliceOrdinal at order
  cases dir : goingRight word (min l.val r.val) with
  | false =>
    have ji : j < i := by simpa [dir] using order
    have same : runNumber word j.succ.val = runNumber word i.castSucc.val :=
      (nextIndex j hj).trans (runNumber_sliceIndex span hi).symm
    have placed := run_coordinate_order ordered (first := j.succ) (last := i.castSucc) ji same
    rw [(nextDirection j hj).trans dir] at placed
    exact placed
  | true =>
    have ij : i < j := by simpa [dir] using order
    have same : runNumber word i.succ.val = runNumber word j.castSucc.val :=
      (nextIndex i hi).trans (runNumber_sliceIndex span hj).symm
    have placed := run_coordinate_order ordered (first := i.succ) (last := j.castSucc) ij same
    rw [(nextDirection i hi).trans dir] at placed
    exact placed

/-- A horizontal layout that identifies the matched indices realizes
the strip check with the global coordinates of those letters. -/
theorem IndexedStripMatch.positioned_on_layout {word : List Junction} {exterior : Fin (word.length + 2)}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3} {x : WordPoint word → Nat}
    (ordered : ∀ a b, Horizontal.Before t a b → x a < x b)
    {tl tr bl br : Fin (word.length + 1)} {before after : Option GapState} {rays : List Ray}
    (matching : IndexedStripMatch word tl tr bl br before after)
    (read : runSlice word bl br = some rays)
    (aligned : ∀ a b, matching.Matches a b → x (markerPoint a) = x (markerPoint b)) :
    PositionedTransition (before.getD GapState.initial) matching.exitState
      (indexedMarks word (sliceIndices word tl tr) (fun j => x (markerPoint j)))
      (indexedMarks word (sliceIndices word bl br) (fun j => x (markerPoint j))) :=
  matching.positioned _ (Horizontal.ordered_slice_placement ordered read) (fun pair => aligned pair.1 pair.2)

/-- A match pairs a letter on the upper run with a letter on the
lower run in the tree's vertical constraints. -/
theorem IndexedStripMatch.paired_below {word : List Junction} {exterior : Fin (word.length + 2)}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    {v u : Fin (Prepared.all word exterior).length} (mem : t.Contains v)
    {p q : Fin 3}
    (strip : PortStrip word ((Prepared.all word exterior).get v).state ((Prepared.all word exterior).get u).state
      (((Prepared.all word exterior).get v).port p) (((Prepared.all word exterior).get u).port q))
    (left : mouth word ((Prepared.all word exterior).get v).state.gluing
      (((Prepared.all word exterior).get v).port p) = some strip.left)
    {tl tr bl br : Fin (word.length + 1)}
    (topL : strip.left.upper = some tl) (topR : strip.right.upper = some tr)
    (botL : strip.left.lower = some bl) (botR : strip.right.lower = some br)
    (matching : IndexedStripMatch word tl tr bl br strip.before strip.after)
    {top bottom : Fin word.length} (paired : matching.Matches top bottom) :
    Vertical.Below t (gapRun word bottom.castSucc) (gapRun word top.castSucc) := by
  have ⟨topMem, bottomMem⟩ := List.of_mem_zip paired
  have ⟨upper, lower⟩ := strip.wall_spans
  rw [topL, topR] at upper
  rw [botL, botR] at lower
  have topRun : gapRun word top.castSucc = gapRun word tl := Fin.ext (runNumber_sliceIndex upper topMem)
  have bottomRun : gapRun word bottom.castSucc = gapRun word bl :=
    Fin.ext (runNumber_sliceIndex lower (matching.fromBottom.subset bottomMem))
  rw [topRun, bottomRun]
  exact .walls mem p left topL botL

/-- The two occurrences of a matched pair lie inside the respective
upper and lower wall intervals of the checked strip. -/
theorem IndexedStripMatch.paired_wall_codes {word : List Junction} {exterior : Fin (word.length + 2)}
    (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (vOther : v.candidate.station ≠ exterior) (uOther : u.candidate.station ≠ exterior)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {tl tr bl br : Fin (word.length + 1)}
    (topL : strip.left.upper = some tl) (topR : strip.right.upper = some tr)
    (botL : strip.left.lower = some bl) (botR : strip.right.lower = some br)
    (matching : IndexedStripMatch word tl tr bl br strip.before strip.after)
    {a b : Fin word.length} (paired : matching.Matches a b) :
    rotated (4 * (word.length + 1)) origin (AcceptedBoundary.letterCode word a (!goingRight word tl.val)) ∈
      Set.uIoo (v.contacts.portFeet (v.port p)).1 (u.contacts.portFeet (u.port q)).1 ∧
    rotated (4 * (word.length + 1)) origin (AcceptedBoundary.letterCode word b (goingRight word bl.val)) ∈
      Set.uIoo (v.contacts.portFeet (v.port p)).2 (u.contacts.portFeet (u.port q)).2 := by
  have ⟨top, bottom⟩ := List.of_mem_zip paired
  obtain ⟨topFirst, topLast⟩ := (mem_sliceIndices tl tr a).mp top
  obtain ⟨bottomFirst, bottomLast⟩ := (mem_sliceIndices bl br b).mp (matching.fromBottom.subset bottom)
  exact ⟨(AcceptedBoundary.letterCode_inside_checked_wall v u p q strip vMouth uMouth vOther uOther
      opened false topL topR a _).mpr ⟨topFirst, topLast, rfl⟩,
    (AcceptedBoundary.letterCode_inside_checked_wall v u p q strip vMouth uMouth vOther uOther
      opened true botL botR b _).mpr ⟨bottomFirst, bottomLast, rfl⟩⟩

/-- In the accepted boundary trace, each occurrence of a matched pair
lies in the segment with the endpoints of its directed connection wall. -/
theorem IndexedStripMatch.paired_trace_segments {word : List Junction} {exterior : Fin (word.length + 2)}
    (capOK : Prepared word exterior → Fin 3 → Bool)
    {root : Fin (Prepared.all word exterior).length} {child}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) (.node root child))
    (trace : AcceptedBoundary.Trace capOK root child)
    {v u : Fin (Prepared.all word exterior).length}
    (vMem : (HiddenTree.Tree.node root child).Contains v) (uMem : (HiddenTree.Tree.node root child).Contains u)
    {p q : Fin 3} (conn : HiddenTree.Connection (searchOracles word exterior capOK) v p u q)
    (vOther : ((Prepared.all word exterior).get v).candidate.station ≠ exterior)
    (uOther : ((Prepared.all word exterior).get u).candidate.station ≠ exterior)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin) :
    let a := (Prepared.all word exterior).get v
    let b := (Prepared.all word exterior).get u
    ∀ (strip : PortStrip word a.state b.state (a.port p) (b.port q)),
    mouth word a.state.gluing (a.port p) = some strip.left →
    mouth word b.state.gluing (b.port q) = some strip.right →
    ∀ {tl tr bl br : Fin (word.length + 1)},
    strip.left.upper = some tl → strip.right.upper = some tr →
    strip.left.lower = some bl → strip.right.lower = some br →
    ∀ (matching : IndexedStripMatch word tl tr bl br strip.before strip.after)
      {top bottom : Fin word.length}, matching.Matches top bottom →
    let xTop := rotated (4 * (word.length + 1)) origin
      (AcceptedBoundary.letterCode word top (!goingRight word tl.val))
    let xBottom := rotated (4 * (word.length + 1)) origin
      (AcceptedBoundary.letterCode word bottom (goingRight word bl.val))
    (∃ i : Fin trace.beforeLast.length,
      AcceptedBoundary.coordinate word exterior (trace.segment i).1 = b.cut.start q ∧
      AcceptedBoundary.coordinate word exterior (trace.segment i).2 = a.cut.stop p ∧
      b.cut.start q < xTop ∧ xTop < a.cut.stop p) ∧
    (∃ i : Fin trace.beforeLast.length,
      AcceptedBoundary.coordinate word exterior (trace.segment i).1 = a.cut.start p ∧
      AcceptedBoundary.coordinate word exterior (trace.segment i).2 = b.cut.stop q ∧
      a.cut.start p < xBottom ∧ xBottom < b.cut.stop q) := by
  intro a b strip vMouth uMouth tl tr bl br topL topR botL botR matching top bottom paired xTop xBottom
  obtain ⟨_, lowerOrder, upperOrder, empty⟩ :=
    accepted_connection_wall_intervals capOK valid vMem uMem conn
  obtain ⟨rightward, leftward, _, _⟩ := readStrip_fields strip.read
  have vStart := (a.oriented_iff_mouth p vMouth).mp (accepted_cut_orientation capOK valid v vMem)
  have uStart := (b.oriented_iff_mouth q uMouth).mp (accepted_cut_orientation capOK valid u uMem)
  simp only [rightward, leftward, Bool.false_eq_true, ite_true, ite_false] at vStart uStart
  have vStop : a.cut.stop p = (a.contacts.portFeet (a.port p)).1 := by
    rcases a.port_feet p with ⟨_, stop⟩ | ⟨_, stop⟩
    · exact (a.cut.start_ne_stop p (vStart.trans stop.symm)).elim
    · exact stop
  have uStop : b.cut.stop q = (b.contacts.portFeet (b.port q)).2 := by
    rcases b.port_feet q with ⟨_, stop⟩ | ⟨_, stop⟩
    · exact stop
    · exact (b.cut.start_ne_stop q (uStart.trans stop.symm)).elim
  obtain ⟨topOnWall, bottomOnWall⟩ := matching.paired_wall_codes a b p q strip
    vMouth uMouth vOther uOther opened topL topR botL botR paired
  change xTop ∈ _ at topOnWall
  change xBottom ∈ _ at bottomOnWall
  rw [← vStop, ← uStart, Set.uIoo_comm, Set.uIoo_of_le upperOrder] at topOnWall
  rw [← vStart, ← uStop, Set.uIoo_of_le lowerOrder] at bottomOnWall
  have topBound := AcceptedBoundary.letterCoordinate_before_end opened top (!goingRight word tl.val)
  have bottomBound := AcceptedBoundary.letterCoordinate_before_end opened bottom (goingRight word bl.val)
  have topClear {w z} (mem : (HiddenTree.Tree.node root child).Contains w)
      (foot : ((Prepared.all word exterior).get w).cut.OnCut z) :
      ¬ (b.cut.start q < z ∧ z < a.cut.stop p) := by
    simpa only [BoundaryCut.CircInterior, ite_eq_left upperOrder] using (empty mem foot).2
  have bottomClear {w z} (mem : (HiddenTree.Tree.node root child).Contains w)
      (foot : ((Prepared.all word exterior).get w).cut.OnCut z) :
      ¬ (a.cut.start p < z ∧ z < b.cut.stop q) := by
    simpa only [BoundaryCut.CircInterior, ite_eq_left lowerOrder] using (empty mem foot).1
  obtain ⟨i, il, ir⟩ := trace.find_wall_segment valid uMem vMem
    (BoundaryCut.JoinedByWalls.start_onCut b.cut q) (BoundaryCut.JoinedByWalls.stop_onCut a.cut p)
    topClear topOnWall topBound
  obtain ⟨j, jl, jr⟩ := trace.find_wall_segment valid vMem uMem
    (BoundaryCut.JoinedByWalls.start_onCut a.cut p) (BoundaryCut.JoinedByWalls.stop_onCut b.cut q)
    bottomClear bottomOnWall bottomBound
  exact ⟨⟨i, il, ir, topOnWall⟩, ⟨j, jl, jr, bottomOnWall⟩⟩

end MapFolding.GluingCandidate
