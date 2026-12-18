import MapFolding.GluingEncoding

/-! The compass-word slice used by the gluing oracle reads the markers of
a geometric interval in physical left-to-right order. -/

namespace MapFolding.RayDiagram

open RayMatching GluingCandidate

private def letters (ms : List Mark) : List Junction :=
  ms.map (fun (_, mark) => if mark = .north then .north else .south)

private def isTurn (j : Junction) : Bool := decide (j = .east ∨ j = .west)

private def isRay (j : Junction) : Bool := (toRay j).isSome

@[simp] private theorem isRay_turn (a b : Nat) :
    isRay (if b < a then .east else .west) = false := by
  split <;> rfl

private theorem takeWhile_stop_append {α : Type} {p : α → Bool} {xs ys : List α}
    (xStop : xs.takeWhile p = []) (yStop : ys.takeWhile p = []) :
    (xs ++ ys).takeWhile p = [] := by
  cases xs with
  | nil => exact yStop
  | cons x xs =>
    cases h : p x <;> simp [h] at xStop ⊢

private theorem takeWhile_rays_append {front back : List Junction}
    (rays : ∀ j ∈ front, isRay j = true) (stop : back.takeWhile isRay = []) :
    (front ++ back).takeWhile isRay = front := by
  induction front with
  | nil => exact stop
  | cons j js ih =>
    have head := rays j List.mem_cons_self
    simp [head, ih (fun k hk => rays k (List.mem_cons_of_mem _ hk))]

private theorem letters_are_rays {ms : List Mark} {j : Junction} (mem : j ∈ letters ms) : isRay j = true := by
  obtain ⟨⟨x, r⟩, _, rfl⟩ := List.mem_map.mp mem
  cases r <;> simp [isRay, toRay]

private theorem count_turns_letters (ms : List Mark) (n : Nat) :
    ((letters ms).take n).countP isTurn = 0 := by
  induction ms generalizing n with
  | nil => simp [letters]
  | cons m ms ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rcases m with ⟨x, ray⟩
      cases ray <;> simpa [letters, isTurn] using ih n

private theorem first_forward_of_check {r : Run} {rs : List Run}
    (valid : check (r :: rs) = true) : r.forward = true := by
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at center
  exact center.1.1.1.1.1.2

private theorem orientations_of_check {runs : List Run} (valid : check runs = true) :
    ∀ p ∈ runs.zip runs.tail, p.1.forward ≠ p.2.forward := by
  intro ⟨r, s⟩ mem
  have join := joins_of_check valid mem
  simpa [joins] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp join).1).2

/-- A finite gap of a drawn run decodes to the index of that run in
the centerline. This recovers its identity from the word alone. -/
theorem runNumber_of_gapIndex {runs : List Run} {r : Run} {x gap : Nat}
    (h : gapIndex r x runs = some gap) : runNumber (word runs) gap = runs.idxOf r := by
  induction runs generalizing gap with
  | nil => simp [gapIndex] at h
  | cons a rest ih =>
    by_cases same : a = r
    · subst r
      have eq : a.gapOnRun x = gap := by simpa [gapIndex] using h
      subst gap
      have bound : a.gapOnRun x ≤ (letters a.marks).length := by
        simpa [Run.gapOnRun, letters] using (List.countP_le_length (p := a.beforeContact x) (l := a.marks))
      have splitWord : word (a :: rest) = letters a.marks ++
          ((match rest with
          | [] => []
          | b :: _ => [if a.height > b.height then .east else .west]) ++ word rest) := by
        cases rest <;> simp [word, letters]
      rw [splitWord, runNumber, List.take_append_of_le_length bound, List.idxOf_cons_self]
      exact count_turns_letters a.marks _
    · cases rest with
      | nil => simp [gapIndex, same] at h
      | cons b rest =>
        change (if a = r then some (a.gapOnRun x)
          else (gapIndex r x (b :: rest)).map (fun i => a.marks.length + 1 + i)) = some gap at h
        rw [ite_eq_right same] at h
        obtain ⟨i, tail, eq⟩ : ∃ i, gapIndex r x (b :: rest) = some i ∧ a.marks.length + 1 + i = gap := by
          cases hi : gapIndex r x (b :: rest) with
          | none => simp [hi] at h
          | some i => exact ⟨i, rfl, by simpa only [hi, Option.map_some, Option.some.injEq] using h⟩
        let j := if a.height > b.height then Junction.east else .west
        let pref := letters a.marks ++ [j]
        have length : pref.length = a.marks.length + 1 := by simp [pref, letters]
        have turns : pref.countP isTurn = 1 := by
          have none := count_turns_letters a.marks (letters a.marks).length
          simp only [List.take_length] at none
          simp [pref, j, isTurn, List.countP_append, none]
        have splitWord : word (a :: b :: rest) = pref ++ word (b :: rest) := by
          simp [pref, j, word, letters]
        rw [splitWord, ← eq, ← length, runNumber, List.take_append, Nat.add_sub_cancel_left,
          List.take_of_length_le (by omega : pref.length ≤ pref.length + i), List.countP_append]
        change pref.countP isTurn + runNumber (word (b :: rest)) i = (a :: b :: rest).idxOf r
        rw [turns, ih tail, List.idxOf_cons_ne _ same]
        omega

private theorem prefix_direction (pref tail : List Junction) (i : Nat) :
    goingRight (pref ++ tail) (pref.length + i) =
      (goingRight pref pref.length == goingRight tail i) := by
  simp only [goingRight, List.take_append, Nat.add_sub_cancel_left, List.countP_append]
  rw [List.take_of_length_le (show pref.length ≤ pref.length + i by omega), List.take_length]
  have hi : (pref.countP isTurn) % 2 = 0 ∨ (pref.countP isTurn) % 2 = 1 := by omega
  have hj : ((tail.take i).countP isTurn) % 2 = 0 ∨ ((tail.take i).countP isTurn) % 2 = 1 := by omega
  change ((pref.countP isTurn + (tail.take i).countP isTurn) % 2 == 0) =
    ((pref.countP isTurn % 2 == 0) == ((tail.take i).countP isTurn % 2 == 0))
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj, Nat.add_mod]

private theorem prefix_run_direction (ms : List Mark) (k : Junction) (tail : List Junction)
    (i : Nat) (bound : i ≤ ms.length) :
    goingRight (letters ms ++ k :: tail) i = true := by
  have size : (letters ms).length = ms.length := by simp [letters]
  have take : (letters ms ++ k :: tail).take i = (letters ms).take i :=
    List.take_append_of_le_length (by omega)
  unfold goingRight
  rw [take]
  change (((letters ms).take i).countP isTurn % 2 == 0) = true
  simp [count_turns_letters]

private theorem run_prefix {runs : List Run} {r : Run} (mem : r ∈ runs)
    (directions : ∀ p ∈ runs.zip runs.tail, p.1.forward ≠ p.2.forward) :
    ∃ pre post, word runs = pre ++ letters r.marks ++ post ∧
      (∀ x, gapIndex r x runs = some (pre.length + r.gapOnRun x)) ∧
      goingRight pre pre.length = ((runs.head?.map Run.forward).getD false == r.forward) ∧
      pre.reverse.takeWhile isRay = [] ∧ post.takeWhile isRay = [] := by
  induction runs with
  | nil => simp at mem
  | cons a rs ih =>
    by_cases eq : a = r
    · subst a
      refine ⟨[], (match rs with
        | [] => []
        | b :: _ => [if r.height > b.height then .east else .west]) ++ word rs, ?_, ?_, ?_, rfl, ?_⟩
      · cases rs <;> simp [word, letters]
      · intro x; simp [gapIndex]
      · simp [goingRight]
      · cases rs <;> simp [word]
    have tailMem := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
    cases rs with
    | nil => simp at tailMem
    | cons b rs =>
      have turn := directions (a, b) List.mem_cons_self
      obtain ⟨pre, post, hw, hg, hp, preStop, postStop⟩ := ih tailMem
        (fun p pm => directions p (List.mem_cons_of_mem _ pm))
      let j := if a.height > b.height then Junction.east else .west
      let pref := letters a.marks ++ [j]
      have size : pref.length = a.marks.length + 1 := by simp [pref, letters]
      refine ⟨pref ++ pre, post, ?_, ?_, ?_, ?_, postStop⟩
      · change pref ++ word (b :: rs) = _
        rw [hw]
        simp [List.append_assoc]
      · intro x
        rw [gapIndex, ite_eq_right eq, hg]
        simp [size, Nat.add_assoc]
      · have isRev : goingRight pref pref.length = false := by
          simp only [goingRight, List.take_length]
          change (pref.countP isTurn % 2 == 0) = false
          have count : pref.countP isTurn = 1 := by
            have none := count_turns_letters a.marks (letters a.marks).length
            simp only [List.take_length] at none
            simp [pref, List.countP_append, none, j, isTurn]
          simp [count]
        rw [List.length_append, prefix_direction, isRev, hp]
        change (false == (b.forward == r.forward)) = (a.forward == r.forward)
        cases h₁ : a.forward <;> cases h₂ : b.forward <;> cases h₃ : r.forward <;>
          simp_all
      · rw [List.reverse_append]
        exact takeWhile_stop_append preStop (by simp [pref, List.reverse_append, j])

private theorem take_drop_block {α : Type} (pre block post : List α) {i j : Nat}
    (i_le : i ≤ j) (j_le : j ≤ block.length) :
    ((pre ++ block ++ post).drop (pre.length + i)).take (j - i) = (block.take j).drop i := by
  rw [List.append_assoc, List.drop_append,
    List.drop_of_length_le (show pre.length ≤ pre.length + i by omega),
    List.nil_append, Nat.add_sub_cancel_left]
  rw [List.drop_append, Nat.sub_eq_zero_of_le (Nat.le_trans i_le j_le)]
  rw [List.drop_zero, List.take_append_of_le_length (by simp; omega), List.drop_take]

private theorem mapM_letters (ms : List Mark) :
    (letters ms).mapM GluingCandidate.toRay = some (ms.map Prod.snd) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨x, ray⟩
    change ((if ray = .north then Junction.north else .south) :: letters ms).mapM toRay =
      some (ray :: ms.map Prod.snd)
    cases ray <;> simp [GluingCandidate.toRay, List.mapM_cons, ih]

private theorem filter_prefix {α : Type} {xs : List α} {p : α → Bool}
    (pref : xs.Pairwise (fun a b => p b = true → p a = true)) :
    xs.filter p = xs.take (xs.countP p) ∧
      xs.filter (fun a => !p a) = xs.drop (xs.countP p) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨across, rest⟩ := List.pairwise_cons.mp pref
    obtain ⟨take, drop⟩ := ih rest
    cases ha : p a with
    | true => simp [ha, take, drop]
    | false =>
      have no : ∀ x ∈ xs, p x = false := fun x mem =>
        Bool.eq_false_iff.mpr (by intro hx; rw [across x mem hx] at ha; contradiction)
      have empty : xs.filter p = [] := List.filter_eq_nil_iff.mpr (by simpa using no)
      have count : xs.countP p = 0 := by simp [List.countP_eq_length_filter, empty]
      have complement : xs.filter (fun a => !p a) = xs :=
        List.filter_eq_self.mpr (fun x hx => by simp [no x hx])
      have countCons : (a :: xs).countP p = 0 := by simp [ha, count]
      rw [countCons, List.take_zero, List.drop_zero, List.filter_cons_of_neg (by simp [ha]),
        List.filter_cons_of_pos (by simp [ha]), empty, complement]
      exact ⟨rfl, rfl⟩

private theorem countBetween_eq_slice {α : Type} {xs : List α} {low high : α → Bool}
    (lowPrefix : xs.Pairwise (fun a b => low b = true → low a = true))
    (highPrefix : xs.Pairwise (fun a b => high b = true → high a = true))
    (nested : ∀ a ∈ xs, low a = true → high a = true) :
    xs.filter (fun a => high a && !low a) = (xs.take (xs.countP high)).drop (xs.countP low) := by
  have beforeEq : (xs.filter high).filter low = xs.filter low := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a ha
    cases hp : low a
    · simp
    · simp [nested a ha hp]
  have count : (xs.filter high).countP low = xs.countP low := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, beforeEq]
  rw [← (filter_prefix highPrefix).1, ← count]
  calc
    _ = (xs.filter high).filter (fun a => !low a) := by rw [List.filter_filter]; simp [Bool.and_comm]
    _ = _ := (filter_prefix (lowPrefix.sublist List.filter_sublist)).2

private theorem traversal_before_prefix {r : Run} (ordered : r.wellOrdered = true) (x : Nat) :
    r.marks.Pairwise (fun a b => r.beforeContact x b = true → r.beforeContact x a = true) := by
  have sorted := r.marks_increasing ordered
  cases dir : r.forward
  · rw [Run.marksLeftToRight, dir] at sorted
    simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_reverse] at sorted
    exact sorted.imp fun dec later => by
      simp [Run.beforeContact, dir] at later ⊢
      omega
  · have asc : r.marks.Pairwise (fun a b => a.1 < b.1) := by
      simpa [Run.marksLeftToRight, dir] using sorted
    exact asc.imp fun inc later => by
      simp [Run.beforeContact, dir] at later ⊢
      omega

private theorem window_eq_slice {r : Run} {left right : Nat} (ordered : r.wellOrdered = true)
    (lr : left ≤ right) (clearLeft : ∀ m ∈ r.marks, m.1 ≠ left)
    (clearRight : ∀ m ∈ r.marks, m.1 ≠ right) :
    let first := if r.forward then r.gapOnRun left else r.gapOnRun right
    let last := if r.forward then r.gapOnRun right else r.gapOnRun left
    first ≤ last ∧ r.marks.filter (fun m => left < m.1 && m.1 < right) =
      (r.marks.take last).drop first := by
  have general (x y : Nat) (nested : ∀ a ∈ r.marks,
      r.beforeContact x a = true → r.beforeContact y a = true) :
      r.gapOnRun x ≤ r.gapOnRun y ∧ r.marks.filter
        (fun m => r.beforeContact y m && !r.beforeContact x m) =
        (r.marks.take (r.gapOnRun y)).drop (r.gapOnRun x) := by
    refine ⟨List.countP_mono_left ?_, countBetween_eq_slice
      (traversal_before_prefix ordered x) (traversal_before_prefix ordered y) nested⟩
    exact nested
  cases dir : r.forward
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have nested (a : Mark) (_ : a ∈ r.marks) (hit : r.beforeContact right a = true) :
        r.beforeContact left a = true := by
      simp [Run.beforeContact, dir] at hit ⊢
      omega
    obtain ⟨idx, slice⟩ := general right left nested
    refine ⟨idx, ?_⟩
    rw [← slice]
    apply List.filter_congr
    intro m mem
    have distinct := clearRight m mem
    apply Bool.eq_iff_iff.mpr
    simp [Run.beforeContact, dir]
    omega
  · simp only [↓reduceIte]
    have nested (a : Mark) (_ : a ∈ r.marks) (hit : r.beforeContact left a = true) :
        r.beforeContact right a = true := by
      simp [Run.beforeContact, dir] at hit ⊢
      omega
    obtain ⟨idx, slice⟩ := general left right nested
    refine ⟨idx, ?_⟩
    rw [← slice]
    apply List.filter_congr
    intro m mem
    have distinct := clearLeft m mem
    apply Bool.eq_iff_iff.mpr
    simp [Run.beforeContact, dir]
    omega

/-- Parity in the compass word recovers the direction of the run at a
contact, including at its first and last gap. -/
theorem goingRight_of_gapIndex {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {x i : Nat} (gap : gapIndex r x runs = some i) :
    goingRight (word runs) i = r.forward := by
  obtain ⟨pre, post, hw, hg, hp, _, _⟩ := run_prefix mem (orientations_of_check valid)
  have forward : (runs.head?.map Run.forward).getD false = true := by
    cases runs with
    | nil => simp at mem
    | cons h tl => exact first_forward_of_check valid
  simp only [forward, Bool.true_beq] at hp
  have idx : i = pre.length + r.gapOnRun x := Option.some.inj (gap.symm.trans (hg x))
  have bound : r.gapOnRun x ≤ (letters r.marks).length := by
    simp [letters, Run.gapOnRun, List.countP_le_length]
  rw [idx, hw, List.append_assoc, prefix_direction, hp]
  have take : (letters r.marks ++ post).take (r.gapOnRun x) = (letters r.marks).take (r.gapOnRun x) :=
    List.take_append_of_le_length bound
  unfold goingRight
  rw [take]
  change (r.forward == (((letters r.marks).take (r.gapOnRun x)).countP isTurn % 2 == 0)) = r.forward
  simp [count_turns_letters]

/-- Every gap of a run lies between the traversal start and finish gaps. -/
theorem gapIndex_traversal_bounds {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {x i a b : Nat} (atX : gapIndex r x runs = some i)
    (atStart : gapIndex r r.start runs = some a) (atFinish : gapIndex r r.finish runs = some b) :
    a ≤ i ∧ i ≤ b := by
  obtain ⟨pre, _, _, gaps, _, _, _⟩ := run_prefix mem (orientations_of_check valid)
  have ordered := List.all_eq_true.mp (ordered_of_check valid) r mem
  have lo := Option.some.inj (atStart.symm.trans (gaps r.start))
  have hi := Option.some.inj (atFinish.symm.trans (gaps r.finish))
  have mid := Option.some.inj (atX.symm.trans (gaps x))
  rw [r.gapOnRun_start ordered] at lo
  rw [r.gapOnRun_finish ordered] at hi
  have bound : r.gapOnRun x ≤ r.marks.length := List.countP_le_length
  omega

/-- Contact indices are monotone along a run in its traversal direction. -/
theorem gapIndex_order {runs : List Run} {r : Run} (valid : check runs = true) (mem : r ∈ runs)
    {left right i j : Nat} (lr : left ≤ right)
    (gl : gapIndex r left runs = some i) (gr : gapIndex r right runs = some j) :
    if r.forward then i ≤ j else j ≤ i := by
  obtain ⟨pre, _, _, gaps, _, _, _⟩ := run_prefix mem (orientations_of_check valid)
  have il := Option.some.inj (gl.symm.trans (gaps left))
  have jr := Option.some.inj (gr.symm.trans (gaps right))
  rw [il, jr]
  cases h : r.forward
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_left]
    apply List.countP_mono_left
    intro m _ hit
    simp [Run.beforeContact, h] at hit ⊢
    omega
  · simp only [↓reduceIte, Nat.add_le_add_iff_left]
    apply List.countP_mono_left
    intro m _ hit
    simp [Run.beforeContact, h] at hit ⊢
    omega

/-- The projection to word indices never places a station strictly
between two marker gaps of one run. -/
theorem no_station_between_gapIndices {runs : List Run} {r : Run}
    (valid : check runs = true) (mem : r ∈ runs) {x y i j : Nat}
    (gx : gapIndex r x runs = some i) (gy : gapIndex r y runs = some j)
    {s : Fin ((word runs).length + 2)} (isStation : IsStation (word runs) s)
    (after : i < s.val) (before : s.val ≤ j) : False := by
  obtain ⟨pre, post, hw, gaps, _, _, _⟩ := run_prefix mem (orientations_of_check valid)
  have il := Option.some.inj (gx.symm.trans (gaps x))
  have jr := Option.some.inj (gy.symm.trans (gaps y))
  have indexLo : pre.length ≤ s.val - 1 := by omega
  have bound : r.gapOnRun y ≤ r.marks.length := List.countP_le_length
  have indexHi : s.val - 1 - pre.length < (letters r.marks).length := by
    simp only [letters, List.length_map]
    omega
  have pointAt (k : Nat) (lo : pre.length ≤ k) (hi : k - pre.length < (letters r.marks).length) :
      (word runs)[k]? = (letters r.marks)[k - pre.length]? := by
    rw [hw, List.append_assoc, List.getElem?_append_right lo, List.getElem?_append_left hi]
  have point := pointAt (s.val - 1) indexLo indexHi
  have noLast : s.val ≠ (word runs).length + 1 := by
    have := gapIndex_bound gy
    omega
  rcases isStation with first | last | east | west
  · have zero : s.val = 0 := by simp [first]
    omega
  · exact noLast last
  · rw [point] at east
    have ray := letters_are_rays (List.mem_of_getElem? east)
    simp [isRay, toRay] at ray
  · rw [point] at west
    have ray := letters_are_rays (List.mem_of_getElem? west)
    simp [isRay, toRay] at ray

/-- A word gap whose index lies between two gaps of the same run belongs
to that run. All gaps of one run occupy a contiguous block. -/
theorem gapIndex_run_of_between {runs : List Run} {r t : Run} {x y z i j k : Nat}
    (gx : gapIndex r x runs = some i) (gy : gapIndex r y runs = some j)
    (gz : gapIndex t z runs = some k) (lo : i ≤ k) (hi : k ≤ j) : r = t := by
  induction runs generalizing i j k with
  | nil => simp [gapIndex] at gx
  | cons h rest ih =>
    by_cases hr : h = r
    · by_cases ht : h = t
      · exact hr.symm.trans ht
      · rw [gapIndex, ite_eq_left hr] at gy
        rw [gapIndex, ite_eq_right ht] at gz
        cases e : gapIndex t z rest with
        | none => simp [e] at gz
        | some v =>
          simp only [e, Option.map_some, Option.some.injEq] at gy gz
          have bound : r.gapOnRun y ≤ r.marks.length := List.countP_le_length
          subst h
          omega
    · rw [gapIndex, ite_eq_right hr] at gx gy
      cases ex : gapIndex r x rest with
      | none => simp [ex] at gx
      | some u =>
        cases ey : gapIndex r y rest with
        | none => simp [ey] at gy
        | some v =>
          simp only [ex, ey, Option.map_some, Option.some.injEq] at gx gy
          by_cases ht : h = t
          · rw [gapIndex, ite_eq_left ht, Option.some.injEq] at gz
            have bound : t.gapOnRun z ≤ t.marks.length := List.countP_le_length
            subst h
            omega
          · rw [gapIndex, ite_eq_right ht] at gz
            cases ez : gapIndex t z rest with
            | none => simp [ez] at gz
            | some w =>
              simp only [ez, Option.map_some, Option.some.injEq] at gz
              exact ih ex ey ez (by omega) (by omega)

/-- Reading between two contacts on the same run returns exactly the rays
strictly between their coordinates, ordered from left to right. -/
theorem runSlice_eq {runs : List Run} {r : Run} (valid : check runs = true) (mem : r ∈ runs)
    {left right : Nat} (lr : left ≤ right)
    (clearLeft : ∀ m ∈ r.marks, m.1 ≠ left) (clearRight : ∀ m ∈ r.marks, m.1 ≠ right)
    {a b : Fin ((word runs).length + 1)}
    (ga : gapIndex r left runs = some a.val) (gb : gapIndex r right runs = some b.val) :
    runSlice (word runs) a b = some ((r.marksLeftToRight.filter
      (fun m => left < m.1 && m.1 < right)).map Prod.snd) := by
  obtain ⟨pre, post, hw, hg, _, _, _⟩ := run_prefix mem (orientations_of_check valid)
  have av : a.val = pre.length + r.gapOnRun left := Option.some.inj (ga.symm.trans (hg left))
  have bv : b.val = pre.length + r.gapOnRun right := Option.some.inj (gb.symm.trans (hg right))
  have order := List.all_eq_true.mp (ordered_of_check valid) r mem
  obtain ⟨indices, filter⟩ := window_eq_slice order lr clearLeft clearRight
  have length (x : Nat) : r.gapOnRun x ≤ (letters r.marks).length := by
    simp [letters, Run.gapOnRun, List.countP_le_length]
  have read (x y : Nat) (inc : r.gapOnRun x ≤ r.gapOnRun y) :
      (((word runs).drop (pre.length + r.gapOnRun x)).take
        (pre.length + r.gapOnRun y - (pre.length + r.gapOnRun x))).mapM GluingCandidate.toRay =
        some (((r.marks.take (r.gapOnRun y)).drop (r.gapOnRun x)).map Prod.snd) := by
    rw [hw, Nat.add_sub_add_left, take_drop_block pre (letters r.marks) post inc (length y)]
    simpa [letters, List.map_take, List.map_drop] using
      mapM_letters ((r.marks.take (r.gapOnRun y)).drop (r.gapOnRun x))
  cases dir : r.forward
  · have inc : r.gapOnRun right ≤ r.gapOnRun left := by simpa [dir] using indices
    have orderedGaps : b.val ≤ a.val := by omega
    have orientation : goingRight (word runs) b.val = false := (goingRight_of_gapIndex valid mem gb).trans dir
    have slice := read right left inc
    simp only [dir, Bool.false_eq_true, ↓reduceIte] at filter
    simp only [runSlice, Nat.min_eq_right orderedGaps, Nat.max_eq_left orderedGaps,
      orientation, Bool.false_eq_true, ↓reduceIte, orderedGaps]
    simp [av, bv, slice, ← filter, Run.marksLeftToRight, dir, List.filter_reverse, List.map_reverse]
  · have inc : r.gapOnRun left ≤ r.gapOnRun right := by simpa [dir] using indices
    have orderedGaps : a.val ≤ b.val := by omega
    have orientation : goingRight (word runs) a.val = true := (goingRight_of_gapIndex valid mem ga).trans dir
    have slice := read left right inc
    simp only [dir, ↓reduceIte] at filter
    simp only [runSlice, Nat.min_eq_left orderedGaps, Nat.max_eq_right orderedGaps,
      orientation, ↓reduceIte, orderedGaps]
    simp [av, bv, slice, ← filter, Run.marksLeftToRight, dir]

/-- Scanning to a run end reaches the gap of the geometric endpoint. The
station index is one greater than the gap at the traversal finish. -/
theorem runEnd_of_gapIndex {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {x : Nat} {gap : Fin ((word runs).length + 1)}
    (encoded : gapIndex r x runs = some gap.val) (rightward : Bool) :
    let atFinish := rightward = r.forward
    let target := if atFinish then r.finish else r.start
    let ending := runEnd (word runs) gap rightward
    gapIndex r target runs = some ending.gap.val ∧
      ending.station.val = ending.gap.val + (if atFinish then 1 else 0) := by
  obtain ⟨pre, post, hw, hg, _, preStop, postStop⟩ := run_prefix mem (orientations_of_check valid)
  let i := r.gapOnRun x
  have idx : gap.val = pre.length + i := Option.some.inj (encoded.symm.trans (hg x))
  have length : (letters r.marks).length = r.marks.length := by simp [letters]
  have bound : i ≤ (letters r.marks).length := by rw [length]; exact List.countP_le_length
  have heading := goingRight_of_gapIndex valid mem encoded
  have order := List.all_eq_true.mp (ordered_of_check valid) r mem
  by_cases dir : rightward = r.forward
  · have dropWord : (word runs).drop gap.val = (letters r.marks).drop i ++ post := by
      rw [idx, hw, List.append_assoc, List.drop_append,
        List.drop_of_length_le (show pre.length ≤ pre.length + i by omega), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_append, Nat.sub_eq_zero_of_le bound, List.drop_zero]
    have travel : ((word runs).drop gap.val).takeWhile isRay = (letters r.marks).drop i := by
      rw [dropWord]
      exact takeWhile_rays_append (fun j hj => letters_are_rays (List.mem_of_mem_drop hj)) postStop
    have span : gap.val + (((word runs).drop gap.val).takeWhile isRay).length =
        pre.length + r.marks.length := by
      rw [travel, List.length_drop, length, idx]
      omega
    simp only [runEnd, heading, dir, ↓reduceIte]
    constructor
    · change gapIndex r r.finish runs = some (gap.val + (((word runs).drop gap.val).takeWhile isRay).length)
      rw [span, hg, r.gapOnRun_finish order]
    · exact True.intro
  · have takeWord : (word runs).take gap.val = pre ++ (letters r.marks).take i := by
      rw [idx, hw, List.append_assoc, List.take_append, Nat.add_sub_cancel_left,
        List.take_of_length_le (show pre.length ≤ pre.length + i by omega),
        List.take_append_of_le_length bound]
    have travel : ((word runs).take gap.val).reverse.takeWhile isRay = ((letters r.marks).take i).reverse := by
      rw [takeWord, List.reverse_append]
      exact takeWhile_rays_append (fun j hj => letters_are_rays
        (List.mem_of_mem_take (List.mem_reverse.mp hj))) preStop
    have span : gap.val - (((word runs).take gap.val).reverse.takeWhile isRay).length = pre.length := by
      rw [travel, List.length_reverse, List.length_take, Nat.min_eq_left bound, idx]
      omega
    simp only [runEnd, heading, dir, ↓reduceIte, Nat.add_zero, and_true]
    change gapIndex r r.start runs = some (gap.val - (((word runs).take gap.val).reverse.takeWhile isRay).length)
    rw [span, hg, r.gapOnRun_start order, Nat.add_zero]

end MapFolding.RayDiagram
