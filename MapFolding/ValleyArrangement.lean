import MapFolding.ValleyArrangementExtract

/-! Construct the ray diagram for a two-turn valley when one outer
run matches in full and read valley factors from checked diagrams. -/

namespace MapFolding.GluingCandidate

open List ValleyArrangementInternal

open RayDiagram RayMatching in
private theorem word_starts_with_run {runs : List Run} {rays : List Ray} {turn : Junction} {tail : List Junction}
    (isTurn : turn.switchWalls = false) (read : word runs = valleyLabels rays ++ turn :: tail) :
    ∃ a b rest, runs = a :: b :: rest ∧ a.marks.map Prod.snd = rays ∧
      (if b.height<a.height then Junction.east else .west) = turn ∧ word (b::rest) = tail := by
  rcases runs with _ | ⟨a, _ | ⟨b,rest⟩⟩
  · have impossible := congrArg List.length read
    simp [word] at impossible
  · have h : turn ∈ word [a] := by rw [read]; exact List.mem_append_right _ List.mem_cons_self
    have ray : turn ∈ valleyLabels (a.marks.map Prod.snd) := by simpa only [word_eq_markLabels, word, List.append_nil, valleyLabels, List.map_map, Function.comp_def] using h
    exact Bool.noConfusion (isTurn.symm.trans (valleyLabels_isRay ray))
  · simp only [word_eq_markLabels a (b::rest), List.append_assoc, List.singleton_append] at read
    have h := ray_prefix_eq (a := if b.height<a.height then .east else .west) (b := turn)
      (by split <;> rfl) isTurn (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) read
    exact ⟨a, b, rest, rfl, valleyLabels_injective h.1, h.2⟩

open RayDiagram RayMatching in
/-- Read the five runs of a double descent, ascent and final descent. -/
theorem read_double_descent_ascent_descent {runs : List Run} {opening down floor up right : List Ray}
    (checked : check runs = true)
    (read : word runs = valleyLabels opening ++ .east :: (valleyLabels down ++ .east ::
      (valleyLabels floor ++ .west :: (valleyLabels up ++ .east :: valleyLabels right)))) :
    ∃ a b c d e : Run, runs = [a,b,c,d,e] ∧ b.height < a.height ∧ c.height < b.height ∧
      c.height < d.height ∧ e.height < d.height ∧ b.marks.map Prod.snd = down ∧
      c.marks.map Prod.snd = floor ∧ word [b,c,d,e] =
        valleyLabels down ++ .east :: (valleyLabels floor ++ .west :: (valleyLabels up ++ .east :: valleyLabels right)) := by
  obtain ⟨a,b,more,rfl,_,east,readTail⟩ := word_starts_with_run rfl read
  obtain ⟨b',c,more',eq,downRead,east',readBed⟩ := word_starts_with_run rfl readTail
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  obtain ⟨c',d,more,eq,floorRead,west,readAscent⟩ := word_starts_with_run rfl readBed
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  obtain ⟨d',e,rest,eq,_,east'',readFinal⟩ := word_starts_with_run rfl readAscent
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  have count : (word (e :: rest)).countP (fun j => !j.switchWalls) = 0 := by
    rw [readFinal]
    exact List.countP_eq_zero.mpr (fun j mem => by simp [valleyLabels_isRay mem])
  rw [word_turn_count, List.length_cons, Nat.add_sub_cancel] at count
  have empty := List.length_eq_zero_iff.mp count
  subst rest
  have ab : b.height < a.height := by split at east <;> simp_all
  have bc : c.height < b.height := by split at east' <;> simp_all
  have de : e.height < d.height := by split at east'' <;> simp_all
  have cd : c.height < d.height := by
    have diff : c.height ≠ d.height := by
      have uniq := heights_nodup_of_check checked
      simp only [List.map_cons, List.map_nil] at uniq
      exact fun eq => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp uniq).2).2).1
        (by simp [eq])
    split at west
    · contradiction
    · omega
  exact ⟨a,b,c,d,e,rfl,ab,bc,cd,de,downRead,floorRead,readTail⟩

open RayDiagram RayMatching in
private theorem word_strip_initial_turns {runs : List Run} {leading tail : List Junction}
    (turns : ∀ j ∈ leading, j.switchWalls = false) (read : word runs = leading ++ tail) :
    ∃ pre rest, runs = pre ++ rest ∧ (∀ r ∈ pre, r.marks = []) ∧ word rest = tail := by
  induction leading generalizing runs with
  | nil => exact ⟨[],runs,rfl,by simp,read⟩
  | cons turn more ih =>
    have kind := turns turn List.mem_cons_self
    change word runs = valleyLabels [] ++ turn :: (more ++ tail) at read
    obtain ⟨a,b,rs,rfl,empty,_,later⟩ := word_starts_with_run kind read
    obtain ⟨pre, rest, eq, unmarked, body⟩ := ih
      (fun j mem => turns j (List.mem_cons_of_mem _ mem)) later
    exact ⟨a::pre, rest, congrArg (List.cons a) eq, fun r rm =>
      (List.mem_cons.mp rm).elim (fun same => same.symm ▸ List.map_eq_nil_iff.mp empty) (unmarked r), body⟩

open RayDiagram RayMatching in
private theorem unmarked_of_word_only_turns {runs : List Run}
    (turns : ∀ j ∈ word runs, j.switchWalls = false) : ∀ r ∈ runs, r.marks = [] := by
  induction runs with
  | nil => simp
  | cons a rs ih =>
    intro r rm
    rcases List.mem_cons.mp rm with rfl | mem
    · by_contra nonempty
      obtain ⟨p, ps, haveMarks⟩ := List.exists_cons_of_ne_nil nonempty
      let label := if p.2 = .north then Junction.north else .south
      have marker : label ∈ valleyLabels (r.marks.map Prod.snd) := by
        rw [haveMarks]
        exact List.mem_cons_self
      have inWord : label ∈ word (r::rs) := by
        rw [word_eq_markLabels]
        exact List.mem_append_left _ (List.mem_append_left _ marker)
      exact Bool.noConfusion ((turns _ inWord).symm.trans (valleyLabels_isRay marker))
    · exact ih (fun j inWord => turns j (by rw [word_eq_markLabels]; exact List.mem_append_right _ inWord)) r mem

open RayDiagram RayMatching in
/-- A valley with only terminal turns outside it is read from three
consecutive runs, with all other runs unmarked. -/
theorem read_valley_between_terminal_turns {runs : List Run} {leading trailing : List Junction}
    {left middle right : List Ray} (checked : check runs = true)
    (leadingTurns : ∀ j ∈ leading, j.switchWalls = false)
    (trailingTurns : ∀ j ∈ trailing, j.switchWalls = false)
    (read : word runs = leading ++ (valleyLabels left ++ .east :: (valleyLabels middle ++ .west ::
      (valleyLabels right ++ trailing)))) :
    ∃ (pre : List Run) (a b c : Run) (post : List Run), runs = pre ++ a :: b :: c :: post ∧
      (∀ r ∈ pre ++ post, r.marks = []) ∧ b.height < a.height ∧ b.height < c.height ∧
      a.marks.map Prod.snd = left ∧ b.marks.map Prod.snd = middle ∧ c.marks.map Prod.snd = right := by
  obtain ⟨pre, body, shape, noFront, readBody⟩ := word_strip_initial_turns leadingTurns read
  obtain ⟨a, b, tail, rfl, labelsA, descends, readTail⟩ := word_starts_with_run (turn := .east) rfl readBody
  obtain ⟨b', c, post, same, labelsB, ascends, readPost⟩ := word_starts_with_run (turn := .west) rfl readTail
  obtain ⟨eq, rfl⟩ := List.cons.inj same
  subst b'
  have heights := heights_nodup_of_check checked
  have bh : b.height < a.height := by split at descends <;> simp_all
  have cb : b.height < c.height := by
    have diff : b.height ≠ c.height := by
      rw [shape, List.map_append, List.nodup_append] at heights
      have distinct := (List.nodup_cons.mp (List.nodup_cons.mp heights.2.1).2).1
      exact fun eq => distinct (by simp [eq])
    split at ascends
    · cases ascends
    · omega
  have markedTail : c.marks.map Prod.snd = right ∧ (∀ r ∈ post, r.marks = []) := by
    cases trailing with
    | nil =>
      simp only [List.append_nil] at readPost
      have count : (word (c::post)).countP (fun j => !j.switchWalls) = 0 := by
        rw [readPost]
        exact List.countP_eq_zero.mpr (fun j mem => by simp [valleyLabels_isRay mem])
      rw [word_turn_count, List.length_cons, Nat.add_sub_cancel] at count
      have empty := List.length_eq_zero_iff.mp count
      subst post
      exact ⟨valleyLabels_injective (by simpa only [word_eq_markLabels, List.append_nil, word, valleyLabels, List.map_map, Function.comp_def] using readPost), by simp⟩
    | cons next remaining =>
      obtain ⟨c', d, rest, same, labels, _, later⟩ :=
        word_starts_with_run (trailingTurns next List.mem_cons_self) readPost
      obtain ⟨eq, rfl⟩ := List.cons.inj same
      subst c'
      have noRear := unmarked_of_word_only_turns (runs := d::rest) (fun j mem =>
        trailingTurns j (List.mem_cons_of_mem _ (later ▸ mem)))
      exact ⟨labels, noRear⟩
  exact ⟨pre, a, b, c, post, shape, fun r mem => (List.mem_append.mp mem).elim
    (noFront r) (markedTail.2 r), bh, cb, labelsA, labelsB, markedTail.1⟩

open RayDiagram RayMatching in
private theorem word_turn_after_leading {runs : List Run} {leading tail : List Junction}
    {rays : List Ray} {turn : Junction} (isTurn : turn.switchWalls = false)
    (read : word runs = leading ++ (valleyLabels rays ++ turn :: tail)) :
    ∃ pre a b rest, runs = pre ++ a :: b :: rest ∧
      rays <:+ a.marks.map Prod.snd ∧
      (if b.height < a.height then Junction.east else .west) = turn ∧ word (b :: rest) = tail := by
  have memTurn : turn ∈ word runs := by
    rw [read]
    exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  induction runs generalizing leading with
  | nil => simp [word] at memTurn
  | cons a rs ih =>
    cases rs with
    | nil =>
      have ray : turn ∈ valleyLabels (a.marks.map Prod.snd) := by
        simpa only [word_eq_markLabels, word, List.append_nil, valleyLabels, List.map_map, Function.comp_def] using memTurn
      exact Bool.noConfusion (isTurn.symm.trans (valleyLabels_isRay ray))
    | cons b rest =>
      let labels := valleyLabels (a.marks.map Prod.snd)
      let connector := if b.height < a.height then Junction.east else .west
      change word (a :: b :: rest) = _ at read
      have shape : labels ++ connector :: word (b :: rest) = leading ++ (valleyLabels rays ++ turn :: tail) := by
        simpa only [word_eq_markLabels a, List.append_assoc, List.singleton_append] using read
      by_cases longer : labels.length < leading.length
      · have shifted := congrArg (List.drop (labels.length + 1)) shape
        rw [List.drop_append_of_le_length (by omega : labels.length + 1 ≤ leading.length)] at shifted
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show labels.length + 1 - labels.length = 1 by omega] at shifted
        change word (b :: rest) = _ at shifted
        have mem : turn ∈ word (b :: rest) := by
          rw [shifted]
          exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
        obtain ⟨pre, u, v, rest', split, suffix, readTurn, more⟩ := ih shifted mem
        exact ⟨a :: pre, u, v, rest', congrArg (List.cons a) split, suffix, readTurn, more⟩
      · have shifted := congrArg (List.drop leading.length) shape
        rw [List.drop_append_of_le_length (by omega : leading.length ≤ labels.length), List.drop_left] at shifted
        have before := ray_prefix_eq (a := connector) (b := turn)
          (by dsimp [connector]; split <;> rfl) isTurn
          (fun _ mem => valleyLabels_isRay (List.mem_of_mem_drop mem))
          (fun _ => valleyLabels_isRay) shifted
        have dropLabels : (a.marks.map Prod.snd).drop leading.length = rays := by
          apply valleyLabels_injective
          simpa only [labels, valleyLabels, List.map_drop] using before.1
        have suffix : rays <:+ a.marks.map Prod.snd :=
          ⟨(a.marks.map Prod.snd).take leading.length, by rw [← dropLabels, List.take_append_drop]⟩
        exact ⟨[], a, b, rest, rfl, suffix, before.2⟩

open RayDiagram RayMatching in
private theorem word_ray_prefix {c : Run} {post : List Run} {rays : List Ray} {tail : List Junction}
    (read : word (c :: post) = valleyLabels rays ++ tail) : rays <+: c.marks.map Prod.snd := by
  let onlyRays := List.takeWhile Junction.switchWalls
  have keeps (a : List Ray) : (valleyLabels a).takeWhile Junction.switchWalls = valleyLabels a :=
    List.takeWhile_eq_self_iff.mpr (fun _ => valleyLabels_isRay)
  have head : onlyRays (word (c :: post)) = valleyLabels (c.marks.map Prod.snd) := by
    change List.takeWhile _ _ = _
    rw [word_eq_markLabels, List.append_assoc, List.takeWhile_append, keeps, ite_eq_left rfl]
    cases post with
    | nil => simp [word]
    | cons d rest =>
      change _ ++ ((if d.height < c.height then .east else .west) :: word (d :: rest)).takeWhile Junction.switchWalls = _
      rw [List.takeWhile_cons, show (if d.height < c.height then Junction.east else .west).switchWalls = false by split <;> rfl]
      simp
  have front : valleyLabels rays <+: valleyLabels (c.marks.map Prod.snd) := by
    refine ⟨onlyRays tail, ?_⟩
    rw [← head, read]
    simp only [onlyRays, List.takeWhile_append, keeps, ↓reduceIte]
  rw [List.prefix_iff_eq_take] at front ⊢
  apply valleyLabels_injective
  simpa only [valleyLabels, List.length_map, List.map_take] using front

open RayDiagram RayMatching in
/-- A ray-bounded valley factor starts in a suffix of one run and ends
in a prefix of the third. Its middle run lies below both outer runs. -/
theorem read_valley_factor {runs : List Run} {leading trailing : List Junction}
    {left middle right : List Ray} (checked : check runs = true)
    (read : word runs = leading ++ (valleyLabels left ++ .east :: (valleyLabels middle ++ .west ::
      (valleyLabels right ++ trailing)))) :
    ∃ (pre : List Run) (a b c : Run) (post : List Run), runs = pre ++ a :: b :: c :: post ∧
      b.height < a.height ∧ b.height < c.height ∧ left <:+ a.marks.map Prod.snd ∧
      b.marks.map Prod.snd = middle ∧ right <+: c.marks.map Prod.snd := by
  obtain ⟨pre, a, b, rest, shape, labelsA, descends, readTail⟩ := word_turn_after_leading (turn := .east) rfl read
  obtain ⟨b', c, post, same, labelsB, ascends, readPost⟩ := word_starts_with_run (turn := .west) rfl readTail
  obtain ⟨eq, rfl⟩ := List.cons.inj same
  subst b'
  have heights := heights_nodup_of_check checked
  have bh : b.height < a.height := by split at descends <;> simp_all
  have cb : b.height < c.height := by
    have diff : b.height ≠ c.height := by
      rw [shape, List.map_append, List.nodup_append] at heights
      have distinct := (List.nodup_cons.mp (List.nodup_cons.mp heights.2.1).2).1
      exact fun eq => distinct (by simp [eq])
    split at ascends
    · cases ascends
    · omega
  exact ⟨pre, a, b, c, post, shape, bh, cb, labelsA, labelsB, word_ray_prefix readPost⟩

end MapFolding.GluingCandidate
