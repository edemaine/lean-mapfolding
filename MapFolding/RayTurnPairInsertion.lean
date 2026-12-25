import MapFolding.RaySplice
import MapFolding.BoundaryFiniteCaps
import MapFolding.RayTurnPairInsertionCheck

/-! Inserting two same-sign turns inside an existing horizontal gap. -/

namespace MapFolding.RayDiagram

open RayMatching

namespace TurnPairInsertion

variable (s : TurnPairInsertion)

private def marks (r : Run) : List Junction :=
  r.marks.map fun m => if m.2 = .north then .north else .south

private def connector (a b : Run) : Junction := if b.height < a.height then .east else .west

private def entering : List Run → Run → List Junction
  | [], _ => []
  | a :: pre, r => marks a ++ connector a ((pre ++ [r]).headD r) :: entering pre r

private def leaving (r : Run) : List Run → List Junction
  | [] => []
  | a :: post => connector r a :: word (a :: post)

private theorem word_context (pre : List Run) (r : Run) (post : List Run) :
    word (pre ++ r :: post) = entering pre r ++ marks r ++ leaving r post := by
  induction pre with
  | nil => cases post <;> simp [word,entering,leaving,marks,connector]
  | cons a pre ih =>
    have append : entering (a :: pre) r = marks a ++
        connector a ((pre ++ [r]).headD r) :: entering pre r := rfl
    rw [append, List.append_assoc, List.cons_append, List.append_assoc, List.cons_append, ← List.append_assoc (entering pre r), ← ih]
    cases pre <;> simp [word,marks,connector,List.append_assoc]

private theorem marks_lift (r : Run) : marks (lift r) = marks r := by
  simp [marks,lift,Run.reindex,List.map_map,Function.comp_def]
  intros
  rfl

private theorem connector_lift (r t : Run) : connector (lift r) (lift t) = connector r t := by
  have order : y t.height < y r.height ↔ t.height < r.height := by unfold y; omega
  simp [connector,lift,Run.reindex,order]

private theorem word_lift (runs : List Run) : word (runs.map lift) = word runs := by
  have coord : CoordinateOrder runs x y :=
    ⟨fun _ _ => by unfold x; omega,fun _ _ => by unfold y; omega⟩
  exact coord.word_reindex

private theorem entering_lift (pre : List Run) (r : Run) :
    entering (pre.map lift) (lift r) = entering pre r := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    have head : ((pre.map lift ++ [lift r]).headD (lift r)) = lift ((pre ++ [r]).headD r) := by
      cases pre <;> rfl
    simp only [List.map_cons,entering,head,marks_lift,connector_lift,ih]

private theorem entering_early : entering (s.before.map lift) s.early = entering s.before s.run := by
  have h : s.early.height = (lift s.run).height := by simp [early,level,lift,Run.reindex]
  rw [← entering_lift s.before s.run]
  generalize s.before.map lift = pre
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    have head : ((pre ++ [s.early]).headD s.early).height =
        ((pre ++ [lift s.run]).headD (lift s.run)).height := by
      cases pre
      · exact h
      · rfl
    simp only [entering,ih,connector,head]

private theorem leaving_late (checked : check s.old = true) :
    leaving s.late (s.after.map lift) = leaving s.run s.after := by
  cases tail : s.after with
  | nil => rfl
  | cons r rest =>
    have mem : r ∈ s.before ++ s.after := by simp [tail]
    have same : (lift r).height < s.late.height ↔ r.height < s.run.height :=
      (s.level_order (k := 2) (by decide) r (s.other_height checked mem)).2
    rw [List.map_cons,leaving,leaving,connector,connector,← List.map_cons,word_lift]
    simp only [same]

private theorem insert_read (checked : check s.old = true) {before after : List Mark}
    (left : s.run.marks.filter s.earlyMark = before)
    (right : s.run.marks.filter (fun m => !s.earlyMark m) = after) :
    word s.new =
      (entering s.before s.run ++ before.map (fun m => if m.2 = .north then .north else .south)) ++
      (if s.east then .east else .west) :: (if s.east then .east else .west) ::
      (after.map (fun m => if m.2 = .north then .north else .south) ++ leaving s.run s.after) := by
  have first : connector s.early s.bridge = (if s.east then .east else .west) := by
    cases d : s.east <;> simp [connector,early,bridge,level,d,y]
  have second : connector s.bridge s.late = (if s.east then .east else .west) := by
    cases d : s.east <;> simp [connector,bridge,late,level,d,y]
  rw [new, word_context, entering_early]
  change (entering s.before s.run ++ marks s.early ++ connector s.early s.bridge ::
    connector s.bridge s.late :: word (s.late :: s.after.map lift)) = _
  have tailWord : word (s.late :: s.after.map lift) = marks s.late ++ leaving s.run s.after := by
    simpa only [List.nil_append,entering,s.leaving_late checked] using
      word_context [] s.late (s.after.map lift)
  rw [tailWord, first, second]
  simp only [marks,early,late,left,right,List.map_map,Function.comp_def]

private theorem points_before (r : Run) (order : r.wellOrdered = true) :
    r.points.Pairwise (Before r.forward) := by
  have sorted := r.pointsLeftToRight_increasing order
  cases d : r.forward
  · change r.points.Pairwise (fun a b => b < a)
    simpa [Run.pointsLeftToRight,d,List.pairwise_reverse] using sorted
  · change r.points.Pairwise (· < ·)
    simpa [Run.pointsLeftToRight,d] using sorted

private theorem find_scoped_gap (runs : List Run) (nonempty : runs ≠ []) (k : Nat) (bound : k ≤ (word runs).length) :
    ∃ pre r post a, runs = pre ++ r :: post ∧ a ≤ r.marks.length ∧ k = (entering pre r).length + a := by
  induction runs generalizing k with
  | nil => contradiction
  | cons r tail ih =>
    by_cases within : k ≤ r.marks.length
    · exact ⟨[],r,tail,k,rfl,within,by simp [entering]⟩
    · cases tail with
      | nil => simp [word] at bound; omega
      | cons t tail =>
        let smaller := k-r.marks.length-1
        have bounded : smaller ≤ (word (t :: tail)).length := by
          have words : word (r :: t :: tail) = marks r ++ connector r t :: word (t :: tail) := by
            simp [word,marks,connector]
          simp only [words,marks,List.length_append,List.length_map,List.length_cons] at bound
          dsimp [smaller]
          omega
        obtain ⟨pre,p,post,a,eq,ha,index⟩ := ih (List.cons_ne_nil _ _) smaller bounded
        refine ⟨r :: pre,p,post,a,congrArg (r :: ·) eq,ha,?_⟩
        simp only [entering, marks, List.length_append, List.length_map, List.length_cons]
        dsimp [smaller] at index
        omega

private theorem choose_coordinate (r : Run) (ordered : r.wellOrdered = true)
    (k : Nat) (bound : k ≤ r.marks.length) :
    ∃ x₀, r.left ≤ x₀ ∧ x₀ < r.right ∧ x₀ ∈ r.points ∧
      r.marks.filter (fun m => if r.forward then m.1 ≤ x₀ else x₀ < m.1) = r.marks.take k ∧
      r.marks.filter (fun m => !(if r.forward then m.1 ≤ x₀ else x₀ < m.1) : Mark → Bool) = r.marks.drop k := by
  have length : r.points.length = r.marks.length+2 := by simp [Run.points]
  let a := r.points[k]'(by omega)
  let b := r.points[k+1]'(by omega)
  let c := if r.forward then a else b
  have orderedAt {i j : Nat} (hi : i < r.points.length) (hj : j < r.points.length) (lt : i < j) :
      Before r.forward r.points[i] r.points[j] :=
    List.pairwise_iff_getElem.mp (points_before r ordered) i j hi hj lt
  have ab : Before r.forward a b := orderedAt (by omega) (by omega) (Nat.lt_succ_self _)
  have am : a ∈ r.points := List.getElem_mem _
  have bm : b ∈ r.points := List.getElem_mem _
  have aSpan := r.point_between_edges ordered am
  have bSpan := r.point_between_edges ordered bm
  have keep {i : Nat} (hi : i < r.marks.length) :
      (if r.forward then r.marks[i].1 ≤ c else c < r.marks[i].1) ↔ i < k := by
    have reads : r.points[i+1]'(by omega) = r.marks[i].1 := by
      simp only [Run.points,List.cons_append,List.getElem_cons_succ,
        List.getElem_append_left (show i < (r.marks.map Prod.fst).length by simpa using hi),List.getElem_map]
    by_cases early : i < k
    · apply iff_of_true _ early
      cases d : r.forward
      · have h := orderedAt (i := i+1) (j := k+1) (by omega) (by omega) (by omega)
        rw [reads] at h
        simpa [Before,d,c,b] using h
      · rcases Nat.lt_or_eq_of_le (show i+1 ≤ k by omega) with lt | eq
        · have h := orderedAt (i := i+1) (j := k) (by omega) (by omega) lt
          rw [reads] at h
          simpa [c,d] using (show r.marks[i].1 < a from by simpa [Before,d,a] using h).le
        · have equal : r.marks[i].1 = a := reads.symm.trans (by simp [a,eq])
          simpa [c,d] using equal.le
    · apply iff_of_false _ early
      cases d : r.forward
      · rcases Nat.lt_or_eq_of_le (show k+1 ≤ i+1 by omega) with lt | eq
        · have h := orderedAt (i := k+1) (j := i+1) (by omega) (by omega) lt
          rw [reads] at h
          simpa [c,d] using (show r.marks[i].1 < b from by simpa [Before,d,b] using h).not_gt
        · have equal : r.marks[i].1 = b := reads.symm.trans (by simp [b,← eq])
          simpa [c,d] using equal.not_gt
      · have h := orderedAt (i := k) (j := i+1) (by omega) (by omega) (by omega)
        rw [reads] at h
        simpa [c,d] using (show a < r.marks[i].1 from by simpa [Before,d,a] using h).not_ge
  let pick (m : Mark) : Bool := if r.forward then m.1 ≤ c else c < m.1
  have head (m : Mark) (mem : m ∈ r.marks.take k) : pick m = true := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    have hk : i < k := by simp only [List.length_take] at hi; omega
    have hm : i < r.marks.length := by simp only [List.length_take] at hi; omega
    have yes := (keep hm).mpr hk
    cases d : r.forward <;> simpa [pick,d] using yes
  have tail (m : Mark) (mem : m ∈ r.marks.drop k) : pick m = false := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    have hm : k+i < r.marks.length := by simp only [List.length_drop] at hi; omega
    have no := (keep hm).not.mpr (by omega : ¬ k+i < k)
    cases d : r.forward <;> simpa [pick,d] using no
  have filters : (r.marks.filter pick = r.marks.take k) ∧
      (r.marks.filter (fun m => !pick m) = r.marks.drop k) := by
    conv in r.marks.filter _ => rw [← List.take_append_drop k r.marks, List.filter_append]
    conv in r.marks.filter _ => rw [← List.take_append_drop k r.marks, List.filter_append]
    have a₁ : (r.marks.take k).filter pick = r.marks.take k := List.filter_eq_self.mpr head
    have b₁ : (r.marks.drop k).filter pick = [] := List.filter_eq_nil_iff.mpr (fun m hm => by simp [tail m hm])
    have a₂ : (r.marks.take k).filter (fun m => !pick m) = [] :=
      List.filter_eq_nil_iff.mpr (fun m hm => by simp [head m hm])
    have b₂ : (r.marks.drop k).filter (fun m => !pick m) = r.marks.drop k :=
      List.filter_eq_self.mpr (fun m hm => by simp [tail m hm])
    rw [a₁,b₁,a₂,b₂,List.append_nil,List.nil_append]
    exact ⟨rfl,rfl⟩
  refine ⟨c,?_ ,?_ ,?_,filters.1,filters.2⟩
  · cases d : r.forward
    · simpa [c,d] using bSpan.1
    · simpa [c,d] using aSpan.1
  · cases d : r.forward
    · simpa [c,d] using (show b < a from by simpa [Before,d] using ab).trans_le aSpan.2
    · simpa [c,d] using (show a < b from by simpa [Before,d] using ab).trans_le bSpan.2
  · cases d : r.forward
    · simpa [c,d] using bm
    · simpa [c,d] using am

private theorem Source.span_bounds {s : TurnPairInsertion} {p r : Run} (rel : s.Source p r)
    (inside : s.Interior) : x p.left ≤ r.left ∧ r.right ≤ x p.right := by
  obtain ⟨spans, bl, br⟩ := s.spans inside
  have lo := inside.1
  have hi := inside.2
  have lowerBound : x s.run.left ≤ TurnPairInsertion.lower s.cut := by simp [x,TurnPairInsertion.lower]; omega
  have upperBound : upper s.cut ≤ x s.run.right := by simp [x,upper]; omega
  cases rel with
  | lifted _ => exact ⟨(lifts _).1.ge,(lifts _).2.1.le⟩
  | early =>
    split at spans
    · rw [spans.1,spans.2.1]
      exact ⟨le_rfl,upperBound⟩
    · rw [spans.2.2.1,spans.2.2.2]
      exact ⟨lowerBound,le_rfl⟩
  | late =>
    split at spans
    · rw [spans.2.2.1,spans.2.2.2]
      exact ⟨lowerBound,le_rfl⟩
    · rw [spans.1,spans.2.1]
      exact ⟨le_rfl,upperBound⟩
  | bridge => rw [bl,br]; exact ⟨lowerBound,upperBound⟩

private theorem exists_extreme_finish (inside : s.Interior)
    {pre : List Run} {last : Run} (read : s.old = pre ++ [last])
    (extreme : ∀ r ∈ pre, if last.forward then r.right < last.finish else last.finish < r.left) :
    ∃ pre' last', s.new = pre' ++ [last'] ∧
      ∀ r ∈ pre', if last'.forward then r.right < last'.finish else last'.finish < r.left := by
  have lift_finish (r : Run) : (lift r).finish = x r.finish := rfl
  have scaled {p r : Run} (origin : s.Source p r) (atPre : p ∈ pre) :
      if last.forward then r.right < x last.finish else x last.finish < r.left := by
    have old := extreme p atPre
    have bounds := origin.span_bounds inside
    cases dir : last.forward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte, x] at bounds old ⊢ <;> omega
  by_cases empty : s.after = []
  · have old : s.before ++ [s.run] = pre ++ [last] := by simpa [old,empty] using read
    have same : s.run = last := by simpa using congrArg List.getLast? old
    have first : s.before = pre := List.append_cancel_right (same ▸ old)
    refine ⟨s.before.map lift ++ [s.early,s.bridge],s.late,by simp [new,empty],?_⟩
    intro r mem
    have dir := (s.directions inside).2.2.trans (congrArg Run.forward same)
    change (if s.late.forward then r.right < x s.run.finish else x s.run.finish < r.left)
    rw [dir,same]
    rcases List.mem_append.mp mem with lifted | new
    · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp lifted
      exact scaled (.lifted (List.mem_append_left _ pm)) (first ▸ pm)
    · rw [← same]
      obtain ⟨spans,bl,br⟩ := s.spans inside
      have lo := inside.1
      have hi := inside.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      cases heading : s.run.forward
      · simp only [heading, Bool.false_eq_true, ↓reduceIte] at spans ⊢
        have le : s.run.finish ≤ s.run.start := by simpa [Run.forward] using heading
        have finish : s.run.finish = s.run.left := (Nat.min_eq_right le).symm
        rw [finish]
        rcases new with rfl | rfl
        · rw [spans.2.2.1]
          change 6 * s.run.left < 6 * s.cut + 2
          omega
        · rw [bl]
          change 6 * s.run.left < 6 * s.cut + 2
          omega
      · simp only [heading, ↓reduceIte] at spans ⊢
        have lt : s.run.start < s.run.finish := by simpa [Run.forward] using heading
        have finish : s.run.finish = s.run.right := (Nat.max_eq_right lt.le).symm
        rw [finish]
        rcases new with rfl | rfl
        · rw [spans.2.1]
          change 6 * s.cut + 4 < 6 * s.run.right
          omega
        · rw [br]
          change 6 * s.cut + 4 < 6 * s.run.right
          omega
  · let after := s.after.dropLast
    let ending := s.after.getLast empty
    have tail : s.after = after ++ [ending] := (List.dropLast_append_getLast empty).symm
    have old : (s.before ++ s.run :: after) ++ [ending] = pre ++ [last] := by
      simpa [old,tail,List.append_assoc] using read
    have same : ending = last := by
      simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq]
        using congrArg List.getLast? old
    have preEq : s.before ++ s.run :: after = pre := List.append_cancel_right (same ▸ old)
    refine ⟨s.before.map lift ++ s.early :: s.bridge :: s.late :: after.map lift,
      lift last, by simp [new,tail,same],?_⟩
    intro r mem
    rw [(lifts last).2.2, lift_finish]
    have source : ∃ p ∈ pre, s.Source p r := by
      simp only [List.mem_append, List.mem_map, List.mem_cons] at mem
      rcases mem with ⟨p,pm,rfl⟩ | rfl | rfl | rfl | ⟨p,pm,rfl⟩
      · exact ⟨p,preEq ▸ List.mem_append_left _ pm,.lifted (List.mem_append_left _ pm)⟩
      · exact ⟨s.run,preEq ▸ List.mem_append_right _ List.mem_cons_self,.early⟩
      · exact ⟨s.run,preEq ▸ List.mem_append_right _ List.mem_cons_self,.bridge⟩
      · exact ⟨s.run,preEq ▸ List.mem_append_right _ List.mem_cons_self,.late⟩
      · exact ⟨p,preEq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ pm),
          .lifted (List.mem_append_right _ (tail.symm ▸ List.mem_append_left _ pm))⟩
    obtain ⟨p,atPre,origin⟩ := source
    exact scaled origin atPre

end TurnPairInsertion

open TurnPairInsertion in
private theorem exists_insertion_of_checked {runs : List Run} {leading trailing : List Junction}
    (reads : word runs = leading ++ trailing) (checked : check runs = true) (east : Bool) :
    ∃ ins : TurnPairInsertion, ins.old = runs ∧ ins.Interior ∧ check ins.new = true ∧
      word ins.new = leading ++ (if east then .east else .west) :: (if east then .east else .west) :: trailing := by
  have nonempty : runs ≠ [] := by
    rintro rfl
    cases checked
  have bound : leading.length ≤ (word runs).length := by simp [reads]
  obtain ⟨pre,r,post,k,parts,markBound,position⟩ := find_scoped_gap runs nonempty leading.length bound
  have oldChecked : check (pre ++ r :: post) = true := parts ▸ checked
  have ordered := List.all_eq_true.mp (ordered_of_check oldChecked) r
    (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨cut, lo, hi, point, before, after⟩ := choose_coordinate r ordered k markBound
  let ins : TurnPairInsertion := ⟨pre,r,post,cut,east⟩
  have current : check ins.old = true := oldChecked
  have readsNew := ins.insert_read current before after
  have readOld : word runs =
      (entering pre r ++ (r.marks.take k).map (fun m => if m.2 = .north then .north else .south)) ++
      ((r.marks.drop k).map (fun m => if m.2 = .north then .north else .south) ++ leaving r post) := by
    rw [parts,word_context]
    unfold marks
    conv_lhs => rw [← List.take_append_drop k r.marks, List.map_append]
    simp only [List.append_assoc]
  obtain ⟨prefixRead,suffixRead⟩ := List.append_inj (readOld.symm.trans reads) (by
    simp only [List.length_append,List.length_map,List.length_take,Nat.min_eq_left markBound]
    exact position.symm)
  exact ⟨ins,parts.symm,⟨lo,hi⟩,ins.check_new ⟨lo,hi⟩ current point,
    by simpa only [ins,prefixRead,suffixRead] using readsNew⟩

/-- One pair of equal turns can be inserted at any gap of a checked
ray diagram. The new turns lie in a narrow interval beside the gap's
left endpoint. All original ray abscissas retain their order. -/
theorem exists_check_insert_turn_pair {runs : List Run} {leading trailing : List Junction}
    (reads : word runs = leading ++ trailing) (checked : check runs = true) (east : Bool) :
    ∃ newRuns, word newRuns = leading ++ (if east then .east else .west) ::
      (if east then .east else .west) :: trailing ∧ check newRuns = true := by
  obtain ⟨ins, _, _, valid, read⟩ := exists_insertion_of_checked reads checked east
  exact ⟨ins.new,read,valid⟩

/-- Equal-turn insertion also preserves a terminal endpoint beyond every
other run, even when the insertion subdivides the terminal run itself. -/
theorem exists_check_insert_turn_pair_of_extreme_finish {pre : List Run} {last : Run}
    {leading trailing : List Junction}
    (reads : word (pre ++ [last]) = leading ++ trailing)
    (checked : check (pre ++ [last]) = true)
    (extreme : ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left)
    (east : Bool) :
    ∃ pre' last', check (pre' ++ [last']) = true ∧
      word (pre' ++ [last']) = leading ++ (if east then .east else .west) ::
        (if east then .east else .west) :: trailing ∧
      ∀ s ∈ pre', if last'.forward then s.right < last'.finish else last'.finish < s.left := by
  obtain ⟨ins, old, inside, valid, read⟩ := exists_insertion_of_checked reads checked east
  obtain ⟨pre',last',new,exposed⟩ := ins.exists_extreme_finish inside old extreme
  exact ⟨pre',last',new ▸ valid,new ▸ read,exposed⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

/-- Morgan's cached search accepts a word obtained by inserting a pair
of east turns or a pair of west turns into any accepted word. -/
theorem solveWordCached_insert_turn_pair (leading trailing : List Junction) (east : Bool)
    (accepted : solveWordCached (leading ++ trailing) = true) :
    solveWordCached (leading ++ (if east then .east else .west) ::
      (if east then .east else .west) :: trailing) = true := by
  obtain ⟨runs, read, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    (RayDiagram.exists_check_insert_turn_pair read checked east)

end MapFolding.GluingCandidate
